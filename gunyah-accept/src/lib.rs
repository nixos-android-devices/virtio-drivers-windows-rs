//! virtio-gunyah-accept: a WDM function driver for crosvm's virtio-gunyah-accept device.
//!
//! The host SHAREs a runtime blob to a pseudo-unprotected Gunyah VM as a memparcel, and the RM
//! only installs the guest's stage-2 mapping when the guest accepts it: a VM with a device tree
//! does that from its own kernel, and a Windows VM cannot. This driver is that accept, moved out
//! of the GPU driver so the transport stays one device with one purpose.
//!
//! Wire contract with crosvm (`devices/src/virtio/gunyah_accept.rs`):
//!
//!   queue 0 requestq    host writes a 32-byte request into a buffer the driver posted
//!                       { u32 req_id, u32 op, u32 handle, u32 flags, u64 gpa, u64 size }
//!   queue 1 completionq driver posts an 8-byte completion { u32 req_id, i32 ret }
//!   queue 2 poolq       created only because the device requires all three; unused here
//!
//! The capability ids the raw HVC needs are served from the device config space, filled in from
//! the boot shim's handoff page because the shim is the only component that ever sees the
//! resource manager's device-tree node.
//!
//! Interrupts are not used: the device's INTx line would have to be connected before it is
//! meaningful to anyone, and the work here is a rare host request, so the worker thread polls
//! the used rings a millisecond at a time.

#![no_std]

extern crate alloc;

mod rm;
mod virtio;

use alloc::boxed::Box;
use core::ffi::c_void;
use core::mem::size_of;
use core::ptr::{null_mut, NonNull};
use core::sync::atomic::AtomicBool;
use core::sync::atomic::AtomicI32;
use core::sync::atomic::AtomicPtr;
use core::sync::atomic::AtomicU32;
use core::sync::atomic::AtomicU64;
use core::sync::atomic::Ordering;

use virtio::Dev;
use virtio::InitError;
use virtio::Queue;
use virtio::BAR_LEN;
use wdk::wdm::*;

/// Plain NTSTATUS values, so this driver does not depend on how a helper crate names them.
const STATUS_SUCCESS: NTSTATUS = 0x0000_0000;
const STATUS_UNSUCCESSFUL: NTSTATUS = 0xC000_0001;
const STATUS_INVALID_PARAMETER: NTSTATUS = 0xC000_000D;
const STATUS_INVALID_DEVICE_REQUEST: NTSTATUS = 0xC000_0010;
const STATUS_MORE_PROCESSING_REQUIRED: NTSTATUS = 0xC000_0016;
const STATUS_BUFFER_TOO_SMALL: NTSTATUS = 0xC000_0023;
const STATUS_INSUFFICIENT_RESOURCES: NTSTATUS = 0xC000_009A;
const STATUS_DEVICE_NOT_READY: NTSTATUS = 0xC000_00A3;

const SL_INVOKE_ON_CANCEL: u8 = 0x20;
const SL_INVOKE_ON_SUCCESS: u8 = 0x40;
const SL_INVOKE_ON_ERROR: u8 = 0x80;

const IO_NO_INCREMENT: i8 = 0;
/// KPROCESSOR_MODE::KernelMode.
const KERNEL_MODE: i8 = 0;

/// `CTL_CODE(FILE_DEVICE_UNKNOWN, 0x800, METHOD_BUFFERED, FILE_ANY_ACCESS)`.
const IOCTL_QUERY: u32 = 0x0022_2000;

const FDO_MAGIC: u32 = u32::from_le_bytes(*b"FDOA");
const CTL_MAGIC: u32 = u32::from_le_bytes(*b"CTLA");
const REPORT_MAGIC: u32 = u32::from_le_bytes(*b"GHRA");

/// What the driver has reached, for the control device to report. Never cleared, only advanced.
const STAGE_DRIVER_ENTRY: u32 = 1;
const STAGE_ADD_DEVICE: u32 = 2;
const STAGE_START: u32 = 3;
const STAGE_BAR_MAPPED: u32 = 4;
const STAGE_CONFIG_READY: u32 = 5;
const STAGE_VIRTIO_READY: u32 = 6;
const STAGE_WORKER_RUNNING: u32 = 7;
const STAGE_CONTROL_DEVICE: u32 = 8;
const STAGE_ERROR: u32 = 0x8000_0000;

static STAGE: AtomicU32 = AtomicU32::new(0);
static LAST_STATUS: AtomicU32 = AtomicU32::new(0);
static INIT_ERROR: AtomicU32 = AtomicU32::new(0);
static TX_CAPID: AtomicU64 = AtomicU64::new(0);
static RX_CAPID: AtomicU64 = AtomicU64::new(0);
static REQUESTS: AtomicU32 = AtomicU32::new(0);
static ACCEPTS_OK: AtomicU32 = AtomicU32::new(0);
static ACCEPTS_FAILED: AtomicU32 = AtomicU32::new(0);
static RELEASES: AtomicU32 = AtomicU32::new(0);
static LAST_REQ_ID: AtomicU32 = AtomicU32::new(0);
static LAST_RET: AtomicI32 = AtomicI32::new(0);
static LAST_HANDLE: AtomicU32 = AtomicU32::new(0);
static LAST_GPA: AtomicU64 = AtomicU64::new(0);
static LAST_SIZE: AtomicU64 = AtomicU64::new(0);
static HVC_SEND_ERRORS: AtomicU32 = AtomicU32::new(0);
static HVC_TIMEOUTS: AtomicU32 = AtomicU32::new(0);

/// The control device, so `DriverUnload` can take it away again.
static CONTROL_DEVICE: AtomicPtr<DEVICE_OBJECT> = AtomicPtr::new(null_mut());

const fn utf16(s: &str) -> [u16; 64] {
    let mut out = [0u16; 64];
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() && i < 63 {
        out[i] = bytes[i] as u16;
        i += 1;
    }
    out
}

static CTL_DEVICE_NAME: [u16; 64] = utf16("\\Device\\GunyahAcceptCtl");
static CTL_SYMLINK_NAME: [u16; 64] = utf16("\\DosDevices\\GunyahAccept");

unsafe fn init_unicode(dst: *mut UNICODE_STRING, src: &[u16]) {
    let mut chars = 0;
    while chars < src.len() && src[chars] != 0 {
        chars += 1;
    }
    unsafe {
        (*dst).Buffer = src.as_ptr() as *mut u16;
        (*dst).Length = (chars * 2) as USHORT;
        (*dst).MaximumLength = (src.len() * 2) as USHORT;
    }
}

fn nt_success(status: NTSTATUS) -> bool {
    (status as i32) >= 0
}

fn set_stage(stage: u32) {
    STAGE.store(stage, Ordering::Release);
}

fn set_last_status(status: NTSTATUS) {
    LAST_STATUS.store(status, Ordering::Release);
}

fn set_error(stage: u32, status: NTSTATUS) {
    set_stage(STAGE_ERROR | (stage & 0xFFFF));
    set_last_status(status);
}

#[global_allocator]
static GLOBAL_ALLOC: WdkAllocator = WdkAllocator;

#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    // A driver cannot unwind. The kernel's bugcheck at least names the failure, and this VM has
    // no other way to report that the transport got into a state it cannot leave.
    unsafe { KeBugCheck(0xDEADDEAD) }
}

// -------------------------------------------------------------------------------------------
// IRP stack helpers. The WDK exposes these as macros over the IRP's tail fields, which bindgen
// does not reproduce, so the few accesses are spelled out here once.

#[inline]
unsafe fn current_stack(irp: *mut IRP) -> *mut IO_STACK_LOCATION {
    unsafe { (*irp).Tail.Overlay.__bindgen_anon_2.__bindgen_anon_1.CurrentStackLocation }
}

#[inline]
unsafe fn next_stack(irp: *mut IRP) -> *mut IO_STACK_LOCATION {
    unsafe { current_stack(irp).sub(1) }
}

unsafe fn copy_stack_to_next(irp: *mut IRP) {
    unsafe { core::ptr::copy_nonoverlapping(current_stack(irp), next_stack(irp), 1) }
}

/// `IoSkipCurrentIrpStackLocation`: the lower driver sees our stack location, not a copy.
unsafe fn skip_current_stack(irp: *mut IRP) {
    unsafe {
        (*irp).CurrentLocation = (*irp).CurrentLocation.wrapping_add(1);
        (*irp).Tail.Overlay.__bindgen_anon_2.__bindgen_anon_1.CurrentStackLocation =
            current_stack(irp).add(1);
    }
}

unsafe fn complete_irp(irp: *mut IRP, status: NTSTATUS, information: usize) -> NTSTATUS {
    unsafe {
        *(*irp).IoStatus.__bindgen_anon_1.Status.as_mut() = status;
        (*irp).IoStatus.Information = information as ULONG_PTR;
        IofCompleteRequest(irp, IO_NO_INCREMENT);
    }
    status
}

// -------------------------------------------------------------------------------------------
// The driver object.

#[unsafe(no_mangle)]
pub unsafe extern "C" fn driver_entry(
    driver: *mut DRIVER_OBJECT,
    _registry_path: *mut UNICODE_STRING,
) -> NTSTATUS {
    set_stage(STAGE_DRIVER_ENTRY);
    if driver.is_null() {
        return STATUS_INVALID_PARAMETER;
    }
    unsafe {
        (*driver).DriverUnload = Some(driver_unload);
        let extension = (*driver).DriverExtension;
        if extension.is_null() {
            return STATUS_INVALID_PARAMETER;
        }
        (*extension).AddDevice = Some(add_device);
        (*driver).MajorFunction[IRP_MJ_PNP as usize] = Some(dispatch_pnp);
        (*driver).MajorFunction[IRP_MJ_POWER as usize] = Some(dispatch_power);
        (*driver).MajorFunction[IRP_MJ_SYSTEM_CONTROL as usize] = Some(dispatch_forward);
        (*driver).MajorFunction[IRP_MJ_CREATE as usize] = Some(dispatch_control);
        (*driver).MajorFunction[IRP_MJ_CLOSE as usize] = Some(dispatch_control);
        (*driver).MajorFunction[IRP_MJ_DEVICE_CONTROL as usize] = Some(dispatch_control);
        create_control_device(driver);
    }
    STATUS_SUCCESS
}

unsafe extern "C" fn driver_unload(_driver: *mut DRIVER_OBJECT) {
    let device = CONTROL_DEVICE.swap(null_mut(), Ordering::AcqRel);
    if !device.is_null() {
        unsafe {
            let mut link = core::mem::zeroed::<UNICODE_STRING>();
            init_unicode(&mut link, &CTL_SYMLINK_NAME);
            let _ = IoDeleteSymbolicLink(&mut link);
            IoDeleteDevice(device);
        }
    }
}

/// `\Device\GunyahAcceptCtl` -> `\DosDevices\GunyahAccept`: a query-only channel the test
/// scripts use to read the stage and the last accept result without a kernel debugger.
unsafe fn create_control_device(driver: *mut DRIVER_OBJECT) {
    unsafe {
        let mut name = core::mem::zeroed::<UNICODE_STRING>();
        init_unicode(&mut name, &CTL_DEVICE_NAME);
        let mut device: *mut DEVICE_OBJECT = null_mut();
        let status = IoCreateDevice(
            driver,
            size_of::<CtlExt>() as u32,
            &mut name,
            FILE_DEVICE_UNKNOWN,
            0,
            0,
            &mut device,
        );
        if status != STATUS_SUCCESS || device.is_null() {
            return;
        }
        let ext = (*device).DeviceExtension as *mut CtlExt;
        core::ptr::write(ext, CtlExt { magic: CTL_MAGIC });
        let mut link = core::mem::zeroed::<UNICODE_STRING>();
        init_unicode(&mut link, &CTL_SYMLINK_NAME);
        if IoCreateSymbolicLink(&mut link, &mut name) != STATUS_SUCCESS {
            IoDeleteDevice(device);
            return;
        }
        CONTROL_DEVICE.store(device, Ordering::Release);
        set_stage(STAGE_CONTROL_DEVICE);
    }
}

// -------------------------------------------------------------------------------------------
// The function device object.

struct FdoExt {
    magic: u32,
    attached: *mut DEVICE_OBJECT,
    stop: Option<Box<AtomicBool>>,
    worker: Option<Box<Worker>>,
    thread: Option<KeThread>,
}

struct CtlExt {
    magic: u32,
}

unsafe fn fdo_ext(device: *mut DEVICE_OBJECT) -> Option<*mut FdoExt> {
    if device.is_null() {
        return None;
    }
    let ext = unsafe { (*device).DeviceExtension as *mut FdoExt };
    if ext.is_null() || unsafe { (*ext).magic } != FDO_MAGIC {
        None
    } else {
        Some(ext)
    }
}

unsafe extern "C" fn add_device(
    driver: *mut DRIVER_OBJECT,
    pdo: *mut DEVICE_OBJECT,
) -> NTSTATUS {
    set_stage(STAGE_ADD_DEVICE);
    if pdo.is_null() {
        return STATUS_INVALID_PARAMETER;
    }
    unsafe {
        let mut fdo: *mut DEVICE_OBJECT = null_mut();
        // OUR driver object, not the PDO's: the FDO belongs to this driver's device list.
        // Using the bus driver's object links the FDO into pci.sys's list, and it later walks
        // a device it knows nothing about -- a system-thread AV in pci.sys.
        let status = IoCreateDevice(
            driver,
            size_of::<FdoExt>() as u32,
            null_mut(),
            FILE_DEVICE_UNKNOWN,
            0,
            0,
            &mut fdo,
        );
        if status != STATUS_SUCCESS || fdo.is_null() {
            set_last_status(status);
            return status;
        }
        let ext = (*fdo).DeviceExtension as *mut FdoExt;
        core::ptr::write(
            ext,
            FdoExt {
                magic: FDO_MAGIC,
                attached: null_mut(),
                stop: None,
                worker: None,
                thread: None,
            },
        );
        // Our stack location plus the devices below us.
        (*fdo).StackSize = (*pdo).StackSize + 1;
        let attached = IoAttachDeviceToDeviceStack(fdo, pdo);
        if attached.is_null() {
            IoDeleteDevice(fdo);
            return STATUS_UNSUCCESSFUL;
        }
        (*ext).attached = attached;
        (*fdo).Flags &= !DO_DEVICE_INITIALIZING;
    }
    STATUS_SUCCESS
}

unsafe extern "C" fn dispatch_forward(
    device: *mut DEVICE_OBJECT,
    irp: *mut IRP,
) -> NTSTATUS {
    if let Some(ext) = unsafe { fdo_ext(device) } {
        unsafe {
            skip_current_stack(irp);
            IofCallDriver((*ext).attached, irp)
        }
    } else {
        unsafe { complete_irp(irp, STATUS_INVALID_DEVICE_REQUEST, 0) }
    }
}

unsafe extern "C" fn dispatch_power(device: *mut DEVICE_OBJECT, irp: *mut IRP) -> NTSTATUS {
    if let Some(ext) = unsafe { fdo_ext(device) } {
        unsafe {
            // Power IRPs go down through the power manager, not IofCallDriver: PoCallDriver
            // takes the per-device power-IRP lock and, on completion, lets the power manager
            // advance the state machine. Calling IofCallDriver here leaves a system power
            // transition -- a shutdown -- waiting for a completion nobody will report.
            PoStartNextPowerIrp(irp);
            skip_current_stack(irp);
            PoCallDriver((*ext).attached, irp)
        }
    } else {
        unsafe { complete_irp(irp, STATUS_INVALID_DEVICE_REQUEST, 0) }
    }
}

unsafe extern "C" fn dispatch_pnp(device: *mut DEVICE_OBJECT, irp: *mut IRP) -> NTSTATUS {
    let Some(ext) = (unsafe { fdo_ext(device) }) else {
        return unsafe { complete_irp(irp, STATUS_INVALID_DEVICE_REQUEST, 0) };
    };
    let stack = unsafe { current_stack(irp) };
    let minor = unsafe { (*stack).MinorFunction } as u32;
    match minor {
        IRP_MN_START_DEVICE => {
            // The resources are only valid on our own stack location, and forwarding moves the
            // pointer, so hold on to the list before the lower driver runs.
            let resources =
                unsafe { (*stack).Parameters.StartDevice.AllocatedResourcesTranslated };
            let lower = unsafe { forward_sync(irp, (*ext).attached) };
            let status = if nt_success(lower) {
                unsafe { start_device(ext, resources) }
            } else {
                lower
            };
            unsafe { complete_irp(irp, status, 0) }
        }
        IRP_MN_REMOVE_DEVICE => unsafe {
            let attached = (*ext).attached;
            stop_worker(ext);
            complete_irp(irp, STATUS_SUCCESS, 0);
            if !attached.is_null() {
                IoDetachDevice(attached);
            }
            (*ext).magic = 0;
            core::ptr::drop_in_place(ext);
            IoDeleteDevice(device);
            STATUS_SUCCESS
        },
        IRP_MN_STOP_DEVICE | IRP_MN_SURPRISE_REMOVAL => unsafe {
            stop_worker(ext);
            complete_irp(irp, STATUS_SUCCESS, 0)
        },
        _ => unsafe {
            skip_current_stack(irp);
            IofCallDriver((*ext).attached, irp)
        },
    }
}

unsafe extern "C" fn start_completion(
    _device: PDEVICE_OBJECT,
    _irp: PIRP,
    context: PVOID,
) -> NTSTATUS {
    unsafe { KeSetEvent(context as *mut KEVENT, 0, 0) };
    STATUS_MORE_PROCESSING_REQUIRED
}

/// Forward an IRP down and wait for it at PASSIVE_LEVEL, then return its final status.
unsafe fn forward_sync(irp: *mut IRP, attached: *mut DEVICE_OBJECT) -> NTSTATUS {
    unsafe {
        let mut event = core::mem::zeroed::<KEVENT>();
        KeInitializeEvent(&mut event, EVENT_TYPE::NotificationEvent, 0);
        copy_stack_to_next(irp);
        let next = next_stack(irp);
        (*next).CompletionRoutine = Some(start_completion);
        (*next).Context = &mut event as *mut _ as PVOID;
        (*next).Control = SL_INVOKE_ON_SUCCESS | SL_INVOKE_ON_ERROR | SL_INVOKE_ON_CANCEL;
        let _ = IofCallDriver(attached, irp);
        let _ = KeWaitForSingleObject(
            &mut event as *mut _ as PVOID,
            KWAIT_REASON::Executive,
            KERNEL_MODE,
            0,
            null_mut(),
        );
        *(*irp).IoStatus.__bindgen_anon_1.Status.as_ref()
    }
}

unsafe fn start_device(ext: *mut FdoExt, resources: PCM_RESOURCE_LIST) -> NTSTATUS {
    set_stage(STAGE_START);

    let Some((bar_base, bar_len)) = (unsafe { find_bus_memory(resources) }) else {
        set_error(1, STATUS_DEVICE_NOT_READY);
        return STATUS_DEVICE_NOT_READY;
    };

    // SAFETY: BAR_LEN is the size the transport capability describes; the range is the device's
    // own translated memory window.
    let Some(mmio) = mm_map_io_space(bar_base, bar_len.min(BAR_LEN), MEMORY_CACHING_TYPE::MmNonCached)
    else {
        set_error(2, STATUS_INSUFFICIENT_RESOURCES);
        return STATUS_INSUFFICIENT_RESOURCES;
    };
    set_stage(STAGE_BAR_MAPPED);

    // SAFETY: the mapping covers the transport BAR for as long as the device is started.
    let dev = unsafe { Dev::new(mmio) };

    let (tx_capid, rx_capid) = match dev.rm_capids() {
        Ok(ids) => ids,
        Err(e) => {
            INIT_ERROR.store(init_error_code(e), Ordering::Release);
            set_error(3, STATUS_DEVICE_NOT_READY);
            mm_unmap_io_space(mmio, bar_len.min(BAR_LEN));
            return STATUS_DEVICE_NOT_READY;
        }
    };
    TX_CAPID.store(tx_capid, Ordering::Release);
    RX_CAPID.store(rx_capid, Ordering::Release);
    set_stage(STAGE_CONFIG_READY);

    // A device reset needs 100 ms before it may be driven again (virtio 1.1, 2.4.2).
    dev.reset();
    let _ = ke_delay_execution_thread(NtTime::relative_ms(100));

    if let Err(e) = dev.negotiate() {
        INIT_ERROR.store(init_error_code(e), Ordering::Release);
        set_error(4, STATUS_DEVICE_NOT_READY);
        mm_unmap_io_space(mmio, bar_len.min(BAR_LEN));
        return STATUS_DEVICE_NOT_READY;
    }

    let Some(req_q) = Queue::new(virtio_queue_size()) else {
        set_error(5, STATUS_INSUFFICIENT_RESOURCES);
        mm_unmap_io_space(mmio, bar_len.min(BAR_LEN));
        return STATUS_INSUFFICIENT_RESOURCES;
    };
    let Some(comp_q) = Queue::new(virtio_queue_size()) else {
        set_error(5, STATUS_INSUFFICIENT_RESOURCES);
        mm_unmap_io_space(mmio, bar_len.min(BAR_LEN));
        return STATUS_INSUFFICIENT_RESOURCES;
    };
    let Some(pool_q) = Queue::new(virtio_queue_size()) else {
        set_error(5, STATUS_INSUFFICIENT_RESOURCES);
        mm_unmap_io_space(mmio, bar_len.min(BAR_LEN));
        return STATUS_INSUFFICIENT_RESOURCES;
    };

    for (index, queue) in [(0u16, &req_q), (1, &comp_q), (2, &pool_q)] {
        if let Err(e) = dev.configure_queue(index, queue) {
            INIT_ERROR.store(init_error_code(e), Ordering::Release);
            set_error(6, STATUS_DEVICE_NOT_READY);
            mm_unmap_io_space(mmio, bar_len.min(BAR_LEN));
            return STATUS_DEVICE_NOT_READY;
        }
    }
    dev.driver_ok();
    set_stage(STAGE_VIRTIO_READY);

    let stop = Box::new(AtomicBool::new(false));
    let stop_ptr: *const AtomicBool = &*stop;
    let Some(mut worker) = Worker::new(dev, req_q, comp_q, pool_q, tx_capid, rx_capid, stop_ptr)
    else {
        set_error(7, STATUS_INSUFFICIENT_RESOURCES);
        mm_unmap_io_space(mmio, bar_len.min(BAR_LEN));
        return STATUS_INSUFFICIENT_RESOURCES;
    };

    // Post the first request buffer and ring the doorbell before the thread exists; anything the
    // host writes before it runs is sitting in the used ring by the time it does.
    worker.post_request_buffer();

    let worker_ptr: *mut Worker = &mut *worker;
    match KeThread::spawn(worker_main, worker_ptr) {
        Ok(thread) => unsafe {
            (*ext).stop = Some(stop);
            (*ext).worker = Some(worker);
            (*ext).thread = Some(thread);
            set_stage(STAGE_WORKER_RUNNING);
            STATUS_SUCCESS
        },
        Err(_) => {
            // The worker and its mapping go away with `worker`; no thread ever ran.
            set_error(8, STATUS_INSUFFICIENT_RESOURCES);
            STATUS_INSUFFICIENT_RESOURCES
        }
    }
}

/// The device's queue is 16 entries (`QUEUE_SIZE` in crosvm); the driver's rings are sized for
/// that and nothing larger.
fn virtio_queue_size() -> u16 {
    16
}

fn init_error_code(error: InitError) -> u32 {
    match error {
        InitError::ConfigMagic => 1,
        InitError::ConfigVersion => 2,
        InitError::ConfigNotReady => 3,
        InitError::NoVersion1 => 4,
        InitError::FeaturesNotOk => 5,
        InitError::QueueMissing(_) => 6,
        InitError::QueueTooSmall(_) => 7,
        InitError::QueueNotEnabled(_) => 8,
    }
}

unsafe fn stop_worker(ext: *mut FdoExt) {
    unsafe {
        if let Some(stop) = (*ext).stop.as_ref() {
            stop.store(true, Ordering::Release);
        }
        if let Some(thread) = (*ext).thread.take() {
            if thread.join(NtTime::relative_ms(2000)).is_err() {
                // The worker did not come back (a stuck hypercall, or the VM is going down).
                // Its memory may still be touched by that thread, so leak both rather than
                // free something still in use.
                if let Some(worker) = (*ext).worker.take() {
                    let _ = Box::into_raw(worker);
                }
                core::mem::forget(thread);
                return;
            }
        }
        if let Some(worker) = (*ext).worker.take() {
            drop(worker);
        }
        let _ = (*ext).stop.take();
    }
}

unsafe fn find_bus_memory(list: PCM_RESOURCE_LIST) -> Option<(u64, u64)> {
    if list.is_null() {
        return None;
    }
    unsafe {
        let mut best: Option<(u64, u64)> = None;
        let count = (*list).Count as usize;
        let full = (*list).List.as_ptr();
        for i in 0..count {
            let descriptor = &*full.add(i);
            let partial = &descriptor.PartialResourceList;
            let partials = partial.PartialDescriptors.as_ptr();
            for j in 0..partial.Count as usize {
                let d = &*partials.add(j);
                let (start, len) = match d.Type as u32 {
                    CmResourceTypeMemory => {
                        let m = d.u.Memory;
                        (m.Start.QuadPart as u64, m.Length as u64)
                    }
                    CmResourceTypeMemoryLarge => {
                        let flags = d.Flags as u32;
                        if flags & CM_RESOURCE_MEMORY_LARGE_40 != 0 {
                            let m = d.u.Memory40;
                            (m.Start.QuadPart as u64, (m.Length40 as u64) << 8)
                        } else if flags & CM_RESOURCE_MEMORY_LARGE_48 != 0 {
                            let m = d.u.Memory48;
                            (m.Start.QuadPart as u64, (m.Length48 as u64) << 16)
                        } else if flags & CM_RESOURCE_MEMORY_LARGE_64 != 0 {
                            let m = d.u.Memory64;
                            (m.Start.QuadPart as u64, (m.Length64 as u64) << 32)
                        } else {
                            continue;
                        }
                    }
                    _ => continue,
                };
                // The accept device has exactly one memory window: its 0x8000-byte transport
                // BAR. Anything much larger than that belongs to some other function.
                if len >= BAR_LEN && len <= 0x1_0000 && best.map_or(true, |(_, best_len)| len > best_len)
                {
                    best = Some((start, len));
                }
            }
        }
        best
    }
}

// -------------------------------------------------------------------------------------------
// The accept worker.

const OP_ACCEPT: u32 = 1;
const OP_RELEASE: u32 = 2;
const REQUEST_WIRE_LEN: u32 = 32;
const COMPLETION_WIRE_LEN: u32 = 8;

struct Worker {
    stop: *const AtomicBool,
    dev: Dev,
    req_q: Queue,
    comp_q: Queue,
    /// Enabled only because the device refuses to activate without all three queues.
    _pool_q: Queue,
    req_buf: virtio::Dma,
    comp_buf: virtio::Dma,
    client: rm::Client,
}

// SAFETY: the worker is owned by its one thread for as long as it runs; the extension only
// touches the stop flag it was handed, which is atomic.
unsafe impl Send for Worker {}

impl Worker {
    fn new(
        dev: Dev,
        req_q: Queue,
        comp_q: Queue,
        pool_q: Queue,
        tx_capid: u64,
        rx_capid: u64,
        stop: *const AtomicBool,
    ) -> Option<Box<Worker>> {
        Some(Box::new(Worker {
            stop,
            dev,
            req_q,
            comp_q,
            _pool_q: pool_q,
            req_buf: virtio::Dma::new(64)?,
            comp_buf: virtio::Dma::new(16)?,
            client: rm::Client::new(tx_capid, rx_capid),
        }))
    }

    fn stopped(&self) -> bool {
        // SAFETY: the flag lives in the extension, which outlives the thread (the extension
        // only drops it after joining us).
        unsafe { (*self.stop).load(Ordering::Relaxed) }
    }

    fn post_request_buffer(&mut self) {
        // The device writes the request into this buffer, so the descriptor is device-writable.
        self.req_q
            .add(0, self.req_buf.gpa(), REQUEST_WIRE_LEN, true);
        self.dev.notify(0);
    }

    /// Process one used entry from the request queue; false when there was none.
    fn handle_request(&mut self) -> bool {
        let Some((id, len)) = self.req_q.take_used() else {
            return false;
        };
        if id != 0 || len < REQUEST_WIRE_LEN {
            // Nothing we posted looks like this; re-post and let the host time out rather than
            // guess at a buffer we do not recognise.
            self.post_request_buffer();
            return true;
        }

        let base = self.req_buf.va();
        // SAFETY: the used entry names the one descriptor we posted, and its length was checked
        // above; the fields are the request wire format, already visible after the acquire in
        // `take_used`.
        let (req_id, op, handle, gpa, size) = unsafe {
            let u32_at = |off: usize| (base.add(off) as *const u32).read_volatile();
            let u64_at = |off: usize| (base.add(off) as *const u64).read_volatile();
            (u32_at(0), u32_at(4), u32_at(8), u64_at(16), u64_at(24))
        };

        REQUESTS.fetch_add(1, Ordering::Relaxed);
        LAST_REQ_ID.store(req_id, Ordering::Relaxed);
        LAST_HANDLE.store(handle, Ordering::Relaxed);
        LAST_GPA.store(gpa, Ordering::Relaxed);
        LAST_SIZE.store(size, Ordering::Relaxed);

        let ret = match op {
            OP_ACCEPT => {
                let ret = self.client.mem_accept(handle, gpa, size);
                if ret == 0 {
                    ACCEPTS_OK.fetch_add(1, Ordering::Relaxed);
                } else {
                    ACCEPTS_FAILED.fetch_add(1, Ordering::Relaxed);
                }
                ret
            }
            OP_RELEASE => {
                let ret = self.client.mem_release(handle);
                if ret == 0 {
                    RELEASES.fetch_add(1, Ordering::Relaxed);
                } else {
                    ACCEPTS_FAILED.fetch_add(1, Ordering::Relaxed);
                }
                ret
            }
            _ => rm::EINVAL,
        };
        LAST_RET.store(ret, Ordering::Relaxed);
        HVC_SEND_ERRORS.store(self.client.trace.send_errors, Ordering::Relaxed);
        HVC_TIMEOUTS.store(self.client.trace.timeouts, Ordering::Relaxed);

        // Report the result, and wait until the device has taken it before reusing the buffer.
        let comp = self.comp_buf.va();
        // SAFETY: the completion buffer is ours and the layout is the 8-byte wire format.
        unsafe {
            (comp as *mut u32).write_volatile(req_id);
            (comp.add(4) as *mut i32).write_volatile(ret);
        }
        self.comp_q
            .add(0, self.comp_buf.gpa(), COMPLETION_WIRE_LEN, false);
        self.dev.notify(1);

        while self.comp_q.take_used().is_none() {
            if self.stopped() {
                return true;
            }
            // SAFETY: PASSIVE_LEVEL worker thread.
            unsafe { KeStallExecutionProcessor(50) };
        }

        self.post_request_buffer();
        true
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        // SAFETY: the mapping was made with this length and nothing else uses the BAR now (the
        // thread has been joined before this runs).
        mm_unmap_io_space(self.dev.base(), BAR_LEN);
    }
}

fn worker_main(worker: &mut Worker) {
    set_stage(STAGE_WORKER_RUNNING);
    loop {
        if worker.stopped() {
            break;
        }
        let mut handled = false;
        while worker.handle_request() {
            handled = true;
            if worker.stopped() {
                break;
            }
        }
        if handled {
            continue;
        }
        let _ = ke_delay_execution_thread(NtTime::relative_ms(1));
    }
}

// -------------------------------------------------------------------------------------------
// The control device: one IOCTL that returns everything above.

#[repr(C)]
struct Report {
    magic: u32,
    version: u32,
    stage: u32,
    last_status: u32,
    init_error: u32,
    reserved0: u32,
    tx_capid: u64,
    rx_capid: u64,
    requests: u32,
    accepts_ok: u32,
    accepts_failed: u32,
    releases: u32,
    last_req_id: u32,
    last_ret: i32,
    last_handle: u32,
    reserved1: u32,
    last_gpa: u64,
    last_size: u64,
    hvc_send_errors: u32,
    hvc_timeouts: u32,
}

fn build_report() -> Report {
    Report {
        magic: REPORT_MAGIC,
        version: 1,
        stage: STAGE.load(Ordering::Acquire),
        last_status: LAST_STATUS.load(Ordering::Acquire),
        init_error: INIT_ERROR.load(Ordering::Acquire),
        reserved0: 0,
        tx_capid: TX_CAPID.load(Ordering::Acquire),
        rx_capid: RX_CAPID.load(Ordering::Acquire),
        requests: REQUESTS.load(Ordering::Relaxed),
        accepts_ok: ACCEPTS_OK.load(Ordering::Relaxed),
        accepts_failed: ACCEPTS_FAILED.load(Ordering::Relaxed),
        releases: RELEASES.load(Ordering::Relaxed),
        last_req_id: LAST_REQ_ID.load(Ordering::Relaxed),
        last_ret: LAST_RET.load(Ordering::Relaxed),
        last_handle: LAST_HANDLE.load(Ordering::Relaxed),
        reserved1: 0,
        last_gpa: LAST_GPA.load(Ordering::Relaxed),
        last_size: LAST_SIZE.load(Ordering::Relaxed),
        hvc_send_errors: HVC_SEND_ERRORS.load(Ordering::Relaxed),
        hvc_timeouts: HVC_TIMEOUTS.load(Ordering::Relaxed),
    }
}

unsafe extern "C" fn dispatch_control(
    device: *mut DEVICE_OBJECT,
    irp: *mut IRP,
) -> NTSTATUS {
    if device.is_null() {
        return unsafe { complete_irp(irp, STATUS_INVALID_DEVICE_REQUEST, 0) };
    }
    let ext = unsafe { (*device).DeviceExtension as *mut CtlExt };
    let is_control = !ext.is_null() && unsafe { (*ext).magic } == CTL_MAGIC;
    if !is_control {
        // An IRP addressed to the (unnamed) function device object: nothing here serves it.
        return unsafe { complete_irp(irp, STATUS_INVALID_DEVICE_REQUEST, 0) };
    }

    let stack = unsafe { current_stack(irp) };
    match unsafe { (*stack).MajorFunction } as u32 {
        IRP_MJ_CREATE | IRP_MJ_CLOSE => unsafe { complete_irp(irp, STATUS_SUCCESS, 0) },
        IRP_MJ_DEVICE_CONTROL => {
            let ioctl = unsafe { (*stack).Parameters.DeviceIoControl };
            if ioctl.IoControlCode != IOCTL_QUERY {
                return unsafe { complete_irp(irp, STATUS_INVALID_DEVICE_REQUEST, 0) };
            }
            let output = unsafe { (*irp).AssociatedIrp.SystemBuffer };
            if output.is_null() || (ioctl.OutputBufferLength as usize) < size_of::<Report>() {
                return unsafe { complete_irp(irp, STATUS_BUFFER_TOO_SMALL, 0) };
            }
            let report = build_report();
            // SAFETY: METHOD_BUFFERED gives us a system buffer at least OutputBufferLength
            // bytes long, which was just checked against the report's size.
            unsafe {
                core::ptr::copy_nonoverlapping(
                    &report as *const Report as *const u8,
                    output as *mut u8,
                    size_of::<Report>(),
                );
            }
            unsafe { complete_irp(irp, STATUS_SUCCESS, size_of::<Report>()) }
        }
        _ => unsafe { complete_irp(irp, STATUS_INVALID_DEVICE_REQUEST, 0) },
    }
}
