//! The bit of virtio-pci the accept driver needs: common config, three split queues, notify.
//!
//! crosvm puts the whole transport in one 0x8000-byte BAR: common config at 0x0000, ISR at
//! 0x1000, device config at 0x2000, notifications at 0x3000 (four bytes per queue), MSI-X table
//! at 0x6000. This driver is built against that layout instead of walking the PCI capability
//! list, because it is written for exactly one device on exactly one VMM; the layout is also how
//! the Windows GPU driver's transport sees this crosvm.

use core::mem::size_of;
use core::ptr::NonNull;
use core::sync::atomic::fence;
use core::sync::atomic::Ordering;

use wdk::wdm::MmAllocateContiguousMemory;
use wdk::wdm::MmFreeContiguousMemory;
use wdk::wdm::MmGetPhysicalAddress;
use wdk::wdm::LARGE_INTEGER;

/// The BAR crosvm gives a virtio device: capability structs, common/ISR/device config, notify.
pub const BAR_LEN: u64 = 0x8000;

const COMMON: usize = 0x0000;
const DEVICE_CONFIG: usize = 0x2000;
const NOTIFY: usize = 0x3000;

const COMMON_DEVICE_FEATURE_SELECT: usize = COMMON + 0x00;
const COMMON_DEVICE_FEATURE: usize = COMMON + 0x04;
const COMMON_DRIVER_FEATURE_SELECT: usize = COMMON + 0x08;
const COMMON_DRIVER_FEATURE: usize = COMMON + 0x0c;
const COMMON_DEVICE_STATUS: usize = COMMON + 0x14;
const COMMON_QUEUE_SELECT: usize = COMMON + 0x16;
const COMMON_QUEUE_SIZE: usize = COMMON + 0x18;
const COMMON_QUEUE_ENABLE: usize = COMMON + 0x1c;
const COMMON_QUEUE_DESC: usize = COMMON + 0x20;
const COMMON_QUEUE_AVAIL: usize = COMMON + 0x28;
const COMMON_QUEUE_USED: usize = COMMON + 0x30;

const STATUS_ACKNOWLEDGE: u8 = 1;
const STATUS_DRIVER: u8 = 2;
const STATUS_DRIVER_OK: u8 = 4;
const STATUS_FEATURES_OK: u8 = 8;

/// The one feature this driver cares about beyond VERSION_1: it is what crosvm advertises for a
/// VM whose memory is not a plain memslot. The driver still passes guest physical addresses; the
/// GPU driver does the same and that is what this VMM expects.
const FEATURE_VERSION_1: u64 = 1 << 32;
const FEATURE_ACCESS_PLATFORM: u64 = 1 << 33;

/// The device's advertised queue size is 16 (crosvm's `QUEUE_SIZE` for this device); these are
/// the only three queues it has.
pub const QUEUES: usize = 3;

/// Device config space (offset 0x2000), published by crosvm.
const CONFIG_MAGIC: u32 = u32::from_le_bytes(*b"GHAC");
const CONFIG_VERSION: u32 = 1;

/// What went wrong before the driver could start; the stage is visible over the control device.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitError {
    ConfigMagic,
    ConfigVersion,
    ConfigNotReady,
    NoVersion1,
    FeaturesNotOk,
    QueueMissing(u16),
    QueueTooSmall(u16),
    QueueNotEnabled(u16),
}

/// The MMIO view of the device. Lives as long as a started device.
pub struct Dev {
    mmio: NonNull<u8>,
}

impl Dev {
    /// # Safety
    /// `mmio` must be a mapping of the whole 0x8000-byte transport BAR, not unmapped before drop.
    pub unsafe fn new(mmio: NonNull<u8>) -> Self {
        Dev { mmio }
    }

    pub fn base(&self) -> NonNull<u8> {
        self.mmio
    }

    unsafe fn r8(&self, off: usize) -> u8 {
        unsafe { self.mmio.as_ptr().add(off).read_volatile() }
    }

    unsafe fn r16(&self, off: usize) -> u16 {
        unsafe { (self.mmio.as_ptr().add(off) as *const u16).read_volatile() }
    }

    unsafe fn r32(&self, off: usize) -> u32 {
        unsafe { (self.mmio.as_ptr().add(off) as *const u32).read_volatile() }
    }

    unsafe fn w8(&self, off: usize, v: u8) {
        unsafe { self.mmio.as_ptr().add(off).write_volatile(v) }
    }

    unsafe fn w16(&self, off: usize, v: u16) {
        unsafe { (self.mmio.as_ptr().add(off) as *mut u16).write_volatile(v) }
    }

    unsafe fn w32(&self, off: usize, v: u32) {
        unsafe { (self.mmio.as_ptr().add(off) as *mut u32).write_volatile(v) }
    }

    /// The resource-manager capability ids from the device config space, or why there are none.
    ///
    /// A guest with a device tree reads the same two numbers from its "gunyah-resource-manager"
    /// node; a guest without one cannot, and the boot shim hands them to the host instead.
    pub fn rm_capids(&self) -> Result<(u64, u64), InitError> {
        // SAFETY: offsets are inside the device config window of the mapped BAR.
        unsafe {
            let magic = self.r32(DEVICE_CONFIG);
            if magic != CONFIG_MAGIC {
                return Err(InitError::ConfigMagic);
            }
            let version = self.r32(DEVICE_CONFIG + 4);
            if version != CONFIG_VERSION {
                return Err(InitError::ConfigVersion);
            }
            let tx = (self.r32(DEVICE_CONFIG + 8) as u64)
                | ((self.r32(DEVICE_CONFIG + 12) as u64) << 32);
            let rx = (self.r32(DEVICE_CONFIG + 16) as u64)
                | ((self.r32(DEVICE_CONFIG + 20) as u64) << 32);
            let ready = self.r32(DEVICE_CONFIG + 24);
            if ready != 1 || tx == 0 || rx == 0 {
                return Err(InitError::ConfigNotReady);
            }
            Ok((tx, rx))
        }
    }

    pub fn reset(&self) {
        // SAFETY: device status is a byte in the common config.
        unsafe { self.w8(COMMON_DEVICE_STATUS, 0) };
    }

    /// ACK|DRIVER, then the two features we understand, then FEATURES_OK.
    pub fn negotiate(&self) -> Result<(), InitError> {
        // SAFETY: common config registers, all inside the mapped BAR, accessed at their defined
        // widths like the virtio spec requires.
        unsafe {
            self.w8(COMMON_DEVICE_STATUS, STATUS_ACKNOWLEDGE);
            self.w8(COMMON_DEVICE_STATUS, STATUS_ACKNOWLEDGE | STATUS_DRIVER);

            self.w32(COMMON_DEVICE_FEATURE_SELECT, 0);
            let low = self.r32(COMMON_DEVICE_FEATURE) as u64;
            self.w32(COMMON_DEVICE_FEATURE_SELECT, 1);
            let high = self.r32(COMMON_DEVICE_FEATURE) as u64;
            let offered = low | (high << 32);
            let want = FEATURE_VERSION_1 | FEATURE_ACCESS_PLATFORM;
            if offered & FEATURE_VERSION_1 == 0 {
                return Err(InitError::NoVersion1);
            }
            let acked = offered & want;

            self.w32(COMMON_DRIVER_FEATURE_SELECT, 0);
            self.w32(COMMON_DRIVER_FEATURE, acked as u32);
            self.w32(COMMON_DRIVER_FEATURE_SELECT, 1);
            self.w32(COMMON_DRIVER_FEATURE, (acked >> 32) as u32);

            self.w8(
                COMMON_DEVICE_STATUS,
                STATUS_ACKNOWLEDGE | STATUS_DRIVER | STATUS_FEATURES_OK,
            );
            if self.r8(COMMON_DEVICE_STATUS) & STATUS_FEATURES_OK == 0 {
                return Err(InitError::FeaturesNotOk);
            }
        }
        Ok(())
    }

    pub fn configure_queue(&self, index: u16, queue: &Queue) -> Result<(), InitError> {
        // SAFETY: queue registers in the common config; the addresses come from a queue the
        // caller keeps alive until the device stops.
        unsafe {
            self.w16(COMMON_QUEUE_SELECT, index);
            let offered = self.r16(COMMON_QUEUE_SIZE);
            let size = queue.size();
            if offered == 0 {
                return Err(InitError::QueueMissing(index));
            }
            if offered < size {
                return Err(InitError::QueueTooSmall(index));
            }
            self.w16(COMMON_QUEUE_SIZE, size);

            let desc = queue.desc_gpa();
            let avail = queue.avail_gpa();
            let used = queue.used_gpa();
            self.w32(COMMON_QUEUE_DESC, desc as u32);
            self.w32(COMMON_QUEUE_DESC + 4, (desc >> 32) as u32);
            self.w32(COMMON_QUEUE_AVAIL, avail as u32);
            self.w32(COMMON_QUEUE_AVAIL + 4, (avail >> 32) as u32);
            self.w32(COMMON_QUEUE_USED, used as u32);
            self.w32(COMMON_QUEUE_USED + 4, (used >> 32) as u32);

            self.w16(COMMON_QUEUE_ENABLE, 1);
            if self.r16(COMMON_QUEUE_ENABLE) != 1 {
                return Err(InitError::QueueNotEnabled(index));
            }
        }
        Ok(())
    }

    pub fn driver_ok(&self) {
        // SAFETY: device status byte; the queues were configured before this.
        unsafe {
            let status = self.r8(COMMON_DEVICE_STATUS);
            self.w8(COMMON_DEVICE_STATUS, status | STATUS_DRIVER_OK);
        }
    }

    /// Ring the doorbell for one queue. crosvm registers an ioevent for each of these addresses.
    pub fn notify(&self, queue: u16) {
        // Normal stores (the ring) must be visible before this Device write leaves the CPU;
        // dmb does not order across the Normal/Device boundary, dsb does.
        dsb_sy();
        // SAFETY: notification window in the mapped BAR, four bytes per queue.
        unsafe { self.w16(NOTIFY + queue as usize * 4, queue) };
    }
}

/// Orders every prior explicit access before every later one. Used around the doorbell.
#[inline]
pub fn dsb_sy() {
    // SAFETY: a barrier, no memory operands.
    unsafe { core::arch::asm!("dsb sy", options(nostack, preserves_flags)) };
}

/// A page of non-paged, physically contiguous memory the device can reach by guest physical
/// address. The pool allocator cannot promise the physical contiguity a descriptor table needs.
pub struct Dma {
    va: NonNull<u8>,
    gpa: u64,
    len: usize,
}

impl Dma {
    pub fn new(len: usize) -> Option<Self> {
        // Below 4 GiB is all any of these addresses need to be; the VM's RAM is well under it.
        let highest = LARGE_INTEGER {
            QuadPart: 0xFFFF_FFFF,
        };
        // SAFETY: an allocation request; the pointer is checked and zeroed below.
        let va = NonNull::new(unsafe { MmAllocateContiguousMemory(len as u64, highest) as *mut u8 })?;
        // SAFETY: `va` points at `len` writable bytes owned by this allocation.
        unsafe { va.as_ptr().write_bytes(0, len) };
        // SAFETY: the allocation is live and page aligned, as MmGetPhysicalAddress requires.
        let gpa = unsafe { MmGetPhysicalAddress(va.as_ptr() as *mut _).QuadPart as u64 };
        Some(Dma { va, gpa, len })
    }

    pub fn va(&self) -> *mut u8 {
        self.va.as_ptr()
    }

    pub fn gpa(&self) -> u64 {
        self.gpa
    }

    pub fn len(&self) -> usize {
        self.len
    }
}

impl Drop for Dma {
    fn drop(&mut self) {
        // SAFETY: the pointer and length are the ones handed out by MmAllocateContiguousMemory.
        unsafe { MmFreeContiguousMemory(self.va.as_ptr() as *mut _) };
    }
}

// SAFETY: `Dma` is owned by one thread at a time; the raw pointers it holds are only dereferenced
// by that owner. The thread-spawn helper asks for Send, not sharing.
unsafe impl Send for Dma {}

const DESC_TABLE_OFF: u64 = 0x000;
const AVAIL_RING_OFF: u64 = 0x100;
const USED_RING_OFF: u64 = 0x200;
const DESC_SIZE: u64 = size_of::<Descriptor>() as u64;

const VIRTQ_DESC_F_WRITE: u16 = 2;

#[repr(C)]
#[derive(Clone, Copy)]
struct Descriptor {
    addr: u64,
    len: u32,
    flags: u16,
    next: u16,
}

/// One split virtqueue. The descriptor table, avail ring and used ring all live in the single
/// DMA page this owns; the offsets are the driver's choice and the device is told each address.
pub struct Queue {
    dma: Dma,
    size: u16,
    avail_idx: u16,
    used_idx: u16,
}

impl Queue {
    pub fn new(size: u16) -> Option<Self> {
        assert!(size <= 16 && (AVAIL_RING_OFF + 4 + 2 * size as u64) <= USED_RING_OFF);
        assert!((USED_RING_OFF + 4 + 8 * size as u64) <= 4096);
        Some(Queue {
            dma: Dma::new(4096)?,
            size,
            avail_idx: 0,
            used_idx: 0,
        })
    }

    pub fn size(&self) -> u16 {
        self.size
    }

    pub fn desc_gpa(&self) -> u64 {
        self.dma.gpa() + DESC_TABLE_OFF
    }

    pub fn avail_gpa(&self) -> u64 {
        self.dma.gpa() + AVAIL_RING_OFF
    }

    pub fn used_gpa(&self) -> u64 {
        self.dma.gpa() + USED_RING_OFF
    }

    /// Put one buffer on the queue and return once the entry is in the avail ring.
    ///
    /// The caller must have made every byte the device will read visible first; this publishes
    /// the descriptor and the index, and the caller rings the doorbell afterwards.
    pub fn add(&mut self, index: u16, gpa: u64, len: u32, device_writable: bool) {
        assert!(index < self.size);
        let base = self.dma.va();
        // SAFETY: `index` names a descriptor inside this queue's own page; the ring slots are
        // bounded by the size the device was told.
        unsafe {
            let desc = base.add(DESC_TABLE_OFF as usize) as *mut Descriptor;
            let desc = desc.add(index as usize);
            desc.write_volatile(Descriptor {
                addr: gpa,
                len,
                flags: if device_writable { VIRTQ_DESC_F_WRITE } else { 0 },
                next: 0,
            });

            let avail = base.add(AVAIL_RING_OFF as usize);
            let slot = (self.avail_idx % self.size) as usize;
            (avail.add(4 + 2 * slot) as *mut u16).write_volatile(index);
            // The device must not see the incremented index before the ring entry it describes.
            fence(Ordering::Release);
            (avail.add(2) as *mut u16).write_volatile(self.avail_idx.wrapping_add(1));
        }
        self.avail_idx = self.avail_idx.wrapping_add(1);
    }

    /// Take one used entry, if the device has added any since last time.
    pub fn take_used(&mut self) -> Option<(u32, u32)> {
        let base = self.dma.va();
        // SAFETY: the used ring lives in our own DMA page; the index is read before the entry it
        // refers to, with an acquire barrier in between.
        unsafe {
            let used = base.add(USED_RING_OFF as usize);
            let idx = (used.add(2) as *const u16).read_volatile();
            if idx == self.used_idx {
                return None;
            }
            fence(Ordering::Acquire);
            let slot = (self.used_idx % self.size) as usize;
            let id = (used.add(4 + 8 * slot) as *const u32).read_volatile();
            let len = (used.add(8 + 8 * slot) as *const u32).read_volatile();
            self.used_idx = self.used_idx.wrapping_add(1);
            Some((id, len))
        }
    }
}
