//! The Gunyah resource-manager client: raw HVC message-queue calls, no driver underneath.
//!
//! The wire format is the one `gunyah_guest.c` (guest-additions) and the boot shim's `rm.rs` use;
//! there are now three implementations of a protocol nobody publishes, kept in step by saying so.
//! A memparcel the host SHARE'd to this VM is only mapped into stage-2 when the guest itself
//! accepts it, and that accept is this file.
//!
//! Everything here runs on the driver's single worker thread at PASSIVE_LEVEL. The buffers live
//! in the client, which itself lives in non-paged pool: their addresses are handed to the
//! hypervisor, which translates them through this thread's stage-1 like any other guest access.

use core::sync::atomic::compiler_fence;
use core::sync::atomic::Ordering;

use wdk::wdm::KeStallExecutionProcessor;

/// Gunyah hypercall ids: vendor-hyp fast SMC64 calls.
const GH_HCALL_MSGQ_SEND: u64 = 0xC600_801B;
const GH_HCALL_MSGQ_RECV: u64 = 0xC600_801C;
const GH_MSGQ_TX_PUSH: u64 = 1 << 0;
const GH_ERROR_OK: u64 = 0;

/// RM RPC framing.
const RPC_API: u8 = 0x21; // version 1 | hdr_words 2 (<< 4)
const RPC_TYPE_REQUEST: u8 = 0x01;
const RPC_TYPE_REPLY: u8 = 0x02;
const RPC_TYPE_MASK: u8 = 0x03;

const RPC_MEM_ACCEPT: u32 = 0x5100_0011;
const RPC_MEM_RELEASE: u32 = 0x5100_0014;

const MSGQ_MSG_SIZE: usize = 240;
const TX_BUF_SIZE: usize = 64;

/// MEM_ACCEPT constants, as proved end to end by the shim and the Linux module.
const MEM_TYPE_NORMAL: u8 = 0;
const TRANS_TYPE_SHARE: u8 = 2;
const ACCEPT_MAP_CONTIGUOUS: u8 = 1 << 4;
const ACCEPT_DONE: u8 = 1 << 7;

/// Mirrors of the guest module's errno returns, which vm_control forwards to its caller.
pub const EIO: i32 = -5;
pub const EACCES: i32 = -13;
pub const ETIMEDOUT: i32 = -110;
pub const EINVAL: i32 = -22;

/// What the last wait or send saw. Read after a timeout, which is the only time it means anything.
#[derive(Default, Clone, Copy)]
pub struct Trace {
    pub received: u32,
    pub last_recv_error: u64,
    pub last_recv_len: u64,
    pub last_header: [u8; 8],
    pub send_errors: u32,
    pub last_send_error: u64,
    pub timeouts: u32,
}

/// SAFETY: `hvc` is only ever used for the two message-queue calls below, which take scalars and a
/// buffer the caller owns. x4-x17 are clobbered by SMCCC and declared so.
unsafe fn hvc(f: u64, a1: u64, a2: u64, a3: u64, a4: u64) -> (u64, u64) {
    let mut x0 = f;
    let mut x1 = a1;
    let x2 = a2;
    let x3 = a3;
    let x4 = a4;
    // No memory clobber: the message buffer is a normal store/load the compiler can see, and the
    // asm has side effects by default, which is what keeps those accesses on the right side of it.
    unsafe {
        core::arch::asm!(
            "hvc #0",
            inout("x0") x0,
            inout("x1") x1,
            in("x2") x2,
            in("x3") x3,
            in("x4") x4,
            lateout("x5") _, lateout("x6") _, lateout("x7") _,
            lateout("x8") _, lateout("x9") _, lateout("x10") _, lateout("x11") _,
            lateout("x12") _, lateout("x13") _, lateout("x14") _, lateout("x15") _,
            lateout("x16") _, lateout("x17") _,
            options(nostack),
        );
    }
    (x0, x1)
}

/// The resource-manager message queue, as two capability ids read from the device config space.
pub struct Client {
    tx_capid: u64,
    rx_capid: u64,
    seq: u16,
    txbuf: [u8; TX_BUF_SIZE],
    rxbuf: [u8; MSGQ_MSG_SIZE],
    pub trace: Trace,
}

impl Client {
    pub fn new(tx_capid: u64, rx_capid: u64) -> Self {
        Client {
            tx_capid,
            rx_capid,
            seq: 0,
            txbuf: [0; TX_BUF_SIZE],
            rxbuf: [0; MSGQ_MSG_SIZE],
            trace: Trace::default(),
        }
    }

    pub fn capids(&self) -> (u64, u64) {
        (self.tx_capid, self.rx_capid)
    }

    fn msgq_send(&mut self, len: usize) -> u64 {
        compiler_fence(Ordering::SeqCst);
        // SAFETY: the buffer is ours, in non-paged pool, and its length is what the hypercall is
        // told; the queue is the one the device tree named and this VM has been using since boot.
        let (err, _) = unsafe {
            hvc(
                GH_HCALL_MSGQ_SEND,
                self.tx_capid,
                len as u64,
                self.txbuf.as_ptr() as u64,
                GH_MSGQ_TX_PUSH,
            )
        };
        err
    }

    fn msgq_recv(&mut self) -> (u64, u64) {
        // SAFETY: as `msgq_send`, with the receive buffer.
        let (err, len) = unsafe {
            hvc(
                GH_HCALL_MSGQ_RECV,
                self.rx_capid,
                self.rxbuf.as_ptr() as u64,
                MSGQ_MSG_SIZE as u64,
                0,
            )
        };
        compiler_fence(Ordering::SeqCst);
        (err, len)
    }

    /// Send the message in `txbuf` and wait for the reply with the same sequence number.
    ///
    /// Returns the resource manager's error code, or a negative errno when no reply was usable.
    fn rpc(&mut self, txlen: usize) -> Result<u32, i32> {
        self.seq = self.seq.wrapping_add(1);
        let seq = self.seq;
        // The header is written by the caller before this is called; only the sequence changes.
        self.txbuf[2..4].copy_from_slice(&seq.to_le_bytes());

        let err = self.msgq_send(txlen);
        if err != GH_ERROR_OK {
            self.trace.send_errors = self.trace.send_errors.saturating_add(1);
            self.trace.last_send_error = err;
            return Err(EIO);
        }

        // The RM answers in microseconds when it answers. Two thousand 100 us stalls is a far
        // longer budget than the host's own 2 s accept deadline allows, and still bounded.
        for _ in 0..2000 {
            let (err, len) = self.msgq_recv();
            if err == GH_ERROR_OK && len >= 12 {
                let received = &self.rxbuf[..len as usize];
                if received[1] & RPC_TYPE_MASK == RPC_TYPE_REPLY
                    && u16::from_le_bytes([received[2], received[3]]) == seq
                {
                    return Ok(u32::from_le_bytes([
                        received[8],
                        received[9],
                        received[10],
                        received[11],
                    ]));
                }
                self.trace.received = self.trace.received.saturating_add(1);
                self.trace.last_header.copy_from_slice(&received[..8]);
            } else {
                self.trace.last_recv_error = err;
                self.trace.last_recv_len = len;
            }
            // SAFETY: just a timed busy-wait, at PASSIVE_LEVEL, on a thread with nothing else to do.
            unsafe { KeStallExecutionProcessor(100) };
        }
        self.trace.timeouts = self.trace.timeouts.saturating_add(1);
        Err(ETIMEDOUT)
    }

    fn begin(&mut self, msg_id: u32) {
        self.txbuf = [0; TX_BUF_SIZE];
        self.txbuf[0] = RPC_API;
        self.txbuf[1] = RPC_TYPE_REQUEST;
        self.txbuf[4..8].copy_from_slice(&msg_id.to_le_bytes());
    }

    /// Accept a host-SHARE'd memparcel at guest physical address `gpa`. 0 on success, else errno.
    pub fn mem_accept(&mut self, handle: u32, gpa: u64, size: u64) -> i32 {
        self.begin(RPC_MEM_ACCEPT);
        let p = &mut self.txbuf;
        p[8..12].copy_from_slice(&handle.to_le_bytes());
        p[12] = MEM_TYPE_NORMAL;
        p[13] = TRANS_TYPE_SHARE;
        p[14] = ACCEPT_MAP_CONTIGUOUS | ACCEPT_DONE;
        // 15: reserved. 16..20: validate_label, which is zero for the no-ACL form.
        // 20..24: acl_desc count 0 -- a SHARE is accepted with no ACL; the RM uses its stored copy.
        p[24..26].copy_from_slice(&1u16.to_le_bytes()); // sgl_desc_intf count
        // 26..28: reserved (map_vmid), zero.
        p[28..36].copy_from_slice(&gpa.to_le_bytes());
        p[36..44].copy_from_slice(&size.to_le_bytes());
        // 44..46 mem_attr_desc count 0; 46..48 reserved.
        match self.rpc(48) {
            Ok(0) => 0,
            Ok(_) => EACCES,
            Err(e) => e,
        }
    }

    /// Release a previously accepted memparcel. 0 on success, else errno.
    pub fn mem_release(&mut self, handle: u32) -> i32 {
        self.begin(RPC_MEM_RELEASE);
        let p = &mut self.txbuf;
        p[8..12].copy_from_slice(&handle.to_le_bytes());
        // 12..16: flags = 0, reserved.
        match self.rpc(16) {
            Ok(0) => 0,
            Ok(_) => EIO,
            Err(e) => e,
        }
    }
}
