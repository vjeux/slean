//! Signal handles: a Rust port of libuv's `src/unix/signal.c` (libuv 1.48.0, MIT license, see
//! `LICENSE-libuv`). A process-wide table of watched signals feeds a signal handler that writes
//! `{handle, signum}` messages to the loop's signal pipe; the loop reads them and runs the
//! callbacks. The table is modified with all signals blocked, under a spin lock that the handler
//! also takes.

use super::ev::{Handle, IoWatcher, Kind, Loop};
use super::{UV_EINVAL, uv_errno};
use core::ffi::{c_int, c_void};
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

pub type SignalCb = unsafe fn(*mut Signal, c_int);

#[repr(C)]
pub struct Signal {
    pub handle: Handle,
    signum: c_int,
    oneshot: bool,
    cb: Option<SignalCb>,
    /// Signals written to the pipe for this handle (by the signal handler, on any thread).
    caught: AtomicUsize,
    dispatched: usize,
    pipe_wr: c_int,
}

impl Signal {
    pub const fn new() -> Signal {
        Signal {
            handle: Handle::new(Kind::Signal),
            signum: 0,
            oneshot: false,
            cb: None,
            caught: AtomicUsize::new(0),
            dispatched: 0,
            pipe_wr: -1,
        }
    }
}

impl Default for Signal {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Copy)]
struct Entry {
    signum: c_int,
    oneshot: bool,
    handle: *mut Signal,
}

const MAX_HANDLES: usize = 4096;

struct Table {
    entries: [Entry; MAX_HANDLES],
    len: usize,
}

static mut TABLE: Table = Table {
    entries: [Entry {
        signum: 0,
        oneshot: false,
        handle: core::ptr::null_mut(),
    }; MAX_HANDLES],
    len: 0,
};
static TABLE_LOCK: AtomicBool = AtomicBool::new(false);

fn table_lock() {
    while TABLE_LOCK
        .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
        .is_err()
    {
        core::hint::spin_loop();
    }
}

fn table_unlock() {
    TABLE_LOCK.store(false, Ordering::Release);
}

/// Blocks all signals in this thread and takes the table lock; returns the previous mask.
///
/// # Safety
/// Paired with `unlock_and_unblock` of the returned mask on the same thread, which must not hold
/// the table lock already (it is not reentrant).
unsafe fn block_and_lock() -> libc::sigset_t {
    unsafe {
        let mut all: libc::sigset_t = core::mem::zeroed();
        let mut saved: libc::sigset_t = core::mem::zeroed();
        libc::sigfillset(&mut all);
        libc::pthread_sigmask(libc::SIG_SETMASK, &all, &mut saved);
        table_lock();
        saved
    }
}

/// # Safety
/// This thread holds the table lock from the `block_and_lock` that returned `saved`.
unsafe fn unlock_and_unblock(saved: &libc::sigset_t) {
    table_unlock();
    unsafe {
        libc::pthread_sigmask(libc::SIG_SETMASK, saved, core::ptr::null_mut());
    }
}

/// # Safety
/// The caller holds the table lock (signals blocked, or in the signal handler) and takes one borrow
/// at a time.
#[allow(static_mut_refs)]
unsafe fn table() -> &'static mut Table {
    unsafe { &mut *(&raw mut TABLE) }
}

/// The first watcher of `signum` (non-one-shot watchers sort first).
///
/// # Safety
/// The caller holds the table lock.
unsafe fn first_handle(signum: c_int) -> Option<Entry> {
    unsafe {
        table().entries[..table().len]
            .iter()
            .find(|e| e.signum == signum)
            .copied()
    }
}

extern "C" fn signal_handler(signum: c_int) {
    // SAFETY: a signal handler: it saves and restores errno and takes the table lock, which the
    // threads that modify the table hold only with every signal blocked (so the code this handler
    // interrupts never holds it); the handles it writes for are live while registered.
    unsafe {
        let saved_errno = *crate::os::errno_location();
        table_lock();
        let t = table();
        for e in &t.entries[..t.len] {
            if e.signum != signum {
                continue;
            }
            let msg: [usize; 2] = [e.handle as usize, signum as usize];
            let r = loop {
                let r = libc::write((*e.handle).pipe_wr, msg.as_ptr() as *const c_void, 16);
                if !(r == -1 && *crate::os::errno_location() == libc::EINTR) {
                    break r;
                }
            };
            if r != -1 {
                (*e.handle).caught.fetch_add(1, Ordering::Relaxed);
            }
        }
        table_unlock();
        *crate::os::errno_location() = saved_errno;
    }
}

/// # Safety
/// The caller holds the table lock, with signals blocked.
unsafe fn register_handler(signum: c_int, oneshot: bool) -> c_int {
    unsafe {
        let mut sa: libc::sigaction = core::mem::zeroed();
        libc::sigfillset(&mut sa.sa_mask);
        sa.sa_sigaction = signal_handler as *const () as usize;
        sa.sa_flags = libc::SA_RESTART | if oneshot { libc::SA_RESETHAND } else { 0 };
        if libc::sigaction(signum, &sa, core::ptr::null_mut()) != 0 {
            return uv_errno();
        }
        0
    }
}

/// # Safety
/// The caller holds the table lock, with signals blocked.
unsafe fn unregister_handler(signum: c_int) {
    unsafe {
        let mut sa: libc::sigaction = core::mem::zeroed();
        sa.sa_sigaction = libc::SIG_DFL;
        if libc::sigaction(signum, &sa, core::ptr::null_mut()) != 0 {
            std::process::abort();
        }
    }
}

/// The loop's signal pipe, created on first use.
struct LoopSignals {
    rd: c_int,
    wr: c_int,
    watcher: IoWatcher,
}

static mut LOOP_SIGNALS: Option<Box<LoopSignals>> = None;

/// # Safety
/// `lp` is the global loop, locked by the caller (which serializes the initialization of
/// `LOOP_SIGNALS`).
#[allow(static_mut_refs)]
unsafe fn loop_once_init(lp: &mut Loop) -> Result<c_int, c_int> {
    unsafe {
        let slot = &mut *(&raw mut LOOP_SIGNALS);
        if let Some(s) = slot {
            return Ok(s.wr);
        }
        let mut fds = [0; 2];
        let e = crate::os::pipe_cloexec(&mut fds, true);
        if e != 0 {
            return Err(e);
        }
        let mut s = Box::new(LoopSignals {
            rd: fds[0],
            wr: fds[1],
            watcher: IoWatcher::new(signal_event),
        });
        s.watcher.fd = s.rd;
        s.watcher.events = super::ev::POLLIN;
        let w: *mut IoWatcher = &mut s.watcher;
        *slot = Some(s);
        lp.io_update(w);
        Ok(fds[1])
    }
}

/// `uv_signal_init`
///
/// # Safety
/// `s` is a live `Signal` handle, not started, and `lp` the global loop, locked by the caller.
pub unsafe fn signal_init(lp: &mut Loop, s: *mut Signal) -> c_int {
    unsafe {
        match loop_once_init(lp) {
            Ok(wr) => {
                (*s).pipe_wr = wr;
                0
            }
            Err(e) => e,
        }
    }
}

/// `uv_signal_start` / `uv_signal_start_oneshot`
///
/// # Safety
/// `s` is an initialized `Signal` handle that stays at its address until it is stopped and closed,
/// and `lp` the global loop, locked by the caller.
pub unsafe fn signal_start(
    lp: &mut Loop,
    s: *mut Signal,
    cb: SignalCb,
    signum: c_int,
    oneshot: bool,
) -> c_int {
    // SAFETY: the function's contract.
    unsafe {
        if signum == 0 {
            return UV_EINVAL;
        }
        if signum == (*s).signum {
            (*s).cb = Some(cb);
            return 0;
        }
        if (*s).signum != 0 {
            signal_stop(lp, s);
        }
        let saved = block_and_lock();
        let first = first_handle(signum);
        if first.is_none() || (!oneshot && first.is_some_and(|f| f.oneshot)) {
            let err = register_handler(signum, oneshot);
            if err != 0 {
                unlock_and_unblock(&saved);
                return err;
            }
        }
        (*s).signum = signum;
        (*s).oneshot = oneshot;
        let t = table();
        if t.len == MAX_HANDLES {
            unlock_and_unblock(&saved);
            return super::UV_ENOMEM;
        }
        let e = Entry {
            signum,
            oneshot,
            handle: s,
        };
        let key = |x: &Entry| (x.signum, x.oneshot, x.handle as usize);
        let pos = t.entries[..t.len].partition_point(|x| key(x) < key(&e));
        t.entries.copy_within(pos..t.len, pos + 1);
        t.entries[pos] = e;
        t.len += 1;
        unlock_and_unblock(&saved);
        (*s).cb = Some(cb);
        lp.handle_start(s as *mut Handle);
        0
    }
}

/// `uv_signal_stop`
///
/// # Safety
/// `s` is an initialized `Signal` handle, and `lp` the global loop, locked by the caller.
pub unsafe fn signal_stop(lp: &mut Loop, s: *mut Signal) {
    unsafe {
        if (*s).signum == 0 {
            return;
        }
        let saved = block_and_lock();
        let t = table();
        if let Some(pos) = t.entries[..t.len].iter().position(|e| e.handle == s) {
            t.entries.copy_within(pos + 1..t.len, pos);
            t.len -= 1;
        }
        match first_handle((*s).signum) {
            None => unregister_handler((*s).signum),
            Some(first) => {
                if first.oneshot && !(*s).oneshot {
                    register_handler((*s).signum, true);
                }
            }
        }
        unlock_and_unblock(&saved);
        (*s).signum = 0;
        lp.handle_stop(s as *mut Handle);
    }
}

/// Whether a closing signal handle has no signal left in the pipe (else it stays in the closing
/// queue so that they are delivered).
///
/// # Safety
/// `h` is a live `Signal` handle.
pub unsafe fn finish_close_ready(_lp: &mut Loop, h: *mut Handle) -> bool {
    unsafe {
        let s = h as *mut Signal;
        (*s).caught.load(Ordering::Relaxed) <= (*s).dispatched
    }
}

/// # Safety
/// Called by the loop, with its lock held, for the signal pipe's watcher; the messages name live
/// handles (a closing handle stays until its signals are dispatched).
unsafe fn signal_event(w: *mut IoWatcher, _events: u32) {
    unsafe {
        let lp = &mut *super::event_loop::loop_ptr();
        let mut buf = [0u8; 16 * 32];
        let mut bytes = 0usize;
        loop {
            let r = libc::read(
                (*w).fd,
                buf.as_mut_ptr().add(bytes) as *mut c_void,
                buf.len() - bytes,
            );
            if r == -1 {
                let e = crate::io::errno();
                if e == libc::EINTR {
                    continue;
                }
                if e == libc::EAGAIN || e == libc::EWOULDBLOCK {
                    if bytes > 0 {
                        continue;
                    }
                    return;
                }
                std::process::abort();
            }
            bytes += r as usize;
            let end = bytes / 16 * 16;
            let mut i = 0;
            while i < end {
                let handle = usize::from_ne_bytes(buf[i..i + 8].try_into().unwrap()) as *mut Signal;
                let signum = usize::from_ne_bytes(buf[i + 8..i + 16].try_into().unwrap()) as c_int;
                if signum == (*handle).signum {
                    if let Some(cb) = (*handle).cb {
                        cb(handle, signum);
                    }
                }
                (*handle).dispatched += 1;
                if (*handle).oneshot {
                    signal_stop(lp, handle);
                }
                i += 16;
            }
            bytes -= end;
            if bytes > 0 {
                buf.copy_within(end..end + bytes, 0);
                continue;
            }
            if end != buf.len() {
                break;
            }
        }
    }
}
