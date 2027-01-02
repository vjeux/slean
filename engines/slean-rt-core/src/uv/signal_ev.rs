//! Signal handles: a Rust port of libuv's `src/unix/signal.c` (libuv 1.48.0, MIT license, see
//! `LICENSE-libuv`) on Unix, and a `SetConsoleCtrlHandler` dispatcher on Windows.

use super::UV_EINVAL;
#[cfg(unix)]
use super::ev::IoWatcher;
use super::ev::{Handle, Kind, Loop};
#[cfg(unix)]
use super::uv_errno;
use core::ffi::c_int;
#[cfg(unix)]
use core::ffi::c_void;
#[cfg(unix)]
use core::sync::atomic::AtomicBool;
use core::sync::atomic::{AtomicUsize, Ordering};

pub type SignalCb = unsafe fn(*mut Signal, c_int);

#[repr(C)]
pub struct Signal {
    pub handle: Handle,
    signum: c_int,
    oneshot: bool,
    cb: Option<SignalCb>,
    /// Signals queued for this handle (by the signal / console handler, on any thread).
    caught: AtomicUsize,
    dispatched: usize,
    #[cfg(unix)]
    pipe_wr: c_int,
}

impl Signal {
    pub fn new() -> Signal {
        Signal {
            handle: Handle::new(Kind::Signal),
            signum: 0,
            oneshot: false,
            cb: None,
            caught: AtomicUsize::new(0),
            dispatched: 0,
            #[cfg(unix)]
            pipe_wr: -1,
        }
    }
}

impl Default for Signal {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(unix)]
mod imp {
    use super::*;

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
        let mut spinning = slean_base::sync::Spinning::new();
        // spec 010 FR69: the swap is tried only when the lock reads free
        while TABLE_LOCK.load(Ordering::Relaxed)
            || TABLE_LOCK
                .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_err()
        {
            spinning.pause();
        }
    }

    fn table_unlock() {
        TABLE_LOCK.store(false, Ordering::Release);
    }

    unsafe fn block_and_lock() -> libc::sigset_t {
        // SAFETY: blocks all signals on this thread before acquiring the async-signal-safe table lock.
        unsafe {
            let mut all: libc::sigset_t = core::mem::zeroed();
            let mut saved: libc::sigset_t = core::mem::zeroed();
            libc::sigfillset(&mut all);
            libc::pthread_sigmask(libc::SIG_SETMASK, &all, &mut saved);
            table_lock();
            saved
        }
    }

    unsafe fn unlock_and_unblock(saved: &libc::sigset_t) {
        table_unlock();
        // SAFETY: restores the signal mask saved by `block_and_lock`.
        unsafe {
            libc::pthread_sigmask(libc::SIG_SETMASK, saved, core::ptr::null_mut());
        }
    }

    #[allow(static_mut_refs)]
    unsafe fn table() -> &'static mut Table {
        // SAFETY: caller holds `TABLE_LOCK` with signals blocked.
        unsafe { &mut TABLE }
    }

    unsafe fn first_handle(signum: c_int) -> Option<Entry> {
        // SAFETY: caller holds `TABLE_LOCK` with signals blocked.
        unsafe {
            table().entries[..table().len]
                .iter()
                .find(|e| e.signum == signum)
                .copied()
        }
    }

    extern "C" fn signal_handler(signum: c_int) {
        // SAFETY: async-signal-safe path; table lock is only held with all signals blocked.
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

    unsafe fn register_handler(signum: c_int, oneshot: bool) -> c_int {
        // SAFETY: installs our async-signal-safe `signal_handler` for `signum`.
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

    unsafe fn unregister_handler(signum: c_int) {
        // SAFETY: resets `signum` back to `SIG_DFL`.
        unsafe {
            let mut sa: libc::sigaction = core::mem::zeroed();
            sa.sa_sigaction = libc::SIG_DFL;
            if libc::sigaction(signum, &sa, core::ptr::null_mut()) != 0 {
                slean_os::abort();
            }
        }
    }

    struct LoopSignals {
        rd: c_int,
        wr: c_int,
        watcher: IoWatcher,
    }

    static mut LOOP_SIGNALS: Option<Box<LoopSignals>> = None;

    #[allow(static_mut_refs)]
    unsafe fn loop_once_init(lp: &mut Loop) -> Result<c_int, c_int> {
        // SAFETY: called under the event-loop lock; initializes the global self-pipe once.
        unsafe {
            let slot = &mut LOOP_SIGNALS;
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
            let w: *mut IoWatcher = &mut s.watcher;
            *slot = Some(s);
            lp.io_start(w, super::super::ev::POLLIN);
            Ok(fds[1])
        }
    }

    pub unsafe fn signal_init(lp: &mut Loop, s: *mut Signal) -> c_int {
        // SAFETY: caller holds the event-loop lock and `s` points to a valid `Signal`.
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

    pub unsafe fn signal_start(
        lp: &mut Loop,
        s: *mut Signal,
        cb: SignalCb,
        signum: c_int,
        oneshot: bool,
    ) -> c_int {
        // SAFETY: caller holds the event-loop lock and `s` is an initialized `Signal`.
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
            if [libc::SIGSEGV, slean_os::fault::CLOSED].contains(&signum) {
                // (slean's own handler for it is gone then: spec 017 FR83)
                slean_os::late::no_more();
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
                return super::super::UV_ENOMEM;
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

    pub unsafe fn signal_stop(lp: &mut Loop, s: *mut Signal) {
        // SAFETY: caller holds the event-loop lock and `s` is an initialized `Signal`.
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

    unsafe fn signal_event(w: *mut IoWatcher, _events: u32) {
        // SAFETY: invoked on the event-loop thread; reads 16-byte `(handle, signum)` records from the signal pipe.
        unsafe {
            let lp = &mut *super::super::event_loop::loop_ptr();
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
                    slean_os::abort();
                }
                bytes += r as usize;
                let end = bytes / 16 * 16;
                let mut i = 0;
                while i < end {
                    let handle =
                        usize::from_ne_bytes(buf[i..i + 8].try_into().unwrap()) as *mut Signal;
                    let signum =
                        usize::from_ne_bytes(buf[i + 8..i + 16].try_into().unwrap()) as c_int;
                    if signum == (*handle).signum
                        && let Some(cb) = (*handle).cb
                    {
                        cb(handle, signum);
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
}

#[cfg(windows)]
mod imp {
    use super::*;
    use slean_base::sync::{Mutex, OnceLock};

    struct WinState {
        async_fd: super::super::net_os::RawSock,
        /// Registered `(signum, handle_addr)` pairs.
        watchers: Vec<(c_int, usize)>,
        /// Delivered `(handle_addr, signum)` events waiting for `run_pending`.
        pending: Vec<(usize, c_int)>,
    }

    static STATE: OnceLock<Mutex<WinState>> = OnceLock::new();

    fn state() -> &'static Mutex<WinState> {
        STATE.get_or_init(|| {
            // SAFETY: installs process-wide console control handler once.
            unsafe {
                windows_sys::Win32::System::Console::SetConsoleCtrlHandler(
                    Some(console_handler),
                    1,
                );
            }
            Mutex::new(WinState {
                async_fd: super::super::net_os::INVALID_SOCK,
                watchers: Vec::new(),
                pending: Vec::new(),
            })
        })
    }

    unsafe extern "system" fn console_handler(ctrl_type: u32) -> i32 {
        use windows_sys::Win32::System::Console::{
            CTRL_BREAK_EVENT, CTRL_C_EVENT, CTRL_CLOSE_EVENT,
        };
        let signum = match ctrl_type {
            CTRL_C_EVENT => libc::SIGINT,
            CTRL_BREAK_EVENT => 21, // SIGBREAK
            CTRL_CLOSE_EVENT => 1,  // SIGHUP
            _ => return 0,
        };
        let mut st = state().lock().unwrap();
        let mut matched = false;
        let async_fd = st.async_fd;
        let mut queued = Vec::new();
        for &(s, h) in &st.watchers {
            if s == signum {
                matched = true;
                // SAFETY: `h` stays live until `signal_stop` removes it and `finish_close_ready`
                // drains all caught notifications.
                unsafe { (*(h as *mut Signal)).caught.fetch_add(1, Ordering::Relaxed) };
                queued.push((h, signum));
            }
        }
        st.pending.extend(queued);
        drop(st);
        if matched && super::super::net_os::is_valid_sock(async_fd) {
            // SAFETY: `async_fd` is the loop's wakeup socket.
            unsafe { Loop::async_send_fd(async_fd) };
            1
        } else {
            0
        }
    }

    pub unsafe fn signal_init(lp: &mut Loop, _s: *mut Signal) -> c_int {
        let mut st = state().lock().unwrap();
        st.async_fd = lp.async_fd();
        0
    }

    pub unsafe fn signal_start(
        lp: &mut Loop,
        s: *mut Signal,
        cb: SignalCb,
        signum: c_int,
        oneshot: bool,
    ) -> c_int {
        // SAFETY: `s` is a live `Signal` handle under the loop lock.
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
            (*s).signum = signum;
            (*s).oneshot = oneshot;
            (*s).cb = Some(cb);
            let mut st = state().lock().unwrap();
            st.async_fd = lp.async_fd();
            st.watchers.push((signum, s as usize));
            drop(st);
            lp.handle_start(s as *mut Handle);
            0
        }
    }

    pub unsafe fn signal_stop(lp: &mut Loop, s: *mut Signal) {
        // SAFETY: `s` is a live `Signal` handle under the loop lock.
        unsafe {
            if (*s).signum == 0 {
                return;
            }
            let addr = s as usize;
            state().lock().unwrap().watchers.retain(|&(_, h)| h != addr);
            (*s).signum = 0;
            lp.handle_stop(s as *mut Handle);
        }
    }

    pub unsafe fn run_pending() {
        let Some(m) = STATE.get() else {
            return;
        };
        let batch: Vec<(usize, c_int)> = core::mem::take(&mut m.lock().unwrap().pending);
        // SAFETY: runs on the loop thread with the loop lock held; handles stay live until
        // `dispatched == caught`.
        unsafe {
            let lp = &mut *super::super::event_loop::loop_ptr();
            for (addr, signum) in batch {
                let handle = addr as *mut Signal;
                if signum == (*handle).signum
                    && let Some(cb) = (*handle).cb
                {
                    cb(handle, signum);
                }
                (*handle).dispatched += 1;
                if (*handle).oneshot {
                    signal_stop(lp, handle);
                }
            }
        }
    }
}

#[cfg(windows)]
pub use imp::run_pending;
pub use imp::{signal_init, signal_start, signal_stop};

/// Whether a closing signal handle has no signal left queued (else it stays in the closing queue
/// so that they are delivered).
///
/// # Safety
/// `h` is a live `Signal` handle.
pub unsafe fn finish_close_ready(_lp: &mut Loop, h: *mut Handle) -> bool {
    unsafe {
        let s = h as *mut Signal;
        (*s).caught.load(Ordering::Relaxed) <= (*s).dispatched
    }
}
