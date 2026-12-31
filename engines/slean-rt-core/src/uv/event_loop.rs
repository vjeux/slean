//! The global event loop shared by all threads, run by its own thread. Ported from
//! `src/runtime/uv/event_loop.cpp` (Lean 4, Apache 2.0). The loop is not thread-safe, so the loop
//! thread and every other thread take turns holding a recursive mutex:
//!
//! - the loop thread holds it while it runs callbacks, but not while it waits for something to happen. (Lean's holds it then, so
//!   whoever wants to start a read or a timer interrupts the wait, and has the loop wait for it in turn.) Whoever waits for the
//!   mutex gets it at the latest when the loop has run what came;
//! - a thread that changed what the loop waits for wakes it (async send) only if the loop would come too late to that;
//! - the mutex is recursive, since callbacks call back into the bindings.

use super::ev::{Async, Loop, Wait};
use super::net_os::{INVALID_SOCK, RawSock};
use crate::abi;
use crate::frame::{Borrowed, Owned};
use core::cell::UnsafeCell;
use slean_base::sync::OnceLock;

#[cfg(unix)]
type RawRecMutex = libc::pthread_mutex_t;

#[cfg(windows)]
type RawRecMutex = windows_sys::Win32::System::Threading::CRITICAL_SECTION;

struct EventLoop {
    lp: UnsafeCell<Loop>,
    mutex: UnsafeCell<RawRecMutex>,
    waker: UnsafeCell<Async>,
    async_fd: RawSock,
}

// SAFETY: the cells are used only with the mutex held (the loop and its waker) or through the OS's
// own synchronization (the recursive mutex).
unsafe impl Sync for EventLoop {}
// SAFETY: as for `Sync`; the loop owns no thread-bound state.
unsafe impl Send for EventLoop {}

static GLOBAL: OnceLock<Box<EventLoop>> = OnceLock::new();

/// No session's number: the waker's ([`EventLoop::waker`]).
const NOBODY: u64 = u64::MAX;

#[inline]
unsafe fn mutex_lock(m: *mut RawRecMutex) {
    #[cfg(unix)]
    // SAFETY: initialized by `global`, lives for the process.
    unsafe {
        libc::pthread_mutex_lock(m);
    }
    #[cfg(windows)]
    // SAFETY: initialized by `global`, lives for the process.
    unsafe {
        windows_sys::Win32::System::Threading::EnterCriticalSection(m);
    }
}

#[inline]
unsafe fn mutex_unlock(m: *mut RawRecMutex) {
    #[cfg(unix)]
    // SAFETY: caller holds `m`.
    unsafe {
        libc::pthread_mutex_unlock(m);
    }
    #[cfg(windows)]
    // SAFETY: caller holds `m`.
    unsafe {
        windows_sys::Win32::System::Threading::LeaveCriticalSection(m);
    }
}

fn global() -> &'static EventLoop {
    // SAFETY: run once: the recursive mutex is initialized before any use,
    // the async waker with its loop, and the loop thread borrows the boxed loop, which `GLOBAL`
    // keeps for the whole process.
    GLOBAL.get_or_init(|| unsafe {
        let ev = Box::new(EventLoop {
            lp: UnsafeCell::new(Loop::new()),
            mutex: UnsafeCell::new(core::mem::zeroed()),
            waker: UnsafeCell::new(Async::new()),
            async_fd: INVALID_SOCK,
        });
        #[cfg(unix)]
        {
            let mut attr: libc::pthread_mutexattr_t = core::mem::zeroed();
            libc::pthread_mutexattr_init(&mut attr);
            libc::pthread_mutexattr_settype(&mut attr, libc::PTHREAD_MUTEX_RECURSIVE);
            libc::pthread_mutex_init(ev.mutex.get(), &attr);
        }
        #[cfg(windows)]
        {
            windows_sys::Win32::System::Threading::InitializeCriticalSection(ev.mutex.get());
        }
        let ev_ptr = Box::into_raw(ev);
        (*ev_ptr).async_fd = (*(*ev_ptr).lp.get()).async_fd();
        (*(*ev_ptr).waker.get()).handle.of = NOBODY;
        (*(*ev_ptr).lp.get()).async_init((*ev_ptr).waker.get(), None);
        let ev = Box::from_raw(ev_ptr);
        let p = &*ev as *const EventLoop as usize;
        // (no session's: the first to use the loop would be kept as long as the process)
        crate::init::spawn_lean_thread_unbound(Some("lean-uv-loop"), move || {
            run(&*(p as *const EventLoop))
        })
        .unwrap_or_else(|e| crate::stop::no_thread(&e));
        ev
    })
}

/// The loop; only to be used with the lock held (`Guard`, or inside callbacks).
pub(crate) fn loop_ptr() -> *mut Loop {
    global().lp.get()
}

fn lock(ev: &EventLoop) {
    // SAFETY: `global` initialized the mutex, which lives for the process.
    unsafe { mutex_lock(ev.mutex.get()) }
}

fn unlock(ev: &EventLoop) {
    // SAFETY: as in `lock`; the caller holds the mutex, and with it the loop.
    unsafe {
        // (the loop's own thread, in a callback, doesn't wait)
        let wake = !here() && (*ev.lp.get()).wake();
        mutex_unlock(ev.mutex.get());
        if wake {
            Loop::async_send_fd(ev.async_fd);
        }
    }
}

/// Holds the event-loop lock for its scope (not for callbacks, which already run under it).
pub(crate) struct Guard {
    /// (given back after the lock) Every session comes for the loop's lock, and nobody sees who
    /// waits for it.
    _held: slean_base::sync::Unseen,
}

impl Guard {
    pub(crate) fn new() -> Guard {
        let ev = global();
        let _held = slean_base::sync::unseen();
        lock(ev);
        Guard { _held }
    }
    /// The loop (valid while the guard lives).
    #[allow(clippy::mut_from_ref)]
    pub(crate) fn lp(&self) -> &mut Loop {
        // SAFETY: the guard holds the loop's lock, so no other thread touches the loop meanwhile;
        // callers take one borrow at a time.
        unsafe { &mut *loop_ptr() }
    }
}

impl Drop for Guard {
    fn drop(&mut self) {
        unlock(global());
    }
}

/// spec 044 FR46: the sockets of the session `of`, which is over, are closed ([`Loop::closes_the_sockets_of`]).
pub(crate) fn lets_go_of(of: u64) {
    // SAFETY: the guard holds the loop's lock.
    unsafe { Guard::new().lp().closes_the_sockets_of(of) }
}

thread_local! {
    /// Whether this is the loop's thread, or one that stands for it.
    static HERE: core::cell::Cell<Here> = const { core::cell::Cell::new(Here::No) };
    /// On such a thread: the children's ends noted when the callbacks it runs now began.
    static ENDS: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Here {
    No,
    Loop,
    /// Runs what a session's code has the loop's thread do (spec 044 FR44).
    Beside,
}

/// Whether the calling thread is the loop's, which every session shares.
pub(crate) fn here() -> bool {
    HERE.with(core::cell::Cell::get) == Here::Loop
}

/// The calling thread runs, for one session, what the loop's thread would.
pub(crate) fn stands_for_the_loop() {
    HERE.with(|h| h.set(Here::Beside));
}

/// Whether the calling thread is the event loop's to the code that runs on it (uv/event_loop.h's
/// `on_loop_thread`): what waits there for the loop never ends.
pub(crate) fn on_loop_thread() -> bool {
    HERE.with(core::cell::Cell::get) != Here::No
}

/// The calling thread, the loop's or one that stands for it, is about to run callbacks: they know of the
/// children's ends noted so far, and of none that is noted while they run (uv/process.cpp's
/// `process_exit_cb`, a callback itself).
pub(crate) fn notice_ends() {
    ENDS.with(|e| e.set(crate::process::ends_noted()));
}

/// Whether the code this thread runs may know of a child's end that was the `nth` noted.
pub(crate) fn may_know_end(nth: u64) -> bool {
    !on_loop_thread() || nth <= ENDS.with(core::cell::Cell::get)
}

/// The loop thread's body.
fn run(ev: &EventLoop) {
    HERE.with(|h| h.set(Here::Loop));
    // a session's code that stops this thread stops every session's timers, sockets and signals
    let _held = slean_base::sync::unseen();
    let mut wait = Wait::new();
    // SAFETY: the mutex and the loop live for the process; the loop is used only with the mutex held.
    unsafe {
        mutex_lock(ev.mutex.get());
        // the waker is always active, so the loop never runs out of things to wait on
        while (*ev.lp.get()).alive() {
            (*ev.lp.get()).before_wait(&mut wait);
            mutex_unlock(ev.mutex.get());
            wait.wait();
            mutex_lock(ev.mutex.get());
            (*ev.lp.get()).after_wait(&wait);
        }
        mutex_unlock(ev.mutex.get());
    }
}

/// `Std.Internal.UV.Loop.configure (options : @& Loop.Options) : IO Unit`
#[abi(frame)]
pub fn lean_uv_event_loop_configure(options: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    // `Loop.Options`' two `Bool`s: `accumulateIdleTime` and `blockSigProfSignal`
    let _accum = options.ctor_u8(0) != 0;
    let block = options.ctor_u8(1) != 0;
    {
        let g = Guard::new();
        // UV_METRICS_IDLE_TIME only enables idle-time accounting, which nothing reads
        if block {
            g.lp().block_signal();
        }
    }
    Owned::io_unit()
}

/// `Std.Internal.UV.Loop.alive : BaseIO Bool`: whether the loop has work, other than the waker, of
/// the session that asks (spec 044 FR44).
#[abi(frame)]
pub fn lean_uv_event_loop_alive() -> u8 {
    crate::observe::outside();
    let of = crate::session::bound_session_id();
    Guard::new().lp().alive_for(of) as u8
}
