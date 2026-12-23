//! The global event loop shared by all threads, run by its own thread. Ported from
//! `src/runtime/uv/event_loop.cpp` (Lean 4, Apache 2.0). The loop is not thread-safe, so the loop
//! thread and every other thread take turns holding a recursive mutex:
//!
//! - the loop thread holds it while it runs one iteration, so callbacks run with it held;
//! - a thread that finds it taken counts itself as a waiter and wakes the loop (async send), which
//!   makes the iteration return; the loop thread then waits on the condition variable before its
//!   next iteration until no waiter is left;
//! - the mutex is recursive, since callbacks call back into the bindings.

use super::ev::{Async, Loop};
use super::net_os::{INVALID_SOCK, RawSock};
use crate::abi;
use crate::frame::{Borrowed, Owned};
use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicI32, Ordering};
use slean_base::sync::OnceLock;

#[cfg(unix)]
type RawRecMutex = libc::pthread_mutex_t;
#[cfg(unix)]
type RawCond = libc::pthread_cond_t;

#[cfg(windows)]
type RawRecMutex = windows_sys::Win32::System::Threading::CRITICAL_SECTION;
#[cfg(windows)]
type RawCond = windows_sys::Win32::System::Threading::CONDITION_VARIABLE;

struct EventLoop {
    lp: UnsafeCell<Loop>,
    mutex: UnsafeCell<RawRecMutex>,
    cond: UnsafeCell<RawCond>,
    waker: UnsafeCell<Async>,
    waiters: AtomicI32,
    async_fd: RawSock,
}

// SAFETY: the cells are used only with the mutex held (the loop and its waker) or through the OS's
// own synchronization (the recursive mutex and condition variable); `waiters` is atomic.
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
unsafe fn mutex_trylock(m: *mut RawRecMutex) -> bool {
    #[cfg(unix)]
    // SAFETY: initialized by `global`, lives for the process.
    unsafe {
        libc::pthread_mutex_trylock(m) == 0
    }
    #[cfg(windows)]
    // SAFETY: initialized by `global`, lives for the process.
    unsafe {
        windows_sys::Win32::System::Threading::TryEnterCriticalSection(m) != 0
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

#[inline]
unsafe fn cond_signal(c: *mut RawCond) {
    #[cfg(unix)]
    // SAFETY: initialized by `global`, lives for the process.
    unsafe {
        libc::pthread_cond_signal(c);
    }
    #[cfg(windows)]
    // SAFETY: initialized by `global`, lives for the process.
    unsafe {
        windows_sys::Win32::System::Threading::WakeConditionVariable(c);
    }
}

#[inline]
unsafe fn cond_wait(c: *mut RawCond, m: *mut RawRecMutex) {
    #[cfg(unix)]
    // SAFETY: caller holds `m`.
    unsafe {
        libc::pthread_cond_wait(c, m);
    }
    #[cfg(windows)]
    // SAFETY: caller holds `m`.
    unsafe {
        windows_sys::Win32::System::Threading::SleepConditionVariableCS(
            c,
            m,
            windows_sys::Win32::System::Threading::INFINITE,
        );
    }
}

fn global() -> &'static EventLoop {
    // SAFETY: run once: the recursive mutex and condition variable are initialized before any use,
    // the async waker with its loop, and the loop thread borrows the boxed loop, which `GLOBAL`
    // keeps for the whole process.
    GLOBAL.get_or_init(|| unsafe {
        let ev = Box::new(EventLoop {
            lp: UnsafeCell::new(Loop::new()),
            mutex: UnsafeCell::new(core::mem::zeroed()),
            cond: UnsafeCell::new(core::mem::zeroed()),
            waker: UnsafeCell::new(Async::new()),
            waiters: AtomicI32::new(0),
            async_fd: INVALID_SOCK,
        });
        #[cfg(unix)]
        {
            let mut attr: libc::pthread_mutexattr_t = core::mem::zeroed();
            libc::pthread_mutexattr_init(&mut attr);
            libc::pthread_mutexattr_settype(&mut attr, libc::PTHREAD_MUTEX_RECURSIVE);
            libc::pthread_mutex_init(ev.mutex.get(), &attr);
            libc::pthread_cond_init(ev.cond.get(), core::ptr::null());
        }
        #[cfg(windows)]
        {
            windows_sys::Win32::System::Threading::InitializeCriticalSection(ev.mutex.get());
            windows_sys::Win32::System::Threading::InitializeConditionVariable(ev.cond.get());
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
        .expect("failed to start the event loop thread");
        ev
    })
}

/// The loop; only to be used with the lock held (`Guard`, or inside callbacks).
pub(crate) fn loop_ptr() -> *mut Loop {
    global().lp.get()
}

fn lock(ev: &EventLoop) {
    // SAFETY: `global` initialized the mutex, which lives for the process.
    unsafe {
        if !mutex_trylock(ev.mutex.get()) {
            ev.waiters.fetch_add(1, Ordering::SeqCst);
            Loop::async_send_fd(ev.async_fd);
            mutex_lock(ev.mutex.get());
            ev.waiters.fetch_sub(1, Ordering::SeqCst);
        }
    }
}

fn unlock(ev: &EventLoop) {
    // SAFETY: as in `lock`; the caller holds the mutex.
    unsafe {
        if ev.waiters.load(Ordering::SeqCst) == 0 {
            cond_signal(ev.cond.get());
        }
        mutex_unlock(ev.mutex.get());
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
    let _guard = crate::stack_overflow::StackGuard::new();
    HERE.with(|h| h.set(Here::Loop));
    // a session's code that stops this thread stops every session's timers, sockets and signals
    let _held = slean_base::sync::unseen();
    loop {
        // SAFETY: the mutex, the condition variable and the loop live for the process; the loop is
        // used only with the mutex held.
        unsafe {
            mutex_lock(ev.mutex.get());
            while ev.waiters.load(Ordering::SeqCst) != 0 {
                cond_wait(ev.cond.get(), ev.mutex.get());
            }
            let lp = &mut *ev.lp.get();
            if !lp.alive() {
                mutex_unlock(ev.mutex.get());
                break;
            }
            // the waker is always active, so the loop never runs out of things to wait on
            lp.run_once();
            mutex_unlock(ev.mutex.get());
        }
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
            g.lp().block_sigprof = true;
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
