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
use crate::lean::*;
use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicI32, Ordering};
use std::sync::OnceLock;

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
        (*(*ev_ptr).lp.get()).async_init((*ev_ptr).waker.get(), None);
        let ev = Box::from_raw(ev_ptr);
        let p = &*ev as *const EventLoop as usize;
        crate::init::spawn_lean_thread(
            Some("lean-uv-loop"),
            move || run(&*(p as *const EventLoop)),
        )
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
pub(crate) struct Guard;

impl Guard {
    pub(crate) fn new() -> Guard {
        lock(global());
        Guard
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
    /// Whether this thread is the event loop's.
    static ON_LOOP_THREAD: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// Whether the calling thread is the event loop thread (`event_loop::on_loop_thread` of uv/event_loop.h),
/// which runs the callbacks: what waits on it there never ends.
pub(crate) fn on_loop_thread() -> bool {
    ON_LOOP_THREAD.with(|f| f.get())
}

/// The loop thread's body.
fn run(ev: &EventLoop) {
    let _guard = crate::stack_overflow::StackGuard::new();
    ON_LOOP_THREAD.with(|f| f.set(true));
    loop {
        // SAFETY: the mutex, the condition variable and the loop live for the process; the loop is
        // used only with the mutex held.
        unsafe {
            mutex_lock(ev.mutex.get());
            while ev.waiters.load(Ordering::SeqCst) != 0 {
                cond_wait(ev.cond.get(), ev.mutex.get());
            }
            let lp = &mut *ev.lp.get();
            // checked with the lock held, since `alive` unreferences the waker under it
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
///
/// # Safety
/// `options` is a live `Std.Internal.UV.Loop.Options` (borrowed; owned up to v4.35).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_event_loop_configure(
    options: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let _accum = lean_ctor_get_uint8(options, 0) != 0;
        let block = lean_ctor_get_uint8(options, 1) != 0;
        {
            let g = Guard::new();
            // UV_METRICS_IDLE_TIME only enables idle-time accounting, which nothing reads
            if block {
                g.lp().block_sigprof = true;
            }
        }
        // spec 036 FR4: up to v4.35 it is `configure (options : Options) : BaseIO Unit`: the
        // options are owned and the unit is returned directly.
        slean_version::if_else_ge_4_36!({
            lean_io_result_mk_ok(lean_box(0))
        } else {
            {
                lean_dec(options);
                lean_box(0)
            }
        })
    }
}

/// `Std.Internal.UV.Loop.alive : BaseIO Bool`: whether the loop has work other than the waker.
///
/// # Safety
/// None beyond the runtime's (Lean's `BaseIO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_event_loop_alive() -> u8 {
    let g = Guard::new();
    let ev = global();
    // SAFETY: the guard holds the loop's lock; the waker is the loop's own handle.
    unsafe {
        let lp = g.lp();
        lp.handle_unref(ev.waker.get() as *mut super::ev::Handle);
        let alive = lp.alive();
        lp.handle_ref(ev.waker.get() as *mut super::ev::Handle);
        alive as u8
    }
}
