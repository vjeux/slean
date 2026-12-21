//! The global event loop shared by all threads, run by its own thread. Ported from
//! `src/runtime/uv/event_loop.cpp` and `src/runtime/libuv.cpp` (Lean 4, Apache 2.0). The loop is
//! not thread-safe, so the loop thread and every other thread take turns holding a recursive mutex:
//!
//! - the loop thread holds it while it runs one iteration, so callbacks run with it held;
//! - a thread that finds it taken counts itself as a waiter and wakes the loop (async send), which
//!   makes the iteration return; the loop thread then waits on the condition variable before its
//!   next iteration until no waiter is left;
//! - the mutex is recursive, since callbacks call back into the bindings.

use super::ev::{Async, Handle, Kind, Loop};
use super::net_os::{INVALID_SOCK, RawSock};
use super::{mk_except_err, promise_resolve};
use crate::abi;
use crate::lean::*;
use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, AtomicI32, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant};

#[cfg(unix)]
type RawRecMutex = libc::pthread_mutex_t;
#[cfg(unix)]
type RawCond = libc::pthread_cond_t;

#[cfg(windows)]
type RawRecMutex = windows_sys::Win32::System::Threading::CRITICAL_SECTION;
#[cfg(windows)]
type RawCond = windows_sys::Win32::System::Threading::CONDITION_VARIABLE;

/// Default grace period for pending writes/shutdowns on `main` return (`g_exit_grace_period_ms`).
const EXIT_GRACE_PERIOD_MS: u32 = 2000;

/// Promises and auxiliary Lean references taken by `lean_uv_stop` under the loop lock,
/// to be settled/released outside the lock after the loop stops.
pub(crate) struct FinalizeBatch {
    pub promises: Vec<*mut lean_object>,
    pub release: Vec<*mut lean_object>,
    pub keep_flushable: bool,
}

impl FinalizeBatch {
    fn new(keep_flushable: bool) -> Self {
        Self {
            promises: Vec::new(),
            release: Vec::new(),
            keep_flushable,
        }
    }
}

// SAFETY: promises and auxiliary objects stored in `FinalizeBatch` are MT-marked Lean objects
// owned exclusively by the batch until settled/released.
unsafe impl Send for FinalizeBatch {}

struct SettleState {
    done: AtomicBool,
    thread: Mutex<Option<std::thread::JoinHandle<()>>>,
}

struct StopState {
    flush_until: Option<Instant>,
    exit_started: bool,
    kept: Vec<FinalizeBatch>,
    settling: Vec<Arc<SettleState>>,
}

impl StopState {
    fn extend_flush(&mut self, grace_period_ms: u32) {
        let target = Instant::now() + Duration::from_millis(grace_period_ms as u64);
        self.flush_until = Some(match self.flush_until {
            Some(prev) => prev.max(target),
            None => target,
        });
    }
}

static STOP_STATE: OnceLock<Mutex<StopState>> = OnceLock::new();
static GAVE_UP: AtomicBool = AtomicBool::new(false);
static STOPPED: AtomicBool = AtomicBool::new(false);
static EXIT_LOCK_HELD: AtomicBool = AtomicBool::new(false);

fn stop_state() -> &'static Mutex<StopState> {
    STOP_STATE.get_or_init(|| {
        Mutex::new(StopState {
            flush_until: None,
            exit_started: false,
            kept: Vec::new(),
            settling: Vec::new(),
        })
    })
}

fn flush_until() -> Instant {
    stop_state()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .flush_until
        .unwrap_or_else(Instant::now)
}

pub(crate) fn exit_started() -> bool {
    stop_state()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .exit_started
}

pub(crate) fn is_stopped() -> bool {
    STOPPED.load(Ordering::Acquire)
}

fn keep_until_exit(batch: FinalizeBatch) {
    if !batch.promises.is_empty() || !batch.release.is_empty() {
        stop_state()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .kept
            .push(batch);
    }
}

fn take_kept() -> Vec<FinalizeBatch> {
    let mut g = stop_state().lock().unwrap_or_else(|e| e.into_inner());
    if g.exit_started {
        Vec::new()
    } else {
        core::mem::take(&mut g.kept)
    }
}

struct EventLoop {
    lp: UnsafeCell<Loop>,
    mutex: UnsafeCell<RawRecMutex>,
    cond: UnsafeCell<RawCond>,
    waker: UnsafeCell<Async>,
    waiters: AtomicI32,
    stop_thread: AtomicBool,
    loop_thread: Mutex<Option<std::thread::JoinHandle<()>>>,
    async_fd: RawSock,
}

// SAFETY: the cells are used only with the mutex held (the loop and its waker) or through the OS's
// own synchronization (the recursive mutex and condition variable); `waiters` and `stop_thread` are atomic.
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

fn spawn_loop_thread(ev: &'static EventLoop) {
    let p = ev as *const EventLoop as usize;
    let h = crate::init::spawn_lean_thread(Some("lean-uv-loop"), move || {
        // SAFETY: `ev` lives in `GLOBAL` for the process.
        run(unsafe { &*(p as *const EventLoop) })
    })
    .expect("failed to start the event loop thread");
    *ev.loop_thread.lock().unwrap_or_else(|e| e.into_inner()) = Some(h);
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
            stop_thread: AtomicBool::new(false),
            loop_thread: Mutex::new(None),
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
        let h = crate::init::spawn_lean_thread(Some("lean-uv-loop"), move || {
            run(&*(p as *const EventLoop))
        })
        .expect("failed to start the event loop thread");
        *ev.loop_thread.lock().unwrap_or_else(|e| e.into_inner()) = Some(h);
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

fn try_lock_until(ev: &EventLoop, deadline: Instant) -> bool {
    // SAFETY: `global` initialized the mutex, which lives for the process.
    unsafe {
        if mutex_trylock(ev.mutex.get()) {
            return true;
        }
        ev.waiters.fetch_add(1, Ordering::SeqCst);
        Loop::async_send_fd(ev.async_fd);
        let mut backoff = Duration::from_micros(100);
        let acquired = loop {
            if mutex_trylock(ev.mutex.get()) {
                break true;
            }
            let now = Instant::now();
            if now >= deadline {
                break false;
            }
            let sleep = backoff.min(deadline - now);
            std::thread::sleep(sleep);
            backoff = (backoff * 2).min(Duration::from_millis(5));
            Loop::async_send_fd(ev.async_fd);
        };
        ev.waiters.fetch_sub(1, Ordering::SeqCst);
        acquired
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
    fn try_until(ev: &EventLoop, deadline: Instant) -> Option<Guard> {
        if try_lock_until(ev, deadline) {
            Some(Guard)
        } else {
            None
        }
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
    /// Whether this thread is currently exiting via `lean_uv_stop_for_exit`.
    static EXITING_ON_THIS_THREAD: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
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
            while ev.waiters.load(Ordering::SeqCst) != 0 && !ev.stop_thread.load(Ordering::Acquire)
            {
                cond_wait(ev.cond.get(), ev.mutex.get());
            }
            if ev.stop_thread.load(Ordering::Acquire) {
                mutex_unlock(ev.mutex.get());
                break;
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

fn stop_loop_thread(ev: &EventLoop) {
    ev.stop_thread.store(true, Ordering::Release);
    // Wake the loop out of either `epoll_wait` or `cond_wait`.
    unsafe {
        Loop::async_send_fd(ev.async_fd);
        if try_lock_until(ev, Instant::now() + Duration::from_millis(200)) {
            cond_signal(ev.cond.get());
            mutex_unlock(ev.mutex.get());
        }
    }
    let handle = ev
        .loop_thread
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take();
    if let Some(h) = handle {
        if !on_loop_thread() {
            let _ = h.join();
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
        lean_io_result_mk_ok(lean_box(0))
    }
}

/// `Std.Internal.UV.Loop.alive : BaseIO Bool`: whether the loop has work other than the waker.
///
/// # Safety
/// None beyond the runtime's (Lean's `BaseIO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_event_loop_alive() -> u8 {
    if is_stopped() {
        return 0;
    }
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

struct TasksIdle {
    since: Option<Instant>,
}

impl TasksIdle {
    fn new() -> Self {
        Self { since: None }
    }
    fn is_idle(&mut self) -> bool {
        let now = Instant::now();
        if crate::task::has_work(true) {
            self.since = None;
            return false;
        }
        let start = *self.since.get_or_insert(now);
        now.saturating_duration_since(start) >= Duration::from_millis(100)
    }
}

/// Whether any TCP write/shutdown or UDP send is still pending (`flush_pending` of `libuv.cpp`).
///
/// # Safety
/// Caller holds the event-loop lock.
unsafe fn flush_pending(lp: &Loop) -> bool {
    for h in lp.walk() {
        // SAFETY: `walk` returns handles registered on `lp` and not yet closed.
        unsafe {
            if (*h).is_closing() || (*h).data.is_null() {
                continue;
            }
            match (*h).kind {
                Kind::Tcp => {
                    if super::tcp::has_flush_pending(h) {
                        return true;
                    }
                }
                Kind::Udp => {
                    if super::udp::has_flush_pending(h) {
                        return true;
                    }
                }
                _ => {}
            }
        }
    }
    false
}

fn wait_for_writes(ev: &EventLoop) {
    let mut backoff = Duration::from_micros(200);
    loop {
        let until = flush_until();
        {
            let Some(g) = Guard::try_until(ev, until + Duration::from_secs(1)) else {
                return;
            };
            // SAFETY: `g` holds the event-loop lock.
            if !unsafe { flush_pending(g.lp()) } {
                return;
            }
        }
        let now = Instant::now();
        if now >= until {
            return;
        }
        std::thread::sleep(backoff.min(until - now));
        backoff = (backoff * 2).min(Duration::from_millis(5));
    }
}

fn finalize_pass(ev: &EventLoop, batch: &mut FinalizeBatch) -> bool {
    let mut guard = Guard::try_until(ev, flush_until() + Duration::from_secs(1));
    let mut idle = TasksIdle::new();
    while guard.is_none() && !exit_started() && !idle.is_idle() {
        guard = Guard::try_until(ev, Instant::now() + Duration::from_millis(100));
    }
    if let Some(g) = guard {
        if !exit_started() {
            STOPPED.store(true, Ordering::Release);
            let lp = g.lp();
            let handles = lp.walk();
            for h in handles {
                // SAFETY: `g` holds the loop lock; each non-closing handle with `data` belongs to
                // its matching UV binding.
                unsafe {
                    if (*h).is_closing() || (*h).data.is_null() {
                        continue;
                    }
                    match (*h).kind {
                        Kind::Timer => super::timer::take_pending(lp, h, batch),
                        Kind::Signal => super::signal::take_pending(lp, h, batch),
                        Kind::Tcp => super::tcp::take_pending(lp, h, batch),
                        Kind::Udp => super::udp::take_pending(lp, h, batch),
                        Kind::Async => {}
                    }
                }
            }
            if batch.keep_flushable {
                // SAFETY: `g` holds the loop lock.
                unsafe { super::dns::cancel_queued(lp, &mut batch.promises) };
            } else {
                crate::process::set_all_cancelled(true);
            }
            return true;
        }
    }
    let taken = core::mem::replace(batch, FinalizeBatch::new(batch.keep_flushable));
    keep_until_exit(taken);
    GAVE_UP.store(true, Ordering::Release);
    while exit_started() {
        std::thread::sleep(Duration::from_secs(3600));
    }
    false
}

fn settle_cancelled(batches: Vec<FinalizeBatch>, until: Option<Instant>) -> Arc<SettleState> {
    let pending = batches.iter().any(|b| !b.promises.is_empty());
    let state = Arc::new(SettleState {
        done: AtomicBool::new(false),
        thread: Mutex::new(None),
    });
    let st2 = state.clone();
    let run_settle = move || {
        if pending {
            if let Some(until) = until {
                let mut backoff = Duration::from_micros(200);
                while Instant::now() < until && crate::task::has_work(false) {
                    let rem = until.saturating_duration_since(Instant::now());
                    std::thread::sleep(backoff.min(rem));
                    backoff = (backoff * 2).min(Duration::from_millis(5));
                }
            }
        }
        // SAFETY: every promise and release ref in `batches` is an owned MT-marked Lean object.
        unsafe {
            for batch in batches {
                for p in batch.promises {
                    let err = crate::io::lean_decode_uv_error(
                        crate::io::LEAN_UV_ESTOPPED,
                        core::ptr::null_mut(),
                    );
                    promise_resolve(mk_except_err(err), p);
                    lean_dec(p);
                }
                for o in batch.release {
                    lean_dec(o);
                }
            }
        }
        st2.done.store(true, Ordering::Release);
    };
    if pending {
        if let Ok(h) = crate::init::spawn_lean_thread(Some("lean-uv-settle"), run_settle) {
            *state.thread.lock().unwrap_or_else(|e| e.into_inner()) = Some(h);
            return state;
        }
    } else {
        run_settle();
    }
    state
}

fn wait_settled() -> bool {
    let until = flush_until().max(Instant::now()) + Duration::from_secs(1);
    let mut backoff = Duration::from_micros(200);
    let mut idle = TasksIdle::new();
    loop {
        let all_done = {
            let g = stop_state().lock().unwrap_or_else(|e| e.into_inner());
            g.settling.iter().all(|s| s.done.load(Ordering::Acquire))
        };
        if all_done {
            let drained: Vec<Arc<SettleState>> = {
                let mut g = stop_state().lock().unwrap_or_else(|e| e.into_inner());
                core::mem::take(&mut g.settling)
            };
            for s in drained {
                if let Some(h) = s.thread.lock().unwrap_or_else(|e| e.into_inner()).take() {
                    let _ = h.join();
                }
            }
            return true;
        }
        let now = Instant::now();
        if now < until {
            std::thread::sleep(backoff.min(until - now));
            backoff = (backoff * 2).min(Duration::from_millis(5));
        } else if idle.is_idle() {
            while exit_started() {
                std::thread::sleep(Duration::from_secs(3600));
            }
            return false;
        } else {
            std::thread::sleep(Duration::from_millis(1));
        }
    }
}

#[abi]
pub extern "C-unwind" fn lean_uv_stop() -> bool {
    crate::task::set_finishing(true);
    let Some(ev) = GLOBAL.get() else {
        STOPPED.store(true, Ordering::Release);
        crate::process::set_all_cancelled(true);
        return true;
    };
    {
        let mut g = stop_state().lock().unwrap_or_else(|e| e.into_inner());
        if !g.exit_started {
            g.extend_flush(EXIT_GRACE_PERIOD_MS);
        }
    }
    let mut batch = FinalizeBatch::new(true);
    if !finalize_pass(ev, &mut batch) {
        return false;
    }
    wait_for_writes(ev);
    batch.keep_flushable = false;
    if !finalize_pass(ev, &mut batch) {
        return false;
    }
    stop_loop_thread(ev);
    let mut batches = take_kept();
    batches.push(batch);
    let st = settle_cancelled(batches, Some(flush_until()));
    stop_state()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .settling
        .push(st);
    let settled = wait_settled();
    GAVE_UP.store(!settled, Ordering::Release);
    settled
}

#[abi]
pub extern "C-unwind" fn lean_uv_stop_for_exit(grace_period_ms: u32) -> bool {
    let Some(ev) = GLOBAL.get() else {
        STOPPED.store(true, Ordering::Release);
        return true;
    };
    if EXITING_ON_THIS_THREAD.with(|f| f.get()) {
        return false;
    }
    EXITING_ON_THIS_THREAD.with(|f| f.set(true));
    let flush = !on_loop_thread();
    {
        let mut g = stop_state().lock().unwrap_or_else(|e| e.into_inner());
        g.exit_started = true;
        if flush {
            g.extend_flush(grace_period_ms);
        }
    }
    STOPPED.store(true, Ordering::Release);
    {
        if let Some(g) = Guard::try_until(ev, flush_until() + Duration::from_secs(1)) {
            let lp = g.lp();
            for h in lp.walk() {
                // SAFETY: `g` holds the loop lock.
                unsafe {
                    if (*h).kind == Kind::Signal && !(*h).is_closing() {
                        super::signal::stop_for_exit(lp, h);
                    }
                }
            }
            let mut cancelled = FinalizeBatch::new(true);
            // SAFETY: `g` holds the loop lock.
            unsafe { super::dns::cancel_queued(lp, &mut cancelled.promises) };
            keep_until_exit(cancelled);
        }
    }
    if flush {
        wait_for_writes(ev);
    }
    // Try to lock the loop permanently for clean `exit()`, or fail for `_exit()`.
    if try_lock_until(ev, flush_until() + Duration::from_secs(1)) {
        EXIT_LOCK_HELD.store(true, Ordering::Release);
        true
    } else {
        false
    }
}

/// Whether `lean_finalize_for_exit_with_code` must bypass `exit()` and call `_exit(code)`.
pub(crate) fn needs_exit_without_finalization() -> bool {
    let Some(ev) = GLOBAL.get() else {
        return false;
    };
    if GAVE_UP.load(Ordering::Acquire) {
        return true;
    }
    if EXIT_LOCK_HELD.load(Ordering::Acquire) {
        return false;
    }
    if try_lock_until(ev, Instant::now() + Duration::from_secs(1)) {
        EXIT_LOCK_HELD.store(true, Ordering::Release);
        false
    } else {
        true
    }
}

#[abi]
pub extern "C-unwind" fn lean_uv_free_closed() {
    let Some(ev) = GLOBAL.get() else {
        return;
    };
    let until = Instant::now() + Duration::from_millis(500);
    while Instant::now() < until {
        let Some(g) = Guard::try_until(ev, until) else {
            return;
        };
        // SAFETY: `g` holds the loop lock.
        let more = unsafe { g.lp().run_closing_now() };
        if !more {
            return;
        }
        drop(g);
        std::thread::sleep(Duration::from_millis(1));
    }
}

#[abi]
pub extern "C-unwind" fn lean_uv_restart() {
    crate::task::set_finishing(false);
    let _ = settle_cancelled(take_kept(), None);
    crate::process::set_all_cancelled(false);
    if let Some(ev) = GLOBAL.get() {
        ev.stop_thread.store(false, Ordering::Release);
        let need_spawn = ev
            .loop_thread
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .is_none();
        if need_spawn {
            spawn_loop_thread(ev);
        }
    }
    let g = stop_state().lock().unwrap_or_else(|e| e.into_inner());
    if !g.exit_started {
        STOPPED.store(false, Ordering::Release);
        GAVE_UP.store(false, Ordering::Release);
    }
}
