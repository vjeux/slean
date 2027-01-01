//! Runtime initialization, `main` support and platform information. Ported from
//! `src/runtime/init_module.cpp`, `platform.cpp`, `thread.cpp`, `interrupt.cpp`, `memory.cpp`,
//! `libuv.cpp`, `openssl.cpp` and `debug.cpp` (Lean 4, Apache 2.0).

use crate::abi;
use crate::frame::{Borrowed, Owned};
use crate::lean::*;
use core::ffi::c_char;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

static INITIALIZED: AtomicBool = AtomicBool::new(false);

/// Idempotent: called both by the generated `main` and by generated module initializers.
#[abi]
pub unsafe extern "C-unwind" fn lean_initialize_runtime_module() {
    if INITIALIZED.swap(true, Ordering::SeqCst) {
        return;
    }
    // thread.cpp `initialize_thread` (#16365): `LEAN_STACK_SIZE_KB` applies to the threads the
    // runtime starts while it initializes too (the event loop thread), not only from `main` on.
    set_thread_stack_size_from_env();
    #[cfg(feature = "lean-lib")]
    crate::startup::set_up_a_program();
    // SAFETY: once, at runtime initialization, before any Lean code runs.
    unsafe { crate::io::initialize_io() };
    crate::stack_overflow::initialize_stack_overflow();
    errors_ask_nobody();
    crate::session::desks_know_the_runtime();
    // spec 010 FR35: `SLEAN_LOG=rc-census`
    crate::rc_census::init();
    crate::heap_sites::init();
    // Lean's CaDiCaL bindings (slean-cadical's port) register their external class with their
    // first solver: no initializer runs here (spec 028 DEC-3).
}

/// Prepares a thread the task manager did not create to run Lean code (Lean caches the thread's
/// mimalloc heap there; slean-rt sets a thread's heap up on its first allocation).
#[abi]
pub extern "C-unwind" fn lean_initialize_thread() {}

/// Ends Lean code on a thread (`lean_finalize_thread` in `src/runtime/thread.cpp`): runs the
/// thread's finalizers. The task manager's threads end this way too; the thread's heap is handed
/// over when the thread exits.
#[abi]
pub extern "C-unwind" fn lean_finalize_thread() {
    run_thread_finalizers();
}

/// A thread finalizer of Lean's runtime (`lean::thread_finalizer`, `void (*)(void *)`) with its
/// argument.
type ThreadFinalizer = (
    extern "C" fn(*mut core::ffi::c_void),
    *mut core::ffi::c_void,
);

thread_local! {
    /// This thread's finalizers, in registration order (`g_finalizers` in thread.cpp).
    static THREAD_FINALIZERS: core::cell::RefCell<Vec<ThreadFinalizer>> =
        const { core::cell::RefCell::new(Vec::new()) };
}

/// `void lean::register_thread_finalizer(thread_finalizer fn, void * p)`, ported from
/// `src/runtime/thread.cpp`: `f(p)` runs when this thread ends its Lean code (the end of a task
/// manager thread, `lean_finalize_thread`). For per-thread state over Lean objects (slean-ir's
/// cached interpreter), which a thread-exit destructor could free after the runtime finalized.
pub fn register_thread_finalizer(
    f: extern "C" fn(*mut core::ffi::c_void),
    p: *mut core::ffi::c_void,
) {
    THREAD_FINALIZERS.with(|v| v.borrow_mut().push((f, p)));
}

/// `lean::run_thread_finalizers()`: runs this thread's finalizers, the newest first, and forgets
/// them.
pub fn run_thread_finalizers() {
    // One at a time, out of the list: a finalizer may register another.
    while let Some((f, p)) = THREAD_FINALIZERS.with(|v| v.borrow_mut().pop()) {
        f(p);
    }
}

/// [`register_thread_finalizer`] under the C++ name of Lean's runtime, which code written against
/// it looks up with `dlsym` (slean-ir).
#[cfg(feature = "abi")]
#[unsafe(export_name = "_ZN4lean25register_thread_finalizerEPFvPvES0_")]
pub extern "C" fn cxx_register_thread_finalizer(
    f: extern "C" fn(*mut core::ffi::c_void),
    p: *mut core::ffi::c_void,
) {
    register_thread_finalizer(f, p);
}

/// [`run_thread_finalizers`] under the C++ name of Lean's runtime.
#[cfg(feature = "abi")]
#[unsafe(export_name = "_ZN4lean21run_thread_finalizersEv")]
pub extern "C" fn cxx_run_thread_finalizers() {
    run_thread_finalizers();
}

#[abi]
pub unsafe extern "C-unwind" fn lean_setup_args(
    argc: i32,
    argv: *mut *mut c_char,
) -> *mut *mut c_char {
    prepare_console();
    // SAFETY: the process's `main` arguments, as the caller's contract states.
    unsafe { crate::uv::sys::setup_args(argc, argv) }
}

/// spec 035 FR11: what `lean` and each program of stock Lean's do before anything else on Windows (`lean_main`,
/// `EmitC.emitMainFn`): the console takes what's written for UTF-8 (lean4#4291), and a drive that isn't ready is an error of
/// whoever asks for a file on it, not a window that waits for an answer.
pub fn prepare_console() {
    #[cfg(windows)]
    {
        use windows_sys::Win32::Globalization::CP_UTF8;
        use windows_sys::Win32::System::Console::SetConsoleOutputCP;
        use windows_sys::Win32::System::Diagnostics::Debug::{
            SEM_FAILCRITICALERRORS, SetErrorMode,
        };
        // SAFETY: two settings of the process, each a number. (The second fails where there is no console.)
        unsafe {
            SetErrorMode(SEM_FAILCRITICALERRORS);
            SetConsoleOutputCP(CP_UTF8);
        }
    }
}

/// spec 035 FR11: what libuv sets of a process on Windows with its first loop (`uv__init`), which the runtime of each program of stock Lean's has made by now: a crash is the process's end, which no window asks
/// about. (Else Windows' reporter reads the process: one that had used up 1 GiB of stack wasn't over after 13 minutes.) So it is for the programs that this one starts, which begin with what it has.
fn errors_ask_nobody() {
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::Diagnostics::Debug as debug;
        let all = debug::SEM_FAILCRITICALERRORS
            | debug::SEM_NOGPFAULTERRORBOX
            | debug::SEM_NOOPENFILEERRORBOX;
        // SAFETY: a setting of the process, a number.
        unsafe { debug::SetErrorMode(all) };
    }
}

/// Default stack size of threads running Lean code (`LEAN_DEFAULT_THREAD_STACK_SIZE`, 64-bit).
static THREAD_STACK_SIZE: AtomicUsize = AtomicUsize::new(1024 * 1024 * 1024);

/// How large the stacks are that this process gives its threads for Lean code.
fn stack_size() -> usize {
    THREAD_STACK_SIZE.load(Ordering::Relaxed)
}

/// How large a stack Lean's threads have for what the calling thread runs: what the run's code asked for, on a thread that was started with
/// that ([`spawn_for_a_task_of`]); else what its `lean` was told ([`crate::session::stack`]), else all that this process gives them.
pub fn thread_stack_size() -> usize {
    match is_the_runs() {
        true => LEAN_STACK.get(),
        false => crate::session::stack().unwrap_or_else(stack_size),
    }
}

thread_local! {
    /// The size of the stack that [`spawn_lean_thread`] started this thread with, 0 for a thread that something
    /// else started.
    static LEAN_STACK: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
    /// Whose code asked for just this stack ([`spawn_for_a_task_of`]): a run's id, 0 for the process's own, none where nobody did.
    static ASKED_BY: core::cell::Cell<Option<u64>> = const { core::cell::Cell::new(None) };
}

/// spec 044 FR57: whether the calling thread was started for the run that it works for now, with the stack that this run's code asked for.
pub(crate) fn is_the_runs() -> bool {
    ASKED_BY.get() == Some(crate::session::bound_session_id())
}

/// Whether the current thread runs on Lean's stack ([`spawn_lean_thread`]'s): a shell it runs needs
/// no thread of its own (`startup::shell_run`).
pub(crate) fn on_lean_stack() -> bool {
    LEAN_STACK.get() != 0
}

/// spec 010 FR116: how large a stack a run finds that one of slean's own threads does as a piece of work.
pub(crate) fn a_runs_stack() -> usize {
    stack_size()
}

/// spec 010 FR116, FR118: `f`, a whole run or one try of several, on one of slean's own threads, which keeps as much stack for it as Lean's threads have. It begins as a task does: what the
/// kernel counts on this thread starts at 0. (A check that ran into its limit leaves the count there, and each later one with that limit would be refused.)
pub(crate) fn on_a_runs_stack<R>(f: impl FnOnce() -> R) -> R {
    let before = LEAN_STACK.replace(stack_size());
    reset_heartbeat();
    let r = f();
    LEAN_STACK.set(before);
    r
}

/// spec 010 FR21: whether the calling thread is one of Lean's with less stack than Lean's threads get, as there was no
/// room for more when it started, and another would get twice as much now.
pub(crate) fn would_get_more_stack() -> bool {
    let (size, full) = (LEAN_STACK.get(), stack_size());
    if size == 0 || size >= full {
        return false;
    }
    let now = slean_base::stack::share_of(full, PARTS);
    now / 2 >= size && slean_base::stack::has_room_for(now)
}

/// The smallest stack [`spawn_lean_thread`] falls back to.
const MIN_FALLBACK_STACK_SIZE: usize = 8 * 1024 * 1024;

/// spec 010 FR21: which part of the address space that's left the stack of a thread takes at most, where that is limited;
/// and that of the thread that a program's `main` runs on.
const PARTS: usize = 8;
const PARTS_FOR_MAIN: usize = 2;

/// spec 010 FR21: how long a thread that the system refuses is waited for, between one try and the next.
const WAITS_MS: [u64; 7] = [1, 3, 10, 30, 100, 300, 1000];

/// spec 010 FR21: `start` a thread with the stack that its code expects, or its `share` of what there is, or as much of it as
/// there is room for. The system gives one error for a stack that it has no room for and for a thread that it can't
/// start now (a container's limit, a machine short of memory). Where there is `room`, only a moment is missing: a
/// thread that got a smaller stack for that would keep it for as long as it runs. (Unless one of slean's threads that sleeps has that much, `of_one`.)
fn with_stack<T>(
    share: impl Fn() -> usize,
    mut start: impl FnMut(usize) -> std::io::Result<T>,
    room: impl Fn(usize) -> bool,
    waits_for: impl Fn(std::time::Duration) -> bool,
    of_one: impl Fn() -> Option<usize>,
) -> std::io::Result<T> {
    let mut waits = WAITS_MS.into_iter();
    let mut size = share();
    loop {
        match start(size) {
            Err(_) if size > MIN_FALLBACK_STACK_SIZE && !room(size) => {
                size = (size / 2).max(MIN_FALLBACK_STACK_SIZE);
            }
            // (it's threads that there's no room for. One of slean's own that sleeps would do it, with the stack that it has: spec 010 FR116)
            Err(_)
                if let Some(less) =
                    of_one().filter(|n| (MIN_FALLBACK_STACK_SIZE..size).contains(n)) =>
            {
                size = less;
            }
            Err(e) => match waits.next().map(std::time::Duration::from_millis) {
                Some(d) if waits_for(d) => size = share(),
                _ => return Err(e),
            },
            started => return started,
        }
    }
}

/// spec 010 FR21: spawns a thread that runs Lean code, with [`stack_size`] (stock's 1 GiB
/// unless `LEAN_STACK_SIZE_KB` says otherwise). When the system refuses a stack that large, as it
/// does under an address-space limit (`RLIMIT_AS`, where every reservation counts in full, used or
/// not), the thread gets half of it, halving down to 8 MiB, instead of the spawn failing: stock
/// panics with "failed to create thread" there, and a farm of REPLs under `ulimit -v` died on its
/// first parallel elaboration. A thread that gets less stack overflows sooner (Lean's stack
/// overflow report), as with a smaller `LEAN_STACK_SIZE_KB`.
pub fn spawn_lean_thread<T, F>(
    name: Option<&str>,
    f: F,
) -> std::io::Result<slean_base::thread::JoinHandle<T>>
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    // spec 044 FR4: the thread runs in the session of the thread that spawns it
    spawn_lean_thread_in(name, crate::session::current(), f)
}

/// [`spawn_lean_thread`] running with no session bound (the event loop's, which binds each callback's own).
pub fn spawn_lean_thread_unbound<T, F>(
    name: Option<&str>,
    f: F,
) -> std::io::Result<slean_base::thread::JoinHandle<T>>
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    spawn_lean_thread_in(name, None, f)
}

/// [`spawn_lean_thread`] running in `session`, or in none (the task manager's workers, which run
/// each task in the task's own session, spec 044 FR4).
pub(crate) fn spawn_lean_thread_in<T, F>(
    name: Option<&str>,
    session: Option<std::sync::Arc<crate::session::Session>>,
    f: F,
) -> std::io::Result<slean_base::thread::JoinHandle<T>>
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    spawn_or_wait(name, session, f, true)
}

/// [`spawn_lean_thread`] for the thread that a program's `main` runs on.
pub(crate) fn spawn_main_thread<T, F>(f: F) -> std::io::Result<slean_base::thread::JoinHandle<T>>
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    spawn(
        PARTS_FOR_MAIN,
        stack_size(),
        None,
        crate::session::current(),
        f,
        true,
    )
}

/// [`spawn_or_wait`] for a thread that runs a task of `run`'s and no other: with the stack that this run's code asked for, or the process's own
/// without a run (`setThreadStackSize`, spec 044 FR57), if it did. (The task binds its session itself.)
pub(crate) fn spawn_for_a_task_of<F>(
    run: Option<&crate::session::Session>,
    name: &str,
    f: F,
) -> std::io::Result<()>
where
    F: FnOnce() + Send + 'static,
{
    let (id, asked) = match run {
        Some(run) => (run.id(), run.asked_stack()),
        None => (0, ASKED_STACK.load(Ordering::Relaxed)),
    };
    let by = (asked != 0).then_some(id);
    let size = if asked == 0 { stack_size() } else { asked };
    let f = move || {
        ASKED_BY.set(by);
        f();
    };
    spawn(PARTS, size, Some(name), None, f, false).map(drop)
}

/// [`spawn_lean_thread_in`], which waits for a thread that the system refuses now only if `waits`.
pub(crate) fn spawn_or_wait<T, F>(
    name: Option<&str>,
    session: Option<std::sync::Arc<crate::session::Session>>,
    f: F,
    waits: bool,
) -> std::io::Result<slean_base::thread::JoinHandle<T>>
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    spawn(PARTS, stack_size(), name, session, f, waits)
}

/// A thread with a stack of `full` bytes, or that one of `parts` of what's left of the address space.
fn spawn<T, F>(
    parts: usize,
    full: usize,
    name: Option<&str>,
    session: Option<std::sync::Arc<crate::session::Session>>,
    f: F,
    waits: bool,
) -> std::io::Result<slean_base::thread::JoinHandle<T>>
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    // a refused spawn drops the closure it was given: the function waits here for the one that
    // succeeds
    let slot = std::sync::Arc::new(slean_base::sync::Mutex::new(Some(f)));
    let start = |size| {
        let s = slot.clone();
        let session = session.clone();
        let mut builder = slean_base::thread::Builder::new().stack_size(size);
        if let Some(name) = name {
            builder = builder.name(name.to_owned());
        }
        builder.spawn(move || {
            // (to the thread's very end: what runs last on it may run over its stack, too)
            let _signals = slean_base::stack::started_with(size);
            #[cfg(unix)]
            crate::stack_overflow::note_stack();
            LEAN_STACK.set(size);
            let _bound = session.map(crate::session::bind);
            // a refused spawn never runs its closure, so the one that runs finds the function
            let f = s.lock().unwrap_or_else(|e| e.into_inner()).take();
            let r = f.expect("the function of the thread")();
            // The thread's end (`thread_main` in thread.cpp): its finalizers release what it kept
            // for itself over Lean objects (its identity memos, slean-ir's cached interpreter),
            // which a session's threads otherwise left behind (spec 044 OQ2).
            run_thread_finalizers();
            r
        })
    };
    let share = || slean_base::stack::share_of(full, parts).max(full.min(MIN_FALLBACK_STACK_SIZE));
    let room = slean_base::stack::has_room_for;
    with_stack(
        share,
        start,
        room,
        |d| {
            if waits {
                std::thread::sleep(d);
            }
            waits
        },
        slean_base::desks::stack_of_one,
    )
}

fn set_thread_stack_size(sz: usize) {
    let size = sz.wrapping_add(slean_base::stack::MARGIN);
    THREAD_STACK_SIZE.store(size, Ordering::Relaxed);
    slean_base::stack::leans_is(size);
}

/// What Lean code asked for in a process that runs no session ([`lean_internal_set_thread_stack_size`]), 0 where it didn't.
static ASKED_STACK: AtomicUsize = AtomicUsize::new(0);

/// `setThreadStackSize (sz : USize) : BaseIO Unit`, as Lean code calls it: how large a stack those threads get that start from now on (spec 044
/// FR57). These are the threads of dedicated tasks, a run's own or, without one, the process's. A worker is there for all that comes, and never
/// has less for the call, as stock Lean's that have started before. (One that starts after it has the new size there, so what a file finds behind
/// the call goes by which tasks ran before it.) Without a run, a worker that starts later has more where more was asked for; the workers that
/// runs share keep what they have.
#[abi(frame)]
pub fn lean_internal_set_thread_stack_size(sz: usize) {
    crate::observe::outside();
    let size = sz.wrapping_add(slean_base::stack::MARGIN);
    match crate::session::current() {
        None => {
            ASKED_STACK.store(size, Ordering::Relaxed);
            // (a worker that starts later has that much, too, and none has less for it)
            let before = THREAD_STACK_SIZE.fetch_max(size, Ordering::Relaxed);
            slean_base::stack::leans_is(before.max(size));
        }
        Some(run) => run.ask_for_stack(size),
    }
}

/// `lean` was told `--tstack`: how large this process's stacks are, or how much of one a run may use that shares them with others (spec 044
/// FR57). One that is told more than they have needs a process of its own.
pub fn told_stack_size(sz: usize) {
    crate::observe::outside();
    match crate::session::current().filter(|s| s.shares()) {
        None => set_thread_stack_size(sz),
        Some(s) if sz <= stack_size() => s.set_stack(sz + slean_base::stack::MARGIN),
        // (what the run does from here on counts for nothing, and its shell goes no further: `startup::shell`)
        Some(_) => _ = crate::runs::own_process("larger stacks", "asks for larger stacks"),
    }
}

pub(crate) fn set_thread_stack_size_from_env() {
    if let Some(v) = slean_base::env::LEAN_STACK_SIZE_KB.get() {
        let sz = (slean_base::c_number::strtoull(&v) as usize / 4 * 4).wrapping_mul(1024);
        if sz > 0 {
            set_thread_stack_size(sz);
        }
    }
}
struct SendPtr<T>(T);
// SAFETY: carries the main function, its argv and its result between `lean_run_main` and the one
// thread that runs `main_fn`, which `lean_run_main` joins.
unsafe impl<T> Send for SendPtr<T> {}

/// Whether `main` runs on a thread with Lean's stack size, and not on the process's first.
pub(crate) fn main_uses_a_thread() -> bool {
    slean_base::env::LEAN_MAIN_USE_THREAD.text().as_deref() != Some("0")
}

/// Runs the program's main function on a thread with Lean's stack size (unless
/// `LEAN_MAIN_USE_THREAD=0`).
#[abi]
pub unsafe extern "C-unwind" fn lean_run_main(
    main_fn: unsafe extern "C-unwind" fn(i32, *mut *mut c_char) -> lean_obj_res,
    argc: i32,
    argv: *mut *mut c_char,
) -> lean_obj_res {
    set_thread_stack_size_from_env();
    if !main_uses_a_thread() {
        // SAFETY: the compiled program's `main` with the process's arguments.
        return unsafe { main_fn(argc, argv) };
    }
    let args = SendPtr((main_fn, argv));
    let h = spawn_main_thread(move || {
        let a = args;
        // SAFETY: as above, on the main thread's stand-in.
        SendPtr(unsafe { (a.0.0)(argc, a.0.1) })
    })
    .unwrap_or_else(|e| crate::stop::no_thread(&e));
    match h.join() {
        Ok(r) => r.0,
        Err(e) => std::panic::resume_unwind(e),
    }
}

// ---------------------------------------------------------------------------------------------
// Platform and build information

#[abi(frame)]
pub fn lean_system_platform_nbits(_unit: Owned) -> Owned {
    Owned::boxed(usize::BITS as usize)
}
#[abi(frame)]
pub fn lean_system_platform_windows(_unit: Owned) -> bool {
    cfg!(windows)
}
#[abi(frame)]
pub fn lean_system_platform_osx(_unit: Owned) -> bool {
    cfg!(target_os = "macos")
}
#[abi(frame)]
pub fn lean_system_platform_linux(_unit: Owned) -> bool {
    cfg!(target_os = "linux")
}
#[abi(frame)]
pub fn lean_system_platform_emscripten(_unit: Owned) -> bool {
    false
}

/// The commit of Lean v4.36.0.
pub use slean_base::lean_release::GITHASH as LEAN_GITHASH;

#[abi(frame)]
pub fn lean_get_githash(_unit: Owned) -> Owned {
    Owned::string(LEAN_GITHASH.as_bytes())
}
#[abi(frame)]
pub fn lean_internal_has_llvm_backend(_unit: Owned) -> bool {
    false
}
#[abi(frame)]
pub fn lean_internal_has_address_sanitizer(_unit: Owned) -> bool {
    false
}
#[abi(frame)]
pub fn lean_internal_is_multi_thread(_unit: Owned) -> bool {
    true
}
#[abi(frame)]
pub fn lean_internal_is_debug(_unit: Owned) -> bool {
    false
}
#[abi(frame)]
pub fn lean_internal_get_build_type(_unit: Owned) -> Owned {
    Owned::string(b"Release")
}
#[abi(frame)]
pub fn lean_internal_get_default_max_heartbeat(_unit: Owned) -> Owned {
    Owned::boxed(0)
}
#[abi(frame)]
pub fn lean_internal_get_default_max_memory(_unit: Owned) -> Owned {
    Owned::boxed(0)
}

static MAX_HEARTBEAT: AtomicUsize = AtomicUsize::new(0);
static MAX_MEMORY: AtomicUsize = AtomicUsize::new(0);

#[abi(frame)]
pub fn lean_internal_set_max_heartbeat(max: usize) {
    crate::observe::outside();
    MAX_HEARTBEAT.store(max, Ordering::Relaxed);
}
#[abi(frame)]
pub fn lean_internal_set_max_memory(max: usize) {
    crate::observe::outside();
    // (the memory of a process that runs share is all of theirs)
    if crate::runs::own_process("a limit on its memory", "limits its memory").is_err() {
        return;
    }
    MAX_MEMORY.store(max, Ordering::Relaxed);
    if max != 0 {
        slean_base::mem::set_interpreter_check(check_interpreter_memory);
    }
}

/// `check_memory("interpreter")` (`src/runtime/memory.cpp` of Lean v4.36.0): past the limit it throws
/// `memory_exception`, which is none of class `exception`: only Lean's shell takes it, on its thread.
fn check_interpreter_memory() {
    if check_memory(1) {
        slean_base::panic::uncaught(
            "lean::memory_exception",
            "excessive memory consumption detected at 'interpreter' (potential solution: increase memory consumption threshold)",
        )
    }
}

/// The most bytes the process may hold (`lean -M`, `max_memory`), if there is a limit.
pub fn memory_limit() -> Option<u64> {
    Some(MAX_MEMORY.load(Ordering::Relaxed) as u64).filter(|&max| max != 0)
}

/// `calls` calls of `check_memory` (`src/runtime/memory.cpp` of Lean v4.36.0) on this thread, every
/// 200th of which asks: whether it found the process holding at least the memory it may. The peak
/// resident set is asked first, which is read faster than the current one; a size that cannot be read
/// is none past the limit, as in Lean's.
pub fn check_memory(calls: u32) -> bool {
    thread_local! {
        static CALLS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    }
    let Some(max) = memory_limit() else {
        return false;
    };
    let made = CALLS.get().saturating_add(calls);
    CALLS.set(if made < 200 { made } else { 0 });
    // `ru_maxrss` is in bytes on macOS, in KiB elsewhere.
    let unit = if cfg!(target_os = "macos") { 1 } else { 1024 };
    made >= 200
        && crate::uv::sys::getrusage().is_ok_and(|u| u[2] * unit >= max)
        && slean_base::mem::held().resident >= max
}

#[abi(frame)]
pub fn lean_internal_get_hardware_concurrency(_unit: Owned) -> u32 {
    // (fits: a machine's processors)
    slean_base::concurrency::machine_processors() as u32
}
/// `enableDebug (tag : @& String) : BaseIO Unit` (debug tags only matter in debug builds).
#[abi(frame)]
pub fn lean_internal_enable_debug(_tag: Borrowed<'_>) {}
/// `Lean.libUVVersionFn`: the version of the libuv Lean bundles.
#[abi(frame)]
pub fn lean_libuv_version(_unit: Owned) -> Owned {
    Owned::nat(u64::from(slean_base::lean_release::LIBUV))
}
/// `Lean.openSSLVersionFn`: the version of the OpenSSL Lean bundles.
#[abi(frame)]
pub fn lean_openssl_version(_unit: Owned) -> Owned {
    Owned::nat(u64::from(slean_base::lean_release::OPENSSL))
}
/// `Lean.openSSLLinkedVersionFn` (v4.37): the version of the OpenSSL linked at run time, the
/// bundled one's in Lean's releases (slean links none).
///
/// # Safety
/// None beyond Lean's `IO` ABI.
#[abi]
pub unsafe extern "C-unwind" fn lean_openssl_linked_version(_: lean_obj_arg) -> lean_obj_res {
    lean_unsigned_to_nat(slean_base::lean_release::OPENSSL)
}

// ---------------------------------------------------------------------------------------------
// Interrupt heartbeats (`src/runtime/interrupt.cpp`): a per-thread step counter, separate from the
// allocation heartbeats, that native code checks against `maxHeartbeat`; reset for each task.

thread_local! {
    static INTERRUPT_HEARTBEAT: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

pub fn reset_heartbeat() {
    INTERRUPT_HEARTBEAT.with(|h| h.set(0));
    if let Some(f) = KERNEL_RESET.get() {
        f();
    }
}

/// slean-kernel-lean's deterministic-timeout counter is reset wherever the task manager resets
/// the heartbeat (lean-patches/0060's contract with Lean's runtime): the function it registers
/// at start-up ([`set_kernel_reset_hook`]), none outside slean's binary.
static KERNEL_RESET: slean_base::sync::OnceLock<fn()> = slean_base::sync::OnceLock::new();

/// Registers the function [`reset_heartbeat`] also runs: slean-kernel-lean's reset of its
/// deterministic-timeout counter (the first registration stays).
pub fn set_kernel_reset_hook(f: fn()) {
    let _ = KERNEL_RESET.set(f);
}

pub fn inc_heartbeat() {
    INTERRUPT_HEARTBEAT.with(|h| h.set(h.get() + 1));
}

pub fn get_max_heartbeat() -> usize {
    MAX_HEARTBEAT.load(Ordering::Relaxed)
}

// lean.h's version and platform constants (`static inline` there, so compiled Lean inlines them):
// exported under their names too, so Rust ports can import them like any extern (`Lean.version.*`,
// `System.Platform.target`, `Lean.Internal.isStage0`, `Lean.manualRoot`).

#[abi(frame)]
pub fn lean_version_get_major(_unit: Owned) -> Owned {
    Owned::boxed(LEAN_VERSION_MAJOR)
}
#[abi(frame)]
pub fn lean_version_get_minor(_unit: Owned) -> Owned {
    Owned::boxed(LEAN_VERSION_MINOR)
}
#[abi(frame)]
pub fn lean_version_get_patch(_unit: Owned) -> Owned {
    Owned::boxed(LEAN_VERSION_PATCH)
}
#[abi(frame)]
pub fn lean_version_get_is_release(_unit: Owned) -> bool {
    LEAN_VERSION_IS_RELEASE != 0
}
#[abi(frame)]
pub fn lean_version_get_special_desc(_unit: Owned) -> Owned {
    Owned::string(LEAN_SPECIAL_VERSION_DESC.as_bytes())
}
#[abi(frame)]
pub fn lean_system_platform_target(_unit: Owned) -> Owned {
    Owned::string(LEAN_PLATFORM_TARGET.as_bytes())
}
#[abi(frame)]
pub fn lean_internal_is_stage0(_unit: Owned) -> bool {
    false
}
#[abi(frame)]
pub fn lean_manual_get_root(_unit: Owned) -> Owned {
    Owned::string(LEAN_MANUAL_ROOT.as_bytes())
}

/// How many file descriptors [`reserve_fd_table`] sizes a process's table for.
pub const RESERVED_FDS: libc::c_int = 1024;

/// spec 010 FR49: sizes the calling process's file-descriptor table for `most`
/// descriptors; called while the process has one thread (first in slean's driver, and in the
/// child of each runtime fork, whose table is only as large as its open descriptors need). Linux
/// grows a table that threads share only after an RCU grace period (`expand_fdtable`'s
/// `synchronize_rcu`), which a loaded machine stretches to seconds: an import opens its 65th
/// descriptor after the runtime's threads started,
/// and a five-line file took 4 to 22 s instead of 0.3 s at a load of 400 on 192 CPUs. With one
/// thread the growth is an allocation. Past the soft limit of open files, it does nothing.
#[cfg(target_os = "linux")]
pub fn reserve_fd_table(most: libc::c_int) {
    for fd in [2, 1, 0] {
        // SAFETY: `fcntl(F_DUPFD_CLOEXEC)` duplicates `fd`, if open, into the lowest free
        // descriptor at or above `most - 1`, growing the table to hold it; the duplicate,
        // which nothing else knows, is closed at once.
        let done = unsafe {
            let dup = libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, most - 1);
            dup >= 0 && libc::close(dup) == 0
        };
        if done {
            break;
        }
    }
}

/// spec 010 FR49: elsewhere a table grows without waiting for other threads.
#[cfg(not(target_os = "linux"))]
pub fn reserve_fd_table(_most: libc::c_int) {}

#[cfg(test)]
mod stack_tests {
    /// spec 010 FR71: C's own functions give the same for each text.
    #[test]
    fn numbers_of_the_environment_are_read_as_c_reads_them() {
        for text in [
            "0",
            "8192",
            " 12kb",
            "+7",
            "-7",
            "- 7",
            "",
            "x1",
            "\u{c}5",
            "18446744073709551615",
            "18446744073709551616",
            "-18446744073709551615",
            "-18446744073709551616",
            "9223372036854775808",
            "-9223372036854775809",
            "2147483648",
            "-2147483649",
        ] {
            let c = std::ffi::CString::new(text).unwrap();
            // SAFETY: a C string, read only.
            let (int, long) = unsafe {
                (
                    libc::atoi(c.as_ptr()),
                    libc::strtoull(c.as_ptr(), core::ptr::null_mut(), 10),
                )
            };
            assert_eq!(
                slean_base::c_number::strtoull(text.as_ref()),
                long,
                "{text:?}"
            );
            #[cfg(target_os = "linux")]
            assert_eq!(slean_base::c_number::atoi(text.as_ref()), int, "{text:?}");
            let _ = int;
        }
    }

    /// spec 010 FR21: the stacks asked for, and how long was waited in between: half of it each time where there is no
    /// room, all of it again where there is, and once it was waited for; and that it ends.
    #[test]
    fn a_thread_waits_for_its_stack_and_takes_less_only_where_there_is_no_room() {
        use std::cell::RefCell;
        const GIB: usize = 1 << 30;
        /// The sizes asked for, in MiB, with the waits between them, in ms and negative; the last size is the
        /// thread's, or none. `of_one`: the stack of one that sleeps, which takes the place of a refused thread that asks for no more.
        fn asked_beside(no_room_from: usize, refused: usize, of_one: usize) -> (Vec<i64>, bool) {
            let seen = RefCell::new(Vec::new());
            let tries = std::cell::Cell::new(0);
            let start = |size: usize| {
                seen.borrow_mut().push((size >> 20) as i64);
                tries.set(tries.get() + 1);
                match size > of_one && (size >= no_room_from || tries.get() <= refused) {
                    true => Err(std::io::ErrorKind::WouldBlock.into()),
                    false => Ok(()),
                }
            };
            let wait = |d: std::time::Duration| {
                seen.borrow_mut().push(-(d.as_millis() as i64));
                true
            };
            let room = |size| size < no_room_from;
            let of_one = || (of_one > 0).then_some(of_one);
            let got = super::with_stack(|| GIB, start, room, wait, of_one).is_ok();
            (seen.into_inner(), got)
        }
        let asked = |no_room_from, refused| asked_beside(no_room_from, refused, 0);
        let nowhere = usize::MAX;
        assert_eq!(asked(nowhere, 0), (vec![1024], true));
        assert_eq!(asked(nowhere, 2), (vec![1024, -1, 1024, -3, 1024], true));
        assert_eq!(asked(GIB / 2, 0), (vec![1024, 512, 256], true));
        assert_eq!(
            asked(GIB / 2, 3),
            (vec![1024, 512, 256, -1, 1024, 512, 256], true)
        );
        let (all, got) = asked(0, 0);
        assert!(!got && all.iter().filter(|&&n| n == 8).count() == super::WAITS_MS.len() + 1);
        let (all, got) = asked(nowhere, 100);
        assert_eq!((all.len(), got), (2 * super::WAITS_MS.len() + 1, false));
        // (one that sleeps has 64 MiB: he does it where there are no more threads, and also where there's no room for more stack; and none that has less than any gets)
        let at = |no_room_from| asked_beside(no_room_from, 100, 64 << 20);
        assert_eq!(at(nowhere), (vec![1024, 64], true));
        assert_eq!(at(GIB / 4), (vec![1024, 512, 256, 128, 64], true));
        assert_eq!(asked_beside(nowhere, 1, 1 << 20).0, [1024, -1, 1024]);
    }

    /// spec 044 FR28: a thread `spawn_lean_thread` starts is on Lean's stack, so a shell it runs
    /// needs no thread of its own (`startup::shell_run`); the test's thread and a standard one are
    /// not.
    #[test]
    fn only_lean_threads_are_on_lean_stack() {
        assert!(!super::on_lean_stack());
        assert!(
            !slean_base::thread::spawn(super::on_lean_stack)
                .join()
                .expect("the thread finishes")
        );
        let lean = super::spawn_lean_thread(None, super::on_lean_stack).expect("a Lean thread");
        assert!(lean.join().expect("the thread finishes"));
    }
}

/// spec 002 FR29: the initializer of a module pure Rust needs no initializer of (an Init or Std
/// module whose initializer only computes constants nothing native reads): a pure-Rust
/// (`xtask slean`) link PROVIDEs each such `initialize_<M>` and
/// `runtime_initialize_<M>` as this no-op (ports/slean-init/gen/noop-initializers.txt), and so do
/// the test binaries of the crates below the binary (build_support/test_link.rs).
#[unsafe(no_mangle)]
pub extern "C" fn slean_noop_module_initializer(_builtin: u8) -> crate::lean::lean_obj_res {
    crate::frame::Owned::io_unit().into_raw()
}

/// spec 004 FR54: what a test binary of a crate below the `slean` binary calls in place of a
/// function only the binary defines (its definer is a crate above the one tested, or the binary's
/// own features: build_support/test_link.rs's `BINARY_ONLY`): it aborts, saying so.
#[unsafe(no_mangle)]
pub extern "C" fn slean_link_trap() -> ! {
    slean_base::eprintln!(
        "slean: a test called a function only the slean binary defines (build_support/test_link.rs)"
    );
    slean_os::abort()
}
