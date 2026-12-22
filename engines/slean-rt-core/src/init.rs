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
    // SAFETY: once, at runtime initialization, before any Lean code runs.
    unsafe { crate::io::initialize_io() };
    crate::stack_overflow::initialize_stack_overflow();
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
    // SAFETY: the process's `main` arguments, as the caller's contract states.
    unsafe { crate::uv::sys::setup_args(argc, argv) }
}

/// Default stack size of threads running Lean code (`LEAN_DEFAULT_THREAD_STACK_SIZE`, 64-bit).
static THREAD_STACK_SIZE: AtomicUsize = AtomicUsize::new(1024 * 1024 * 1024);
/// Extra space reserved on top of a requested stack size (`LEAN_STACK_BUFFER_SPACE`).
const STACK_BUFFER_SPACE: usize = 128 * 1024;

pub fn thread_stack_size() -> usize {
    THREAD_STACK_SIZE.load(Ordering::Relaxed)
}

/// The lowest address of the calling thread's stack, `None` when the system does not say
/// ([`stack_low_of_the_system`]). The kernel's stack check (slean-kernel-lean) stops a recursion
/// this far above it.
///
/// spec 010 FR65: the system is asked once a thread. A thread's stack stays where it is until the
/// thread ends, and the answer is the thread's own: work that moves to another thread asks there.
pub fn current_thread_stack_low() -> Option<usize> {
    thread_local! {
        static LOW: core::cell::Cell<Option<Option<usize>>> = const { core::cell::Cell::new(None) };
    }
    LOW.with(|low| match low.get() {
        Some(answer) => answer,
        None => {
            let answer = stack_low_of_the_system();
            low.set(Some(answer));
            answer
        }
    })
}

/// The lowest address of the calling thread's stack as the system gives it: glibc's thread
/// attributes on Linux (which ask the kernel for the thread's processors too, a system call),
/// Darwin's pthreads on macOS (spec 035 FR7, as Lean's stackinfo.cpp),
/// `GetCurrentThreadStackLimits` on Windows (spec 035 FR11).
fn stack_low_of_the_system() -> Option<usize> {
    #[cfg_attr(any(target_vendor = "apple", windows), allow(unused_assignments))]
    let mut low = None;
    // SAFETY: queries of the calling thread's own attributes, into locals.
    unsafe {
        #[cfg(all(unix, not(target_vendor = "apple")))]
        {
            let mut attr: libc::pthread_attr_t = std::mem::zeroed();
            if libc::pthread_getattr_np(libc::pthread_self(), &mut attr) == 0 {
                let mut addr: *mut libc::c_void = std::ptr::null_mut();
                let mut size: libc::size_t = 0;
                if libc::pthread_attr_getstack(&attr, &mut addr, &mut size) == 0 {
                    low = Some(addr as usize);
                }
                libc::pthread_attr_destroy(&mut attr);
            }
        }
        #[cfg(target_vendor = "apple")]
        {
            let top = libc::pthread_get_stackaddr_np(libc::pthread_self()) as usize;
            let size = libc::pthread_get_stacksize_np(libc::pthread_self());
            low = Some(top.saturating_sub(size));
        }
        #[cfg(windows)]
        {
            let (mut lo, mut hi) = (0usize, 0usize);
            windows_sys::Win32::System::Threading::GetCurrentThreadStackLimits(&mut lo, &mut hi);
            low = (lo != 0).then_some(lo);
        }
    }
    low
}

thread_local! {
    /// Whether this thread was started by [`spawn_lean_thread`], on Lean's stack.
    static LEAN_STACK: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// Whether the current thread runs on Lean's stack ([`spawn_lean_thread`]'s): a shell it runs needs
/// no thread of its own (`startup::shell_run`).
#[cfg(any(feature = "lean-lib", test))]
pub(crate) fn on_lean_stack() -> bool {
    LEAN_STACK.with(|c| c.get())
}

/// The smallest stack [`spawn_lean_thread`] falls back to.
const MIN_FALLBACK_STACK_SIZE: usize = 8 * 1024 * 1024;

/// spec 010 FR21: spawns a thread that runs Lean code, with [`thread_stack_size`] (stock's 1 GiB
/// unless `LEAN_STACK_SIZE_KB` says otherwise). When the system refuses a stack that large, as it
/// does under an address-space limit (`RLIMIT_AS`, where every reservation counts in full, used or
/// not), the thread gets half of it, halving down to 8 MiB, instead of the spawn failing: stock
/// panics with "failed to create thread" there, and a farm of REPLs under `ulimit -v` died on its
/// first parallel elaboration. A thread that gets less stack overflows sooner (Lean's stack
/// overflow report), as with a smaller `LEAN_STACK_SIZE_KB`.
pub fn spawn_lean_thread<T, F>(
    name: Option<&str>,
    f: F,
) -> std::io::Result<std::thread::JoinHandle<T>>
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    // spec 044 FR4: the thread runs in the session of the thread that spawns it
    spawn_lean_thread_in(name, crate::session::current(), f)
}

/// [`spawn_lean_thread`] running with no session bound (for long-lived runner pools such as
/// `slean-lake`'s `lake-lean-*` workers, which explicitly bind each job's session).
pub fn spawn_lean_thread_unbound<T, F>(
    name: Option<&str>,
    f: F,
) -> std::io::Result<std::thread::JoinHandle<T>>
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
) -> std::io::Result<std::thread::JoinHandle<T>>
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    // a refused spawn drops the closure it was given: the function waits here for the one that
    // succeeds
    let slot = std::sync::Arc::new(slean_base::sync::Mutex::new(Some(f)));
    let mut size = thread_stack_size();
    loop {
        let s = slot.clone();
        let session = session.clone();
        let mut builder = std::thread::Builder::new().stack_size(size);
        if let Some(name) = name {
            builder = builder.name(name.to_owned());
        }
        let spawned = builder.spawn(move || {
            #[cfg(unix)]
            crate::stack_overflow::note_stack();
            LEAN_STACK.with(|c| c.set(true));
            let _bound = session.map(crate::session::bind);
            // a refused spawn never runs its closure, so the one that runs finds the function
            let f = s.lock().unwrap_or_else(|e| e.into_inner()).take();
            let r = f.expect("the function of the thread")();
            // The thread's end (`thread_main` in thread.cpp): its finalizers release what it kept
            // for itself over Lean objects (its identity memos, slean-ir's cached interpreter),
            // which a session's threads otherwise left behind (spec 044 OQ2).
            run_thread_finalizers();
            r
        });
        match spawned {
            Ok(h) => return Ok(h),
            Err(_) if size > MIN_FALLBACK_STACK_SIZE => {
                size = (size / 2).max(MIN_FALLBACK_STACK_SIZE)
            }
            Err(e) => return Err(e),
        }
    }
}

fn set_thread_stack_size(sz: usize) {
    THREAD_STACK_SIZE.store(sz.wrapping_add(STACK_BUFFER_SPACE), Ordering::Relaxed);
}

/// `setThreadStackSize (sz : USize) : BaseIO Unit`
#[abi(frame)]
pub fn lean_internal_set_thread_stack_size(sz: usize) {
    crate::observe::outside();
    set_thread_stack_size(sz);
}

pub(crate) fn set_thread_stack_size_from_env() {
    if let Some(v) = std::env::var_os("LEAN_STACK_SIZE_KB") {
        let sz = (c_strtoull(&v) as usize / 4 * 4).wrapping_mul(1024);
        if sz > 0 {
            set_thread_stack_size(sz);
        }
    }
}

/// The decimal number C's `strtoll` and `strtoull` find at the start of `text`, after white space and
/// a sign: whether the sign is minus, and the digits' value (0 without one, `None` past 2^64 - 1).
fn c_leading_number(text: &std::ffi::OsStr) -> (bool, Option<u64>) {
    let text = text.as_encoded_bytes();
    // (`isspace`, which has the vertical tab too)
    let space = |b: &u8| matches!(b, b' ' | b'\t'..=b'\r');
    let text = &text[text.iter().take_while(|b| space(b)).count()..];
    let (minus, text) = match text {
        [b'-', rest @ ..] => (true, rest),
        [b'+', rest @ ..] => (false, rest),
        _ => (false, text),
    };
    let digits = text.iter().take_while(|b| b.is_ascii_digit());
    let value = digits.fold(Some(0u64), |n, b| {
        n?.checked_mul(10)?.checked_add(u64::from(b - b'0'))
    });
    (minus, value)
}

/// spec 010 FR71: C's `atoi`, which Lean's runtime reads `LEAN_NUM_THREADS` with: `strtoll` (a number
/// out of its range is the nearest in it), of which the low 32 bits stay.
pub(crate) fn c_atoi(text: &std::ffi::OsStr) -> i32 {
    let (minus, value) = c_leading_number(text);
    let n = match (minus, value.map(i64::try_from)) {
        (false, Some(Ok(n))) => n,
        (true, Some(Ok(n))) => -n,
        (false, _) => i64::MAX,
        (true, _) => i64::MIN,
    };
    // fits: cut to its low 32 bits as C's `atoi` cuts it
    n as i32
}

/// spec 010 FR71: C's `strtoull`, which Lean's runtime reads `LEAN_STACK_SIZE_KB` with.
fn c_strtoull(text: &std::ffi::OsStr) -> u64 {
    match c_leading_number(text) {
        (true, Some(n)) => n.wrapping_neg(),
        (false, Some(n)) => n,
        (_, None) => u64::MAX,
    }
}

struct SendPtr<T>(T);
// SAFETY: carries the main function, its argv and its result between `lean_run_main` and the one
// thread that runs `main_fn`, which `lean_run_main` joins.
unsafe impl<T> Send for SendPtr<T> {}

/// Runs the program's main function on a thread with Lean's stack size (unless
/// `LEAN_MAIN_USE_THREAD=0`).
#[abi]
pub unsafe extern "C-unwind" fn lean_run_main(
    main_fn: unsafe extern "C-unwind" fn(i32, *mut *mut c_char) -> lean_obj_res,
    argc: i32,
    argv: *mut *mut c_char,
) -> lean_obj_res {
    set_thread_stack_size_from_env();
    if std::env::var("LEAN_MAIN_USE_THREAD").as_deref() == Ok("0") {
        // SAFETY: the compiled program's `main` with the process's arguments.
        return unsafe { main_fn(argc, argv) };
    }
    let args = SendPtr((main_fn, argv));
    let h = spawn_lean_thread(None, move || {
        let a = args;
        let _guard = crate::stack_overflow::StackGuard::new();
        // SAFETY: as above, on the main thread's stand-in.
        SendPtr(unsafe { (a.0.0)(argc, a.0.1) })
    })
    .expect("failed to create thread");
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

/// The commit of the Lean release this branch implements (`lean --githash`).
pub const LEAN_GITHASH: &str = slean_base::lean_release::GITHASH;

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
<<<<<<< branch
// v4.37 (spec 036 FR3): both take `Unit` (a boxed 0, nothing to release).
#[abi]
pub extern "C-unwind" fn lean_internal_get_default_max_heartbeat(
    _unit: lean_obj_arg,
) -> lean_obj_res {
    lean_box(0)
||||||| base
#[abi]
pub extern "C-unwind" fn lean_internal_get_default_max_heartbeat() -> lean_obj_res {
    lean_box(0)
=======
#[abi(frame)]
pub fn lean_internal_get_default_max_heartbeat() -> Owned {
    Owned::boxed(0)
>>>>>>> main
}
<<<<<<< branch
#[abi]
pub extern "C-unwind" fn lean_internal_get_default_max_memory(_unit: lean_obj_arg) -> lean_obj_res {
    lean_box(0)
||||||| base
#[abi]
pub extern "C-unwind" fn lean_internal_get_default_max_memory() -> lean_obj_res {
    lean_box(0)
=======
#[abi(frame)]
pub fn lean_internal_get_default_max_memory() -> Owned {
    Owned::boxed(0)
>>>>>>> main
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
    MAX_MEMORY.store(max, Ordering::Relaxed);
    if max != 0 {
        slean_base::mem::set_interpreter_check(check_interpreter_memory);
    }
}

/// `check_memory("interpreter")` (`src/runtime/memory.cpp` of Lean v4.36.0): past the limit it throws
/// `memory_exception`, which nothing catches there: the release's libc++ reports it and aborts
/// (`SIGABRT`).
fn check_interpreter_memory() {
    if check_memory(1) {
        crate::object::raw_stderr(
            b"libc++abi: terminating due to uncaught exception of type lean::memory_exception: excessive memory consumption detected at 'interpreter' (potential solution: increase memory consumption threshold)\n",
        );
        slean_base::panic::abort()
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
        && slean_base::mem::resident().is_some_and(|r| r >= max)
}
<<<<<<< branch
/// The libuv version Lean v4.37.0 bundles: 1.53.0.
const LIBUV_VERSION: u32 = 0x013500;
/// The OpenSSL version Lean v4.37.0 bundles: 4.1.0.
const OPENSSL_VERSION: u32 = 0x40100000;
||||||| base
/// The libuv version Lean v4.36.0 bundles: 1.48.0.
const LIBUV_VERSION: u32 = 0x013000;
/// The OpenSSL version Lean v4.36.0 bundles: 3.6.0.
const OPENSSL_VERSION: u32 = 0x30600000;
=======

#[abi(frame)]
pub fn lean_internal_get_hardware_concurrency(_unit: Owned) -> u32 {
    slean_base::concurrency::processors() as u32
}
/// `enableDebug (tag : @& String) : BaseIO Unit` (debug tags only matter in debug builds).
#[abi(frame)]
pub fn lean_internal_enable_debug(_tag: Borrowed<'_>) {}
/// The libuv version Lean v4.36.0 bundles: 1.48.0.
const LIBUV_VERSION: u32 = 0x013000;
/// The OpenSSL version Lean v4.36.0 bundles: 3.6.0.
const OPENSSL_VERSION: u32 = 0x30600000;
>>>>>>> main

/// `Lean.libUVVersionFn`: the version of the libuv Lean bundles.
#[abi(frame)]
pub fn lean_libuv_version(_unit: Owned) -> Owned {
    Owned::nat(LIBUV_VERSION as u64)
}
/// `Lean.openSSLVersionFn`: the version of the OpenSSL Lean bundles.
#[abi(frame)]
pub fn lean_openssl_version(_unit: Owned) -> Owned {
    Owned::nat(OPENSSL_VERSION as u64)
}
/// `Lean.openSSLLinkedVersionFn` (v4.37): the version of the OpenSSL linked at run time, the
/// bundled one's in Lean's releases (slean links none).
///
/// # Safety
/// None beyond Lean's `IO` ABI.
#[abi]
pub unsafe extern "C-unwind" fn lean_openssl_linked_version(_: lean_obj_arg) -> lean_obj_res {
    lean_unsigned_to_nat(OPENSSL_VERSION)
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

/// Tells slean-kernel-lean that this runtime resets its counter with the task manager's
/// ([`set_kernel_reset_hook`]; it looks the marker up with `dlsym`; without it the kernel resets
/// its counter on cancel-token changes).
#[cfg(feature = "abi")]
#[unsafe(no_mangle)]
#[allow(non_upper_case_globals)]
pub static slean_kernel_reset_heartbeat_hook: i32 = 1;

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

/// spec 010 FR49: sizes the calling process's file-descriptor table for [`RESERVED_FDS`]
/// descriptors; called while the process has one thread (first in slean's driver, and in the
/// child of each runtime fork, whose table is only as large as its open descriptors need). Linux
/// grows a table that threads share only after an RCU grace period (`expand_fdtable`'s
/// `synchronize_rcu`), which a loaded machine stretches to seconds: an import opens its 65th
/// descriptor (the region archives slean-olean keeps open) after the runtime's threads started,
/// and a five-line file took 4 to 22 s instead of 0.3 s at a load of 400 on 192 CPUs. With one
/// thread the growth is an allocation. Past the soft limit of open files, it does nothing.
#[cfg(target_os = "linux")]
pub fn reserve_fd_table() {
    for fd in [2, 1, 0] {
        // SAFETY: `fcntl(F_DUPFD_CLOEXEC)` duplicates `fd`, if open, into the lowest free
        // descriptor at or above `RESERVED_FDS - 1`, growing the table to hold it; the duplicate,
        // which nothing else knows, is closed at once.
        let done = unsafe {
            let dup = libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, RESERVED_FDS - 1);
            dup >= 0 && libc::close(dup) == 0
        };
        if done {
            break;
        }
    }
}

/// spec 010 FR49: elsewhere a table grows without waiting for other threads.
#[cfg(not(target_os = "linux"))]
pub fn reserve_fd_table() {}

#[cfg(test)]
mod stack_tests {
    /// The low end of `current_thread_stack_low` on this thread, against one of its locals.
    fn below_a_local() -> bool {
        let local = 0u8;
        let here = std::hint::black_box(&local) as *const u8 as usize;
        super::current_thread_stack_low().is_some_and(|low| low < here)
    }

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
            assert_eq!(super::c_strtoull(text.as_ref()), long, "{text:?}");
            #[cfg(target_os = "linux")]
            assert_eq!(super::c_atoi(text.as_ref()), int, "{text:?}");
            let _ = int;
        }
    }

    /// spec 014 FR31: the kernel's stack check stops a recursion a buffer above its thread's
    /// stack low end, which is below the thread's own locals, on the main thread and on a spawned
    /// one.
    #[test]
    fn a_threads_stack_low_end_is_below_its_locals() {
        assert!(below_a_local());
        let spawned = std::thread::Builder::new()
            .stack_size(4 << 20)
            .spawn(below_a_local)
            .expect("spawn a thread")
            .join()
            .expect("the thread finishes");
        assert!(spawned);
    }

    /// spec 010 FR65: the bound kept for a thread is that thread's: on each of a few threads alive
    /// at once, asked again and again, it is what the system says there, and no two agree.
    #[test]
    fn each_thread_keeps_its_own_stack_low_end() {
        let all_asked = std::sync::Arc::new(std::sync::Barrier::new(4));
        let threads: Vec<_> = (0..4)
            .map(|_| {
                let all_asked = all_asked.clone();
                std::thread::spawn(move || {
                    let first = super::current_thread_stack_low();
                    all_asked.wait();
                    assert_eq!(super::current_thread_stack_low(), first);
                    assert_eq!(super::stack_low_of_the_system(), first);
                    first.expect("the system knows a thread's stack")
                })
            })
            .collect();
        let mut lows: Vec<usize> = threads
            .into_iter()
            .map(|t| t.join().expect("the thread finishes"))
            .collect();
        lows.extend(super::current_thread_stack_low());
        let n = lows.len();
        lows.sort_unstable();
        lows.dedup();
        assert_eq!(lows.len(), n, "two threads share a stack: {lows:x?}");
    }

    /// spec 044 FR28: a thread `spawn_lean_thread` starts is on Lean's stack, so a shell it runs
    /// needs no thread of its own (`startup::shell_run`); the test's thread and a standard one are
    /// not.
    #[test]
    fn only_lean_threads_are_on_lean_stack() {
        assert!(!super::on_lean_stack());
        assert!(
            !std::thread::spawn(super::on_lean_stack)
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
    std::process::abort()
}
