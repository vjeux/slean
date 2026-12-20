//! Runtime initialization, `main` support and platform information. Ported from
//! `src/runtime/init_module.cpp`, `platform.cpp`, `thread.cpp`, `interrupt.cpp`, `memory.cpp`,
//! `libuv.cpp`, `openssl.cpp` and `debug.cpp` (Lean 4, Apache 2.0).

use crate::abi;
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

/// Whether this process is one batch elaboration (`batch_elaboration`).
static BATCH_ELABORATION: AtomicBool = AtomicBool::new(false);

/// spec 010 FR17: whether this process is one batch elaboration: `lean_main` running the frontend on
/// one file, neither the language server or one of its file workers (`--server`, `--worker`) nor a
/// script (`--run`, which may go on elaborating for as long as it runs). Such a process keeps what
/// it elaborates to its end (the environment it writes), so values that live as long as it may be
/// frozen (`object::freeze_shared`). False in every other program (the REPL, the daemon, Lake,
/// slean's subcommands), which never call `lean_main`, and in a session (spec 044 OQ2): a
/// worker's sessions elaborate file after file, and what one froze was never freed.
pub fn batch_elaboration() -> bool {
    BATCH_ELABORATION.load(Ordering::Relaxed) && crate::session::bound_session_id() == 0
}

// set by `lean_main` (the `lean-lib` feature)
#[cfg_attr(not(feature = "lean-lib"), allow(dead_code))]
pub(crate) fn set_batch_elaboration(v: bool) {
    BATCH_ELABORATION.store(v, Ordering::Relaxed);
}

/// Default stack size of threads running Lean code (`LEAN_DEFAULT_THREAD_STACK_SIZE`, 64-bit).
static THREAD_STACK_SIZE: AtomicUsize = AtomicUsize::new(1024 * 1024 * 1024);
/// Extra space reserved on top of a requested stack size (`LEAN_STACK_BUFFER_SPACE`).
const STACK_BUFFER_SPACE: usize = 128 * 1024;

pub fn thread_stack_size() -> usize {
    THREAD_STACK_SIZE.load(Ordering::Relaxed)
}

/// The lowest address of the calling thread's stack, `None` when the system does not say:
/// glibc's thread attributes on Linux, Darwin's pthreads on macOS (spec 035 FR7, as Lean's
/// stackinfo.cpp), `GetCurrentThreadStackLimits` on Windows (spec 035 FR11). The kernel's stack
/// check (slean-kernel-lean) stops a recursion this far above it.
pub fn current_thread_stack_low() -> Option<usize> {
    #[cfg_attr(target_vendor = "apple", allow(unused_assignments))]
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
    let slot = std::sync::Arc::new(std::sync::Mutex::new(Some(f)));
    let mut size = thread_stack_size();
    loop {
        let s = slot.clone();
        let session = session.clone();
        let mut builder = std::thread::Builder::new().stack_size(size);
        if let Some(name) = name {
            builder = builder.name(name.to_owned());
        }
        let spawned = builder.spawn(move || {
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
    THREAD_STACK_SIZE.store(sz + STACK_BUFFER_SPACE, Ordering::Relaxed);
}

/// `setThreadStackSize (sz : USize) : BaseIO Unit`
#[abi]
pub extern "C-unwind" fn lean_internal_set_thread_stack_size(sz: usize) -> lean_obj_res {
    set_thread_stack_size(sz);
    lean_box(0)
}

pub(crate) fn set_thread_stack_size_from_env() {
    if let Ok(v) = std::env::var("LEAN_STACK_SIZE_KB") {
        let digits: String = v
            .trim_start()
            .chars()
            .take_while(|c| c.is_ascii_digit())
            .collect();
        let sz = digits.parse::<usize>().unwrap_or(0) / 4 * 4 * 1024;
        if sz > 0 {
            set_thread_stack_size(sz);
        }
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

#[abi]
pub extern "C-unwind" fn lean_system_platform_nbits(_: lean_obj_arg) -> lean_obj_res {
    lean_box(usize::BITS as usize)
}
#[abi]
pub extern "C-unwind" fn lean_system_platform_windows(_: lean_obj_arg) -> u8 {
    cfg!(windows) as u8
}
#[abi]
pub extern "C-unwind" fn lean_system_platform_osx(_: lean_obj_arg) -> u8 {
    cfg!(target_os = "macos") as u8
}
#[abi]
pub extern "C-unwind" fn lean_system_platform_linux(_: lean_obj_arg) -> u8 {
    cfg!(target_os = "linux") as u8
}
#[abi]
pub extern "C-unwind" fn lean_system_platform_emscripten(_: lean_obj_arg) -> u8 {
    0
}

/// The commit of the Lean release this branch implements (`lean --githash`).
pub const LEAN_GITHASH: &str = slean_base::lean_release::GITHASH;

#[abi]
pub unsafe extern "C-unwind" fn lean_get_githash(_: lean_obj_arg) -> lean_obj_res {
    crate::string::mk_string(LEAN_GITHASH)
}
#[abi]
pub extern "C-unwind" fn lean_internal_has_llvm_backend(_: lean_obj_arg) -> u8 {
    0
}
#[abi]
pub extern "C-unwind" fn lean_internal_has_address_sanitizer(_: lean_obj_arg) -> u8 {
    0
}
#[abi]
pub extern "C-unwind" fn lean_internal_is_multi_thread(_: lean_obj_arg) -> u8 {
    1
}
#[abi]
pub extern "C-unwind" fn lean_internal_is_debug(_: lean_obj_arg) -> u8 {
    0
}
#[abi]
pub unsafe extern "C-unwind" fn lean_internal_get_build_type(_: lean_obj_arg) -> lean_obj_res {
    crate::string::mk_string("Release")
}
// v4.37 (spec 036 FR3): both take `Unit` (a boxed 0, nothing to release).
#[abi]
pub extern "C-unwind" fn lean_internal_get_default_max_heartbeat(
    _unit: lean_obj_arg,
) -> lean_obj_res {
    lean_box(0)
}
#[abi]
pub extern "C-unwind" fn lean_internal_get_default_max_memory(_unit: lean_obj_arg) -> lean_obj_res {
    lean_box(0)
}

static MAX_HEARTBEAT: AtomicUsize = AtomicUsize::new(0);
static MAX_MEMORY: AtomicUsize = AtomicUsize::new(0);

#[abi]
pub extern "C-unwind" fn lean_internal_set_max_heartbeat(max: usize) -> lean_obj_res {
    MAX_HEARTBEAT.store(max, Ordering::Relaxed);
    lean_box(0)
}
#[abi]
pub extern "C-unwind" fn lean_internal_set_max_memory(max: usize) -> lean_obj_res {
    MAX_MEMORY.store(max, Ordering::Relaxed);
    lean_box(0)
}
#[abi]
pub extern "C-unwind" fn lean_internal_get_hardware_concurrency(_: lean_obj_arg) -> u32 {
    std::thread::available_parallelism()
        .map(|n| n.get() as u32)
        .unwrap_or(1)
}
/// `enableDebug (tag : @& String) : BaseIO Unit` (debug tags only matter in debug builds).
#[abi]
pub extern "C-unwind" fn lean_internal_enable_debug(_tag: b_lean_obj_arg) -> lean_obj_res {
    lean_box(0)
}
/// The libuv version Lean v4.37.0 bundles: 1.53.0.
const LIBUV_VERSION: u32 = 0x013500;
/// The OpenSSL version Lean v4.37.0 bundles: 4.1.0.
const OPENSSL_VERSION: u32 = 0x40100000;

/// `Lean.libUVVersionFn`: the version of the libuv Lean bundles.
#[abi]
pub unsafe extern "C-unwind" fn lean_libuv_version(_: lean_obj_arg) -> lean_obj_res {
    lean_unsigned_to_nat(LIBUV_VERSION)
}
/// `Lean.openSSLVersionFn`: the version of the OpenSSL Lean bundles.
#[abi]
pub unsafe extern "C-unwind" fn lean_openssl_version(_: lean_obj_arg) -> lean_obj_res {
    lean_unsigned_to_nat(OPENSSL_VERSION)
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
static KERNEL_RESET: std::sync::OnceLock<fn()> = std::sync::OnceLock::new();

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

#[abi]
pub extern "C-unwind" fn lean_version_get_major(u: lean_obj_arg) -> lean_obj_res {
    crate::lean::lean_version_get_major(u)
}
#[abi]
pub extern "C-unwind" fn lean_version_get_minor(u: lean_obj_arg) -> lean_obj_res {
    crate::lean::lean_version_get_minor(u)
}
#[abi]
pub extern "C-unwind" fn lean_version_get_patch(u: lean_obj_arg) -> lean_obj_res {
    crate::lean::lean_version_get_patch(u)
}
#[abi]
pub extern "C-unwind" fn lean_version_get_is_release(u: lean_obj_arg) -> u8 {
    crate::lean::lean_version_get_is_release(u)
}
#[abi]
pub extern "C-unwind" fn lean_version_get_special_desc(u: lean_obj_arg) -> lean_obj_res {
    crate::lean::lean_version_get_special_desc(u)
}
#[abi]
pub extern "C-unwind" fn lean_system_platform_target(u: lean_obj_arg) -> lean_obj_res {
    crate::lean::lean_system_platform_target(u)
}
#[abi]
pub extern "C-unwind" fn lean_internal_is_stage0(u: lean_obj_arg) -> u8 {
    crate::lean::lean_internal_is_stage0(u)
}
#[abi]
pub extern "C-unwind" fn lean_manual_get_root(u: lean_obj_arg) -> lean_obj_res {
    crate::lean::lean_manual_get_root(u)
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
/// (`xtask slean --no-stock`) link PROVIDEs each such `initialize_<M>` and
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
    eprintln!(
        "slean: a test called a function only the slean binary defines (build_support/test_link.rs)"
    );
    std::process::abort()
}
