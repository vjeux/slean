//! The plumbing of the Rust port's entry points: every ported module is always in use (the port
//! switch and the cross-checks against the compiled originals were deleted with the hybrid build,
//! PLAN Phase 1 #4, Dec 13), and no build links a compiled original (spec 002 FR30).
//!
//! A module's initializers ([`module_init!`]) run its init steps, which reach their init
//! functions by C symbol ([`resolve`], spec 002 FR22): the ports' `#[lean_export]` entries, which
//! any crate of the binary can define.

use slean_rt::lean::*;
use std::ffi::{CString, c_void};
use std::sync::OnceLock;
use std::sync::atomic::Ordering;

/// The address of the executable's symbol `name` (spec 002 FR22): its GNU hash table's, else
/// `dlsym`'s; null when neither has it.
fn find_symbol(name: &[u8]) -> *mut c_void {
    if let Some(a) = lean_obj::dynsym::lookup(name) {
        return a as *mut c_void;
    }
    // RTLD_DEFAULT searches the executable, which is linked with -rdynamic.
    lean_obj::dynsym::dlsym_addr(&CString::new(name).unwrap()) as *mut c_void
}

/// The function `name` of the running executable, by its exact symbol. Aborts when the binary
/// lacks it.
///
/// # Safety
/// `F` must be the `extern "C"` function pointer type of the symbol.
pub unsafe fn resolve<F: Copy>(name: &str) -> F {
    assert_eq!(size_of::<F>(), size_of::<*mut c_void>());
    let p = find_symbol(name.as_bytes());
    if p.is_null() {
        eprintln!("slean: {name} is not linked");
        std::process::abort();
    }
    // SAFETY: a found symbol is a function of type `F` (the caller's contract).
    unsafe { std::mem::transmute_copy::<*mut c_void, F>(&p) }
}

/// The three initializers of a ported module, as Lean's compiler emits them:
/// `runtime_initialize_<M>` (once: the runtime module, the imports' runtime initializers, then
/// `runtime`), `meta_initialize_<M>` (once: `meta`), and `initialize_<M>` (once: the imports'
/// initializers, then the module's runtime and meta initializers). Each step stops at the first
/// error, whose IO result it returns. The `phases` are Lean's `emitInitFn`'s: the runtime
/// initializer runs the non-`meta` imports' runtime initializers, the comptime one the `meta`
/// imports' runtime initializers; the combined initializer (`imports`) runs every import's.
///
/// ```ignore
/// slean_leanobj::module_init! {
///     module: MODULE,
///     names: runtime_initialize_Lean_Runtime, meta_initialize_Lean_Runtime, initialize_Lean_Runtime;
///     imports: [Init_Prelude: runtime_initialize_Init_Prelude, initialize_Init_Prelude];
///     phases: runtime [runtime_initialize_Init_Prelude], meta [];
///     runtime: |builtin| { unsafe { l_Lean_maxSmallNat = ...; lean_mark_persistent(...) }; None };
///     meta: |builtin| None;
/// }
/// ```
/// `runtime` and `meta` return `None` on success or `Some(error IO result)`.
#[macro_export]
macro_rules! module_init {
    (
        module: $module:expr,
        names: $rt:ident, $meta:ident, $init:ident;
        imports: [$($imp:ident: $imp_rt:ident, $imp_init:ident),* $(,)?];
        phases: runtime [$($rimp:ident),* $(,)?], meta [$($mimp:ident),* $(,)?];
        runtime: $runtime:expr;
        meta: $meta_body:expr;
    ) => {
        mod __module_init {
            unsafe extern "C" {
                $(
                    pub fn $imp_init(builtin: u8) -> *mut $crate::__lean::lean_object;
                )*
                pub fn lean_initialize_runtime_module();
            }
            pub mod rt {
                unsafe extern "C" {
                    $(
                        pub fn $rimp(builtin: u8) -> *mut $crate::__lean::lean_object;
                    )*
                }
            }
            pub mod meta {
                unsafe extern "C" {
                    $(
                        pub fn $mimp(builtin: u8) -> *mut $crate::__lean::lean_object;
                    )*
                }
            }
            pub static mut RUNTIME: bool = false;
            pub static mut META: bool = false;
            pub static mut INIT: bool = false;
            // spec 031 FR85: skipped while initializers are deferred (`port::begin_deferral`).
            pub static mut DEFERRED: bool = false;
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $rt(builtin: u8) -> *mut $crate::__lean::lean_object {
            use $crate::__lean::*;
            let body: fn(u8) -> Option<*mut lean_object> = $runtime;
            // SAFETY: called once by Lean's module initialization with the `builtin` flag, as the
            // compiled initializer it replaces.
            unsafe {
                if __module_init::RUNTIME {
                    return lean_io_result_mk_ok(lean_box(0));
                }
                // spec 031 FR85: a deferred module, by name or as an importer of one, is left
                // uninitialized for a later call.
                if $crate::port::deferring()
                    && (__module_init::DEFERRED || $crate::port::defer_by_name($module))
                {
                    __module_init::DEFERRED = true;
                    $crate::port::note_deferred();
                    return lean_io_result_mk_ok(lean_box(0));
                }
                __module_init::RUNTIME = true;
                let __deferred = $crate::port::deferred_count();
                __module_init::lean_initialize_runtime_module();
                $(
                    let res = __module_init::rt::$rimp(builtin);
                    if lean_io_result_is_error(res) {
                        return res;
                    }
                    lean_dec_ref(res);
                )*
                if $crate::port::deferring()
                    && $crate::port::deferred_count() != __deferred
                    && !$crate::port::init_independent($module)
                {
                    __module_init::RUNTIME = false;
                    __module_init::DEFERRED = true;
                    $crate::port::note_deferred();
                    return lean_io_result_mk_ok(lean_box(0));
                }
                if let Some(err) = $crate::port::with_init_module($module, || body(builtin)) {
                    return err;
                }
                lean_io_result_mk_ok(lean_box(0))
            }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $meta(builtin: u8) -> *mut $crate::__lean::lean_object {
            use $crate::__lean::*;
            let body: fn(u8) -> Option<*mut lean_object> = $meta_body;
            // SAFETY: called once by Lean's module initialization with the `builtin` flag, as the
            // compiled initializer it replaces.
            unsafe {
                if __module_init::META {
                    return lean_io_result_mk_ok(lean_box(0));
                }
                __module_init::META = true;
                $(
                    let res = __module_init::meta::$mimp(builtin);
                    if lean_io_result_is_error(res) {
                        return res;
                    }
                    lean_dec_ref(res);
                )*
                if let Some(err) = $crate::port::with_init_module($module, || body(builtin)) {
                    return err;
                }
                lean_io_result_mk_ok(lean_box(0))
            }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $init(builtin: u8) -> *mut $crate::__lean::lean_object {
            use $crate::__lean::*;
            type Init = unsafe extern "C" fn(u8) -> *mut lean_object;
            // SAFETY: called once by Lean's module initialization with the `builtin` flag, as the
            // compiled initializer it replaces; the initializers called as `Init` have that C
            // signature.
            unsafe {
                if __module_init::INIT {
                    return lean_io_result_mk_ok(lean_box(0));
                }
                // spec 031 FR85: as the runtime initializer, while initializers are deferred.
                if $crate::port::deferring()
                    && (__module_init::DEFERRED || $crate::port::defer_by_name($module))
                {
                    __module_init::DEFERRED = true;
                    $crate::port::note_deferred();
                    return lean_io_result_mk_ok(lean_box(0));
                }
                __module_init::INIT = true;
                $(
                    let res = __module_init::$imp_init(builtin);
                    if lean_io_result_is_error(res) {
                        return res;
                    }
                    lean_dec_ref(res);
                )*
                for step in [$rt as Init, $meta] {
                    let res = step(builtin);
                    if lean_io_result_is_error(res) {
                        return res;
                    }
                    lean_dec_ref(res);
                }
                lean_io_result_mk_ok(lean_box(0))
            }
        }
    };
}

/// The evaluator of a nullary declaration's IR body (slean-ir's interpreter), which a binary
/// registers before Lean's initializers run: an `init!` step computes with it a constant of a
/// module whose ported constants the compiled initializer would register (spec 002 FR5).
static CONSTANT_EVALUATOR: OnceLock<fn(&str, &str) -> Result<usize, String>> = OnceLock::new();

/// Registers the constant evaluator (the first registration wins).
pub fn set_constant_evaluator(f: fn(&str, &str) -> Result<usize, String>) {
    let _ = CONSTANT_EVALUATOR.set(f);
}

/// The value (owned) of the nullary declaration `decl` of `module`, computed from its IR by the
/// registered evaluator (`init!`).
pub fn eval_constant(module: &str, decl: &str) -> *mut lean_object {
    eval_constant_bits(module, decl) as usize as *mut lean_object
}

/// As [`eval_constant`], for a declaration of a scalar type: its value's bits.
pub fn eval_constant_bits(module: &str, decl: &str) -> u64 {
    let Some(f) = CONSTANT_EVALUATOR.get() else {
        eprintln!(
            "slean: init! of {module} computes {decl} with the interpreter, which this binary did not register (port::set_constant_evaluator)"
        );
        std::process::abort();
    };
    match f(module, decl) {
        Ok(p) => p as u64,
        Err(e) => {
            eprintln!("slean: init! of {module}: {decl}: {e}");
            std::process::abort();
        }
    }
}

#[cfg(test)]
mod module_init_tests {
    // Compiles `module_init!` (the initializers are not run here).
    crate::module_init! {
        module: "Slean.Test",
        names: runtime_initialize_Slean_Test, meta_initialize_Slean_Test, initialize_Slean_Test;
        imports: [];
        phases: runtime [], meta [];
        runtime: |_| None;
        meta: |_| None;
    }

    #[test]
    fn initializers_exist() {
        let _ = [
            runtime_initialize_Slean_Test as *const (),
            initialize_Slean_Test as *const (),
        ];
    }
}

// ----- spec 031 FR85: deferred module initialization.

/// Whether module initializers are being deferred ([`begin_deferral`]).
static DEFERRING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// How many times an initializer was skipped, deferred: an importer compares it around its imports'
/// initializers to learn whether one of them is deferred.
static DEFERRED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
/// The modules deferred by name, and those initialized even when one of their imports is
/// deferred (their initializers read nothing a deferred module sets).
static DEFERRAL: OnceLock<(fn(&str) -> bool, fn(&str) -> bool)> = OnceLock::new();

/// spec 031 FR85: until [`end_deferral`], skips the initializers of the modules `defer` names and
/// of their importers, except those `independent` names (whose initializers read nothing of a
/// deferred module): each such initializer returns without marking its module initialized, so
/// that calling it again once the deferral ended initializes it (`lake` defers Lean's frontend
/// until it elaborates a `lakefile.lean`).
pub fn begin_deferral(defer: fn(&str) -> bool, independent: fn(&str) -> bool) {
    let _ = DEFERRAL.set((defer, independent));
    DEFERRING.store(true, Ordering::SeqCst);
}

/// Ends [`begin_deferral`]'s deferral: initializers run as usual from then on. Returns whether
/// any was deferred.
pub fn end_deferral() -> bool {
    DEFERRING.store(false, Ordering::SeqCst);
    DEFERRED.load(Ordering::SeqCst) > 0
}

#[doc(hidden)]
pub fn deferring() -> bool {
    DEFERRING.load(Ordering::Relaxed)
}

#[doc(hidden)]
pub fn defer_by_name(module: &str) -> bool {
    DEFERRAL.get().is_some_and(|(d, _)| d(module))
}

#[doc(hidden)]
pub fn init_independent(module: &str) -> bool {
    DEFERRAL.get().is_some_and(|(_, i)| i(module))
}

#[doc(hidden)]
pub fn note_deferred() {
    DEFERRED.fetch_add(1, Ordering::SeqCst);
}

#[doc(hidden)]
pub fn deferred_count() -> usize {
    DEFERRED.load(Ordering::SeqCst)
}

/// What a program that defers Lean's frontend ([`begin_deferral`]) runs before the frontend is
/// first needed ([`frontend_needed`]).
static FRONTEND_HOOK: OnceLock<fn()> = OnceLock::new();

/// spec 031 FR85: registers what initializes the deferred frontend (`lake`'s
/// `ensure_frontend`).
pub fn set_frontend_hook(hook: fn()) {
    let _ = FRONTEND_HOOK.set(hook);
}

/// spec 031 FR85: Lean's frontend is about to be used (modules are imported into an environment:
/// their extensions and attribute implementations are the frontend's modules' registrations): runs
/// the hook a program that deferred the frontend registered, if any.
pub fn frontend_needed() {
    if let Some(hook) = FRONTEND_HOOK.get() {
        hook();
    }
}

thread_local! {
    /// spec 011 FR32: the builtin module whose compiled initializer body is running on this thread
    /// (set by `lean_module_init!` via [`with_init_module`]), so registrations such as
    /// `registerPersistentEnvExtensionUnsafe` record their defining builtin module even when
    /// deferred initialization (`begin_deferral`) runs initializers out of `lean_initialize()` order.
    static CURRENT_INIT_MODULE: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}

/// The builtin module whose initializer body is currently running on this thread, if any.
pub fn current_init_module() -> Option<&'static str> {
    CURRENT_INIT_MODULE.with(std::cell::Cell::get)
}

#[doc(hidden)]
pub fn with_init_module<R>(module: &'static str, f: impl FnOnce() -> R) -> R {
    let prev = CURRENT_INIT_MODULE.with(|c| c.replace(Some(module)));
    let r = f();
    CURRENT_INIT_MODULE.with(|c| c.set(prev));
    r
}
