//! The plumbing of the Rust port's entry points: every ported module is always in use (the port
//! switch and the cross-checks against the compiled originals were deleted with the hybrid build,
//! PLAN Phase 1 #4, Dec 13), and no build links a compiled original (spec 002 FR30).
//!
//! A module's initializers ([`module_init!`]) run its init steps, which reach their init
//! functions by C symbol ([`resolve`], spec 002 FR22): the ports' `#[lean_export]` entries, which
//! any crate of the binary can define.

use slean_base::sync::OnceLock;
use slean_rt::lean::*;
use std::ffi::{CString, c_void};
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
        slean_base::panic::abort_with(&format!("slean: {name} is not linked"));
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
            pub static STATE: $crate::port::ModuleState = $crate::port::ModuleState::new();
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $rt(builtin: u8) -> *mut $crate::__lean::lean_object {
            // The body's names (lean.h's functions) as the compiled initializer's.
            #[allow(unused_imports)]
            use $crate::__lean::*;
            // SAFETY: called by Lean's module initialization with the `builtin` flag, as the
            // compiled initializer it replaces; the imports' initializers have its C signature.
            unsafe {
                $crate::port::run_runtime(
                    &__module_init::STATE,
                    $module,
                    builtin,
                    &[$(__module_init::rt::$rimp),*],
                    $runtime,
                )
            }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $meta(builtin: u8) -> *mut $crate::__lean::lean_object {
            #[allow(unused_imports)]
            use $crate::__lean::*;
            // SAFETY: as the runtime initializer's.
            unsafe {
                $crate::port::run_meta(
                    &__module_init::STATE,
                    $module,
                    builtin,
                    &[$(__module_init::meta::$mimp),*],
                    $meta_body,
                )
            }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $init(builtin: u8) -> *mut $crate::__lean::lean_object {
            // SAFETY: as the runtime initializer's; `$rt` and `$meta` are this module's.
            unsafe {
                $crate::port::run_init(
                    &__module_init::STATE,
                    $module,
                    builtin,
                    &[$(__module_init::$imp_init),*],
                    [$rt, $meta],
                )
            }
        }
    };
}

/// A module initializer's C signature (`initialize_<M>`, `runtime_initialize_<M>`, ...).
pub type InitFn = unsafe extern "C" fn(u8) -> *mut lean_object;

/// A ported module's initialization state ([`module_init!`]): which of its initializers ran, and
/// whether one was deferred (spec 031 FR85). Initializers run on one thread, as Lean's.
pub struct ModuleState {
    runtime: std::sync::atomic::AtomicBool,
    meta: std::sync::atomic::AtomicBool,
    init: std::sync::atomic::AtomicBool,
    deferred: std::sync::atomic::AtomicBool,
}

impl ModuleState {
    #[allow(clippy::new_without_default)]
    pub const fn new() -> ModuleState {
        use std::sync::atomic::AtomicBool;
        ModuleState {
            runtime: AtomicBool::new(false),
            meta: AtomicBool::new(false),
            init: AtomicBool::new(false),
            deferred: AtomicBool::new(false),
        }
    }
}

unsafe extern "C" {
    fn lean_initialize_runtime_module();
}

/// Runs `inits` in order with `builtin`: the first error's IO result, or `None`.
///
/// # Safety
/// Each of `inits` is a module initializer.
unsafe fn run_all(inits: &[InitFn], builtin: u8) -> Option<*mut lean_object> {
    for f in inits {
        // SAFETY: a module initializer (the caller's contract); its result is an owned IO result.
        unsafe {
            let res = f(builtin);
            if lean_io_result_is_error(res) {
                return Some(res);
            }
            lean_dec_ref(res);
        }
    }
    None
}

/// The IO result `ok ()`.
fn io_ok() -> *mut lean_object {
    // SAFETY: a boxed scalar, wrapped in a fresh IO result.
    unsafe { lean_io_result_mk_ok(lean_box(0)) }
}

/// spec 031 FR85: whether `module`'s initializer is deferred now (by its name, or as the importer
/// of a deferred module): marks it so and counts it.
fn defer_now(st: &ModuleState, module: &str) -> bool {
    if deferring() && (st.deferred.load(Ordering::Relaxed) || defer_by_name(module)) {
        st.deferred.store(true, Ordering::Relaxed);
        note_deferred();
        return true;
    }
    false
}

/// `runtime_initialize_<M>` ([`module_init!`]): once, the runtime module, the imports' runtime
/// initializers (`imports`), then `body`, unless deferred (spec 031 FR85).
///
/// # Safety
/// Called by Lean's module initialization; each of `imports` is a module initializer.
#[doc(hidden)]
pub unsafe fn run_runtime(
    st: &ModuleState,
    module: &'static str,
    builtin: u8,
    imports: &[InitFn],
    body: fn(u8) -> Option<*mut lean_object>,
) -> *mut lean_object {
    if st.runtime.load(Ordering::Relaxed) || defer_now(st, module) {
        return io_ok();
    }
    st.runtime.store(true, Ordering::Relaxed);
    let deferred = deferred_count();
    // SAFETY: the runtime's own initializer, idempotent; then the imports' (the caller's
    // contract).
    unsafe {
        lean_initialize_runtime_module();
        if let Some(err) = run_all(imports, builtin) {
            return err;
        }
    }
    // spec 031 FR85: an import was deferred: this module waits for it, unless independent.
    if deferring() && deferred_count() != deferred && !init_independent(module) {
        st.runtime.store(false, Ordering::Relaxed);
        st.deferred.store(true, Ordering::Relaxed);
        note_deferred();
        return io_ok();
    }
    if let Some(err) = with_init_module(module, || body(builtin)) {
        return err;
    }
    io_ok()
}

/// `meta_initialize_<M>` ([`module_init!`]): once, the `meta` imports' runtime initializers
/// (`imports`), then `body`.
///
/// # Safety
/// As [`run_runtime`].
#[doc(hidden)]
pub unsafe fn run_meta(
    st: &ModuleState,
    module: &'static str,
    builtin: u8,
    imports: &[InitFn],
    body: fn(u8) -> Option<*mut lean_object>,
) -> *mut lean_object {
    if st.meta.load(Ordering::Relaxed) {
        return io_ok();
    }
    st.meta.store(true, Ordering::Relaxed);
    // SAFETY: the caller's contract.
    if let Some(err) = unsafe { run_all(imports, builtin) } {
        return err;
    }
    if let Some(err) = with_init_module(module, || body(builtin)) {
        return err;
    }
    io_ok()
}

/// `initialize_<M>` ([`module_init!`]): once, every import's initializer (`imports`), then the
/// module's runtime and meta initializers (`own`), unless deferred (spec 031 FR85).
///
/// # Safety
/// As [`run_runtime`]; `own` are this module's runtime and meta initializers.
#[doc(hidden)]
pub unsafe fn run_init(
    st: &ModuleState,
    module: &'static str,
    builtin: u8,
    imports: &[InitFn],
    own: [InitFn; 2],
) -> *mut lean_object {
    if st.init.load(Ordering::Relaxed) || defer_now(st, module) {
        return io_ok();
    }
    st.init.store(true, Ordering::Relaxed);
    // SAFETY: the caller's contract.
    unsafe {
        if let Some(err) = run_all(imports, builtin) {
            return err;
        }
        if let Some(err) = run_all(&own, builtin) {
            return err;
        }
    }
    io_ok()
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
        slean_base::panic::abort_with(&format!(
            "slean: init! of {module} computes {decl} with the interpreter, which this binary did not register (port::set_constant_evaluator)"
        ));
    };
    match f(module, decl) {
        Ok(p) => p as u64,
        Err(e) => slean_base::panic::abort_with(&format!("slean: init! of {module}: {decl}: {e}")),
    }
}

/// Where an init step stores its value (spec 002 FR5): one of its module's globals, by address,
/// in the global's C type.
#[derive(Clone, Copy)]
pub enum Store {
    /// The value is dropped.
    None,
    Obj(*mut *mut lean_object),
    U8(*mut u8),
    U16(*mut u16),
    U32(*mut u32),
    U64(*mut u64),
    Usize(*mut usize),
    F32(*mut f32),
    F64(*mut f64),
}

/// The integer literal an eager constant's body boxes, in the constant's C type.
#[derive(Clone, Copy)]
pub enum Lit {
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    Usize(usize),
    F32(f32),
    F64(f64),
}

/// One step of a ported module's initializer schedule, as `lean_module_init!` lists it (spec 002
/// FR5, FR19, FR22): a module's initializers run their lists of steps with [`run_steps`], a table
/// rather than code per step (each step's code was a body of its module's initializer: 7,200 of
/// them in slean-lean).
pub enum Step {
    /// The init entry `sym` (`IO` of the global's value), its value stored.
    Init { sym: &'static str, store: Store },
    /// spec 002 FR19: a builtin attribute's registration (`_regBuiltin…`): the registry's entry
    /// for the declaration and kind (lean-obj's `builtin`, `key` its [`lean_obj::builtin::key`]),
    /// run by the binary's runner, else the init entry `sym`.
    Builtin {
        sym: &'static str,
        decl: &'static str,
        kind: lean_obj::builtin::BuiltinKind,
        ordinal: u32,
        key: u64,
    },
    /// spec 002 FR5: a constant whose `#[lean_export]` defines its global, forced at its place.
    Exported(unsafe extern "C" fn()),
    /// An eager constant boxed natively from the integer literal its body boxes.
    Boxed {
        global: *mut *mut lean_object,
        value: Lit,
    },
    /// An eager constant the interpreter computes from the declaration's IR.
    Constant { decl: &'static str, store: Store },
}

// SAFETY: a step's pointers are its module's globals, which only the module's initializers write,
// on the one thread initializers run on (as Lean's).
unsafe impl Sync for Step {}

/// The binary's runner of a builtin registry entry (slean-lean's `core::rt::builtin::run`).
pub type BuiltinRun = fn(&'static lean_obj::builtin::BuiltinEntry) -> Result<(), lean_obj::Obj>;

/// Runs `steps`, one of `module`'s initializer lists, in order (spec 002 FR5): the first failing
/// step's IO result, else `None`. `builtin` runs a [`Step::Builtin`]'s registry entry.
///
/// # Safety
/// Each step's symbol is an init entry (`IO` of its store's type), its store a global of that type.
pub unsafe fn run_steps(
    module: &'static str,
    steps: &[Step],
    builtin: Option<BuiltinRun>,
) -> Option<*mut lean_object> {
    type F = unsafe extern "C" fn() -> *mut lean_object;
    for s in steps {
        match *s {
            // SAFETY: `sym` is an init entry and `store` a global of its value's type (the
            // caller's contract); the result is an IO result, which the step consumes.
            Step::Init { sym, store } => unsafe {
                let res = resolve::<F>(sym)();
                if lean_io_result_is_error(res) {
                    return Some(res);
                }
                let b = lean_io_result_get_value(res);
                match store {
                    Store::None => {}
                    Store::Obj(g) => {
                        lean_mark_persistent(b);
                        *g = b;
                    }
                    Store::U8(g) => *g = lean_unbox(b) as u8,
                    Store::U16(g) => *g = lean_unbox(b) as u16,
                    Store::U32(g) => *g = lean_unbox(b) as u32,
                    Store::U64(g) => *g = lean_unbox_uint64(b),
                    Store::Usize(g) => *g = lean_unbox_usize(b),
                    Store::F32(g) => *g = lean_unbox_float32(b),
                    Store::F64(g) => *g = lean_unbox_float(b),
                }
                lean_dec_ref(res);
            },
            Step::Builtin {
                sym,
                decl,
                kind,
                ordinal,
                key,
            } => match lean_obj::builtin::find_key(key, module, decl, kind, ordinal) {
                Some(e) => {
                    let run = builtin.expect("a module with builtin steps passes its runner");
                    if let Err(err) = run(e) {
                        // SAFETY: `err` is an owned object, the error's value.
                        return Some(unsafe {
                            lean_io_result_mk_error(lean_obj::ffi::into_raw(err))
                        });
                    }
                }
                // SAFETY: `sym` is the registration's init entry (an `IO Unit`).
                None => unsafe {
                    let res = resolve::<F>(sym)();
                    if lean_io_result_is_error(res) {
                        return Some(res);
                    }
                    lean_dec_ref(res);
                },
            },
            // SAFETY: a forcer takes nothing and stores its constant's global.
            Step::Exported(force) => unsafe { force() },
            Step::Boxed { global, value } => {
                use lean_obj::ffi::IntoBoxed;
                let v = lean_obj::ffi::into_raw(match value {
                    Lit::U8(n) => n.into_boxed(),
                    Lit::U16(n) => n.into_boxed(),
                    Lit::U32(n) => n.into_boxed(),
                    Lit::U64(n) => n.into_boxed(),
                    Lit::Usize(n) => n.into_boxed(),
                    Lit::F32(n) => n.into_boxed(),
                    Lit::F64(n) => n.into_boxed(),
                });
                // SAFETY: `v` is an owned object; `global` the constant's global.
                unsafe {
                    lean_mark_persistent(v);
                    *global = v;
                }
            }
            // SAFETY: `store` is the constant's global, of its type (the caller's contract).
            Step::Constant { decl, store } => unsafe {
                if let Store::Obj(g) = store {
                    let v = eval_constant(module, decl);
                    lean_mark_persistent(v);
                    *g = v;
                    continue;
                }
                let bits = eval_constant_bits(module, decl);
                match store {
                    Store::None | Store::Obj(_) => {}
                    Store::U8(g) => *g = bits as u8,
                    Store::U16(g) => *g = bits as u16,
                    Store::U32(g) => *g = bits as u32,
                    Store::U64(g) => *g = bits,
                    Store::Usize(g) => *g = bits as usize,
                    Store::F32(g) => *g = f32::from_bits(bits as u32),
                    Store::F64(g) => *g = f64::from_bits(bits),
                }
            },
        }
    }
    None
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

/// What a program that defers the `Lean` package ([`set_environment_hook`]) runs before it makes an
/// environment of its own or reads every option's declaration.
static ENVIRONMENT_HOOK: OnceLock<fn()> = OnceLock::new();

/// spec 035 FR33: registers what initializes the rest of `Lean` before a program makes an empty
/// environment or reads the options' declarations (which every module's registrations fill); `lake`
/// registers none: its TOML configuration's empty environment needs none of its frontend.
pub fn set_environment_hook(hook: fn()) {
    let _ = ENVIRONMENT_HOOK.set(hook);
}

/// spec 035 FR33: a program is about to make an environment of its own or to read every option's
/// declaration: runs the hook a program that deferred the `Lean` package registered, if any.
pub fn environment_needed() {
    if let Some(hook) = ENVIRONMENT_HOOK.get() {
        hook();
    }
}

/// spec 031 FR85: whether this program deferred Lean's frontend at startup ([`set_frontend_hook`]):
/// what it does lazily (the language server's references) waits for its first use.
pub fn frontend_deferred() -> bool {
    FRONTEND_HOOK.get().is_some()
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

/// An entry of an executable's shim's table of the constants it defines of this library's
/// modules (spec 035 FR10; slean-ir's AOT writes it, `module_constants_table`): the module's
/// name, NUL-terminated (null ends the table), its phase (1: `meta`) and the function computing
/// them, each through its once-cell.
#[repr(C)]
struct ShimConstants {
    module: *const std::ffi::c_char,
    meta: u64,
    compute: Option<unsafe extern "C" fn()>,
}

/// The executable's shim's table (slean-ir's `shim::EXE_SHIM_CONSTANTS`), if the process has an
/// executable's shim: looked up once, as the shim is loaded with the executable.
fn shim_constants_table() -> *const ShimConstants {
    static TABLE: OnceLock<usize> = OnceLock::new();
    *TABLE.get_or_init(|| find_symbol(b"slean_exe_shim_module_constants") as usize)
        as *const ShimConstants
}

/// spec 035 FR10: computes the constants of `module` (of its `meta` phase if `meta`) that the
/// executable's shim defines, once the module's imports are initialized, as Lean's compiled
/// initializer of the module computes its constants then. The shim's own initializer runs only
/// from `lean_initialize`, which a program on `Init` and `Std` never calls, and the program's
/// code reads these constants (`Std.Http.Response.ok`) after initializing its imports.
pub fn run_shim_constants(module: &str, meta: bool) {
    let table = shim_constants_table();
    if table.is_null() {
        return;
    }
    // SAFETY: the shim's table, as its AOT wrote it: entries of `ShimConstants`' layout up to a
    // null name, each name NUL-terminated, each function taking and returning nothing.
    unsafe { run_table(table, module, meta) }
}

/// Runs the functions of the table `e` for `module`'s `meta` phase (or its runtime one).
///
/// # Safety
/// `e` points to entries of [`ShimConstants`] ended by one with a null name, each other name a
/// NUL-terminated string and each function one taking and returning nothing.
unsafe fn run_table(mut e: *const ShimConstants, module: &str, meta: bool) {
    // SAFETY: the caller's contract: every entry read precedes the end marker.
    unsafe {
        while !(*e).module.is_null() {
            let entry = &*e;
            if (entry.meta != 0) == meta
                && std::ffi::CStr::from_ptr(entry.module).to_bytes() == module.as_bytes()
                && let Some(f) = entry.compute
            {
                f();
            }
            e = e.add(1);
        }
    }
}

#[cfg(test)]
mod shim_constants_tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static RUNTIME_RUNS: AtomicUsize = AtomicUsize::new(0);
    static META_RUNS: AtomicUsize = AtomicUsize::new(0);

    unsafe extern "C" fn runtime_constants() {
        RUNTIME_RUNS.fetch_add(1, Ordering::SeqCst);
    }

    unsafe extern "C" fn meta_constants() {
        META_RUNS.fetch_add(1, Ordering::SeqCst);
    }

    /// spec 035 FR10: a module's initializer computes the constants an executable's shim defines
    /// of it, those of its phase only, and no other module's.
    #[test]
    fn shim_constants_run_for_their_module_and_phase() {
        let table = [
            ShimConstants {
                module: c"Std.Http.Data.Response".as_ptr(),
                meta: 0,
                compute: Some(runtime_constants),
            },
            ShimConstants {
                module: c"Std.Http.Data.Response".as_ptr(),
                meta: 1,
                compute: Some(meta_constants),
            },
            ShimConstants {
                module: std::ptr::null(),
                meta: 0,
                compute: None,
            },
        ];
        // SAFETY: a table of that layout, ended by a null name.
        unsafe {
            run_table(table.as_ptr(), "Std.Http.Data.Response", false);
            run_table(table.as_ptr(), "Std.Http.Data", false);
            run_table(table.as_ptr(), "Std.Http.Data.Response.Extra", false);
        }
        assert_eq!(RUNTIME_RUNS.load(Ordering::SeqCst), 1);
        assert_eq!(META_RUNS.load(Ordering::SeqCst), 0);
        // SAFETY: as above.
        unsafe { run_table(table.as_ptr(), "Std.Http.Data.Response", true) };
        assert_eq!(META_RUNS.load(Ordering::SeqCst), 1);
        assert_eq!(RUNTIME_RUNS.load(Ordering::SeqCst), 1);
        // A process without an executable's shim has no table: nothing runs.
        run_shim_constants("Std.Http.Data.Response", false);
        assert_eq!(RUNTIME_RUNS.load(Ordering::SeqCst), 1);
    }
}
