//! Startup code of `Lean.CoreM` (src/Lean/CoreM.lean): its `register_builtin_option`s, its
//! `registerTraceClass` initializers, `compileDeclsRef`'s and `checkDeprecatedAtRef`'s. Ported by
//! compiler-ir (elab-do's init steps, the coordinator's finish-line split).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.CoreM.0.Lean.initFn._@.Lean.CoreM.3719377344._hygCtx._hyg.4", io, boxed)] init_fn_diagnostics = "diagnostics": Bool = false,
        "collect diagnostic information";
    #[lean_obj::lean_export("_private.Lean.CoreM.0.Lean.initFn._@.Lean.CoreM.1504562188._hygCtx._hyg.4", io, boxed)] init_fn_diagnostics_threshold = "diagnostics.threshold": Nat = 20,
        "only diagnostic counters above this threshold are reported by the definitional equality";
    #[lean_obj::lean_export("_private.Lean.CoreM.0.Lean.initFn._@.Lean.CoreM.1276945831._hygCtx._hyg.4", io, boxed)] init_fn_max_heartbeats = "maxHeartbeats": Nat = 200000,
        "maximum amount of heartbeats per command. A heartbeat is number of (small) memory allocations (in thousands), 0 means no limit";
    #[lean_obj::lean_export("_private.Lean.CoreM.0.Lean.initFn._@.Lean.CoreM.2159144449._hygCtx._hyg.4", io, boxed)] init_fn_elab_async = "Elab.async": Bool = false,
        "perform elaboration using multiple threads where possible\n\nThis option defaults to `false` but (when not explicitly set) is overridden to `true` in the Lean language server and cmdline. Metaprogramming users driving elaboration directly via e.g. `Lean.Elab.Command.elabCommandTopLevel` can opt into asynchronous elaboration by setting this option but then are responsible for processing messages and other data not only in the resulting command state but also from async tasks in `Lean.Command.Context.snap?` and `Lean.Command.State.snapshotTasks`.";
    #[lean_obj::lean_export("_private.Lean.CoreM.0.Lean.initFn._@.Lean.CoreM.4053927728._hygCtx._hyg.4", io, boxed)] init_fn_elab_in_server = "Elab.inServer": Bool = false,
        "true if elaboration is being run inside the Lean language server\n\nThis option is set by the file worker and should not be modified otherwise.";
    #[lean_obj::lean_export("_private.Lean.CoreM.0.Lean.initFn._@.Lean.CoreM.652821380._hygCtx._hyg.4", io, boxed)] init_fn_internal_cmdline_snapshots = "internal.cmdlineSnapshots": Bool = false,
        "reduce information stored in snapshots to the minimum necessary for the cmdline driver: diagnostics per command and final full snapshot";
}

crate::builtin_options! {
    namespace "Lean.Core";
    #[lean_obj::lean_export("_private.Lean.CoreM.0.Lean.Core.initFn._@.Lean.CoreM.2405441116._hygCtx._hyg.4", io, boxed)] init_fn_debug_module_name_at_timeout = "debug.moduleNameAtTimeout": Bool = true,
        "include module name in deterministic timeout error messages.\nRemark: we set this option to false to increase the stability of our test suite";
    #[lean_obj::lean_export("_private.Lean.CoreM.0.Lean.Core.initFn._@.Lean.CoreM.768847207._hygCtx._hyg.4", io, boxed)] init_fn_stderr_as_messages = "stderrAsMessages": Bool = true,
        "(server) capture output to the Lean stderr channel (such as from `dbg_trace`) during elaboration of a command as a diagnostic message";
}

/// The `initFn` of hygiene context `ctx` (`_private.Lean.CoreM.0.<ns>.initFn._@.Lean.CoreM.<ctx>.
/// _hygCtx._hyg.2`), a trace class's `ref`.
fn init_fn_name(ns: &[&str], ctx: u64) -> lean_types::init::prelude::Name {
    crate::core::rt::names::hygienic_private_name(&["Lean", "CoreM"], ns, ctx, 2)
}

/// `builtin_initialize registerTraceClass `diagnostics`.
#[lean_obj::lean_export(
    "_private.Lean.CoreM.0.Lean.initFn._@.Lean.CoreM.1205073392._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_diagnostics() -> Result<Obj, IoError> {
    crate::core::rt::trace::register_trace_classes(
        &[(name!("diagnostics"), false)],
        init_fn_name(&["Lean", "initFn"], 1205073392),
    )
}

/// `builtin_initialize registerTraceClass `Kernel` (`namespace Lean.Core`).
#[lean_obj::lean_export(
    "_private.Lean.CoreM.0.Lean.Core.initFn._@.Lean.CoreM.3777671385._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_kernel() -> Result<Obj, IoError> {
    crate::core::rt::trace::register_trace_classes(
        &[(name!("Kernel"), false)],
        init_fn_name(&["Lean", "Core", "initFn"], 3777671385),
    )
}

/// `builtin_initialize registerTraceClass `Elab.async; registerTraceClass `Elab.block`.
#[lean_obj::lean_export(
    "_private.Lean.CoreM.0.Lean.initFn._@.Lean.CoreM.660971656._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_elab_async() -> Result<Obj, IoError> {
    crate::core::rt::trace::register_trace_classes(
        &[(name!("Elab.async"), false), (name!("Elab.block"), false)],
        init_fn_name(&["Lean", "initFn"], 660971656),
    )
}

lean_obj::import! {
    /// `compileDeclsRef`'s initial value (`initFn._lam_0`) as a closure.
    pap fn compile_decls_uninit_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_CoreM_0__Lean_initFn___lam__0_00___x40_Lean_CoreM_1231651494____hygCtx___hyg_2____boxed" / 5;
    fn st_mk_ref(v: Obj) -> Obj = "lean_st_mk_ref";
}

/// `builtin_initialize compileDeclsRef : IO.Ref (Array Name → Options → CoreM Unit) ← IO.mkRef
/// (fun _ _ => throwError m!"call to compileDecls with uninitialized compileDeclsRef")` (the
/// compiler sets the ref at its own initialization).
#[lean_obj::lean_export(
    "_private.Lean.CoreM.0.Lean.initFn._@.Lean.CoreM.1231651494._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_compile_decls_ref() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    Ok(st_mk_ref(compile_decls_uninit_pap().into_obj()))
}

/// `compileDeclsRef`'s initial value (`initFn._lam_0`): the error a `compileDecls` before the
/// compiler's initialization gets.
#[lean_obj::lean_export(
    "_private.Lean.CoreM.0.Lean.initFn._lam_0._@.Lean.CoreM.1231651494._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_compile_decls_uninit(
    m: &mut lean_types::monad::CoreM<'_>,
    _decl_names: &Obj,
    _opts: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::core::rt::monad_env::throw_error(
        m,
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
            "call to compileDecls with uninitialized compileDeclsRef",
        )),
    )
}

lean_obj::import! {
    /// `checkDeprecatedAtRef`'s initial value (`Core.initFn._lam_0`) as a closure.
    pap fn check_deprecated_at_noop_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_CoreM_0__Lean_Core_initFn___lam__0_00___x40_Lean_CoreM_671519807____hygCtx___hyg_2____boxed" / 5;
}

lean_obj::global! {
    /// `Core.checkDeprecatedAtRef : IO.Ref (Syntax → Name → CoreM Unit)`.
    pub static CHECK_DEPRECATED_AT_REF: Obj = "l_Lean_Core_checkDeprecatedAtRef";
}

/// `builtin_initialize checkDeprecatedAtRef : IO.Ref (Syntax → Name → CoreM Unit) ← IO.mkRef
/// fun _ _ => pure ()` (`Lean.Linter.Deprecated` sets the ref at its own initialization, which
/// breaks the import cycle: the modules it imports can report deprecated constants).
#[lean_obj::lean_export(
    "_private.Lean.CoreM.0.Lean.Core.initFn._@.Lean.CoreM.671519807._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_check_deprecated_at_ref() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    Ok(st_mk_ref(check_deprecated_at_noop_pap().into_obj()))
}

/// `checkDeprecatedAtRef`'s initial value (`Core.initFn._lam_0`): `fun _ _ => pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.CoreM.0.Lean.Core.initFn._lam_0._@.Lean.CoreM.671519807._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_check_deprecated_at_noop(
    _m: &mut lean_types::monad::CoreM<'_>,
    _ref: &Obj,
    _decl_name: &Obj,
) -> Result<(), lean_types::lean::exception::Exception> {
    Ok(())
}
