//! Startup code of `Lean.CoreM` (src/Lean/CoreM.lean): its `register_builtin_option`s, its
//! `registerTraceClass` initializers and `compileDeclsRef`'s. Ported by compiler-ir (elab-do's
//! init steps, the coordinator's finish-line split).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

slean_data::builtin_options! {
    namespace "Lean";
    init_fn_diagnostics = "diagnostics": Bool = false,
        "collect diagnostic information";
    init_fn_diagnostics_threshold = "diagnostics.threshold": Nat = 20,
        "only diagnostic counters above this threshold are reported by the definitional equality";
    init_fn_max_heartbeats = "maxHeartbeats": Nat = 200000,
        "maximum amount of heartbeats per command. A heartbeat is number of (small) memory allocations (in thousands), 0 means no limit";
    init_fn_elab_async = "Elab.async": Bool = false,
        "perform elaboration using multiple threads where possible\n\nThis option defaults to `false` but (when not explicitly set) is overridden to `true` in the Lean language server and cmdline. Metaprogramming users driving elaboration directly via e.g. `Lean.Elab.Command.elabCommandTopLevel` can opt into asynchronous elaboration by setting this option but then are responsible for processing messages and other data not only in the resulting command state but also from async tasks in `Lean.Command.Context.snap?` and `Lean.Command.State.snapshotTasks`.";
    init_fn_elab_in_server = "Elab.inServer": Bool = false,
        "true if elaboration is being run inside the Lean language server\n\nThis option is set by the file worker and should not be modified otherwise.";
    init_fn_internal_cmdline_snapshots = "internal.cmdlineSnapshots": Bool = false,
        "reduce information stored in snapshots to the minimum necessary for the cmdline driver: diagnostics per command and final full snapshot";
}

slean_data::builtin_options! {
    namespace "Lean.Core";
    init_fn_debug_module_name_at_timeout = "debug.moduleNameAtTimeout": Bool = true,
        "include module name in deterministic timeout error messages.\nRemark: we set this option to false to increase the stability of our test suite";
    init_fn_stderr_as_messages = "stderrAsMessages": Bool = true,
        "(server) capture output to the Lean stderr channel (such as from `dbg_trace`) during elaboration of a command as a diagnostic message";
}

/// The `initFn` of hygiene context `ctx` (`_private.Lean.CoreM.0.<ns>.initFn._@.Lean.CoreM.<ctx>.
/// _hygCtx._hyg.2`), a trace class's `ref`.
fn init_fn_name(ns: &[&str], ctx: u64) -> lean_types::init::prelude::Name {
    slean_core::rt::names::hygienic_private_name(&["Lean", "CoreM"], ns, ctx, 2)
}

/// `builtin_initialize registerTraceClass `diagnostics`.
pub fn init_fn_trace_diagnostics() -> Result<Obj, IoError> {
    slean_core::rt::trace::register_trace_classes(
        &[("diagnostics", false)],
        init_fn_name(&["Lean", "initFn"], 1205073392),
    )
}

/// `builtin_initialize registerTraceClass `Kernel` (`namespace Lean.Core`).
pub fn init_fn_trace_kernel() -> Result<Obj, IoError> {
    slean_core::rt::trace::register_trace_classes(
        &[("Kernel", false)],
        init_fn_name(&["Lean", "Core", "initFn"], 3777671385),
    )
}

/// `builtin_initialize registerTraceClass `Elab.async; registerTraceClass `Elab.block`.
pub fn init_fn_trace_elab_async() -> Result<Obj, IoError> {
    slean_core::rt::trace::register_trace_classes(
        &[("Elab.async", false), ("Elab.block", false)],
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
pub fn init_fn_compile_decls_ref() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    Ok(st_mk_ref(compile_decls_uninit_pap().into_obj()))
}

/// `compileDeclsRef`'s initial value (`initFn._lam_0`): the error a `compileDecls` before the
/// compiler's initialization gets.
pub fn init_fn_compile_decls_uninit(
    m: &mut lean_types::monad::CoreM<'_>,
    _decl_names: &Obj,
    _opts: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    slean_core::rt::monad_env::throw_error(
        m,
        slean_data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
            "call to compileDecls with uninitialized compileDeclsRef",
        )),
    )
}
