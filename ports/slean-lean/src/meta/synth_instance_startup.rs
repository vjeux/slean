//! Startup code of `Lean.Meta.SynthInstance` (`src/Lean/Meta/SynthInstance.lean`): its
//! `register_builtin_option` blocks' `initFn`s (each registers the option and returns it; `ref :=
//! decl_name%`, the option's `Lean.Meta.…` constant) and its trace classes'. Ported by compiler-ir
//! for elaborator core (the coordinator's startup work).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Option as LeanOption;
use lean_types::lean::meta::basic::ConfigApi as _;

/// The option's name and its `decl_name%`, in `namespace Lean.Meta`.
fn option(
    name: &str,
) -> (
    lean_types::init::prelude::Name,
    lean_types::init::prelude::Name,
) {
    let parts: Vec<&str> = name.split('.').collect();
    let mut r = vec!["Lean", "Meta"];
    r.extend_from_slice(&parts);
    (
        crate::core::rt::names::name(&parts),
        crate::core::rt::names::name(&r),
    )
}

/// `register_builtin_option synthInstance.maxHeartbeats : Nat`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.SynthInstance.0.Lean.Meta.initFn._@.Lean.Meta.SynthInstance.2211077559._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_synth_instance_max_heartbeats() -> Result<LeanOption<Obj>, IoError> {
    let (n, r) = option("synthInstance.maxHeartbeats");
    crate::data::data::options::register_builtin_nat_option(
        n,
        lean_obj::Nat::from_u64(20000),
        "maximum amount of heartbeats per typeclass resolution problem. A heartbeat is number of (small) memory allocations (in thousands), 0 means no limit",
        r,
    )
}

/// `register_builtin_option debug.synthInstance.checkCacheHits : Bool`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.SynthInstance.0.Lean.Meta.initFn._@.Lean.Meta.SynthInstance.3057115917._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_debug_synth_instance_check_cache_hits() -> Result<LeanOption<Obj>, IoError> {
    let (n, r) = option("debug.synthInstance.checkCacheHits");
    crate::data::data::options::register_builtin_bool_option(
        n,
        false,
        "differentially validate type class resolution cache hits: rerun every served query and panic if the result differs from the cached one, which means a dependency of the entry was not recorded (roughly doubles resolution cost)",
        r,
    )
}

/// `register_builtin_option synthInstance.maxSize : Nat`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.SynthInstance.0.Lean.Meta.initFn._@.Lean.Meta.SynthInstance.3124109062._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_synth_instance_max_size() -> Result<LeanOption<Obj>, IoError> {
    let (n, r) = option("synthInstance.maxSize");
    crate::data::data::options::register_builtin_nat_option(
        n,
        lean_obj::Nat::from_u64(128),
        "maximum number of instances used to construct a solution in the type class instance synthesis procedure",
        r,
    )
}

/// `register_builtin_option backward.synthInstance.canonInstances : Bool`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.SynthInstance.0.Lean.Meta.initFn._@.Lean.Meta.SynthInstance.2310057804._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_backward_synth_instance_canon_instances() -> Result<LeanOption<Obj>, IoError> {
    let (n, r) = option("backward.synthInstance.canonInstances");
    crate::data::data::options::register_builtin_bool_option(
        n,
        true,
        "use optimization that relies on 'morally canonical' instances during type class resolution",
        r,
    )
}

/// `register_builtin_option trace.Meta.synthInstance : Bool`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.SynthInstance.0.Lean.Meta.initFn._@.Lean.Meta.SynthInstance.1805915400._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_trace_meta_synth_instance() -> Result<LeanOption<Obj>, IoError> {
    let (n, r) = option("trace.Meta.synthInstance");
    crate::data::data::options::register_builtin_bool_option(
        n,
        false,
        "track the backtracking attempt to synthesize type class instances",
        r,
    )
}

/// The module's `builtin_initialize registerTraceClass …` block: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.SynthInstance.0.Lean.Meta.initFn._@.Lean.Meta.SynthInstance.1794694641._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_classes() -> Result<Obj, IoError> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "SynthInstance"],
        &["Lean", "Meta", "initFn"],
        1794694641,
        2,
    );
    for (class, inherited) in [
        ("Meta.synthPending", false),
        ("Meta.synthInstance.apply", true),
        ("Meta.synthInstance.instances", true),
        ("Meta.synthInstance.tryResolve", true),
        ("Meta.synthInstance.answer", true),
        ("Meta.synthInstance.resume", true),
        ("Meta.synthInstance.unusedArgs", false),
        ("Meta.synthInstance.newAnswer", false),
        ("Meta.synthInstance.cache", false),
    ] {
        let parts: Vec<&str> = class.split('.').collect();
        crate::data::util::trace::register_trace_class(
            lean_obj::Shared::new(crate::core::rt::names::name(&parts)).into_inner(),
            inherited,
            r.clone(),
        )?;
    }
    Ok(Obj::boxed(0))
}

/// `private def synthInstanceConfig : Config := { isDefEqStuckEx := true, transparency :=
/// .instances, foApprox := true, ctxApprox := true, constApprox := false, univApprox := false }`
/// (own constant, spec 002 FR16): the other fields at `Meta.Config`'s defaults.
#[lean_obj::lean_export(
    "_private.Lean.Meta.SynthInstance.0.Lean.Meta.synthInstanceConfig",
    module = "Lean.Meta.SynthInstance"
)]
pub fn synth_instance_config() -> lean_types::lean::meta::basic::Config {
    use lean_types::init::meta_types::{EtaStructMode, TransparencyMode};
    use lean_types::lean::meta::basic::{Config, ProjReductionKind};
    static C: lean_obj::LeanLazy<Config> = lean_obj::LeanLazy::new(|| {
        lean_types::lean::meta::basic::Config::mk(
            true,  // foApprox
            true,  // ctxApprox
            false, // quasiPatternApprox
            false, // constApprox
            true,  // isDefEqStuckEx
            true,  // unificationHints
            true,  // proofIrrelevance
            false, // assignSyntheticOpaque
            true,  // offsetCnstrs
            TransparencyMode::Instances,
            EtaStructMode::All,
            false, // univApprox
            true,  // iota
            true,  // beta
            ProjReductionKind::YesWithDelta,
            true,  // zeta
            true,  // zetaDelta
            true,  // zetaUnused
            true,  // zetaHave
            false, // canUnfoldPredicateConfig := .default
            true,  // stringLitToCtor
        )
    });
    C.get().clone()
}

/// `Lean.Meta.Instances`' `private def warnClassDefReducibility : Lean.Option Bool := { defValue :=
/// true, name := `warn.classDefReducibility }` (own constant, spec 002 FR16; the option is
/// registered in `Lean.Elab.MutualDef`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Instances.0.Lean.Meta.warnClassDefReducibility",
    module = "Lean.Meta.Instances"
)]
pub fn warn_class_def_reducibility()
-> lean_types::lean::data::options::Option<lean_types::Boxed<bool>> {
    use lean_types::BoxedApi as _;
    use lean_types::lean::data::options::{Option as LeanOption, OptionApi as _};
    static O: lean_obj::LeanLazy<LeanOption<lean_types::Boxed<bool>>> =
        lean_obj::LeanLazy::new(|| {
            LeanOption::mk(
                crate::core::rt::names::name(&["warn", "classDefReducibility"]),
                lean_types::Boxed::new(true),
            )
        });
    O.get().clone()
}
