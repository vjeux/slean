//! Startup code of `Lean.Meta.SynthInstance` (`src/Lean/Meta/SynthInstance.lean`): its
//! `register_builtin_option` blocks' `initFn`s (each registers the option and returns it; `ref :=
//! decl_name%`, the option's `Lean.Meta.…` constant) and its trace classes'. Ported by compiler-ir
//! for elaborator core (the coordinator's startup work).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Option as LeanOption;
use slean_base::names::NameLit;

/// The option's name and its `decl_name%`, in `namespace Lean.Meta`.
fn option(
    name: NameLit,
) -> (
    lean_types::init::prelude::Name,
    lean_types::init::prelude::Name,
) {
    let of_lean = lean_types::names::append(lean_name!("Lean.Meta"), name);
    (crate::data::names::of(name), of_lean)
}

/// `register_builtin_option synthInstance.maxHeartbeats : Nat`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.SynthInstance.0.Lean.Meta.initFn._@.Lean.Meta.SynthInstance.2211077559._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_synth_instance_max_heartbeats() -> Result<LeanOption<Obj>, IoError> {
    let (n, r) = option(name!("synthInstance.maxHeartbeats"));
    crate::data::data::options::register_builtin_nat_option(
        n,
        lean_obj::Nat::from_u64(20000),
        "maximum amount of heartbeats per typeclass resolution problem. A heartbeat is number of (small) memory allocations (in thousands), 0 means no limit",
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
    let (n, r) = option(name!("synthInstance.maxSize"));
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
    let (n, r) = option(name!("backward.synthInstance.canonInstances"));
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
    let (n, r) = option(name!("trace.Meta.synthInstance"));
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
    let classes = [
        (name!("Meta.synthPending"), false),
        (name!("Meta.synthInstance.apply"), true),
        (name!("Meta.synthInstance.instances"), true),
        (name!("Meta.synthInstance.tryResolve"), true),
        (name!("Meta.synthInstance.answer"), true),
        (name!("Meta.synthInstance.resume"), true),
        (name!("Meta.synthInstance.unusedArgs"), false),
        (name!("Meta.synthInstance.newAnswer"), false),
        (name!("Meta.synthInstance.cache"), false),
    ];
    crate::core::rt::trace::register_trace_classes(&classes, r)
}
