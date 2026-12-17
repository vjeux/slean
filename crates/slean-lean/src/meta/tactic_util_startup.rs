//! Startup code of `Lean.Meta.Tactic.Util` (`src/Lean/Meta/Tactic/Util.lean`): its
//! `register_builtin_option`s' `initFn`s and `Meta.Tactic`'s trace class. With the module's ports
//! in this crate (they were slean-tactic's, spec 016 FR58).

crate::builtin_options! {
    namespace "Lean.Meta";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Util.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Util.2566314605._hygCtx._hyg.4", io, boxed)] init_fn_debug_terminal_tactics_as_sorry = "debug.terminalTacticsAsSorry": Bool = false,
        "when enabled, terminal tactics such as `grind` and `omega` are replaced with `sorry`. Useful for debugging and fixing bootstrapping issues";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Util.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Util.3824588779._hygCtx._hyg.4", io, boxed)] init_fn_tactic_skip_assigned_instances = "tactic.skipAssignedInstances": Bool = true,
        "in the `rw` and `simp` tactics, if an instance implicit argument is assigned, do not try to synthesize instance.";
}

/// `builtin_initialize registerTraceClass `Meta.Tactic` (`namespace Lean.Meta`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Util.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Util.1901113268._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_meta_tactic_trace_class()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "Util"],
        &["Lean", "Meta", "initFn"],
        1901113268,
        2,
    );
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::core::rt::names::name(&["Meta", "Tactic"])).into_inner(),
        false,
        r,
    )
}
