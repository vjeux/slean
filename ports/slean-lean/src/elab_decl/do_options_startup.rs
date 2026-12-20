//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Elab/Do/Basic.lean
crate::builtin_options! {
    namespace "Lean.Elab.Do";
    #[lean_obj::lean_export("_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.initFn._@.Lean.Elab.Do.Basic.1279554676._hygCtx._hyg.4", io, boxed)] init_fn_debug_do_eager_abstraction = "debug.do.eagerAbstraction": Bool = false,
        "(do elaborator) abstract every continuation of a `do` block eagerly with `mkLambdaFVars`, also when it contains metavariables. This is for debugging only: terms printed during elaboration then show continuation bodies instead of delayed-assigned metavariables, but elaboration time grows quadratically or cubically with the length of the block";
    #[lean_obj::lean_export("_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.initFn._@.Lean.Elab.Do.Basic.1863261354._hygCtx._hyg.4", io, boxed)] init_fn_experimental_intrinsic = "experimental.intrinsic": Bool = false,
        "acknowledge that the intrinsic verification syntax (the contract clauses of a `def`, the `assert` element, and the `invariant` and `decreasing` clauses of a loop) is experimental and subject to change; `true` silences the warning that each of these forms reports";
}

// src/Lean/Elab/Do/Switch.lean
crate::builtin_options! {
    namespace "Lean.Elab.Term";
    #[lean_obj::lean_export("_private.Lean.Elab.Do.Switch.0.Lean.Elab.Term.initFn._@.Lean.Elab.Do.Switch.1835640568._hygCtx._hyg.4", io, boxed)] init_fn_backward_do_legacy = "backward.do.legacy": Bool = false,
        "Use the legacy `do` elaborator instead of the new, extensible implementation.";
}
