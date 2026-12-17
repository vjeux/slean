//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Meta/Tactic/Grind/EMatchTheorem.lean
crate::builtin_options! {
    namespace "Lean.Meta.Grind";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.EMatchTheorem.3079947196._hygCtx._hyg.4", io, boxed)] init_fn_backward_grind_check_infer_pattern_discrepancy = "backward.grind.checkInferPatternDiscrepancy": Bool = false,
        "check whether old and new pattern inference procedures infer the same pattern";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.EMatchTheorem.1561772625._hygCtx._hyg.4", io, boxed)] init_fn_grind_param_code_action = "grind.param.codeAction": Bool = false,
        "code-action for `grind` parameters";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.EMatchTheorem.3641107727._hygCtx._hyg.4", io, boxed)] init_fn_backward_grind_infer_pattern = "backward.grind.inferPattern": Bool = false,
        "use old E-matching pattern inference";
}
