//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Meta/Tactic/Grind/EMatchTheorem.lean
slean_data::builtin_options! {
    namespace "Lean.Meta.Grind";
    init_fn_backward_grind_check_infer_pattern_discrepancy = "backward.grind.checkInferPatternDiscrepancy": Bool = false,
        "check whether old and new pattern inference procedures infer the same pattern";
    init_fn_grind_param_code_action = "grind.param.codeAction": Bool = false,
        "code-action for `grind` parameters";
    init_fn_backward_grind_infer_pattern = "backward.grind.inferPattern": Bool = false,
        "use old E-matching pattern inference";
}
