//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Meta/Basic.lean
slean_data::builtin_options! {
    namespace "Lean.Meta";
    init_fn_max_synth_pending_depth = "maxSynthPendingDepth": Nat = 1,
        "maximum number of nested `synthPending` invocations. When resolving unification constraints, pending type class problems may need to be synthesized. These type class problems may create new unification constraints that again require solving new type class problems. This option puts a threshold on how many nested problems are created.";
}

// src/Lean/Meta/Coe.lean
slean_data::builtin_options! {
    namespace "Lean.Meta";
    init_fn_auto_lift = "autoLift": Bool = true,
        "Insert monadic lifts (i.e., `liftM` and coercions) when needed.";
}

// src/Lean/Meta/Injective.lean
slean_data::builtin_options! {
    namespace "Lean.Meta";
    init_fn_gen_injectivity = "genInjectivity": Bool = true,
        "generate injectivity theorems for inductive datatype constructors. Temporarily (for bootstrapping reasons) also controls the generation of the\n    `ctorIdx` definition.";
}

// src/Lean/Meta/Instances.lean
slean_data::builtin_options! {
    namespace "Lean.Meta";
    init_fn_synth_instance_check_synth_order = "synthInstance.checkSynthOrder": Bool = true,
        "check that instances do not introduce metavariable in non-out-params";
}

// src/Lean/Meta/TryThis.lean
slean_data::builtin_options! {
    namespace "Lean.Meta.Tactic.TryThis";
    init_fn_format_input_width = "format.inputWidth": Nat = 100,
        "ideal input width";
}
