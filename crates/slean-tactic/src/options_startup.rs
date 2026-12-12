//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Elab/Tactic/Induction.lean
slean_data::builtin_options! {
    namespace "Lean";
    init_fn_tactic_custom_eliminators = "tactic.customEliminators": Bool = true,
        "enable using custom eliminators in the `induction` and `cases` tactics defined using the `@[induction_eliminator]` and `@[cases_eliminator]` attributes";
}

slean_data::builtin_options! {
    namespace "Lean.Elab.Tactic";
    private "Lean.Elab.Tactic.Induction";
    init_fn_tactic_fun_induction_unfolding = "tactic.fun_induction.unfolding": Bool = true,
        "if set to `true`, then `fun_induction` and `fun_cases` will use the \"unfolding functional induction (resp. cases) principle\" (`….induct_unfolding`/`….fun_cases_unfolding`), which will attempt to replace the function goal of interest in the goal with the appropriate right-hand-side in each case. If `false`, the regular \"functional induction principle\" (`….induct`/`….fun_cases`) is used.";
}

// src/Lean/Meta/Tactic/SplitIf.lean
slean_data::builtin_options! {
    namespace "Lean.Meta";
    init_fn_backward_split = "backward.split": Bool = true,
        "use the old semantics for the `split` tactic where nested `if-then-else` terms could be simplified too";
}
