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

// src/Lean/Elab/Tactic/Lets.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Tactic";
    init_fn_linter_tactic_unused_name = "linter.tactic.unusedName": Bool = true,
        "enable the 'unused name' tactic linter";
}

// src/Lean/Meta/Tactic/SplitIf.lean
slean_data::builtin_options! {
    namespace "Lean.Meta";
    init_fn_backward_split = "backward.split": Bool = true,
        "use the old semantics for the `split` tactic where nested `if-then-else` terms could be simplified too";
}

// src/Lean/Elab/Deriving/BEq.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Deriving.BEq";
    private "Lean.Elab.Deriving.BEq";
    init_fn_deriving_beq_threshold = "deriving.beq.linear_construction_threshold": Nat = 10,
        "If the inductive data type has this many or more constructors, use a different implementation for implementing `BEq` that avoids the quadratic code size produced by the default implementation.\n\nThe alternative construction compiles to less efficient code in some cases, so by default it is only used for inductive types with 10 or more constructors.";
}

// src/Lean/Elab/Deriving/DecEq.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Deriving.DecEq";
    private "Lean.Elab.Deriving.DecEq";
    init_fn_deriving_dec_eq_threshold = "deriving.decEq.linear_construction_threshold": Nat = 10,
        "If the inductive data type has this many or more constructors, use a different implementation for deciding equality that avoids the quadratic code size produced by the default implementation.\n\nThe alternative construction compiles to less efficient code in some cases, so by default it is only used for inductive types with 10 or more constructors.";
}

// src/Lean/Elab/Deriving/Ord.lean (outside any namespace)
slean_data::builtin_options! {
    namespace "";
    private "Lean.Elab.Deriving.Ord";
    init_fn_deriving_ord_threshold = "deriving.ord.linear_construction_threshold": Nat = 10,
        "If the inductive data type has this many or more constructors, use a different implementation for implementing `Ord` that avoids the quadratic code size produced by the default implementation.\n\nThe alternative construction compiles to less efficient code in some cases, so by default it is only used for inductive types with 10 or more constructors.";
}

// src/Lean/Elab/Tactic/RCases.lean (`public register_option`)
slean_data::builtin_options! {
    namespace "Lean.Elab.Tactic.RCases";
    init_fn_linter_unused_rcases_pattern = "linter.unusedRCasesPattern": Bool = true,
        "enable the 'unused rcases pattern' linter";
}

// src/Lean/Meta/Tactic/Intro.lean
slean_data::builtin_options! {
    namespace "Lean.Meta";
    init_fn_tactic_hygienic = "tactic.hygienic": Bool = true,
        "make sure tactics are hygienic";
}
