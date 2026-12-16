//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Elab/Tactic/Try.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Tactic";
    init_fn_debug_tactic_try_only_user_suggestions = "debug.tactic.try.onlyUserSuggestions": Bool = false,
        "if set, `try?` skips its built-in suggestion branches (simple, simp, grind, simp_all, induction/fun_induction, exact?) and only runs tactics produced by user-registered `@[try_suggestion]` generators. Primarily intended for tests that want to exercise the `try?` machinery without paying for library search and other expensive default branches.";
}

// src/Lean/Elab/Tactic/Rwa.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Tactic";
    init_fn_linter_unnecessary_rwa = "linter.unnecessaryRwa": Bool = true,
        "enable the unnecessary `rwa` linter";
}

// src/Lean/Elab/Tactic/Simpa.lean
slean_data::builtin_options! {
    namespace "Lean";
    init_fn_linter_unnecessary_simpa = "linter.unnecessarySimpa": Bool = true,
        "enable the 'unnecessary simpa' linter";
}

// src/Lean/Meta/Tactic/Cbv/Main.lean
slean_data::builtin_options! {
    namespace "Lean.Meta.Tactic.Cbv";
    init_fn_cbv_warning = "cbv.warning": Bool = false,
        "When enabled, displays a warning that the `cbv` tactic is being used.";
    init_fn_cbv_max_steps = "cbv.maxSteps": Nat = 100_000,
        "Controls the maximum number of steps for the `cbv` tactic.";
}
