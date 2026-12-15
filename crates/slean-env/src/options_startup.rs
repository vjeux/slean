//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/AddDecl.lean
slean_data::builtin_options! {
    namespace "Lean";
    init_fn_warn_sorry = "warn.sorry": Bool = true,
        "warn about uses of `sorry` in declarations added to the environment";
}

// src/Lean/DeprecatedModule.lean
slean_data::builtin_options! {
    namespace "Lean";
    init_fn_linter_deprecated_module = "linter.deprecated.module": Bool = true,
        "if true, generate warnings when importing deprecated modules";
}

// src/Lean/Hygiene.lean
slean_data::builtin_options! {
    namespace "Lean";
    init_fn_pp_sanitize_names = "pp.sanitizeNames": Bool = true,
        "add suffix to shadowed/inaccessible variables when pretty printing";
}

// src/Lean/ReducibilityAttrs.lean
slean_data::builtin_options! {
    namespace "Lean";
    init_fn_allow_unsafe_reducibility = "allowUnsafeReducibility": Bool = false,
        "enables users to modify the reducibility settings for declarations even when such changes are deemed potentially hazardous. For example, `simp` and type class resolution maintain term indices where reducible declarations are expanded.";
}
