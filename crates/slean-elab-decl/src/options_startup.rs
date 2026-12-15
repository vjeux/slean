//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Elab/MutualInductive.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Command";
    init_fn_inductive_auto_promote_indices = "inductive.autoPromoteIndices": Bool = true,
        "Promote indices to parameters in inductive types whenever possible.";
    init_fn_bootstrap_inductive_check_resulting_universe = "bootstrap.inductiveCheckResultingUniverse": Bool = true,
        "by default the `inductive`/`structure` commands report an error if the resulting universe is not zero, but may be zero for some universe parameters. Reason: unless this type is a subsingleton, it is hardly what the user wants since it can only eliminate into `Prop`. In the `Init` package, we define subsingletons, and we use this option to disable the check. This option may be deleted in the future after we improve the validator";
}

// src/Lean/Elab/Structure.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Command";
    init_fn_structure_strict_resolution_order = "structure.strictResolutionOrder": Bool = false,
        "if true, require a strict resolution order for structures";
    init_fn_structure_diamond_warning = "structureDiamondWarning": Bool = false,
        "if true, enable warnings when a structure has diamond inheritance";
}
