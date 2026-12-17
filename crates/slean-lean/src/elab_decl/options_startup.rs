//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Elab/MutualInductive.lean
crate::builtin_options! {
    namespace "Lean.Elab.Command";
    #[lean_obj::lean_export("_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.initFn._@.Lean.Elab.MutualInductive.3550478639._hygCtx._hyg.4", io, boxed)] init_fn_inductive_auto_promote_indices = "inductive.autoPromoteIndices": Bool = true,
        "Promote indices to parameters in inductive types whenever possible.";
    #[lean_obj::lean_export("_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.initFn._@.Lean.Elab.MutualInductive.723052858._hygCtx._hyg.4", io, boxed)] init_fn_bootstrap_inductive_check_resulting_universe = "bootstrap.inductiveCheckResultingUniverse": Bool = true,
        "by default the `inductive`/`structure` commands report an error if the resulting universe is not zero, but may be zero for some universe parameters. Reason: unless this type is a subsingleton, it is hardly what the user wants since it can only eliminate into `Prop`. In the `Init` package, we define subsingletons, and we use this option to disable the check. This option may be deleted in the future after we improve the validator";
}

// src/Lean/Elab/Structure.lean
crate::builtin_options! {
    namespace "Lean.Elab.Command";
    #[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.initFn._@.Lean.Elab.Structure.4158476._hygCtx._hyg.4", io, boxed)] init_fn_structure_strict_resolution_order = "structure.strictResolutionOrder": Bool = false,
        "if true, require a strict resolution order for structures";
    #[lean_obj::lean_export("_private.Lean.Elab.Structure.0.Lean.Elab.Command.initFn._@.Lean.Elab.Structure.3541201813._hygCtx._hyg.4", io, boxed)] init_fn_structure_diamond_warning = "structureDiamondWarning": Bool = false,
        "if true, enable warnings when a structure has diamond inheritance";
}
