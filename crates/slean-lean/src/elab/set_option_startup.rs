//! Startup code of `Lean.Elab.SetOption` (`src/Lean/Elab/SetOption.lean`): its
//! `register_builtin_option`'s `initFn`.

crate::builtin_options! {
    namespace "Lean.Elab";
    #[lean_obj::lean_export("_private.Lean.Elab.SetOption.0.Lean.Elab.initFn._@.Lean.Elab.SetOption.1989029226._hygCtx._hyg.4", io, boxed)] init_fn_linter_deprecated_options = "linter.deprecated.options": Bool = true,
        "if true, generate deprecation warnings for deprecated options";
}
