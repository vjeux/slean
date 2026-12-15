//! Startup code of `Lean.Elab.SetOption` (`src/Lean/Elab/SetOption.lean`): its
//! `register_builtin_option`'s `initFn`.

slean_data::builtin_options! {
    namespace "Lean.Elab";
    init_fn_linter_deprecated_options = "linter.deprecated.options": Bool = true,
        "if true, generate deprecation warnings for deprecated options";
}
