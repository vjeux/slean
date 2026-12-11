//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Widget/Diff.lean
slean_data::builtin_options! {
    namespace "Lean.Widget";
    private "Lean.Widget.Diff";
    init_fn_show_tactic_diff = "showTacticDiff": Bool = true,
        "When true, interactive goals for tactics will be decorated with diffing information. ";
}
