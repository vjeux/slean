//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Elab/Do/Basic.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Do";
    init_fn_experimental_intrinsic = "experimental.intrinsic": Bool = false,
        "acknowledge that the intrinsic verification syntax (the contract clauses of a `def`, the `assert` element, and the `invariant` and `decreasing` clauses of a loop) is experimental and subject to change; `true` silences the warning that each of these forms reports";
}

// src/Lean/Elab/Do/Switch.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Term";
    init_fn_backward_do_legacy = "backward.do.legacy": Bool = false,
        "Use the legacy `do` elaborator instead of the new, extensible implementation.";
}
