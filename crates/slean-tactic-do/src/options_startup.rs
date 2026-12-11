//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Elab/Tactic/Do/VCGen/Basic.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Tactic.Do";
    init_fn_mvcgen_warning = "mvcgen.warning": Bool = true,
        "this option has no effect; `mvcgen` reports a deprecation warning controlled by `linter.deprecated.syntax`";
}

// src/Lean/Elab/Tactic/VCGen/Frontend.lean
slean_data::builtin_options! {
    namespace "initFn._@.Lean.Elab.Tactic.VCGen.Frontend.2212016760._hygCtx._hyg.4";
    init_fn_experimental_vcgen = "experimental.vcgen": Bool = false,
        "acknowledge that the `vcgen` tactic is experimental and subject to change; `true` silences the warning that each `vcgen` call reports";
}
