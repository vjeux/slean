//! Startup code of grind's submodules' `builtin_initialize registerTraceClass` blocks
//! (`src/Lean/Meta/Tactic/Grind/Injective.lean`, `NormSym.lean`, `Homomorphism.lean`): their
//! `initFn`s, ported from source for the all-Rust link (kernel perf, the all-Rust finish line's
//! init steps).

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "Injective"];
    namespace ["Lean", "Meta", "Grind"];
    init_fn_grind_inj = 3173337487: "grind.inj", false;
    init_fn_grind_inj_assert = 1215188614: "grind.inj.assert", false;
    init_fn_grind_debug_inj = 3941467707: "grind.debug.inj", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "NormSym"];
    namespace ["Lean", "Meta", "Grind"];
    init_fn_grind_norm_sym = 448808965: "grind.norm.sym", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "Homomorphism"];
    namespace ["Lean", "Meta", "Grind", "Homo"];
    init_fn_grind_hom = 3754153130: "grind.hom", false;
    init_fn_grind_hom_pred = 2531264644: "grind.hom.pred", true;
}
