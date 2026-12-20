//! Startup code of grind's submodules' `builtin_initialize registerTraceClass` blocks
//! (`src/Lean/Meta/Tactic/Grind/Injective.lean`, `Attr.lean`, `Homomorphism.lean`): their
//! `initFn`s, ported from source for the all-Rust link (kernel perf, the all-Rust finish line's
//! init steps).

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "Injective"];
    namespace ["Lean", "Meta", "Grind"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Injective.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Injective.3173337487._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_inj = 3173337487: "grind.inj", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Injective.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Injective.1215188614._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_inj_assert = 1215188614: "grind.inj.assert", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Injective.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Injective.3941467707._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_inj = 3941467707: "grind.debug.inj", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "Attr"];
    namespace ["Lean", "Meta", "Grind"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Attr.448808965._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_norm_sym = 448808965: "grind.norm.sym", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "Homomorphism"];
    namespace ["Lean", "Meta", "Grind", "Homo"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.initFn._@.Lean.Meta.Tactic.Grind.Homomorphism.3754153130._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_hom = 3754153130: "grind.hom", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.initFn._@.Lean.Meta.Tactic.Grind.Homomorphism.2531264644._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_hom_pred = 2531264644: "grind.hom.pred", true;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "Relevance"];
    namespace ["Lean", "Meta", "Grind"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Relevance.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Relevance.2530342220._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_relevance = 2530342220: "grind.relevance", false;
}
