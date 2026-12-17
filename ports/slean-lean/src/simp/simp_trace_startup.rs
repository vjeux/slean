//! Startup code of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp.lean` (Copyright (c) 2020 Microsoft
//! Corporation, Apache 2.0): its `builtin_initialize registerTraceClass` blocks' `initFn`s, ported
//! from source for the all-Rust link (tactics, for elaborator core).

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Simp"];
    namespace ["Lean"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.0.Lean.initFn._@.Lean.Meta.Tactic.Simp.2225316046._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_debug_meta_tactic_simp_congr = 2225316046: "Debug.Meta.Tactic.simp.congr", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.0.Lean.initFn._@.Lean.Meta.Tactic.Simp.337957312._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_debug_meta_tactic_simp = 337957312: "Debug.Meta.Tactic.simp", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.0.Lean.initFn._@.Lean.Meta.Tactic.Simp.4009644764._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_simp_backward_def_eq = 4009644764: "Meta.Tactic.simp.backwardDefEq", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.0.Lean.initFn._@.Lean.Meta.Tactic.Simp.3870689133._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_simp_congr = 3870689133: "Meta.Tactic.simp.congr", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.0.Lean.initFn._@.Lean.Meta.Tactic.Simp.1097110872._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_simp_discharge = 1097110872: "Meta.Tactic.simp.discharge", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.0.Lean.initFn._@.Lean.Meta.Tactic.Simp.1719608285._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_simp = 1719608285: "Meta.Tactic.simp", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.0.Lean.initFn._@.Lean.Meta.Tactic.Simp.793727544._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_simp_ground = 793727544: "Meta.Tactic.simp.ground", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.0.Lean.initFn._@.Lean.Meta.Tactic.Simp.888696210._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_simp_heads = 888696210: "Meta.Tactic.simp.heads", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.0.Lean.initFn._@.Lean.Meta.Tactic.Simp.768544759._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_simp_loop_protection = 768544759: "Meta.Tactic.simp.loopProtection", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.0.Lean.initFn._@.Lean.Meta.Tactic.Simp.581839081._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_simp_num_steps = 581839081: "Meta.Tactic.simp.numSteps", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.0.Lean.initFn._@.Lean.Meta.Tactic.Simp.1156789139._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_simp_rewrite = 1156789139: "Meta.Tactic.simp.rewrite", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.0.Lean.initFn._@.Lean.Meta.Tactic.Simp.1418113237._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_simp_unify = 1418113237: "Meta.Tactic.simp.unify", true;
}
