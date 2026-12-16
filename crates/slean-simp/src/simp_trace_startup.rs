//! Startup code of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp.lean` (Copyright (c) 2020 Microsoft
//! Corporation, Apache 2.0): its `builtin_initialize registerTraceClass` blocks' `initFn`s, ported
//! from source for the all-Rust link (tactics, for elaborator core).

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Simp"];
    namespace ["Lean"];
    init_fn_debug_meta_tactic_simp_congr = 2225316046: "Debug.Meta.Tactic.simp.congr", true;
    init_fn_debug_meta_tactic_simp = 337957312: "Debug.Meta.Tactic.simp", false;
    init_fn_meta_tactic_simp_backward_def_eq = 4009644764: "Meta.Tactic.simp.backwardDefEq", true;
    init_fn_meta_tactic_simp_congr = 3870689133: "Meta.Tactic.simp.congr", true;
    init_fn_meta_tactic_simp_discharge = 1097110872: "Meta.Tactic.simp.discharge", true;
    init_fn_meta_tactic_simp = 1719608285: "Meta.Tactic.simp", false;
    init_fn_meta_tactic_simp_ground = 793727544: "Meta.Tactic.simp.ground", true;
    init_fn_meta_tactic_simp_heads = 888696210: "Meta.Tactic.simp.heads", false;
    init_fn_meta_tactic_simp_loop_protection = 768544759: "Meta.Tactic.simp.loopProtection", true;
    init_fn_meta_tactic_simp_num_steps = 581839081: "Meta.Tactic.simp.numSteps", false;
    init_fn_meta_tactic_simp_rewrite = 1156789139: "Meta.Tactic.simp.rewrite", true;
    init_fn_meta_tactic_simp_unify = 1418113237: "Meta.Tactic.simp.unify", true;
}
