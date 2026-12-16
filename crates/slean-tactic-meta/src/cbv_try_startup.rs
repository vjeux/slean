//! Startup code of Lean v4.36.0's `src/Lean/Meta/Tactic/Cbv.lean` (Copyright (c) 2026 Lean FRO,
//! LLC) and `src/Lean/Meta/Tactic/Try.lean` (Copyright (c) 2025 Amazon.com, Inc. or its
//! affiliates), Apache 2.0: their `builtin_initialize registerTraceClass` blocks' `initFn`s,
//! ported from source for the all-Rust link (tactics, for tactic-meta).

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Cbv"];
    namespace ["Lean"];
    init_fn_debug_meta_tactic_cbv = 2526460641: "Debug.Meta.Tactic.cbv", false;
    init_fn_debug_meta_tactic_cbv_reduce = 4273416105: "Debug.Meta.Tactic.cbv.reduce", true;
    init_fn_meta_tactic_cbv_control_flow = 1675791195: "Meta.Tactic.cbv.controlFlow", true;
    init_fn_meta_tactic_cbv = 4268171306: "Meta.Tactic.cbv", false;
    init_fn_meta_tactic_cbv_rewrite = 1674345266: "Meta.Tactic.cbv.rewrite", true;
    init_fn_meta_tactic_cbv_simprocs = 3053287543: "Meta.Tactic.cbv.simprocs", true;
    init_fn_meta_tactic_cbv_unfold = 1090948466: "Meta.Tactic.cbv.unfold", true;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Try"];
    namespace ["Lean"];
    init_fn_try_collect = 381124472: "try.collect", false;
    init_fn_try_collect_fun_ind = 3813147919: "try.collect.funInd", false;
    init_fn_try_debug_chain = 2306426978: "try.debug.chain", false;
    init_fn_try_debug = 103928808: "try.debug", false;
    init_fn_try_debug_fun_ind = 2260799134: "try.debug.funInd", false;
    init_fn_try = 2909380237: "try", false;
}
