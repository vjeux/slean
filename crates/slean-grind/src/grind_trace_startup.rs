//! Startup code of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind.lean` (Copyright (c) 2024
//! Amazon.com, Inc. or its affiliates, Apache 2.0): its `builtin_initialize registerTraceClass`
//! blocks' `initFn`s, ported from source for the all-Rust link (tactics, for kernel).

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind"];
    namespace ["Lean"];
    init_fn_grind_assert = 964293774: "grind.assert", false;
    init_fn_grind_beta = 2239554481: "grind.beta", false;
    init_fn_grind_debug_app_map = 3575722790: "grind.debug.appMap", false;
    init_fn_grind_debug_beta = 3129348886: "grind.debug.beta", false;
    init_fn_grind_debug_canon = 1932954739: "grind.debug.canon", false;
    init_fn_grind_debug_congr = 3765097528: "grind.debug.congr", false;
    init_fn_grind_debug_ematch = 942114620: "grind.debug.ematch", false;
    init_fn_grind_debug_ematch_pattern = 3036382584: "grind.debug.ematch.pattern", false;
    init_fn_grind_debug_ext = 152317745: "grind.debug.ext", false;
    init_fn_grind_debug = 4253340762: "grind.debug", false;
    init_fn_grind_debug_final = 3880289020: "grind.debug.final", false;
    init_fn_grind_debug_forall_propagator = 3921417167: "grind.debug.forallPropagator", false;
    init_fn_grind_debug_internalize = 4094675293: "grind.debug.internalize", false;
    init_fn_grind_debug_locals = 2691769277: "grind.debug.locals", false;
    init_fn_grind_debug_match_cond = 1279589469: "grind.debug.matchCond", false;
    init_fn_grind_debug_match_cond_lambda = 901832444: "grind.debug.matchCond.lambda", false;
    init_fn_grind_debug_match_cond_prove_false = 2833612631: "grind.debug.matchCond.proveFalse", false;
    init_fn_grind_debug_mbtc = 3357376128: "grind.debug.mbtc", false;
    init_fn_grind_debug_parent = 2205948307: "grind.debug.parent", false;
    init_fn_grind_debug_proj = 1374249216: "grind.debug.proj", false;
    init_fn_grind_debug_proof = 1713749687: "grind.debug.proof", false;
    init_fn_grind_debug_proofs = 3209233474: "grind.debug.proofs", false;
    init_fn_grind_debug_prove_eq = 3746484445: "grind.debug.proveEq", false;
    init_fn_grind_debug_push_new_fact = 4104889296: "grind.debug.pushNewFact", false;
    init_fn_grind_debug_split = 328880924: "grind.debug.split", false;
    init_fn_grind_debug_suggestions = 2489964793: "grind.debug.suggestions", false;
    init_fn_grind_debug_theorem_activate = 904368556: "grind.debug.theorem.activate", false;
    init_fn_grind_ematch_diagnostics_compact = 3832561742: "grind.ematch.diagnostics.compact", false;
    init_fn_grind_ematch = 3083242752: "grind.ematch", false;
    init_fn_grind_ematch_instance_assignment = 642649038: "grind.ematch.instance.assignment", false;
    init_fn_grind_ematch_instance_delayed = 3198151522: "grind.ematch.instance.delayed", false;
    init_fn_grind_ematch_instance = 198996121: "grind.ematch.instance", false;
    init_fn_grind_ematch_pattern = 2490045716: "grind.ematch.pattern", false;
    init_fn_grind_eqc = 1498262528: "grind.eqc", false;
    init_fn_grind_eq_resolution = 89146720: "grind.eqResolution", false;
    init_fn_grind_ext_candidate = 1723019193: "grind.ext.candidate", false;
    init_fn_grind_ext = 3390734082: "grind.ext", false;
    init_fn_grind = 1240498661: "grind", false;
    init_fn_grind_internalize = 3999206488: "grind.internalize", false;
    init_fn_grind_lookahead_add = 3035027224: "grind.lookahead.add", true;
    init_fn_grind_lookahead_assert = 435833240: "grind.lookahead.assert", true;
    init_fn_grind_lookahead = 2167643761: "grind.lookahead", false;
    init_fn_grind_lookahead_try = 1356401647: "grind.lookahead.try", true;
    init_fn_grind_mbtc = 2451788450: "grind.mbtc", false;
    init_fn_grind_simp = 789062521: "grind.simp", false;
    init_fn_grind_split_candidate = 487703842: "grind.split.candidate", false;
    init_fn_grind_split = 671723160: "grind.split", false;
    init_fn_grind_split_resolved = 2208804552: "grind.split.resolved", false;
    init_fn_grind_trace = 1103938016: "grind.trace", false;
}
