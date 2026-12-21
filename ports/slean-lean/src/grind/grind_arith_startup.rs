//! Startup code of grind's arithmetic solvers' umbrella modules
//! (`src/Lean/Meta/Tactic/Grind/Arith/{CommRing,Cutsat,Linear}.lean`): their `builtin_initialize
//! registerTraceClass` blocks and their `…Ext.setMethods` blocks, as `initFn`s (spec 002 FR24). Ported by kernel perf (the all-Rust finish
//! line's unported modules). The trace classes' `inherited` flags as Lean registers them.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::init::grind::config::ConfigApi as _;

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "Arith", "CommRing"];
    namespace ["Lean", "Meta", "Grind", "Arith", "CommRing"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.3846929371._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ring = 3846929371: "grind.ring", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.2457222630._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ring_internalize = 2457222630: "grind.ring.internalize", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.3098732122._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ring_assert = 3098732122: "grind.ring.assert", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.2186548928._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ring_assert_unsat = 2186548928: "grind.ring.assert.unsat", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.1969170405._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ring_assert_trivial = 1969170405: "grind.ring.assert.trivial", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.3179228936._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ring_assert_queue = 3179228936: "grind.ring.assert.queue", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.2108750218._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ring_assert_basis = 2108750218: "grind.ring.assert.basis", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.3534157571._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ring_assert_store = 3534157571: "grind.ring.assert.store", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.3068134925._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ring_simp = 3068134925: "grind.ring.simp", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.2227562522._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ring_superpose = 2227562522: "grind.ring.superpose", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.3134173114._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ring_imp_eq = 3134173114: "grind.ring.impEq", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.384311930._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_ring_simp = 384311930: "grind.debug.ring.simp", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.4257455002._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_ring_proof = 4257455002: "grind.debug.ring.proof", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.4255071972._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_ring_check = 4255071972: "grind.debug.ring.check", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.849718559._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_ring_imp_eq = 849718559: "grind.debug.ring.impEq", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.3800764929._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_ring_simp_basis = 3800764929: "grind.debug.ring.simpBasis", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.3383779916._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_ring_basis = 3383779916: "grind.debug.ring.basis", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.3006444232._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_ring_rabinowitsch = 3006444232: "grind.debug.ring.rabinowitsch", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "Arith", "Cutsat"];
    namespace ["Lean", "Meta", "Grind", "Arith", "Cutsat"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.1544613409._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_lia = 1544613409: "grind.lia", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.537780665._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_lia_assert = 537780665: "grind.lia.assert", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.3140426734._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_lia_assert_trivial = 3140426734: "grind.lia.assert.trivial", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.2860508919._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_lia_assert_unsat = 2860508919: "grind.lia.assert.unsat", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.2288204289._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_lia_assert_store = 2288204289: "grind.lia.assert.store", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.1839615665._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_lia_assert_nonlinear = 1839615665: "grind.lia.assert.nonlinear", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.1905195225._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_lia_model = 1905195225: "grind.lia.model", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.2341206022._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_lia_nonlinear = 2341206022: "grind.lia.nonlinear", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.3762227469._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_lia_reorder = 3762227469: "grind.lia.reorder", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.798741302._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_lia_search = 798741302: "grind.debug.lia.search", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.655095259._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_lia_search_conflict = 655095259: "grind.debug.lia.search.conflict", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.1019473888._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_lia_search_assign = 1019473888: "grind.debug.lia.search.assign", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.2124775375._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_lia_search_split = 2124775375: "grind.debug.lia.search.split", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.2719854357._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_lia_search_backtrack = 2719854357: "grind.debug.lia.search.backtrack", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.3902918421._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_lia_search_cnstrs = 3902918421: "grind.debug.lia.search.cnstrs", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.372033._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_lia_search_reorder = 372033: "grind.debug.lia.search.reorder", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.179901175._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_lia_subst = 179901175: "grind.debug.lia.subst", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.2389350560._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_lia_internalize = 2389350560: "grind.debug.lia.internalize", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.1337303273._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_lia_reactivate = 1337303273: "grind.debug.lia.reactivate", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.2403492330._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_lia_norm = 2403492330: "grind.debug.lia.norm", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.2594082301._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_lia_to_int = 2594082301: "grind.debug.lia.toInt", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.69582620._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_lia_elim_eq = 69582620: "grind.debug.lia.elimEq", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "Arith", "Linear"];
    namespace ["Lean", "Meta", "Grind", "Arith", "Linear"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.1977064142._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_linarith = 1977064142: "grind.linarith", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.864946378._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_linarith_internalize = 864946378: "grind.linarith.internalize", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.2867706376._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_linarith_assert = 2867706376: "grind.linarith.assert", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.118464817._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_linarith_assert_unsat = 118464817: "grind.linarith.assert.unsat", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.3761402091._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_linarith_assert_trivial = 3761402091: "grind.linarith.assert.trivial", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.1769673126._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_linarith_assert_store = 1769673126: "grind.linarith.assert.store", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.2188899847._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_linarith_assert_ignored = 2188899847: "grind.linarith.assert.ignored", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.273425714._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_linarith_model = 273425714: "grind.linarith.model", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.1878016030._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_linarith_search = 1878016030: "grind.debug.linarith.search", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.356702522._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_linarith_search_conflict = 356702522: "grind.debug.linarith.search.conflict", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.1398474614._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_linarith_search_assign = 1398474614: "grind.debug.linarith.search.assign", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.1427258088._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_linarith_search_split = 1427258088: "grind.debug.linarith.search.split", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.3602332852._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_linarith_search_backtrack = 3602332852: "grind.debug.linarith.search.backtrack", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.2917960733._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_linarith_subst = 2917960733: "grind.debug.linarith.subst", false;
}

lean_obj::import! {
    pap fn ring_internalize() -> Closure = "l_Lean_Meta_Grind_Arith_CommRing_internalize___boxed" / 13;
    pap fn ring_new_eq() -> Closure = "l_Lean_Meta_Grind_Arith_CommRing_processNewEq___boxed" / 13;
    pap fn ring_new_diseq() -> Closure = "l_Lean_Meta_Grind_Arith_CommRing_processNewDiseq___boxed" / 13;
    pap fn ring_action() -> Closure = "l_Lean_Meta_Grind_Action_ring___boxed" / 13;
    pap fn ring_check() -> Closure = "l_Lean_Meta_Grind_Arith_CommRing_check_x27___boxed" / 11;
    pap fn ring_check_inv() -> Closure = "l_Lean_Meta_Grind_Arith_CommRing_checkInvariants___boxed" / 11;

    pap fn lia_internalize() -> Closure = "l_Lean_Meta_Grind_Arith_Cutsat_internalize___boxed" / 13;
    pap fn lia_new_eq() -> Closure = "l_Lean_Meta_Grind_Arith_Cutsat_processNewEq___boxed" / 13;
    pap fn lia_new_diseq() -> Closure = "l_Lean_Meta_Grind_Arith_Cutsat_processNewDiseq___boxed" / 13;
    pap fn lia_mbtc() -> Closure = "l_Lean_Meta_Grind_Arith_Cutsat_mbtc___boxed" / 11;
    pap fn lia_action() -> Closure = "l_Lean_Meta_Grind_Action_lia___boxed" / 13;
    pap fn lia_check() -> Closure = "l_Lean_Meta_Grind_Arith_Cutsat_check___boxed" / 11;
    pap fn lia_check_inv() -> Closure = "l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants___boxed" / 11;

    pap fn linarith_internalize() -> Closure = "l_Lean_Meta_Grind_Arith_Linear_internalize___boxed" / 13;
    pap fn linarith_new_eq() -> Closure = "l_Lean_Meta_Grind_Arith_Linear_processNewEq___boxed" / 13;
    pap fn linarith_new_diseq() -> Closure = "l_Lean_Meta_Grind_Arith_Linear_processNewDiseq___boxed" / 13;
    pap fn linarith_mbtc() -> Closure = "l_Lean_Meta_Grind_Arith_Linear_mbtc___boxed" / 11;
    pap fn linarith_action() -> Closure = "l_Lean_Meta_Grind_Action_linarith___boxed" / 13;
    pap fn linarith_check() -> Closure = "l_Lean_Meta_Grind_Arith_Linear_check___boxed" / 11;
    pap fn linarith_check_inv() -> Closure = "l_Lean_Meta_Grind_Arith_Linear_checkInvariants___boxed" / 11;
}

type IoResult = Result<Obj, lean_types::init::system::io_error::Error>;

#[allow(clippy::too_many_arguments)]
fn set_methods(
    ext: &Obj,
    enabled: Obj,
    internalize: Closure,
    new_eq: Closure,
    new_diseq: Closure,
    mbtc: Obj,
    action: Closure,
    check: Closure,
    check_inv: Closure,
    is_relevant_atom: lean_types::Option<Obj>,
) -> IoResult {
    use lean_types::lean::meta::tactic::grind::types::SolverExtension;
    crate::grind::types_solvers::solver_extension_set_methods(
        SolverExtension::<Obj>::cast_ref(ext),
        enabled,
        internalize.into_obj(),
        new_eq.into_obj(),
        new_diseq.into_obj(),
        mbtc,
        action.into_obj(),
        check.into_obj(),
        check_inv.into_obj(),
        is_relevant_atom,
    )
    .map(|()| Obj::boxed(0))
}

/// `builtin_initialize ringExt.setMethods (internalize := CommRing.internalize) (newEq :=
/// CommRing.processNewEq) (newDiseq := CommRing.processNewDiseq) (action := Action.ring) (check :=
/// CommRing.check') (checkInv := CommRing.checkInvariants)`: its `initFn` (`mbtc` the default).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.1106280506._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_ring_set_methods() -> IoResult {
    set_methods(
        crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
            .get()
            .as_obj(),
        crate::grind::types_solvers::enabled_by(|c| c.ring()),
        ring_internalize(),
        ring_new_eq(),
        ring_new_diseq(),
        crate::grind::types_solvers::default_return_false(),
        ring_action(),
        ring_check(),
        ring_check_inv(),
        crate::grind::types_solvers::relevant_atom_check(
            crate::grind::arith::comm_ring::ring_id::is_relevant_atom,
        ),
    )
}

/// `builtin_initialize cutsatExt.setMethods (internalize := Cutsat.internalize) … (mbtc :=
/// Cutsat.mbtc)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.2984515418._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_cutsat_set_methods() -> IoResult {
    set_methods(
        crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::types::CUTSAT_EXT
            .get()
            .as_obj(),
        crate::grind::types_solvers::enabled_by(|c| c.lia()),
        lia_internalize(),
        lia_new_eq(),
        lia_new_diseq(),
        lia_mbtc().into_obj(),
        lia_action(),
        lia_check(),
        lia_check_inv(),
        crate::grind::types_solvers::relevant_atom_check(
            crate::grind::arith::cutsat::util::is_relevant_atom,
        ),
    )
}

/// `builtin_initialize linearExt.setMethods (internalize := Linear.internalize) … (mbtc :=
/// Linear.mbtc)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.97727264._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_linear_set_methods() -> IoResult {
    set_methods(
        crate::lean_globals::lean::meta::tactic::grind::arith::linear::types::LINEAR_EXT
            .get()
            .as_obj(),
        crate::grind::types_solvers::enabled_by(|c| c.linarith()),
        linarith_internalize(),
        linarith_new_eq(),
        linarith_new_diseq(),
        linarith_mbtc().into_obj(),
        linarith_action(),
        linarith_check(),
        linarith_check_inv(),
        crate::grind::types_solvers::relevant_atom_check(
            crate::grind::arith::linear::struct_id::is_relevant_atom,
        ),
    )
}
