//! Startup code of grind's arithmetic solvers' umbrella modules
//! (`src/Lean/Meta/Tactic/Grind/Arith/{CommRing,Cutsat,Linear}.lean`): their `builtin_initialize
//! registerTraceClass` blocks and their `…Ext.setMethods` blocks, as `initFn`s (spec 002 FR24;
//! the default `mbtc` lambda an exported entry, FR26). Ported by kernel perf (the all-Rust finish
//! line's unported modules). The trace classes' `inherited` flags as Lean registers them.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "Arith", "CommRing"];
    namespace ["Lean", "Meta", "Grind", "Arith", "CommRing"];
    init_fn_grind_ring = 3846929371: "grind.ring", false;
    init_fn_grind_ring_internalize = 2457222630: "grind.ring.internalize", false;
    init_fn_grind_ring_assert = 3098732122: "grind.ring.assert", false;
    init_fn_grind_ring_assert_unsat = 2186548928: "grind.ring.assert.unsat", true;
    init_fn_grind_ring_assert_trivial = 1969170405: "grind.ring.assert.trivial", true;
    init_fn_grind_ring_assert_queue = 3179228936: "grind.ring.assert.queue", true;
    init_fn_grind_ring_assert_basis = 2108750218: "grind.ring.assert.basis", true;
    init_fn_grind_ring_assert_store = 3534157571: "grind.ring.assert.store", true;
    init_fn_grind_ring_simp = 3068134925: "grind.ring.simp", false;
    init_fn_grind_ring_superpose = 2227562522: "grind.ring.superpose", false;
    init_fn_grind_ring_imp_eq = 3134173114: "grind.ring.impEq", false;
    init_fn_grind_debug_ring_simp = 384311930: "grind.debug.ring.simp", false;
    init_fn_grind_debug_ring_proof = 4257455002: "grind.debug.ring.proof", false;
    init_fn_grind_debug_ring_check = 4255071972: "grind.debug.ring.check", false;
    init_fn_grind_debug_ring_imp_eq = 849718559: "grind.debug.ring.impEq", false;
    init_fn_grind_debug_ring_simp_basis = 3800764929: "grind.debug.ring.simpBasis", false;
    init_fn_grind_debug_ring_basis = 3383779916: "grind.debug.ring.basis", false;
    init_fn_grind_debug_ring_rabinowitsch = 3006444232: "grind.debug.ring.rabinowitsch", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "Arith", "Cutsat"];
    namespace ["Lean", "Meta", "Grind", "Arith", "Cutsat"];
    init_fn_grind_lia = 1544613409: "grind.lia", false;
    init_fn_grind_lia_assert = 537780665: "grind.lia.assert", false;
    init_fn_grind_lia_assert_trivial = 3140426734: "grind.lia.assert.trivial", false;
    init_fn_grind_lia_assert_unsat = 2860508919: "grind.lia.assert.unsat", false;
    init_fn_grind_lia_assert_store = 2288204289: "grind.lia.assert.store", false;
    init_fn_grind_lia_assert_nonlinear = 1839615665: "grind.lia.assert.nonlinear", false;
    init_fn_grind_lia_model = 1905195225: "grind.lia.model", false;
    init_fn_grind_lia_nonlinear = 2341206022: "grind.lia.nonlinear", false;
    init_fn_grind_lia_reorder = 3762227469: "grind.lia.reorder", false;
    init_fn_grind_debug_lia_search = 798741302: "grind.debug.lia.search", false;
    init_fn_grind_debug_lia_search_conflict = 655095259: "grind.debug.lia.search.conflict", true;
    init_fn_grind_debug_lia_search_assign = 1019473888: "grind.debug.lia.search.assign", true;
    init_fn_grind_debug_lia_search_split = 2124775375: "grind.debug.lia.search.split", true;
    init_fn_grind_debug_lia_search_backtrack = 2719854357: "grind.debug.lia.search.backtrack", true;
    init_fn_grind_debug_lia_search_cnstrs = 3902918421: "grind.debug.lia.search.cnstrs", false;
    init_fn_grind_debug_lia_search_reorder = 372033: "grind.debug.lia.search.reorder", false;
    init_fn_grind_debug_lia_subst = 179901175: "grind.debug.lia.subst", false;
    init_fn_grind_debug_lia_internalize = 2389350560: "grind.debug.lia.internalize", false;
    init_fn_grind_debug_lia_to_int = 2594082301: "grind.debug.lia.toInt", false;
    init_fn_grind_debug_lia_elim_eq = 69582620: "grind.debug.lia.elimEq", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "Arith", "Linear"];
    namespace ["Lean", "Meta", "Grind", "Arith", "Linear"];
    init_fn_grind_linarith = 1977064142: "grind.linarith", false;
    init_fn_grind_linarith_internalize = 864946378: "grind.linarith.internalize", false;
    init_fn_grind_linarith_assert = 2867706376: "grind.linarith.assert", false;
    init_fn_grind_linarith_assert_unsat = 118464817: "grind.linarith.assert.unsat", true;
    init_fn_grind_linarith_assert_trivial = 3761402091: "grind.linarith.assert.trivial", true;
    init_fn_grind_linarith_assert_store = 1769673126: "grind.linarith.assert.store", true;
    init_fn_grind_linarith_assert_ignored = 2188899847: "grind.linarith.assert.ignored", true;
    init_fn_grind_linarith_model = 273425714: "grind.linarith.model", false;
    init_fn_grind_debug_linarith_search = 1878016030: "grind.debug.linarith.search", false;
    init_fn_grind_debug_linarith_search_conflict = 356702522: "grind.debug.linarith.search.conflict", true;
    init_fn_grind_debug_linarith_search_assign = 1398474614: "grind.debug.linarith.search.assign", true;
    init_fn_grind_debug_linarith_search_split = 1427258088: "grind.debug.linarith.search.split", true;
    init_fn_grind_debug_linarith_search_backtrack = 3602332852: "grind.debug.linarith.search.backtrack", true;
    init_fn_grind_debug_linarith_subst = 2917960733: "grind.debug.linarith.subst", false;
}

lean_obj::import! {
    pap fn ring_internalize() -> Closure = "l_Lean_Meta_Grind_Arith_CommRing_internalize___boxed" / 13;
    pap fn ring_new_eq() -> Closure = "l_Lean_Meta_Grind_Arith_CommRing_processNewEq___boxed" / 13;
    pap fn ring_new_diseq() -> Closure = "l_Lean_Meta_Grind_Arith_CommRing_processNewDiseq___boxed" / 13;
    /// `CommRing`'s default `mbtc`, `fun _ => return b` (`initFn._lam_0`, over `false`).
    pap fn ring_mbtc_default(b: Obj) -> Closure = "l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_0__Lean_Meta_Grind_Arith_CommRing_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_2586229517____hygCtx___hyg_2____boxed" / 12;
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
    internalize: Closure,
    new_eq: Closure,
    new_diseq: Closure,
    mbtc: Closure,
    action: Closure,
    check: Closure,
    check_inv: Closure,
) -> IoResult {
    use lean_types::lean::meta::tactic::grind::types::SolverExtension;
    crate::types_solvers::solver_extension_set_methods(
        SolverExtension::<Obj>::cast_ref(ext),
        internalize.into_obj(),
        new_eq.into_obj(),
        new_diseq.into_obj(),
        mbtc.into_obj(),
        action.into_obj(),
        check.into_obj(),
        check_inv.into_obj(),
    )
    .map(|()| Obj::boxed(0))
}

/// `builtin_initialize ringExt.setMethods (internalize := CommRing.internalize) (newEq :=
/// CommRing.processNewEq) (newDiseq := CommRing.processNewDiseq) (action := Action.ring) (check :=
/// CommRing.check') (checkInv := CommRing.checkInvariants)`: its `initFn` (`mbtc` the default).
pub fn init_fn_ring_set_methods() -> IoResult {
    set_methods(
        crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
            .get()
            .as_obj(),
        ring_internalize(),
        ring_new_eq(),
        ring_new_diseq(),
        ring_mbtc_default(Obj::boxed(0)),
        ring_action(),
        ring_check(),
        ring_check_inv(),
    )
}

/// `CommRing`'s default `mbtc`, `fun _ => return b` (`initFn._lam_0`, over `b`): `EST.Out.ok b`.
#[allow(clippy::too_many_arguments)]
pub fn ring_set_methods_lam_0(
    b: u8,
    _x_2: &Obj,
    _x_3: &Obj,
    _x_4: &Obj,
    _x_5: &Obj,
    _x_6: &Obj,
    _x_7: &Obj,
    _x_8: &Obj,
    _x_9: &Obj,
    _x_10: &Obj,
    _x_11: &Obj,
) -> Obj {
    lean_obj::closure::est_out(Ok(Obj::boxed(usize::from(b))))
}

/// `builtin_initialize cutsatExt.setMethods (internalize := Cutsat.internalize) … (mbtc :=
/// Cutsat.mbtc)`: its `initFn`.
pub fn init_fn_cutsat_set_methods() -> IoResult {
    set_methods(
        crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::types::CUTSAT_EXT
            .get()
            .as_obj(),
        lia_internalize(),
        lia_new_eq(),
        lia_new_diseq(),
        lia_mbtc(),
        lia_action(),
        lia_check(),
        lia_check_inv(),
    )
}

/// `builtin_initialize linearExt.setMethods (internalize := Linear.internalize) … (mbtc :=
/// Linear.mbtc)`: its `initFn`.
pub fn init_fn_linear_set_methods() -> IoResult {
    set_methods(
        crate::lean_globals::lean::meta::tactic::grind::arith::linear::types::LINEAR_EXT
            .get()
            .as_obj(),
        linarith_internalize(),
        linarith_new_eq(),
        linarith_new_diseq(),
        linarith_mbtc(),
        linarith_action(),
        linarith_check(),
        linarith_check_inv(),
    )
}
