//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Cegar/Basic.lean` (Copyright (c)
//! 2025 Lean FRO, LLC, Apache 2.0): the CEGAR monad's context and state accessors, the
//! counterexample maps, and certificates.
//!
//! The theory state's `{}` defaults are built here too. Safe code over lean-types handles;
//! its C entries are generated (by its `#[lean_export]` attributes).

use lean_obj::{LArray, LString, Nat};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::bv_decide::prover::basic::{
    ReflectionResult, ReflectionResultApi,
};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{
    CegarCert, CegarCertApi, CegarHyp, CounterExample, CounterExampleApi, TheoryState,
    TheoryStateApi,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec;
use lean_types::monad::{CegarM, ReifyM};
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};
use slean_rt::containers::HashMapExt;

type Res<T> = Result<T, Exception>;

/// `CegarM.getReflectionResult`.
pub fn get_reflection_result(d: &mut CegarM<'_>) -> ReflectionResult {
    let sat = d.with_state(|s| s.sat_expr().clone());
    ReflectionResult::mk(sat, d.ctx().unused_hypotheses().clone())
}

/// `CegarM.getDidChange`.
pub fn get_did_change(d: &mut CegarM<'_>) -> bool {
    d.with_state(|s| s.did_change())
}

/// `CegarM.setDidChange v`.
pub fn set_did_change(d: &mut CegarM<'_>, v: bool) {
    d.state().update(|s| s.with_did_change(v));
}

/// `CegarM.pushNewHyp hyp`.
pub fn push_new_hyp(d: &mut CegarM<'_>, hyp: CegarHyp) {
    d.state().update(|s| s.update_hyp_queue(|q| q.push(hyp)));
}

/// `CegarM.getUsedHyps`.
pub fn get_used_hyps(d: &mut CegarM<'_>) -> LArray<CegarHyp> {
    d.with_state(|s| s.used_hyps().clone())
}

/// `CegarM.drainNewHyps`: the queued hypotheses, moved to the used ones.
pub fn drain_new_hyps(d: &mut CegarM<'_>) -> LArray<CegarHyp> {
    let q = d.with_state(|s| s.hyp_queue().clone());
    let q2 = q.clone();
    d.state().update(|s| {
        let mut used: Vec<CegarHyp> = s.used_hyps().iter().cloned().collect();
        used.extend(q2.iter().cloned());
        s.with_hyp_queue(LArray::from_vec(Vec::new()))
            .with_used_hyps(LArray::from_vec(used))
    });
    q
}

/// `CegarM.getTacticContext`.
pub fn get_tactic_context(
    d: &mut CegarM<'_>,
) -> lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext {
    d.ctx().tactic_context().clone()
}

/// `CegarM.consumeSolverTime ms`.
pub fn consume_solver_time(d: &mut CegarM<'_>, ms: &Nat) {
    d.state().update(|s| {
        let left = s.solver_time_budget_ms().sub(ms);
        s.with_solver_time_budget_ms(left)
    });
}

/// `CegarM.getSolverTime`.
pub fn get_solver_time(d: &mut CegarM<'_>) -> Nat {
    d.with_state(|s| s.solver_time_budget_ms().clone())
}

/// `CegarM.consumeRound`.
pub fn consume_round(d: &mut CegarM<'_>) {
    d.state().update(|s| {
        let left = s.round_budget().sub(&Nat::small(1));
        s.with_round_budget(left)
    });
}

/// `CegarM.getRounds`.
pub fn get_rounds(d: &mut CegarM<'_>) -> Nat {
    d.with_state(|s| s.round_budget().clone())
}

/// `CegarM.setPreProcessCaches caches`.
pub fn set_pre_process_caches(
    d: &mut CegarM<'_>,
    caches: lean_types::lean::meta::tactic::grind::bv_decide::types::Caches,
) {
    d.state().update(|s| {
        let ts = s.theory_state().clone().with_preprocess_caches(caches);
        s.with_theory_state(ts)
    });
}

/// `CegarM.getSatSolver`.
pub fn get_sat_solver(d: &mut CegarM<'_>) -> lean_types::lean::cadical::basic::Solver {
    d.with_state(|s| s.theory_state().sat_solver().clone())
}

/// `CegarM.CounterExample.ofArray arr`: the counterexample by expression and by atom number.
pub fn counter_example_of_array(
    m: &mut ReifyM<'_>,
    arr: &LArray<Prod<Expr, Prod<Boxed<bool>, PackedBitVec>>>,
) -> Res<CounterExample> {
    let mut expr_cex: HashMap<Expr, PackedBitVec> = HashMap::empty();
    let mut atom_cex: HashMap<Nat, PackedBitVec> = HashMap::with_capacity(arr.len());
    for p in arr.iter() {
        let (expr, val) = (p.fst(), p.snd().snd());
        let Some(atom) = crate::sym::bv_decide::reflect::basic::entry_get_atom_number(m, expr)?
            .get()
            .cloned()
        else {
            crate::sym::sym_m::lean_panic(
                "PANIC at Lean.Meta.Tactic.BVDecide.CegarM.CounterExample.ofArray Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic:239:48: unreachable code has been reached",
            );
            return Err(
                crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                    .get()
                    .default()
                    .clone(),
            );
        };
        atom_cex = atom_cex.insert(atom, val.clone());
        expr_cex = expr_cex.insert(expr.clone(), val.clone());
    }
    Ok(CounterExample::mk(expr_cex, atom_cex))
}

/// `CegarCert.solvedWithPreProcessing`.
pub fn solved_with_pre_processing() -> CegarCert {
    CegarCert::mk(LArray::from_vec(Vec::new()), lean_types::Option::none())
}

/// `CegarCert.ofLratCert cert`.
pub fn of_lrat_cert(cert: LString) -> CegarCert {
    CegarCert::mk(LArray::from_vec(Vec::new()), lean_types::Option::some(cert))
}

/// `CegarM.createCert cert`: the certificate with the hypotheses used.
pub fn create_cert(d: &mut CegarM<'_>, cert: lean_types::Option<LString>) -> CegarCert {
    CegarCert::mk(get_used_hyps(d), cert)
}

/// `TheoryState.new` (private): a fresh solver, the rest empty.
pub fn theory_state_new() -> TheoryState {
    theory_state_new_rs()
}

// ----- C entries (the compiled signatures' argument forms)

/// `CegarCert.solvedWithPreProcessing`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.CegarCert.solvedWithPreProcessing",
    module = "Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic"
)]
pub fn entry_solved_with_pre_processing() -> CegarCert {
    solved_with_pre_processing()
}

// ----- `TheoryState.new` and its `{}` defaults, `clearCaches`, `takePreProcessCaches`,
// `modifyTheoryState` and `CegarM.run`.

/// `Std.Sat.AIG.empty` at `BVBit`, as `TheoryState.new` takes it: slean-init's Rust (spec 002
/// FR29).
fn aig_empty() -> lean_types::lean_std::sat::aig::basic::AIG<
    lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
> {
    slean_init::sat::lean_std::sat::aig::basic::aig_empty()
}

lean_obj::import! {
    /// `Std.Sat.AIG.toCNF.State.empty aig` at `BVBit`, as the compiled `TheoryState.new`
    /// specializes it.
    fn cnf_state_empty(
        aig: &lean_types::lean_std::sat::aig::basic::AIG<
            lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
        >,
    ) -> lean_types::lean_std::sat::aig::cnf::State<
        lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
    > = "l_Std_Sat_AIG_toCNF_State_empty___redArg"(aig);
}

/// `FunState`'s `{}`: an empty congruence cache.
fn empty_fun_state() -> lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::FunState {
    use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{FunState, FunStateApi};
    FunState::mk(HashMap::empty())
}

/// `BitVecState`'s `{}`: the empty AIG, its empty blast cache and CNF state.
fn empty_bitvec_state()
-> lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::BitVecState {
    use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{
        BitVecState, BitVecStateApi,
    };
    let aig = aig_empty();
    let cnf = cnf_state_empty(&aig);
    // `BVExpr.Cache.empty`: its map (the proof field is erased).
    let blast = lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::expr::Cache::from_obj(
        HashMap::<Nat, Nat>::empty().into_obj(),
    );
    BitVecState::mk(aig, blast, cnf)
}

/// `Grind.BVDecide.Caches`' `{}`: four empty caches.
fn empty_caches() -> lean_types::lean::meta::tactic::grind::bv_decide::types::Caches {
    use lean_types::lean::meta::tactic::grind::bv_decide::types::{Caches, CachesApi};
    use slean_rt::containers::PersistentHashMapExt;
    let e = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            lean_types::lean::meta::sym::expr_ptr::ExprPtr,
            Expr,
        >::empty()
        .into_obj()
    };
    Caches::mk(e(), e(), e(), e())
}

/// `TheoryState.new` (private): a fresh SAT solver, the rest empty.
pub fn theory_state_new_rs() -> TheoryState {
    use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::TheoryStateApi;
    let solver = crate::sym::cadical::basic::entry_solver_new();
    TheoryState::mk(
        empty_fun_state(),
        empty_bitvec_state(),
        empty_caches(),
        solver,
    )
}

/// `CegarM.modifyTheoryState f`.
pub fn modify_theory_state(d: &mut CegarM<'_>, f: impl FnOnce(TheoryState) -> TheoryState) {
    d.state().update(|s| {
        let ts = s.theory_state().clone();
        s.with_theory_state(f(ts))
    });
}

/// `CegarM.clearCaches`: the UF, bit-vector and preprocessing caches emptied.
pub fn clear_caches(d: &mut CegarM<'_>) {
    use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::TheoryStateApi;
    modify_theory_state(d, |s| {
        s.with_fun_state(empty_fun_state())
            .with_bitvec_state(empty_bitvec_state())
            .with_preprocess_caches(empty_caches())
    });
}

/// `CegarM.takePreProcessCaches`: the preprocessing caches, emptied in the state.
pub fn take_pre_process_caches(
    d: &mut CegarM<'_>,
) -> lean_types::lean::meta::tactic::grind::bv_decide::types::Caches {
    use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::TheoryStateApi;
    let mut caches = None;
    d.state().update(|s| {
        let ts = s.theory_state().clone();
        caches = Some(ts.preprocess_caches().clone());
        s.with_theory_state(ts.with_preprocess_caches(empty_caches()))
    });
    caches.expect("the state was read")
}

/// `CegarM.clearCaches`.
pub fn entry_clear_caches(d: &mut CegarM<'_>) -> Res<()> {
    clear_caches(d);
    Ok(())
}

/// `CegarM.takePreProcessCaches`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.takePreProcessCaches", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn entry_take_pre_process_caches(
    d: &mut CegarM<'_>,
) -> Res<lean_types::lean::meta::tactic::grind::bv_decide::types::Caches> {
    Ok(take_pre_process_caches(d))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Sat.AIG.empty._at_._private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic.0.Lean.Meta.Tactic.BVDecide.CegarM.TheoryState.new.spec_0", module = "Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic")] pub c_l_std_sat_aig_empty_at_00_private_lean_meta_tactic_bvdecide_prover_cegar_basic_0_lean_meta_tactic_bvdecide_cegarm_theorystate_new_spec_0 "Std.Sat.AIG.empty._at_._private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic.0.Lean.Meta.Tactic.BVDecide.CegarM.TheoryState.new.spec_0" = {
        let v2177_x_1 = boxed(0);
        let v2177_x_2 = nat(16);
        let v2178_x_1 = { let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v2177_x_2).to_u64().expect("a replicate count") as usize; obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![v2177_x_1.clone(); n])) };
        let v2178_x_2 = nat(0);
        let v2179_x_1 = ctor(0, [v2178_x_2.clone(), v2178_x_1.clone()], 0).finish();
        let v2176_x_1 = boxed(0);
        let _x_2 = nat(1);
        let v2176_x_3 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v2179_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v2176_x_3.clone()).push(v2176_x_1.clone()));
        ctor(0, [v2179_x_2.clone(), v2179_x_1.clone()], 0).finish()
    } }
}
