//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Cegar/Basic.lean` (Copyright (c)
//! 2025 Lean FRO, LLC, Apache 2.0): the CEGAR monad's context and state accessors (the UF, BitVec
//! and EPR theory states), the preprocessor lifted into it, the counterexample maps, and
//! certificates.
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

/// `CegarM.getTheoryState`.
pub fn get_theory_state(d: &mut CegarM<'_>) -> TheoryState {
    d.with_state(|s| s.theory_state().clone())
}

/// `CegarM.pushNewHyp hyp`.
pub fn push_new_hyp(d: &mut CegarM<'_>, hyp: CegarHyp) {
    d.state().update(|s| {
        let q = s.hyp_queue().clone().push(hyp);
        s.with_hyp_queue(q)
    });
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

/// `CegarM.hasRefinementProcedures`: the `uf` or `epr` option.
pub fn has_refinement_procedures(d: &mut CegarM<'_>) -> bool {
    let ctx = get_tactic_context(d);
    let cfg = ctx.config().view();
    cfg.uf || cfg.epr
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
                "PANIC at Lean.Meta.Tactic.BVDecide.CegarM.CounterExample.ofArray Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic:370:48: unreachable code has been reached",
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

/// `TheoryState.new problem` (private): a fresh solver, the EPR elements the translation of
/// `problem` introduced, the rest empty.
pub fn theory_state_new(
    problem: &lean_types::lean::meta::tactic::bv_decide::epr::basic::EprBvProblem,
) -> TheoryState {
    theory_state_new_rs(problem)
}

// ----- C entries (the compiled signatures' argument forms)

/// `CegarM.getReflectionResult`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.getReflectionResult", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn entry_get_reflection_result(d: &mut CegarM<'_>) -> Res<ReflectionResult> {
    Ok(get_reflection_result(d))
}

/// `CegarM.getDidChange`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.getDidChange", boxed)]
pub fn entry_get_did_change(d: &mut CegarM<'_>) -> Res<bool> {
    Ok(get_did_change(d))
}

/// `CegarM.setDidChange v`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.setDidChange", boxed)]
pub fn entry_set_did_change(d: &mut CegarM<'_>, v: bool) -> Res<()> {
    set_did_change(d, v);
    Ok(())
}

/// `CegarM.getTheoryState`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.getTheoryState", boxed)]
pub fn entry_get_theory_state(d: &mut CegarM<'_>) -> Res<TheoryState> {
    Ok(get_theory_state(d))
}

/// `CegarM.pushNewHyp hyp`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.pushNewHyp", boxed)]
pub fn entry_push_new_hyp(d: &mut CegarM<'_>, hyp: CegarHyp) -> Res<()> {
    push_new_hyp(d, hyp);
    Ok(())
}

/// `CegarM.getUsedHyps`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.getUsedHyps", boxed)]
pub fn entry_get_used_hyps(d: &mut CegarM<'_>) -> Res<LArray<CegarHyp>> {
    Ok(get_used_hyps(d))
}

/// `CegarM.drainNewHyps`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.drainNewHyps", boxed)]
pub fn entry_drain_new_hyps(d: &mut CegarM<'_>) -> Res<LArray<CegarHyp>> {
    Ok(drain_new_hyps(d))
}

/// `CegarM.getTacticContext`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.getTacticContext", boxed)]
pub fn entry_get_tactic_context(
    d: &mut CegarM<'_>,
) -> Res<lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext> {
    Ok(get_tactic_context(d))
}

/// `CegarM.hasRefinementProcedures`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.hasRefinementProcedures", boxed)]
pub fn entry_has_refinement_procedures(d: &mut CegarM<'_>) -> Res<bool> {
    Ok(has_refinement_procedures(d))
}

/// `CegarM.consumeSolverTime ms`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.consumeSolverTime", boxed)]
pub fn entry_consume_solver_time(d: &mut CegarM<'_>, ms: &Nat) -> Res<()> {
    consume_solver_time(d, ms);
    Ok(())
}

/// `CegarM.getSolverTime`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.getSolverTime", boxed)]
pub fn entry_get_solver_time(d: &mut CegarM<'_>) -> Res<Nat> {
    Ok(get_solver_time(d))
}

/// `CegarM.consumeRound`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.consumeRound", boxed)]
pub fn entry_consume_round(d: &mut CegarM<'_>) -> Res<()> {
    consume_round(d);
    Ok(())
}

/// `CegarM.getRounds`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.getRounds", boxed)]
pub fn entry_get_rounds(d: &mut CegarM<'_>) -> Res<Nat> {
    Ok(get_rounds(d))
}

/// `CegarM.setPreProcessCaches caches`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.setPreProcessCaches", boxed)]
pub fn entry_set_pre_process_caches(
    d: &mut CegarM<'_>,
    caches: lean_types::lean::meta::tactic::grind::bv_decide::types::Caches,
) -> Res<()> {
    set_pre_process_caches(d, caches);
    Ok(())
}

/// `CegarM.getSatSolver`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.getSatSolver", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn entry_get_sat_solver(d: &mut CegarM<'_>) -> Res<lean_types::lean::cadical::basic::Solver> {
    Ok(get_sat_solver(d))
}

/// `CegarM.CounterExample.ofArray arr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.CounterExample.ofArray", boxed)]
pub fn entry_counter_example_of_array(
    m: &mut ReifyM<'_>,
    arr: &LArray<Prod<Expr, Prod<Boxed<bool>, PackedBitVec>>>,
) -> Res<CounterExample> {
    counter_example_of_array(m, arr)
}

/// `CegarCert.solvedWithPreProcessing`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.CegarCert.solvedWithPreProcessing",
    module = "Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic"
)]
pub fn entry_solved_with_pre_processing() -> CegarCert {
    solved_with_pre_processing()
}

/// `CegarCert.ofLratCert cert`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarCert.ofLratCert")]
pub fn entry_of_lrat_cert(cert: LString) -> CegarCert {
    of_lrat_cert(cert)
}

/// `CegarM.createCert cert`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.createCert", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_create_cert(d: &mut CegarM<'_>, cert: lean_types::Option<LString>) -> Res<CegarCert> {
    Ok(create_cert(d, cert))
}

// ----- `TheoryState.new` and its `{}` defaults, `clearCaches`, `takePreProcessCaches`,
// `modifyTheoryState` and `CegarM.run`.

/// `Std.Sat.AIG.empty` at `BVBit`, as `TheoryState.new` takes it: slean-init's Rust (spec 002
/// FR29).
fn aig_empty() -> lean_types::lean_std::internal::sat::aig::basic::AIG<
    lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
> {
    slean_init::sat::lean_std::sat::aig::basic::aig_empty()
}

lean_obj::import! {
    /// `Std.Sat.AIG.toCNF.State.empty aig` at `BVBit`, as the compiled `TheoryState.new`
    /// specializes it.
    fn cnf_state_empty(
        aig: &lean_types::lean_std::internal::sat::aig::basic::AIG<
            lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
        >,
    ) -> lean_types::lean_std::internal::sat::aig::cnf::State<
        lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
    > = "l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg"(aig);
}

/// `FunState`'s `{}`: an empty congruence cache and model.
fn empty_fun_state() -> lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::FunState {
    use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{
        FunModel, FunModelApi, FunState, FunStateApi,
    };
    FunState::mk(HashMap::empty(), FunModel::mk(HashMap::empty()))
}

/// `BitVecState`'s `{}`: the empty AIG, its empty blast cache (`BVLogicalExpr.Cache.empty`) and
/// CNF state.
pub(crate) fn empty_bitvec_state()
-> lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::BitVecState {
    use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{
        BitVecState, BitVecStateApi,
    };
    let aig = aig_empty();
    let cnf = cnf_state_empty(&aig);
    let blast =
        slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::substructure::cache_empty();
    BitVecState::mk(aig, blast, cnf)
}

/// `EprState`'s `{ introduced := problem.introduced }`: no instantiation sets or template yet.
fn initial_epr_state(
    problem: &lean_types::lean::meta::tactic::bv_decide::epr::basic::EprBvProblem,
) -> lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::EprState {
    use lean_types::lean::meta::tactic::bv_decide::epr::basic::EprBvProblemApi;
    use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{EprState, EprStateApi};
    EprState::mk(
        lean_types::Option::none(),
        lean_types::Option::none(),
        problem.introduced().clone(),
    )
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

/// `TheoryState.new problem` (private): a fresh SAT solver, the EPR elements the translation
/// introduced, the rest empty.
pub fn theory_state_new_rs(
    problem: &lean_types::lean::meta::tactic::bv_decide::epr::basic::EprBvProblem,
) -> TheoryState {
    use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::TheoryStateApi;
    let solver = crate::sym::cadical::basic::entry_solver_new();
    TheoryState::mk(
        empty_fun_state(),
        empty_bitvec_state(),
        initial_epr_state(problem),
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

/// `CegarM.liftPreProcessM x`: `x` run by the preprocessor on the goal, with the tactic's
/// preprocessing context minus the passes that only run once up front (enums, structures, fixed
/// width integers, short circuiting, EPR detection) and with its caches handed over and back.
pub fn lift_pre_process_m<R>(
    d: &mut CegarM<'_>,
    x: impl FnOnce(&mut lean_types::monad::PreProcessM<'_>) -> Res<R>,
) -> Res<R> {
    use crate::sym::bv_decide::normalize::basic as nb;
    use lean_obj::monad::{Layer, MonadHandle};
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
        PreProcessContextApi, PreProcessStateApi, Target, TargetApi,
    };
    use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
    let target = Target::mvar_id_target(d.ctx().goal().clone());
    let ctx = nb::tactic_context_pre_process_context(&get_tactic_context(d));
    let cfg = ctx
        .config()
        .clone()
        .with_enums(false)
        .with_structures(false)
        .with_fixed_int(false)
        .with_short_circuit(false)
        .with_epr(false);
    let ctx = nb::pre_process_context_new(ctx.mode(), &cfg, Some(true));
    let caches = take_pre_process_caches(d);
    let gm = d.inner_mut().inner_mut().inner_mut();
    let (val, state) = Layer::run(&ctx, nb::initial_state(target), gm.reborrow(), |p| {
        let p = &mut p.reborrow();
        // `PreProcessM.setCaches caches`
        p.state().update(|s| s.with_caches(caches));
        x(p)
    });
    let val = val?;
    set_pre_process_caches(d, state.caches().clone());
    Ok(val)
}

/// `CegarM.run ctx x goal reflectionResult`: `x` over the goal, its unused hypotheses and the
/// tactic context, from a state with the reflected expression, a fresh theory state and the
/// configured budgets.
pub fn cegar_m_run(
    l: &mut lean_types::monad::LemmaM<'_>,
    ctx: lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext,
    x: impl for<'b> FnOnce(&mut CegarM<'b>) -> Res<lean_obj::Obj>,
    goal: lean_types::lean::expr::MVarId,
    rr: &ReflectionResult,
) -> Res<lean_obj::Obj> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::meta::tactic::bv_decide::prover::basic::ReflectionResultApi;
    use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{
        Context, ContextApi, State, StateApi,
    };
    use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContextApi;
    let config = ctx.config().view();
    let budget = Nat::from_u64(
        config
            .timeout
            .to_u64()
            .unwrap_or(u64::MAX / 1000)
            .saturating_mul(1000),
    );
    let problem = l
        .inner_mut()
        .with_state(|s| s.theory_state().epr_state().problem().clone());
    let state = State::mk(
        rr.sat_expr().clone(),
        LArray::from_vec(Vec::new()),
        LArray::from_vec(Vec::new()),
        true,
        theory_state_new_rs(&problem),
        budget,
        config.cegar_rounds.clone(),
    );
    let cctx = Context::mk(goal, rr.unused_hypotheses().clone(), ctx.clone());
    let (r, _) = lean_obj::monad::Layer::run(&cctx, state, l.reborrow(), |c| x(&mut c.reborrow()));
    r
}

/// `TheoryState.new`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic.0.Lean.Meta.Tactic.BVDecide.CegarM.TheoryState.new",
    world,
    boxed
)]
pub fn entry_theory_state_new(
    problem: &lean_types::lean::meta::tactic::bv_decide::epr::basic::EprBvProblem,
) -> TheoryState {
    theory_state_new_rs(problem)
}

/// `CegarM.modifyTheoryState f` for a compiled `f`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.modifyTheoryState", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_modify_theory_state(d: &mut CegarM<'_>, f: lean_obj::Obj) -> Res<()> {
    use lean_obj::Value;
    let f = lean_obj::closure::Closure::from_obj(f);
    modify_theory_state(d, |s| TheoryState::from_obj(f.apply1(s.into_obj())));
    Ok(())
}

/// `CegarM.clearCaches`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.clearCaches", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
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

/// `CegarM.run ctx x goal reflectionResult` for a compiled `x`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.CegarM.run", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, x16 borrowed, void), red_arg_boxed)]
pub fn entry_cegar_m_run(
    l: &mut lean_types::monad::LemmaM<'_>,
    ctx: lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext,
    x: lean_obj::Obj,
    goal: lean_types::lean::expr::MVarId,
    rr: &ReflectionResult,
) -> Res<lean_obj::Obj> {
    use lean_obj::Value;
    let x = lean_obj::closure::Closure::from_obj(x);
    cegar_m_run(
        l,
        ctx,
        |c| x.call(c, Vec::new()).map_err(Exception::from_obj),
        goal,
        rr,
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Internal.Sat.AIG.empty._at_._private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic.0.Lean.Meta.Tactic.BVDecide.CegarM.TheoryState.new.spec_0", module = "Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic")] pub c_l_std_sat_aig_empty_at_00_private_lean_meta_tactic_bvdecide_prover_cegar_basic_0_lean_meta_tactic_bvdecide_cegarm_theorystate_new_spec_0 "Std.Internal.Sat.AIG.empty._at_._private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic.0.Lean.Meta.Tactic.BVDecide.CegarM.TheoryState.new.spec_0" = {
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
