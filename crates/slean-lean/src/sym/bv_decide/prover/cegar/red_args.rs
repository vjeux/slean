//! The compiler's `_redArg` forms of the `CegarM` accessors in Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Prover/Cegar/Basic.lean` (Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0): each takes only the parts of the monad it uses (the state reference or the
//! context) and returns its `EST.Out` cell, as the compiled forms do.

use lean_obj::closure::est_out;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{
    CegarHyp, Context, ContextApi, State, StateApi, TheoryStateApi,
};
use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContextApi;
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;

lean_obj::import! {
    /// `ST.Prim.Ref.get`.
    fn st_ref_get_cg(r: &Obj) -> Obj = "lean_st_ref_get";
    /// `ST.Prim.Ref.take`.
    fn st_ref_take_cg(r: &Obj) -> Obj = "lean_st_ref_take";
    /// `ST.Prim.Ref.set` (the runtime's `lean_st_ref_put`).
    fn st_ref_put_cg(r: &Obj, a: Obj) -> Obj = "lean_st_ref_put";
}

fn get(st: &Obj) -> State {
    State::from_obj(st_ref_get_cg(st))
}

fn modify(st: &Obj, f: impl FnOnce(State) -> State) {
    let s = State::from_obj(st_ref_take_cg(st));
    let _ = st_ref_put_cg(st, f(s).into_obj());
}

fn ok(v: Obj) -> Obj {
    est_out(Ok(v))
}

fn unit() -> Obj {
    ok(Obj::boxed(0))
}

/// `getDidChange._redArg`.
pub fn get_did_change(st: &Obj) -> Obj {
    ok(Obj::boxed(get(st).did_change() as usize))
}

/// `setDidChange._redArg v`.
pub fn set_did_change(v: u8, st: &Obj) -> Obj {
    modify(st, |s| s.with_did_change(v != 0));
    unit()
}

/// `getTheoryState._redArg`.
pub fn get_theory_state(st: &Obj) -> Obj {
    ok(get(st).theory_state().clone().into_obj())
}

/// `pushNewHyp._redArg hyp`.
pub fn push_new_hyp(hyp: Obj, st: &Obj) -> Obj {
    modify(st, |s| {
        let mut q: Vec<CegarHyp> = s.hyp_queue().iter().cloned().collect();
        q.push(CegarHyp::from_obj(hyp));
        s.with_hyp_queue(LArray::from_vec(q))
    });
    unit()
}

/// `getUsedHyps._redArg`.
pub fn get_used_hyps(st: &Obj) -> Obj {
    ok(get(st).used_hyps().clone().into_obj())
}

/// `drainNewHyps._redArg`: the queue, moved to the used hypotheses.
pub fn drain_new_hyps(st: &Obj) -> Obj {
    let s = State::from_obj(st_ref_take_cg(st));
    let q = s.hyp_queue().clone();
    let used: Vec<CegarHyp> = s.used_hyps().iter().chain(q.iter()).cloned().collect();
    let s = s
        .with_hyp_queue(LArray::from_vec(Vec::new()))
        .with_used_hyps(LArray::from_vec(used));
    let _ = st_ref_put_cg(st, s.into_obj());
    ok(q.into_obj())
}

/// `getTacticContext._redArg`.
pub fn get_tactic_context(ctx: &Obj) -> Obj {
    ok(Context::from_obj(ctx.clone())
        .tactic_context()
        .clone()
        .into_obj())
}

/// `hasRefinementProcedures._redArg`: whether uninterpreted functions are handled.
pub fn has_refinement_procedures(ctx: &Obj) -> Obj {
    ok(Obj::boxed(
        Context::from_obj(ctx.clone())
            .tactic_context()
            .config()
            .uf() as usize,
    ))
}

/// `consumeSolverTime._redArg ms`.
pub fn consume_solver_time(ms: &Obj, st: &Obj) -> Obj {
    let ms = Nat::from_obj(ms.clone());
    modify(st, |s| {
        let b = s.solver_time_budget_ms().sub(&ms);
        s.with_solver_time_budget_ms(b)
    });
    unit()
}

/// `getSolverTime._redArg`.
pub fn get_solver_time(st: &Obj) -> Obj {
    ok(get(st).solver_time_budget_ms().clone().into_obj())
}

/// `consumeRound._redArg`.
pub fn consume_round(st: &Obj) -> Obj {
    modify(st, |s| {
        let b = s.round_budget().sub(&Nat::small(1));
        s.with_round_budget(b)
    });
    unit()
}

/// `getRounds._redArg`.
pub fn get_rounds(st: &Obj) -> Obj {
    ok(get(st).round_budget().clone().into_obj())
}

/// `setPreProcessCaches._redArg caches`.
pub fn set_pre_process_caches(caches: Obj, st: &Obj) -> Obj {
    modify(st, |s| {
        let ts = s
            .theory_state()
            .clone()
            .with_preprocess_caches(Value::from_obj(caches));
        s.with_theory_state(ts)
    });
    unit()
}
