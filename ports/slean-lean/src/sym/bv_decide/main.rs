//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/BVDecide/Main.lean` (Copyright (c) 2024 Lean FRO,
//! LLC, Apache 2.0): the `bv_decide` frontend itself (preprocessing, then reflection and the
//! LRAT bitblaster).

use crate::sym::bv_decide::normalize::basic::{initial_state, target_mvar_id};
use crate::sym::bv_decide::prover::basic::close_with_bv_reflection;
use crate::sym::bv_decide::prover::bitblast::lrat_bitblaster;
use crate::sym::bv_decide::reflect::basic::m_run;
use lean_obj::{LArray, LString, Value};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::bv_decide::counterexample::{
    CounterExample, CounterExampleApi,
};
use lean_types::lean::meta::tactic::bv_decide::main::{Result as BVDecideResult, ResultApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    Hyp, PreProcessStateApi, Target,
};
use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext;
use lean_types::monad::{GrindM, SymM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// The `SymM` under `GrindM` (`ReaderT Grind.Context (StateRefT Grind.State SymM)`).
fn grind_sym<'b, 'a>(g: &'b mut GrindM<'a>) -> &'b mut SymM<'a> {
    g.inner_mut().inner_mut()
}

/// `g.withContext x` in `GrindM`.
fn grind_with_mvar_context<R>(
    g: &mut GrindM<'_>,
    goal: &MVarId,
    f: impl FnOnce(&mut GrindM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_obj::monad::MonadHandle;
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let meta = grind_sym(g).inner_mut();
    let decl = crate::meta::imports::mvar_id_get_decl(meta, goal.clone())?;
    let meta_ctx = crate::core::rt::core_m::copy_of(meta.ctx())
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    let mut g2 = g.map_inner(|gl| gl.map_inner(|s| s.map_inner(|meta| meta.rebind(&meta_ctx))));
    f(&mut g2.reborrow())
}

/// `bvUnsat g hypotheses ctx`: the reflected goal handed to the LRAT bitblaster.
fn bv_unsat(
    s: &mut SymM<'_>,
    goal: &MVarId,
    hypotheses: &LArray<Hyp>,
    ctx: &TacticContext,
) -> Res<Except<CounterExample, LString>> {
    m_run(s, hypotheses, |r| {
        let res = close_with_bv_reflection(r, goal, |m, g, rr, atoms| {
            lrat_bitblaster(m, ctx, g, rr, atoms)
        })?;
        Ok(Value::from_obj(res.into_obj()))
    })
}

/// `bvDecide' target ctx`: the target closed by the preprocessing alone (no certificate), or by an
/// LRAT certificate, or a counterexample.
pub fn bv_decide_prime(
    gm: &mut GrindM<'_>,
    target: Target,
    ctx: &TacticContext,
) -> Res<Except<CounterExample, BVDecideResult>> {
    use lean_obj::monad::{Layer, MonadHandle};
    let pctx = crate::sym::bv_decide::normalize::basic::tactic_context_pre_process_context(ctx);
    let (r, _state) = Layer::run(&pctx, initial_state(target), gm.reborrow(), |p| {
        let p = &mut p.reborrow();
        if crate::sym::bv_decide::normalize::bv_normalize(p)? {
            return Ok(Except::ok(BVDecideResult::mk(lean_types::Option::none())));
        }
        let goal = p.with_state(|s| target_mvar_id(s.target()));
        let hyps = p.with_state(|s| s.hypotheses().clone());
        let r = bv_unsat(grind_sym(p.inner_mut()), &goal, &hyps, ctx)?;
        Ok(match r.view() {
            ExceptView::Ok { a0 } => {
                Except::ok(BVDecideResult::mk(lean_types::Option::some(a0.clone())))
            }
            ExceptView::Error { a0 } => Except::error(a0.clone()),
            ExceptView::_Phantom(..) => unreachable!(),
        })
    });
    r
}

/// `bvDecide target ctx`: `bvDecide'`, a counterexample thrown as an error explaining it.
pub fn bv_decide(gm: &mut GrindM<'_>, target: Target, ctx: &TacticContext) -> Res<BVDecideResult> {
    match bv_decide_prime(gm, target, ctx)?.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0: cex } => {
            let goal = cex.goal().clone();
            let cex = cex.clone();
            grind_with_mvar_context(gm, &goal, |gm| {
                let meta = grind_sym(gm).inner_mut();
                let error = crate::sym::bv_decide::counterexample::explain_counter_example_quality(
                    meta, &cex,
                )?;
                let msg = crate::core::rt::trace::TraceM::add_message_context(meta, error)?;
                crate::meta::imports::throw_error_meta(meta, msg)
            })
        }
        ExceptView::_Phantom(..) => unreachable!(),
    }
}

/// `bvUnsat g hypotheses ctx`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Main.0.Lean.Meta.Tactic.BVDecide.bvUnsat",
    boxed
)]
pub fn entry_bv_unsat(
    s: &mut SymM<'_>,
    g: MVarId,
    hypotheses: LArray<Hyp>,
    ctx: TacticContext,
) -> Res<Except<CounterExample, LString>> {
    bv_unsat(s, &g, &hypotheses, &ctx)
}

/// `bvDecide' target ctx`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.bvDecide'", boxed)]
pub fn entry_bv_decide_prime(
    gm: &mut GrindM<'_>,
    target: Target,
    ctx: TacticContext,
) -> Res<Except<CounterExample, BVDecideResult>> {
    bv_decide_prime(gm, target, &ctx)
}

/// `bvDecide target ctx`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.bvDecide", boxed)]
pub fn entry_bv_decide(
    gm: &mut GrindM<'_>,
    target: Target,
    ctx: TacticContext,
) -> Res<BVDecideResult> {
    bv_decide(gm, target, &ctx)
}
