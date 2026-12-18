//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Main.lean` (Copyright (c) 2024 Lean FRO,
//! LLC, Apache 2.0): the `bv_decide` frontend itself (preprocessing, then reflection and the
//! LRAT bitblaster).

use crate::meta::basic::MetaOps;
use crate::sym::bv_decide::prover::basic::close_with_bv_reflection;
use crate::sym::bv_decide::prover::bitblast::lrat_bitblaster;
use crate::sym::bv_decide::reflect::basic::{m_run, reify_meta};
use lean_obj::{LString, Value};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::bv_decide::counterexample::{
    CounterExample, CounterExampleApi,
};
use lean_types::lean::meta::tactic::bv_decide::main::{Result as BVDecideResult, ResultApi};
use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `bvUnsat g ctx`: the goal reflected and handed to the LRAT bitblaster (`closeWithBVReflection`
/// lifted into an `M.run`).
fn bv_unsat(
    m: &mut MetaM<'_>,
    goal: &MVarId,
    ctx: &TacticContext,
) -> Res<Except<CounterExample, LString>> {
    m_run(m, |r| {
        let res = close_with_bv_reflection(reify_meta(r), goal, |m, g, rr, atoms| {
            lrat_bitblaster(m, ctx, g, rr, atoms)
        })?;
        Ok(Value::from_obj(res.into_obj()))
    })
}

/// `bvDecide' g ctx`: `g` closed by the preprocessing alone (no certificate), or by an LRAT
/// certificate, or a counterexample.
pub fn bv_decide_prime(
    m: &mut MetaM<'_>,
    g: &MVarId,
    ctx: &TacticContext,
) -> Res<Except<CounterExample, BVDecideResult>> {
    use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContextApi;
    let Some(g) = crate::sym::bv_decide::normalize::bv_normalize(m, g.clone(), ctx.config())?
    else {
        return Ok(Except::ok(BVDecideResult::mk(lean_types::Option::none())));
    };
    let r = bv_unsat(m, &g, ctx)?;
    Ok(match r.view() {
        ExceptView::Ok { a0 } => {
            Except::ok(BVDecideResult::mk(lean_types::Option::some(a0.clone())))
        }
        ExceptView::Error { a0 } => Except::error(a0.clone()),
        ExceptView::_Phantom(..) => unreachable!(),
    })
}

/// `bvDecide g ctx`: `bvDecide'`, a counterexample thrown as an error explaining it.
pub fn bv_decide(m: &mut MetaM<'_>, g: &MVarId, ctx: &TacticContext) -> Res<BVDecideResult> {
    match bv_decide_prime(m, g, ctx)?.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0: cex } => {
            let goal = cex.goal().clone();
            let cex = cex.clone();
            m.with_mvar_context(&goal, |m| {
                let error = crate::sym::bv_decide::counterexample::explain_counter_example_quality(
                    m, &cex,
                )?;
                let msg = crate::core::rt::trace::TraceM::add_message_context(m, error)?;
                crate::meta::imports::throw_error_meta(m, msg)
            })
        }
        ExceptView::_Phantom(..) => unreachable!(),
    }
}

/// `bvUnsat g ctx`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Main.0.Lean.Meta.Tactic.BVDecide.bvUnsat",
    boxed
)]
pub fn entry_bv_unsat(
    m: &mut MetaM<'_>,
    g: MVarId,
    ctx: TacticContext,
) -> Res<Except<CounterExample, LString>> {
    bv_unsat(m, &g, &ctx)
}

/// `bvDecide' g ctx`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.bvDecide'", boxed)]
pub fn entry_bv_decide_prime(
    m: &mut MetaM<'_>,
    g: MVarId,
    ctx: TacticContext,
) -> Res<Except<CounterExample, BVDecideResult>> {
    bv_decide_prime(m, &g, &ctx)
}

/// `bvDecide g ctx`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.bvDecide", boxed)]
pub fn entry_bv_decide(m: &mut MetaM<'_>, g: MVarId, ctx: TacticContext) -> Res<BVDecideResult> {
    bv_decide(m, &g, &ctx)
}
