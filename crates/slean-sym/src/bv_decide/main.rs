//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/BVDecide/Main.lean` (Copyright (c) 2024 Lean FRO,
//! LLC, Apache 2.0): the `bv_decide` frontend itself (preprocessing, then reflection and the
//! bitblaster), and the rest of `Prover/Basic.lean`: `closeWithBVReflection` and
//! `UnsatProver.map`.

use crate::bv_decide::normalize::basic::{initial_state, target_mvar_id};
use crate::bv_decide::reflect::basic::{lemma_m_run, reify_m_run};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::bv_decide::counterexample::{
    CounterExample, CounterExampleApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    Hyp, PreProcessStateApi, Target,
};
use lean_types::lean::meta::tactic::bv_decide::prover::basic::{
    ReflectionResult, ReflectionResultApi,
};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::CegarCert;
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::SatAtBVLogicalApi;
use lean_types::lean::meta::tactic::bv_decide::tactic_context::{TacticContext, TacticContextApi};
use lean_types::monad::{GrindM, ReifyM};
use lean_types::prelude::*;
use slean_core::rt::message::{MessageData, of_str};

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
}

lean_obj::import! {
    /// `cegarBlaster ctx`, an `UnsatProver CegarCert` (`g`, the reflection result, `LemmaM`).
    pap fn cegar_blaster_pap(ctx: TacticContext) -> Closure = "l_Lean_Meta_Tactic_BVDecide_cegarBlaster___boxed" / 16;
    /// `toString` of a `BVLogicalExpr`, as compiled `closeWithBVReflection` specializes
    /// `BoolExpr.toString`.
    fn bv_logical_expr_to_string(e: Obj) -> lean_obj::LString =
        "l_Std_Tactic_BVDecide_BoolExpr_toString___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0";
}

/// `g.withContext x` in `ReifyM`.
fn reify_with_mvar_context<R>(
    m: &mut ReifyM<'_>,
    g: &MVarId,
    f: impl FnOnce(&mut ReifyM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl = slean_meta::imports::mvar_id_get_decl(
        m.inner_mut().inner_mut().inner_mut().inner_mut(),
        g.clone(),
    )?;
    let meta_ctx =
        slean_core::rt::core_m::copy_of(m.inner_mut().inner_mut().inner_mut().inner_mut().ctx())
            .with_lctx(decl.lctx().clone())
            .with_local_instances(decl.local_instances().clone());
    m.with_inner(
        |grind| grind.map_inner(|gl| gl.map_inner(|s| s.map_inner(|meta| meta.rebind(&meta_ctx)))),
        f,
    )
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
    let meta = g.inner_mut().inner_mut().inner_mut();
    let decl = slean_meta::imports::mvar_id_get_decl(meta, goal.clone())?;
    let meta_ctx = slean_core::rt::core_m::copy_of(meta.ctx())
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    let mut g2 = g.map_inner(|gl| gl.map_inner(|s| s.map_inner(|meta| meta.rebind(&meta_ctx))));
    f(&mut g2.reborrow())
}

/// `closeWithBVReflection g unsatProver`: the goal's hypotheses reflected into one
/// `BVLogicalExpr` (lemmas included), handed to `unsatProver` (a Lean closure:
/// `g → ReflectionResult → LemmaM (Except CounterExample α)`).
pub fn close_with_bv_reflection(m: &mut ReifyM<'_>, g: &MVarId, unsat_prover: &Obj) -> Res<Obj> {
    let empty = crate::bv_decide::prover::basic::empty_lemma_state();
    reify_with_mvar_context(m, g, |m| {
        let (res, _lemmas) = lemma_m_run(m, empty, |l| {
            let reflection = slean_core::rt::trace::with_trace_node(
                l,
                META_TACTIC_BV.get(),
                slean_core::rt::trace::default_trace_result,
                |_, _| Ok(of_str("Reflecting goal into BVLogicalExpr")),
                |l| crate::bv_decide::prover::basic::reflect_bv(l.inner_mut(), g),
                true,
                "",
            )?;
            let e = reflection.sat_expr().bv_expr().clone().into_obj();
            slean_core::rt::trace::trace(l, META_TACTIC_BV.get(), move || {
                MessageData::compose(
                    lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(
                        "Reflected bv logical expression: ",
                    )),
                    slean_core::rt::message::of_text_string(bv_logical_expr_to_string(e)),
                )
            })?;
            <Closure as Value>::from_obj(unsat_prover.clone())
                .call(l, vec![g.clone().into_obj(), reflection.into_obj()])
                .map_err(Exception::from_obj)
        })?;
        Ok(res)
    })
}

/// `bvUnsat g hypotheses ctx`: the reflected goal handed to the CEGAR bitblaster.
fn bv_unsat(
    gm: &mut GrindM<'_>,
    goal: &MVarId,
    hypotheses: &LArray<Hyp>,
    ctx: &TacticContext,
) -> Res<Except<CounterExample, CegarCert>> {
    let prover = cegar_blaster_pap(ctx.clone()).into_obj();
    reify_m_run(gm, hypotheses, ctx.config().clone(), |r| {
        close_with_bv_reflection(r, goal, &prover).map(Value::from_obj)
    })
}

/// `bvDecide' target ctx`: the target closed by the preprocessing alone, or a CEGAR
/// certificate, or a counterexample.
pub fn bv_decide_prime(
    gm: &mut GrindM<'_>,
    target: Target,
    ctx: &TacticContext,
) -> Res<Except<CounterExample, CegarCert>> {
    use lean_obj::monad::{Layer, MonadHandle};
    let pctx = crate::bv_decide::normalize::basic::tactic_context_pre_process_context(ctx);
    let (r, _state) = Layer::run(&pctx, initial_state(target), gm.reborrow(), |p| {
        let p = &mut p.reborrow();
        if crate::bv_decide::normalize::bv_normalize(p, None)? {
            // `.ok ⟨.solvedWithPreProcessing⟩` (`Result` is its certificate at runtime).
            return Ok(Except::ok(
                lean_calls::lean::meta::tactic::bv_decide::prover::cegar::basic::SOLVED_WITH_PRE_PROCESSING
                    .get()
                    .clone(),
            ));
        }
        let goal = p.with_state(|s| target_mvar_id(s.target()));
        let hyps = p.with_state(|s| s.hypotheses().clone());
        let r = bv_unsat(p.inner_mut(), &goal, &hyps, ctx)?;
        Ok(match r.view() {
            ExceptView::Ok { a0 } => Except::ok(a0.clone()),
            ExceptView::Error { a0 } => Except::error(a0.clone()),
            ExceptView::_Phantom(..) => unreachable!(),
        })
    });
    r
}

/// `bvDecide target ctx`: `bvDecide'`, a counterexample thrown as an error explaining it.
pub fn bv_decide(gm: &mut GrindM<'_>, target: Target, ctx: &TacticContext) -> Res<CegarCert> {
    match bv_decide_prime(gm, target, ctx)?.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0: cex } => {
            let goal = cex.goal().clone();
            let cex = cex.clone();
            grind_with_mvar_context(gm, &goal, |gm| {
                let meta = gm.inner_mut().inner_mut().inner_mut();
                let error =
                    crate::bv_decide::counterexample::explain_counter_example_quality(meta, &cex)?;
                let msg = slean_core::rt::trace::TraceM::add_message_context(meta, error)?;
                slean_meta::imports::throw_error_meta(meta, msg)
            })
        }
        ExceptView::_Phantom(..) => unreachable!(),
    }
}

/// `UnsatProver.map f x`: `x`'s result mapped by `f` (both Lean closures).
pub fn unsat_prover_map(
    l: &mut lean_types::monad::LemmaM<'_>,
    f: &Obj,
    x: &Obj,
    g: MVarId,
    r: ReflectionResult,
) -> Res<Obj> {
    let res = <Closure as Value>::from_obj(x.clone())
        .call(l, vec![g.into_obj(), r.into_obj()])
        .map_err(Exception::from_obj)?;
    let res = Except::<CounterExample, Obj>::from_obj(res);
    Ok(match res.view() {
        ExceptView::Ok { a0 } => Except::<CounterExample, Obj>::ok(
            <Closure as Value>::from_obj(f.clone()).apply(vec![a0.clone()]),
        )
        .into_obj(),
        ExceptView::Error { a0 } => Except::<CounterExample, Obj>::error(a0.clone()).into_obj(),
        ExceptView::_Phantom(..) => unreachable!(),
    })
}

/// `closeWithBVReflection g unsatProver`.
pub fn entry_close_with_bv_reflection(
    m: &mut ReifyM<'_>,
    g: MVarId,
    unsat_prover: Obj,
) -> Res<Except<CounterExample, Obj>> {
    close_with_bv_reflection(m, &g, &unsat_prover).map(Value::from_obj)
}

/// `UnsatProver.map f x g r`.
pub fn entry_unsat_prover_map(
    l: &mut lean_types::monad::LemmaM<'_>,
    f: Obj,
    x: Obj,
    g: MVarId,
    r: ReflectionResult,
) -> Res<Except<CounterExample, Obj>> {
    unsat_prover_map(l, &f, &x, g, r).map(Value::from_obj)
}

/// `bvUnsat g hypotheses ctx`.
pub fn entry_bv_unsat(
    gm: &mut GrindM<'_>,
    g: MVarId,
    hypotheses: LArray<Hyp>,
    ctx: TacticContext,
) -> Res<Except<CounterExample, CegarCert>> {
    bv_unsat(gm, &g, &hypotheses, &ctx)
}

/// `bvDecide' target ctx`.
pub fn entry_bv_decide_prime(
    gm: &mut GrindM<'_>,
    target: Target,
    ctx: TacticContext,
) -> Res<Except<CounterExample, CegarCert>> {
    bv_decide_prime(gm, target, &ctx)
}

/// `bvDecide target ctx`.
pub fn entry_bv_decide(gm: &mut GrindM<'_>, target: Target, ctx: TacticContext) -> Res<CegarCert> {
    bv_decide(gm, target, &ctx)
}
