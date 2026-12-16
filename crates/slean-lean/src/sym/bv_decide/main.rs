//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/BVDecide/Main.lean` (Copyright (c) 2024 Lean FRO,
//! LLC, Apache 2.0): the `bv_decide` frontend itself (preprocessing, then reflection and the
//! bitblaster).

use crate::sym::bv_decide::normalize::basic::{initial_state, target_mvar_id};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Value};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::bv_decide::counterexample::{
    CounterExample, CounterExampleApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    Hyp, PreProcessStateApi, Target,
};
use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext;
use lean_types::monad::GrindM;

type Res<T> = Result<T, Exception>;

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
    let decl = crate::meta::imports::mvar_id_get_decl(meta, goal.clone())?;
    let meta_ctx = crate::core::rt::core_m::copy_of(meta.ctx())
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    let mut g2 = g.map_inner(|gl| gl.map_inner(|s| s.map_inner(|meta| meta.rebind(&meta_ctx))));
    f(&mut g2.reborrow())
}

slean_version::if_ge_4_36! {
    use crate::sym::bv_decide::reflect::basic::reify_m_run;
    use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::CegarCert;
    use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContextApi;

    lean_obj::import! {
        /// `cegarBlaster ctx`, an `UnsatProver CegarCert` (`g`, the reflection result, `LemmaM`).
        pap fn cegar_blaster_pap(ctx: TacticContext) -> Closure = "l_Lean_Meta_Tactic_BVDecide_cegarBlaster___boxed" / 16;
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
            crate::sym::bv_decide::prover::basic::close_with_bv_reflection(
                r,
                goal,
                &<Closure as Value>::from_obj(prover.clone()),
            )
            .map(Value::from_obj)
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
        let pctx = crate::sym::bv_decide::normalize::basic::tactic_context_pre_process_context(ctx);
        let (r, _state) = Layer::run(&pctx, initial_state(target), gm.reborrow(), |p| {
            let p = &mut p.reborrow();
            if crate::sym::bv_decide::normalize::bv_normalize(p, None)? {
                // `.ok ⟨.solvedWithPreProcessing⟩` (`Result` is its certificate at runtime).
                return Ok(Except::ok(
                    crate::lean_globals::lean::meta::tactic::bv_decide::prover::cegar::basic::SOLVED_WITH_PRE_PROCESSING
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
                        crate::sym::bv_decide::counterexample::explain_counter_example_quality(meta, &cex)?;
                    let msg = crate::core::rt::trace::TraceM::add_message_context(meta, error)?;
                    crate::meta::imports::throw_error_meta(meta, msg)
                })
            }
            ExceptView::_Phantom(..) => unreachable!(),
        }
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
}

slean_version::if_lt_4_36! {
    use crate::sym::bv_decide::reflect::basic::reify_m_run_sym;
    use lean_obj::LString;
    use lean_types::lean::meta::tactic::bv_decide::main::{Result as BvResult, ResultApi as _};
    use lean_types::monad::SymM;
    use lean_types::{Option as LOption, OptionApi as _};

    lean_obj::import! {
        /// `lratBitblaster ctx` (<= v4.35 `UnsatProver LratCert`: `goal, rr, atoms` in `MetaM`).
        pap fn lrat_bitblaster_pap(ctx: TacticContext) -> Closure = "l_Lean_Meta_Tactic_BVDecide_lratBitblaster___boxed" / 9;
    }

    /// `bvUnsat g hypotheses ctx` (<= v4.35, in `SymM`).
    pub fn bv_unsat_v35(
        sm: &mut SymM<'_>,
        goal: &MVarId,
        hypotheses: &LArray<Hyp>,
        ctx: &TacticContext,
    ) -> Res<Except<CounterExample, LString>> {
        let prover = lrat_bitblaster_pap(ctx.clone()).into_obj();
        reify_m_run_sym(sm, hypotheses, |r| {
            crate::sym::bv_decide::prover::basic::close_with_bv_reflection(
                r,
                goal,
                &<Closure as Value>::from_obj(prover.clone()),
            )
            .map(Value::from_obj)
        })
    }

    /// `bvDecide' target ctx` (<= v4.35).
    pub fn bv_decide_prime_v35(
        gm: &mut GrindM<'_>,
        target: Target,
        ctx: &TacticContext,
    ) -> Res<Except<CounterExample, BvResult>> {
        use lean_obj::monad::{Layer, MonadHandle};
        let pctx = crate::sym::bv_decide::normalize::basic::tactic_context_pre_process_context(ctx);
        let (r, _state) = Layer::run(&pctx, initial_state(target), gm.reborrow(), |p| {
            let p = &mut p.reborrow();
            if crate::sym::bv_decide::normalize::bv_normalize(p, None)? {
                return Ok(Except::ok(BvResult::mk(LOption::none())));
            }
            let goal = p.with_state(|s| target_mvar_id(s.target()));
            let hyps = p.with_state(|s| s.hypotheses().clone());
            let r = bv_unsat_v35(p.inner_mut().inner_mut().inner_mut(), &goal, &hyps, ctx)?;
            Ok(match r.view() {
                ExceptView::Ok { a0 } => Except::ok(BvResult::mk(LOption::some(a0.clone()))),
                ExceptView::Error { a0 } => Except::error(a0.clone()),
                ExceptView::_Phantom(..) => unreachable!(),
            })
        });
        r
    }

    /// `bvDecide target ctx` (<= v4.35).
    pub fn bv_decide_v35(gm: &mut GrindM<'_>, target: Target, ctx: &TacticContext) -> Res<BvResult> {
        match bv_decide_prime_v35(gm, target, ctx)?.view() {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0: cex } => {
                let goal = cex.goal().clone();
                let cex = cex.clone();
                grind_with_mvar_context(gm, &goal, |gm| {
                    let meta = gm.inner_mut().inner_mut().inner_mut();
                    let error =
                        crate::sym::bv_decide::counterexample::explain_counter_example_quality(meta, &cex)?;
                    let msg = crate::core::rt::trace::TraceM::add_message_context(meta, error)?;
                    crate::meta::imports::throw_error_meta(meta, msg)
                })
            }
            ExceptView::_Phantom(..) => unreachable!(),
        }
    }

    pub fn entry_bv_unsat(
        sm: &mut SymM<'_>,
        g: MVarId,
        hypotheses: LArray<Hyp>,
        ctx: TacticContext,
    ) -> Res<Except<CounterExample, LString>> {
        bv_unsat_v35(sm, &g, &hypotheses, &ctx)
    }

    pub fn entry_bv_decide_prime(
        gm: &mut GrindM<'_>,
        target: Target,
        ctx: TacticContext,
    ) -> Res<Except<CounterExample, BvResult>> {
        bv_decide_prime_v35(gm, target, &ctx)
    }

    pub fn entry_bv_decide(
        gm: &mut GrindM<'_>,
        target: Target,
        ctx: TacticContext,
    ) -> Res<BvResult> {
        bv_decide_v35(gm, target, &ctx)
    }
}
