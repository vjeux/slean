//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Cegar/Subsolver.lean` (Copyright
//! (c) 2026 Lean FRO, LLC, Apache 2.0, new in 4.37): an incremental `QF_BV` subsolver with a
//! push/pop/solve API, incremental preprocessing and bitblasting but no theories, a building
//! block for the other theories (EPR's MBQI).

use lean_obj::{LArray, LString, Nat};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    PreProcessContextApi, PreProcessStateApi, Target, TargetApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::CounterExample;
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::bit_vec::{
    BitVecSolverState, BitVecSolverStateApi,
};
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
    Context as ReifyContext, ContextApi as ReifyContextApi, SatAtBVLogicalApi, State as ReifyState,
};
use lean_types::lean::meta::tactic::bv_decide::tactic_context::{TacticContext, TacticContextApi};
use lean_types::lean::meta::tactic::grind::bv_decide::types::Caches;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr;
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{GrindM, LemmaM, ReifyM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    FALSE = "False",
    TRUE = "True",
}

/// `Subsolver`: the incremental reification state, the preprocessor's rewrite caches, the
/// bitvector solver state (with its assumption levels), the goal and the configuration.
pub struct Subsolver {
    reify_state: ReifyState,
    pre_process_state: Caches,
    bv_solver: BitVecSolverState,
    mvar: MVarId,
    ctx: TacticContext,
}

/// `Subsolver.new ctx mvar reifyState trackFunAtoms`: the configuration without the passes that
/// run once up front (enums, structures, fixed width integers, short circuiting, EPR), UF atoms
/// tracked only when `trackFunAtoms` (the subsolver still treats them as plain atoms), and a fresh
/// incremental SAT solver.
pub fn subsolver_new(
    ctx: &TacticContext,
    mvar: MVarId,
    reify_state: ReifyState,
    track_fun_atoms: bool,
) -> Subsolver {
    let config = ctx
        .config()
        .clone()
        .with_enums(false)
        .with_structures(false)
        .with_fixed_int(false)
        .with_short_circuit(false)
        .with_uf(track_fun_atoms)
        .with_epr(false);
    let ctx = ctx.clone().with_config(config);
    let sat_solver = crate::sym::cadical::basic::entry_solver_new();
    let opts = crate::sym::bv_decide::external::sat_options_add_incremental(
        crate::sym::bv_decide::external::sat_options_of_mode(ctx.config().solver_mode()),
    );
    crate::sym::bv_decide::external::sat_options_configure_solver(&opts, &sat_solver);
    let budget = ctx.config().timeout().mul(&Nat::small(1000));
    Subsolver {
        reify_state,
        pre_process_state: crate::sym::bv_decide::normalize::basic::empty_caches(),
        bv_solver: BitVecSolverState::mk(
            super::basic::empty_bitvec_state(),
            sat_solver,
            budget,
            LArray::new(),
        ),
        mvar,
        ctx,
    }
}

impl Subsolver {
    /// `liftBvSolverM x`: `x` on the bitvector solver state.
    fn lift_bv_solver_m<R>(
        &mut self,
        g: &mut GrindM<'_>,
        x: impl for<'b> FnOnce(&mut lean_types::monad::BvSolverM<'b>) -> Res<R>,
    ) -> Res<R> {
        let state = self.bv_solver.clone();
        self.bv_solver = self
            .bv_solver
            .clone()
            .with_bitvec_state(super::basic::empty_bitvec_state());
        let s = g.inner_mut().inner_mut();
        let (a, state) = super::bit_vec::bv_solver_m_run(s, &self.ctx, state, x)?;
        self.bv_solver = state;
        Ok(a)
    }

    /// `liftReifyM x`: `x` on the reification state, over no hypotheses.
    pub fn lift_reify_m<R>(
        &mut self,
        g: &mut GrindM<'_>,
        x: impl for<'b> FnOnce(&mut ReifyM<'b>) -> Res<R>,
    ) -> Res<R> {
        use lean_obj::monad::{Layer, MonadHandle};
        let ctx = ReifyContext::mk(LArray::new(), self.ctx.config().clone());
        let state = std::mem::replace(
            &mut self.reify_state,
            crate::sym::bv_decide::reflect::basic::default_state(),
        );
        let (a, state) = Layer::run(&ctx, state, g.reborrow(), |r| x(&mut r.reborrow()));
        self.reify_state = state;
        a
    }

    /// `liftPreProcessM x`: `x` run by the preprocessor on a fresh `False` goal in the goal's
    /// context, with the caches handed over and back.
    pub fn lift_pre_process_m<R>(
        &mut self,
        g: &mut GrindM<'_>,
        x: impl FnOnce(&mut lean_types::monad::PreProcessM<'_>) -> Res<R>,
    ) -> Res<R> {
        use crate::sym::bv_decide::normalize::basic as nb;
        use lean_obj::monad::{Layer, MonadHandle};
        let pctx = nb::tactic_context_pre_process_context(&self.ctx);
        let pctx = nb::pre_process_context_new(pctx.mode(), pctx.config(), Some(true));
        let caches = std::mem::replace(&mut self.pre_process_state, nb::empty_caches());
        let m = g.inner_mut().inner_mut().inner_mut();
        let decl = crate::meta::imports::mvar_id_get_decl(m, self.mvar.clone())?;
        use lean_types::lean::metavar_context::MetavarDeclApi;
        let target = crate::meta::meta_basic::exports::mk_fresh_expr_mvar_at(
            m,
            decl.lctx().clone(),
            decl.local_instances().clone(),
            Expr::r#const(FALSE.get().clone(), lean_types::List::nil()),
            lean_types::lean::metavar_context::MetavarKind::from_repr(0),
            lean_types::init::prelude::Name::anonymous(),
            Nat::small(0),
        )?;
        let lean_types::lean::expr::ExprView::Mvar { mvar_id: target_id } = target.view() else {
            unreachable!("mkFreshExprMVarAt returns a metavariable")
        };
        let target_id = target_id.clone();
        let (val, state) = Layer::run(
            &pctx,
            nb::initial_state(Target::mvar_id_target(target_id)),
            g.reborrow(),
            |p| {
                let p = &mut p.reborrow();
                p.state().update(|s| s.with_caches(caches));
                x(p)
            },
        );
        let val = val?;
        self.pre_process_state = state.caches().clone();
        Ok(val)
    }

    /// `reifyNormalized hyps`: hypotheses already in `bv_decide` normal form reified (with the
    /// lemmas reification adds, first) without asserting them.
    pub fn reify_normalized(
        &mut self,
        g: &mut GrindM<'_>,
        hyps: &[Hyp],
    ) -> Res<Vec<BVLogicalExpr>> {
        let hyps = hyps.to_vec();
        self.lift_reify_m(g, move |r| {
            let (sats, lemmas) = crate::sym::bv_decide::reflect::basic::lemma_m_run(
                r,
                crate::sym::bv_decide::prover::basic::empty_lemma_state(),
                move |l: &mut LemmaM<'_>| {
                    let mut out = Vec::new();
                    for hyp in &hyps {
                        crate::env::core_m_ops::check_system(
                            crate::core::rt::trace::MetaStack::meta_m_mut(l).inner_mut(),
                            LString::new("bv_decide"),
                        )?;
                        if crate::meta::expr_match::safe::is_const_of(hyp.r#type(), TRUE.get()) {
                            continue;
                        }
                        let Some(reflected) =
                            crate::sym::bv_decide::reflect::reify::sat_of(l, hyp)?
                        else {
                            let t = hyp.r#type().clone();
                            let msg = crate::m!("Failed to reify subsolver hypothesis ", t);
                            return crate::meta::imports::throw_error_meta(
                                crate::core::rt::trace::MetaStack::meta_m_mut(l),
                                msg,
                            );
                        };
                        out.push(reflected);
                    }
                    Ok(out)
                },
            )?;
            Ok(lemmas
                .iter()
                .cloned()
                .chain(sats)
                .map(|s| s.bv_expr().clone())
                .collect())
        })
    }

    /// `pushReified bvExprs`: a new assertion level of expressions reified in this subsolver's
    /// reification context.
    pub fn push_reified(&mut self, g: &mut GrindM<'_>, bv_exprs: &[BVLogicalExpr]) -> Res<()> {
        let exprs = bv_exprs.to_vec();
        self.lift_bv_solver_m(g, move |b| super::bit_vec::push(b, &exprs))
    }

    /// `pushNormalized hyps`: a new assertion level of normalized hypotheses (no preprocessing).
    pub fn push_normalized(&mut self, g: &mut GrindM<'_>, hyps: &[Hyp]) -> Res<()> {
        let exprs = self.reify_normalized(g, hyps)?;
        self.push_reified(g, &exprs)
    }

    /// `push hyps`: a new assertion level of hypotheses, preprocessed (`false` when the
    /// preprocessor closes them).
    pub fn push(&mut self, g: &mut GrindM<'_>, hyps: &[Hyp]) -> Res<()> {
        let hyps_arr = LArray::from_vec(hyps.to_vec());
        let r = self.lift_pre_process_m(g, move |p| {
            if crate::sym::bv_decide::normalize::bv_normalize(p, Some(hyps_arr))? {
                Ok(None)
            } else {
                Ok(Some(p.with_state(|s| {
                    s.hypotheses().iter().cloned().collect::<Vec<Hyp>>()
                })))
            }
        })?;
        match r {
            Some(hyps) => self.push_normalized(g, &hyps),
            None => self.lift_bv_solver_m(g, |b| {
                super::bit_vec::push(
                    b,
                    &[slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::computed::logical_const_override(false)],
                )
            }),
        }
    }

    /// `pop`: the most recent assertion level popped.
    pub fn pop(&mut self, g: &mut GrindM<'_>) -> Res<()> {
        self.lift_bv_solver_m(g, |b| {
            super::bit_vec::pop(b);
            Ok(())
        })
    }

    /// `check`: whether the pushed assertions are unsatisfiable (`Ok`), else a model (`Err`).
    pub fn check(&mut self, g: &mut GrindM<'_>) -> Res<Result<(), CounterExample>> {
        let res = self.lift_bv_solver_m(g, super::bit_vec::solve)?;
        let assignment = match res {
            Ok(()) => return Ok(Ok(())),
            Err(a) => a,
        };
        let atoms = self.lift_reify_m(g, |r| {
            Ok(crate::sym::bv_decide::reflect::basic::atoms_assignment_map(
                r,
            ))
        })?;
        use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::BitVecStateApi;
        let aig = self.bv_solver.bitvec_state().aig().clone();
        let cex = crate::sym::bv_decide::counterexample::reconstruct_counter_example(
            &aig,
            &assignment,
            &atoms,
        );
        let cex = self.lift_reify_m(g, |r| super::basic::counter_example_of_array(r, &cex))?;
        Ok(Err(cex))
    }

    /// `getReifyState`: the reification state, its atoms' assignment map cached once for every
    /// solver started from it.
    pub fn get_reify_state(&mut self, g: &mut GrindM<'_>) -> Res<ReifyState> {
        self.lift_reify_m(g, |r| {
            crate::sym::bv_decide::reflect::basic::atoms_assignment_map(r);
            Ok(())
        })?;
        Ok(self.reify_state.clone())
    }
}

/// The closed constants of the compiled module: `Std.Sat.AIG.empty` at `BVBit`, as
/// `Subsolver.new` specializes it (`#[Decl.false]` and an empty cache).
pub mod lean_consts {
    use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit;

    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Internal.Sat.AIG.empty._at_.Lean.Meta.Tactic.BVDecide.Cegar.Subsolver.new.spec_0", module = "Lean.Meta.Tactic.BVDecide.Prover.Cegar.Subsolver")] pub c_l_std_sat_aig_empty_at_subsolver_new_spec_0 "Std.Internal.Sat.AIG.empty._at_.Lean.Meta.Tactic.BVDecide.Cegar.Subsolver.new.spec_0" = {
        lean_obj::Value::into_obj(slean_init::sat::lean_std::sat::aig::basic::aig_empty::<BVBit>())
    } }
}
