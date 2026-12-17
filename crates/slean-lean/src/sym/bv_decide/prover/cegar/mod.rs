//! Ports of `Lean.Meta.Tactic.BVDecide.Prover.Cegar`, Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Prover/Cegar/`.

pub mod basic;
pub mod bit_vec;
pub mod function;
pub mod lemmas;
pub mod red_args;

// ----- `Lean/Meta/Tactic/BVDecide/Prover/Cegar.lean`: the lemmas-on-demand solver of
// `bv_decide`.

use lean_obj::{LArray, LString};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::meta::tactic::bv_decide::counterexample::{
    CounterExample as BvCounterExample, CounterExampleApi as _,
};
use lean_types::lean::meta::tactic::bv_decide::prover::basic::{
    ReflectionResult, ReflectionResultApi,
};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{
    CegarCert, Context, ContextApi, CounterExample, State, StateApi,
};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::lemmas::ProcessHypResult;
use lean_types::lean::meta::tactic::bv_decide::tactic_context::{TacticContext, TacticContextApi};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec;
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{CegarM, LemmaM};
use lean_types::prelude::*;
use lean_types::{Boxed, Prod, ProdApi};

type Res<T> = Result<T, Exception>;

type CexArray = LArray<Prod<Expr, Prod<Boxed<bool>, PackedBitVec>>>;

lean_obj::import! {
    /// `lratBitblaster ctx g reflectionResult` (Prover/Bitblast.lean).
    fn lrat_bitblaster(l: &mut LemmaM<'_>, ctx: TacticContext, g: MVarId, r: ReflectionResult) -> Result<Except<BvCounterExample, LString>, Exception> =
        "l_Lean_Meta_Tactic_BVDecide_lratBitblaster"(ctx, g, r, l..12);
    /// `Cegar.checkBitVec` (Prover/Cegar/BitVec.lean).
    fn check_bit_vec(d: &mut CegarM<'_>) -> Result<Except<CexArray, LString>, Exception> =
        "l_Lean_Meta_Tactic_BVDecide_Cegar_checkBitVec"(d..14);
    /// `Cegar.checkUf cex` (Prover/Cegar/Function.lean).
    fn check_uf(d: &mut CegarM<'_>, cex: CounterExample) -> Result<bool, Exception> =
        "l_Lean_Meta_Tactic_BVDecide_Cegar_checkUf"(cex, d..14);
}

/// `CegarM.run ctx x goal reflectionResult`: `x` over a fresh CEGAR state (the reflected
/// expression, a fresh theory state, the configured time and round budgets).
pub fn cegar_m_run<R>(
    l: &mut LemmaM<'_>,
    ctx: &TacticContext,
    goal: MVarId,
    reflection: &ReflectionResult,
    x: impl FnOnce(&mut CegarM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_obj::monad::{Layer, MonadHandle};
    let cfg = ctx.config().clone();
    let state = State::mk(
        reflection.sat_expr().clone(),
        LArray::new(),
        LArray::new(),
        true,
        basic::theory_state_new(),
        cfg.timeout().mul(&lean_obj::Nat::small(1000)),
        cfg.cegar_rounds().clone(),
    );
    let cctx = Context::mk(goal, reflection.unused_hypotheses().clone(), ctx.clone());
    let (r, _s) = Layer::run(&cctx, state, l.reborrow(), |d| x(&mut d.reborrow()));
    r
}

/// `cegarBlaster.checkTermination`: an error once the round budget is spent, else one round
/// consumed.
fn check_termination(d: &mut CegarM<'_>) -> Res<()> {
    use crate::core::rt::trace::MetaStack;
    crate::env::core_m_ops::check_system(d.meta_m_mut().inner_mut(), LString::new("bv_decide"))?;
    if basic::get_rounds(d).is_zero() {
        return crate::meta::imports::throw_error_meta(
            d.meta_m_mut(),
            crate::core::rt::message::of_str(
                "bv_decide reached its round limit, consider increasing it via the `cegarRounds` config option",
            ),
        );
    }
    basic::consume_round(d);
    Ok(())
}

/// `cegarBlaster.configureSolver`: the incremental solver configured for the solver mode.
fn configure_solver(d: &mut CegarM<'_>) {
    let solver = basic::get_sat_solver(d);
    let mode = basic::get_tactic_context(d).config().solver_mode();
    let opts = crate::sym::bv_decide::external::sat_options_add_incremental(
        crate::sym::bv_decide::external::sat_options_of_mode(mode),
    );
    crate::sym::bv_decide::external::sat_options_configure_solver(&opts, &solver);
}

/// `cegarBlaster.cegarLoop`: bitvector solving and uninterpreted-function refinement until no
/// new hypothesis comes up; a counterexample from the last bitvector model otherwise.
fn cegar_loop(
    l: &mut LemmaM<'_>,
    ctx: &TacticContext,
    goal: MVarId,
    reflection: &ReflectionResult,
) -> Res<Except<BvCounterExample, CegarCert>> {
    cegar_m_run(l, ctx, goal, reflection, |d| {
        let mut last_cex: CexArray = LArray::new();
        basic::set_did_change(d, true);
        configure_solver(d);
        while basic::get_did_change(d) {
            check_termination(d)?;
            match check_bit_vec(d)?.view() {
                ExceptView::Ok { a0: cert } => {
                    let cert = basic::create_cert(d, lean_types::Option::some(cert.clone()));
                    return Ok(Except::ok(cert));
                }
                ExceptView::Error { a0: cex } => {
                    last_cex = cex.clone();
                    let cex = basic::counter_example_of_array(d.inner_mut().inner_mut(), cex)?;
                    check_uf(d, cex)?;
                }
                ExceptView::_Phantom(..) => unreachable!(),
            }
            match lemmas::process_new_hyps(d)? {
                ProcessHypResult::Solved => {
                    let cert = basic::create_cert(d, lean_types::Option::none());
                    return Ok(Except::ok(cert));
                }
                ProcessHypResult::NewHyps => basic::set_did_change(d, true),
                ProcessHypResult::None => basic::set_did_change(d, false),
            }
        }
        // The equations of the atoms the solver chose (`synth` ones are left out).
        let equations: Vec<Prod<Expr, PackedBitVec>> = last_cex
            .iter()
            .filter(|p| !p.snd().fst().view())
            .map(|p| Prod::new(p.fst().clone(), p.snd().snd().clone()))
            .collect();
        let fun_atoms: Vec<Expr> = {
            use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
                FunAtomApi, FunStateApi, StateApi as ReifyStateApi, TheoryStateApi,
            };
            d.inner_mut().inner_mut().with_state(|s| {
                s.theory_state()
                    .fun_state()
                    .atoms()
                    .iter()
                    .map(|a| a.fun_expr().clone())
                    .collect()
            })
        };
        let (goal, unused) = (d.ctx().goal().clone(), d.ctx().unused_hypotheses().clone());
        Ok(Except::error(BvCounterExample::mk(
            goal,
            unused,
            LArray::from_vec(equations),
            LArray::from_vec(fun_atoms),
        )))
    })
}

/// `cegarBlaster ctx g reflectionResult`: the CEGAR loop when the configuration needs the
/// incremental solver, the LRAT bitblaster otherwise.
pub fn cegar_blaster(
    l: &mut LemmaM<'_>,
    ctx: &TacticContext,
    g: MVarId,
    reflection: ReflectionResult,
) -> Res<Except<BvCounterExample, CegarCert>> {
    // `BVDecideConfig.needsIncremental` is `uf`.
    if ctx.config().uf() {
        cegar_loop(l, ctx, g, &reflection)
    } else {
        // `(lratBitblaster ctx).map CegarCert.ofLratCert`
        Ok(
            match lrat_bitblaster(l, ctx.clone(), g, reflection)?.view() {
                ExceptView::Ok { a0 } => Except::ok(basic::of_lrat_cert(a0.clone())),
                ExceptView::Error { a0 } => Except::error(a0.clone()),
                ExceptView::_Phantom(..) => unreachable!(),
            },
        )
    }
}

/// `cegarBlaster ctx g reflectionResult`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.cegarBlaster", boxed)]
pub fn entry_cegar_blaster(
    l: &mut LemmaM<'_>,
    ctx: TacticContext,
    g: MVarId,
    reflection: ReflectionResult,
) -> Res<Except<BvCounterExample, CegarCert>> {
    cegar_blaster(l, &ctx, g, reflection)
}

/// `cegarBlaster.checkTermination`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.0.Lean.Meta.Tactic.BVDecide.cegarBlaster.checkTermination",
    boxed
)]
pub fn entry_check_termination(d: &mut CegarM<'_>) -> Res<()> {
    check_termination(d)
}

/// `cegarBlaster.configureSolver`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.0.Lean.Meta.Tactic.BVDecide.cegarBlaster.configureSolver", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn entry_configure_solver(d: &mut CegarM<'_>) -> Res<()> {
    configure_solver(d);
    Ok(())
}

/// `cegarBlaster.cegarLoop ctx g reflectionResult`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.0.Lean.Meta.Tactic.BVDecide.cegarBlaster.cegarLoop",
    boxed
)]
pub fn entry_cegar_loop(
    l: &mut LemmaM<'_>,
    ctx: TacticContext,
    g: MVarId,
    reflection: &ReflectionResult,
) -> Res<Except<BvCounterExample, CegarCert>> {
    cegar_loop(l, &ctx, g, reflection)
}
