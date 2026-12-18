//! Port of `reductionPass` from Lean v4.34.1's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/Reduction.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): zeta, zeta-delta, beta and ground evaluation in every hypothesis
//! (`reductionPass._lam_4`, over the `pre` chain's tail `_lam_1`/`_lam_0` and the `post` `_lam_2`
//! the compiled constant closes over).

use crate::sym::bv_decide::normalize::basic::{map_dsimp_hyps, target_mvar_id, with_mvar_context};
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::d_simp::d_simp_m::{
    Config, ConfigApi, Methods, MethodsApi, Result as DResult, ResultApi, ResultView,
};
use lean_types::lean::meta::sym::d_simp::eval_ground::{EvalStepConfig, EvalStepConfigApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    PreProcessContextApi, PreProcessStateApi,
};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{DSimpFamily, DSimpM, PreProcessM};

type Res<T> = Result<T, Exception>;

type DSimproc = fn(&mut DSimpM<'_>, Expr) -> Res<DResult>;

/// `f >> g` (`DSimproc.andThen`): `g` on `f`'s result unless `f` is done.
fn and_then(d: &mut DSimpM<'_>, fs: &[DSimproc], e: Expr) -> Res<DResult> {
    let Some((f, rest)) = fs.split_first() else {
        return Ok(DResult::rfl(false));
    };
    if rest.is_empty() {
        return f(d, e);
    }
    let r = f(d, e.clone())?;
    match r.view() {
        ResultView::Rfl { done: true } | ResultView::Step { done: true, .. } => Ok(r),
        ResultView::Rfl { done: false } => and_then(d, rest, e),
        ResultView::Step {
            e_prime,
            done: false,
        } => {
            let e2 = e_prime.clone();
            match and_then(d, rest, e2.clone())?.view() {
                ResultView::Rfl { done } => Ok(DResult::step(e2, done)),
                ResultView::Step { e_prime, done } => Ok(DResult::step(e_prime.clone(), done)),
                ResultView::_Phantom(..) => unreachable!(),
            }
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

fn eval_ground(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    crate::sym::d_simp::eval_ground::eval_ground(d, &EvalStepConfig::mk(Nat::small(255)), e)
}

const PRE: [DSimproc; 4] = [
    eval_ground,
    crate::sym::d_simp::reduce::zeta,
    crate::sym::d_simp::reduce::zeta_delta_all,
    crate::sym::d_simp::reduce::beta,
];

/// `reductionPass.run'`.
pub fn reduction_run(m: &mut PreProcessM<'_>) -> Res<bool> {
    let cfg = m.ctx().config().clone();
    let config = Config::mk(cfg.max_steps().clone(), true);
    let pre = Closure::from_monadic_fn::<DSimpFamily>(1, |d, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        and_then(d, &PRE, e)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    let post =
        Closure::from_monadic_fn::<DSimpFamily>(1, |_d, _args| Ok(DResult::rfl(false).into_obj()));
    let methods = Methods::mk(pre.into_obj(), post.into_obj());
    let g = m.with_state(|s| target_mvar_id(s.target()));
    with_mvar_context(m, &g, |m| map_dsimp_hyps(m, &methods, &config))
}

/// `reductionPass._lam_4 tail post`: the pass body. `tail` (`zeta >> zetaDeltaAll >> beta`) and
/// `post` are the closures the constant captures; the body builds the same methods in Rust.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.reductionPass._lam_4",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_reduction_run(m: &mut PreProcessM<'_>, _tail: Obj, _post: Obj) -> Res<Obj> {
    Ok(Obj::boxed(reduction_run(m)? as usize))
}

/// `reductionPass._lam_0 () e`: `zetaDeltaAll >> beta`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.reductionPass._lam_0",
    via = "Lean.Meta.Sym.DSimp.DSimpM",
    boxed
)]
pub fn entry_reduction_lam_0(d: &mut DSimpM<'_>, _unit: Obj, e: Obj) -> Res<Obj> {
    Ok(and_then(d, &PRE[2..], Expr::from_obj(e))?.into_obj())
}

/// `reductionPass._lam_1 tail () e`: `zeta >> tail ()`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.reductionPass._lam_1",
    via = "Lean.Meta.Sym.DSimp.DSimpM",
    boxed
)]
pub fn entry_reduction_lam_1(d: &mut DSimpM<'_>, _tail: Obj, _unit: Obj, e: Obj) -> Res<Obj> {
    Ok(and_then(d, &PRE[1..], Expr::from_obj(e))?.into_obj())
}

/// `reductionPass._lam_2 e`: the methods' `post`, `.rfl`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.reductionPass._lam_2",
    via = "Lean.Meta.Sym.DSimp.DSimpM",
    boxed
)]
pub fn entry_reduction_lam_2(_d: &mut DSimpM<'_>, _e: &Obj) -> Res<Obj> {
    Ok(DResult::rfl(false).into_obj())
}

lean_obj::import! {
    pap fn reduction_lam_0() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_reductionPass___lam__0___boxed" / 12;
    pap fn reduction_lam_1(lam_0: Obj) -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_reductionPass___lam__1___boxed" / 13;
    pap fn reduction_lam_2() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_reductionPass___lam__2___boxed" / 11;
    pap fn reduction_run_pap(tail: Obj, post: Obj) -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_reductionPass___lam__4___boxed" / 14;
}

/// `reductionPass`: the pass named `reductionPass`, its `run'` the exported body over the `pre`
/// chain's tail and the `post` (closures over native code, as the compiled constant holds them).
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.reductionPass",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Reduction"
)]
pub fn reduction_pass() -> lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass {
    use lean_types::init::prelude::{Name, NameApi};
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{Pass, PassApi};
    let tail = reduction_lam_1(reduction_lam_0().into_obj());
    let run = reduction_run_pap(tail.into_obj(), reduction_lam_2().into_obj());
    Pass::mk(
        Name::str(Name::anonymous(), lean_obj::LString::new("reductionPass")),
        run.into_obj(),
    )
}
