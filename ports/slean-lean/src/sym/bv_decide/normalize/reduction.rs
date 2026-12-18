//! Port of `reductionPass`'s body from Lean v4.37.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/Reduction.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): zeta, zeta-delta, beta, ground evaluation, matches and projections of
//! constructors reduced in every hypothesis (`reductionPass._lam_1`).

use crate::sym::bv_decide::normalize::basic::{
    dsimp_hyp, map_hyps, target_mvar_id, with_mvar_context,
};
use lean_obj::closure::Closure;
use lean_obj::{Nat, Value};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::d_simp::d_simp_m::{
    Config, ConfigApi, Methods, MethodsApi, Result as DResult, ResultApi, ResultView,
};
use lean_types::lean::meta::sym::d_simp::eval_ground::{EvalStepConfig, EvalStepConfigApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    DSimpCacheId, PreProcessContextApi, PreProcessStateApi,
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
    // `{}`: `maxExponent := 255`, `maxShiftLeft := 65536`.
    let config = EvalStepConfig::mk(Nat::small(255), Nat::small(65536));
    crate::sym::d_simp::eval_ground::eval_ground(d, &config, e)
}

fn dsimp_match(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    crate::sym::d_simp::reduce::dsimp_match(d, &e)
}

fn dsimp_proj_prime(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    crate::sym::bv_decide::normalize::procs::entry_dsimp_proj_q(d, e)
}

const PRE: [DSimproc; 6] = [
    eval_ground,
    crate::sym::d_simp::reduce::zeta,
    crate::sym::d_simp::reduce::zeta_delta_all,
    crate::sym::d_simp::reduce::beta,
    dsimp_match,
    dsimp_proj_prime,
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
    with_mvar_context(m, &g, |m| {
        map_hyps(m, |m, hyp| {
            dsimp_hyp(m, DSimpCacheId::Reduction, &methods, &config, hyp)
        })
    })
}

/// `reductionPass._lam_1`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.reductionPass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_reduction_run(m: &mut PreProcessM<'_>) -> Res<lean_obj::Obj> {
    Ok(lean_obj::Obj::boxed(reduction_run(m)? as usize))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_reductionpass_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_reductionPass___lam__1___boxed" / 12;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.reductionPass", module = "Lean.Meta.Tactic.BVDecide.Normalize.Reduction")] pub c_l_lean_meta_tactic_bvdecide_normalize_reductionpass "Lean.Meta.Tactic.BVDecide.Normalize.reductionPass" = {
        let v1168_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_reductionpass_lam_1_boxed_0());
        let v1167_x_1 = s("reductionPass");
        let v1168_x_2 = f_l_lean_name_mkstr1(v1167_x_1.clone());
        ctor(0, [v1168_x_2.clone(), v1168_x_1.clone()], 0).finish()
    } }
}
