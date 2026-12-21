//! Port of Lean v4.38.0-rc2's `src/Lean/Elab/Tactic/VCGen/Simp.lean`
//! (Copyright Lean FRO LLC, Apache 2.0): simplifying terms and goals with `Scope.substs` and
//! `Context.simpMethods` on the persistent `State.simpState` cache.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::imports::MetaResult;
use crate::tactic_do::vc_gen::handles::sym_v;
use lean_obj::{Obj, Value as _};
use lean_types::lean::elab::tactic::vc_gen::context::{ContextApi as _, Scope, ScopeApi as _};
use lean_types::lean::meta::sym::simp::goal::SimpGoalResult;
use lean_types::lean::meta::sym::simp::simp_m::{
    Methods, MethodsApi as _, Result as SResult, ResultApi as _, ResultView,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::VCGenM;
use slean_rt::containers::TreeMapExt as _;

fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    slean_leanobj::expr_lt::name_cmp(a.name().as_obj(), b.name().as_obj())
}

fn substs_map(scope: &Scope) -> TreeMap<FVarId, lean_types::Prod<Expr, FVarId>> {
    TreeMap::from_obj(scope.substs().clone())
}

/// `eqsSimproc scope`: rewrite a local `x` to `t` with `h : x = t` from `scope.substs`.
pub fn eqs_simproc(scope: &Scope, e: &Expr) -> SResult {
    let ExprView::Fvar { fvar_id } = e.view() else {
        return SResult::rfl(false, false);
    };
    let map = substs_map(scope);
    let Some(pair) = map.get(&fvar_cmp, fvar_id) else {
        return SResult::rfl(false, false);
    };
    let t = pair.fst().clone();
    let h = Expr::fvar(pair.snd().clone());
    SResult::step(t, h, false, true)
}

/// `runCachedSimp methods k`: run `k` with `methods` on the persistent `State.simpState`.
pub fn run_cached_simp<T>(
    v: &mut VCGenM<'_>,
    methods: &Methods,
    k: impl for<'b> FnOnce(&mut lean_types::monad::SimpM<'b>) -> crate::sym::simp::simp_m::Res<T>,
) -> MetaResult<T> {
    crate::tactic_do::vc_gen::context::run_simp(v, methods, k)
}

fn call_sym_simp_closure(
    sm: &mut lean_types::monad::SimpM<'_>,
    k: &Obj,
    e: Expr,
) -> crate::sym::simp::simp_m::Res<SResult> {
    crate::sym::simp::simp_m::call_simproc(sm, k, e)
}

fn expr_has_any_fvar(e: &Expr, pred: &impl Fn(&FVarId) -> bool) -> bool {
    match e.view() {
        ExprView::Fvar { fvar_id } => pred(fvar_id),
        ExprView::App { r#fn, arg } => {
            expr_has_any_fvar(r#fn, pred) || expr_has_any_fvar(arg, pred)
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => expr_has_any_fvar(binder_type, pred) || expr_has_any_fvar(body, pred),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            expr_has_any_fvar(r#type, pred)
                || expr_has_any_fvar(value, pred)
                || expr_has_any_fvar(body, pred)
        }
        ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
            expr_has_any_fvar(expr, pred)
        }
        _ => false,
    }
}

pub fn expr_has_any_fvar_in_substs(scope: &Scope, e: &Expr) -> bool {
    let map = substs_map(scope);
    !map.is_empty() && expr_has_any_fvar(e, &|id| map.contains(&fvar_cmp, id))
}

/// Rust-native `runSubsts` without building an intermediate Lean closure for `k`.
pub fn run_substs_fn<F>(v: &mut VCGenM<'_>, scope: &Scope, e: Expr, k: F) -> MetaResult<SResult>
where
    F: for<'b> FnOnce(
        &mut lean_types::monad::SimpM<'b>,
        Expr,
    ) -> crate::sym::simp::simp_m::Res<SResult>,
{
    let map = substs_map(scope);
    if map.is_empty() || !expr_has_any_fvar(&e, &|id| map.contains(&fvar_cmp, id)) {
        return Ok(SResult::rfl(false, false));
    }
    let scope_cl = scope.clone();
    let pre = lean_obj::closure::Closure::from_fn_local(1, move |args| {
        let e = Expr::from_obj(args[0].clone());
        let r = eqs_simproc(&scope_cl, &e);
        let res = r.into_obj();
        lean_obj::closure::Closure::from_fn_local(10, move |sargs| {
            let w = sargs[9].clone();
            lean_obj::Obj::new_ctor(0, [res.clone(), w], 0).finish()
        })
        .into_obj()
    })
    .into_obj();
    let post = lean_obj::closure::Closure::from_fn_local(1, |_| {
        let res = SResult::rfl(false, false).into_obj();
        lean_obj::closure::Closure::from_fn_local(10, move |sargs| {
            let w = sargs[9].clone();
            lean_obj::Obj::new_ctor(0, [res.clone(), w], 0).finish()
        })
        .into_obj()
    })
    .into_obj();
    let methods = Methods::mk(pre, post);
    let config = v.ctx().simp_config().clone();
    crate::sym::simp::simp_m::simp_m_run_prime(sym_v(v), &methods, config, |sm| k(sm, e))
}

/// Rust-native `runSimp`: `runSubsts`, then simplify with `Context.simpMethods` on `State.simpState`.
pub fn run_simp_fn<F>(v: &mut VCGenM<'_>, scope: &Scope, e: Expr, k: F) -> MetaResult<SResult>
where
    F: Fn(&mut lean_types::monad::SimpM<'_>, Expr) -> crate::sym::simp::simp_m::Res<SResult>,
{
    let r = run_substs_fn(v, scope, e.clone(), |sm, x| k(sm, x))?;
    let Some(methods) = v.ctx().simp_methods().get().cloned() else {
        return Ok(r);
    };
    match r.view() {
        ResultView::Rfl { .. } => run_cached_simp(v, &methods, |sm| k(sm, e)),
        ResultView::Step {
            e_prime,
            proof,
            context_dependent,
            ..
        } => {
            let e2 = e_prime.clone();
            let h = proof.clone();
            let cd = context_dependent;
            let r2 = run_cached_simp(v, &methods, |sm| k(sm, e2.clone()))?;
            crate::sym::simp::result::mk_eq_trans_result(sym_v(v), &e, e2, h, &r2, cd)
        }
    }
}

/// Rust-native `Scope.simpGoal`: simplify `goal`'s target inside `goal`'s local context.
pub fn scope_simp_goal_fn<F>(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    goal: &MVarId,
    k: F,
) -> MetaResult<SimpGoalResult>
where
    F: Fn(&mut lean_types::monad::SimpM<'_>, Expr) -> crate::sym::simp::simp_m::Res<SResult>,
{
    let goal2 = goal.clone();
    crate::tactic_do::vc_gen::handles::with_mvar_context_v(v, goal, move |v| {
        let ty = crate::meta::imports::mvar_id_get_decl(
            crate::tactic_do::vc_gen::handles::meta_v(v),
            goal2.clone(),
        )?
        .r#type()
        .clone();
        let r = run_simp_fn(v, scope, ty, k)?;
        crate::sym::simp::goal::result_to_simp_goal_result(sym_v(v), &r, &goal2)
    })
}

/// `runSubsts scope k e`: rewrite `e` with `scope.substs` on empty caches.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.runSubsts",
    boxed,
    red_arg(x0, x1, x2, x3 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void),
    red_arg_boxed
)]
pub fn run_substs(v: &mut VCGenM<'_>, scope: Scope, k: Obj, e: Expr) -> MetaResult<SResult> {
    let map = substs_map(&scope);
    if map.is_empty() || !expr_has_any_fvar(&e, &|id| map.contains(&fvar_cmp, id)) {
        return Ok(SResult::rfl(false, false));
    }
    let scope_cl = scope.clone();
    let pre = lean_obj::closure::Closure::from_fn_local(1, move |args| {
        let e = Expr::from_obj(args[0].clone());
        let r = eqs_simproc(&scope_cl, &e);
        let res = r.into_obj();
        lean_obj::closure::Closure::from_fn_local(10, move |sargs| {
            let w = sargs[9].clone();
            lean_obj::Obj::new_ctor(0, [res.clone(), w], 0).finish()
        })
        .into_obj()
    })
    .into_obj();
    let post = lean_obj::closure::Closure::from_fn_local(1, |_| {
        let res = SResult::rfl(false, false).into_obj();
        lean_obj::closure::Closure::from_fn_local(10, move |sargs| {
            let w = sargs[9].clone();
            lean_obj::Obj::new_ctor(0, [res.clone(), w], 0).finish()
        })
        .into_obj()
    })
    .into_obj();
    let methods = Methods::mk(pre, post);
    let config = v.ctx().simp_config().clone();
    crate::sym::simp::simp_m::simp_m_run_prime(sym_v(v), &methods, config, |sm| {
        call_sym_simp_closure(sm, &k, e)
    })
}

/// `runSimp scope k e`: `runSubsts scope k e`, then simplify with `Context.simpMethods`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.runSimp",
    boxed,
    red_arg(x0, x1, x2, x3 borrowed, x4 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void),
    red_arg_boxed
)]
pub fn run_simp(v: &mut VCGenM<'_>, scope: Scope, k: Obj, e: Expr) -> MetaResult<SResult> {
    let r = run_substs(v, scope, k.clone(), e.clone())?;
    let Some(methods) = v.ctx().simp_methods().get().cloned() else {
        return Ok(r);
    };
    match r.view() {
        ResultView::Rfl { .. } => {
            run_cached_simp(v, &methods, |sm| call_sym_simp_closure(sm, &k, e))
        }
        ResultView::Step {
            e_prime,
            proof,
            context_dependent,
            ..
        } => {
            let e2 = e_prime.clone();
            let h = proof.clone();
            let cd = context_dependent;
            let r2 = run_cached_simp(v, &methods, |sm| call_sym_simp_closure(sm, &k, e2.clone()))?;
            crate::sym::simp::result::mk_eq_trans_result(sym_v(v), &e, e2, h, &r2, cd)
        }
    }
}

/// `Scope.simpGoal scope k goal`.
#[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.Scope.simpGoal", boxed)]
pub fn scope_simp_goal(
    v: &mut VCGenM<'_>,
    scope: Scope,
    k: Obj,
    goal: MVarId,
) -> MetaResult<SimpGoalResult> {
    let goal2 = goal.clone();
    crate::tactic_do::vc_gen::handles::with_mvar_context_v(v, &goal, move |v| {
        let ty = crate::meta::imports::mvar_id_get_decl(
            crate::tactic_do::vc_gen::handles::meta_v(v),
            goal2.clone(),
        )?
        .r#type()
        .clone();
        let r = run_simp(v, scope, k, ty)?;
        crate::sym::simp::goal::result_to_simp_goal_result(sym_v(v), &r, &goal2)
    })
}
