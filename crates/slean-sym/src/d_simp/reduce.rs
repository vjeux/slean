//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/DSimp/Reduce.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `Sym.Reduce`'s steps as `dsimp` procedures, and `unfold`.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries
//! are generated (`ports.txt`, `gen/exports.rs`).

use crate::d_simp::d_simp_m::{Res, meta, sym};
use crate::reduce::{reduce_beta_q, reduce_matcher_app_q, reduce_zeta_delta_q, reduce_zeta_q};
use crate::sym_m::share_common;
use lean_containers::TreeSetExt;
use lean_containers::name::quick_cmp;
use lean_types::Option as LOption;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::meta::sym::d_simp::d_simp_m::Result as DResult;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::DSimpM;
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;
use slean_core::rt::views::ExprExt;

/// `ofReduce? r` (private): a step to the reduced term, `rfl` when nothing applied.
pub fn of_reduce_q(r: &LOption<Expr>) -> DResult {
    match r.get() {
        None => DResult::rfl(false),
        Some(e) => DResult::step(e.clone(), false),
    }
}

/// `beta e`.
pub fn beta(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    Ok(of_reduce_q(&reduce_beta_q(sym(d), &e)?))
}

/// `zetaDelta s e`: the let-bound free variables of `s` unfolded at the head.
pub fn zeta_delta(d: &mut DSimpM<'_>, s: TreeSet<FVarId>, e: Expr) -> Res<DResult> {
    if !zeta_delta_target(&e) {
        return Ok(DResult::rfl(false));
    }
    let r = reduce_zeta_delta_q(sym(d), &e, |x| {
        s.contains(|a: &FVarId, b: &FVarId| quick_cmp(a.name(), b.name()), x)
    })?;
    Ok(of_reduce_q(&r))
}

/// `zetaDeltaAll e`.
pub fn zeta_delta_all(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    if !zeta_delta_target(&e) {
        return Ok(DResult::rfl(false));
    }
    Ok(of_reduce_q(&reduce_zeta_delta_q(sym(d), &e, |_| true)?))
}

/// Whether `zetaDelta` looks at `e`: an application headed by a variable too (v4.36's
/// `reduceZetaDelta?`), or on v4.35 the variable alone (its `zetaDelta`, `let .fvar fvarId := e`;
/// spec 036 FR4).
fn zeta_delta_target(e: &Expr) -> bool {
    slean_version::if_else_ge_4_36!({
        {
            let _ = e;
            true
        }
    } else {
        matches!(e.view(), ExprView::Fvar { .. })
    })
}

/// `zeta e`.
pub fn zeta(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    Ok(of_reduce_q(&reduce_zeta_q(sym(d), &e)?))
}

/// `dsimpProj e`.
pub fn dsimp_proj(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    slean_version::if_else_ge_4_36!({
        Ok(of_reduce_q(&crate::reduce::reduce_proj_app_q(sym(d), &e)?))
    } else {
        dsimp_proj_v435(d, e)
    })
}

slean_version::if_lt_4_36! {
/// `dsimpProj e` as v4.35 writes it (spec 036 FR4): any projection function's application, a
/// class's too, unfolded and its structure argument's projection reduced at the ambient
/// transparency (v4.36's `reduceProjApp?` skips class projections and reduces at `reducible`).
fn dsimp_proj_v435(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    let s = sym(d);
    let ExprView::Const { decl_name, .. } = e.get_app_fn().view() else {
        return Ok(DResult::rfl(false));
    };
    let env = s.inner().inner().env();
    if slean_core::proj_fns::get_projection_fn_info_q(env, decl_name.clone())
        .get()
        .is_none()
    {
        return Ok(DResult::rfl(false));
    }
    let Some(e) = slean_meta::whnf::exports::unfold_definition_q(s.inner_mut(), e.clone(), false)?
        .get()
        .cloned()
    else {
        return Ok(DResult::rfl(false));
    };
    let head = e.get_app_fn().clone();
    let Some(f) = slean_meta::whnf::exports::reduce_proj_q(s.inner_mut(), head)?
        .get()
        .cloned()
    else {
        return Ok(DResult::rfl(false));
    };
    let mut r = f;
    for a in e.get_app_args() {
        r = Expr::app(r, a);
    }
    Ok(DResult::step(share_common(s, r)?, false))
}
}

/// `dsimpMatch e`.
pub fn dsimp_match(d: &mut DSimpM<'_>, e: &Expr) -> Res<DResult> {
    Ok(of_reduce_q(&reduce_matcher_app_q(sym(d), e)?))
}

/// `unfold declNames e`: the applications of the definitions in `declNames` unfolded (one with
/// smart unfolding only when its recursion argument reduces, any other only when applied to
/// at least as many arguments as its leading lambdas).
pub fn unfold(
    d: &mut DSimpM<'_>,
    decl_names: &TreeSet<lean_types::init::prelude::Name>,
    e: Expr,
) -> Res<DResult> {
    let ExprView::Const { decl_name, .. } = e.get_app_fn().view() else {
        return Ok(DResult::rfl(false));
    };
    if !decl_names.contains(quick_cmp, decl_name) {
        return Ok(DResult::rfl(false));
    }
    let env = meta(d).inner().env();
    if !slean_meta::whnf::exports::has_smart_unfolding_decl(env.clone(), decl_name.clone()) {
        let info = slean_env::environment::find_q(env, decl_name.clone(), false);
        let value = info.get().and_then(|i| {
            slean_data::vocab::declaration::value_q(i.clone(), false)
                .get()
                .cloned()
        });
        let Some(value) = value else {
            return Ok(DResult::rfl(false));
        };
        if slean_data::vocab::expr2::get_num_head_lambdas(&value)
            > lean_obj::Nat::small(e.get_app_num_args())
        {
            return Ok(DResult::rfl(false));
        }
    }
    let Some(e2) = slean_meta::whnf::exports::unfold_definition_q(meta(d), e, true)?
        .get()
        .cloned()
    else {
        return Ok(DResult::rfl(false));
    };
    Ok(DResult::step(share_common(sym(d), e2)?, false))
}
