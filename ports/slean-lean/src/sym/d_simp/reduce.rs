//! Port of Lean v4.35.0's `src/Lean/Meta/Sym/DSimp/Reduce.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): reduction steps as `dsimp` procedures (beta, zeta, zeta-delta of
//! a let-bound free variable, projections of constructors, matchers on constructors).
//!
//! Safe code over lean-types handles; its C entries
//! are generated (by its `#[lean_export]` attributes).

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::views::ExprExt;
use crate::sym::d_simp::d_simp_m::{Res, meta, sym};
use crate::sym::instantiate_s::{beta_rev_s, instantiate_rev_s};
use crate::sym::sym_m::{share, share_common};
use lean_obj::LArray;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::meta::sym::d_simp::d_simp_m::Result as DResult;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::DSimpM;
use lean_types::prelude::*;
use slean_rt::containers::TreeSetExt;
use slean_rt::containers::name::quick_cmp;

/// `beta e`: `e` beta-reduced when its head is a lambda.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.beta", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn beta(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(DResult::rfl(false));
    }
    let f = e.get_app_fn().clone();
    if !crate::data::vocab::expr2::is_head_beta_target_fn(false, &f) {
        return Ok(DResult::rfl(false));
    }
    let rev = crate::data::vocab::expr::get_app_rev_args(e.clone());
    Ok(DResult::step(beta_rev_s(sym(d), &f, &rev)?, false))
}

/// `zetaDelta s e`: the value of `e` when it is a let-bound free variable of `s`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.zetaDelta", boxed, red_arg(x0 borrowed, x1, x7 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn zeta_delta(d: &mut DSimpM<'_>, s: &TreeSet<FVarId>, e: Expr) -> Res<DResult> {
    let ExprView::Fvar { fvar_id } = e.view() else {
        return Ok(DResult::rfl(false));
    };
    if !s.contains(
        |a: &FVarId, b: &FVarId| quick_cmp(a.name(), b.name()),
        fvar_id,
    ) {
        return Ok(DResult::rfl(false));
    }
    zeta_delta_fvar(d, fvar_id.clone())
}

/// `zetaDeltaAll e`: the value of `e` when it is a let-bound free variable.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.zetaDeltaAll", boxed, red_arg(x0, x6 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn zeta_delta_all(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    let ExprView::Fvar { fvar_id } = e.view() else {
        return Ok(DResult::rfl(false));
    };
    zeta_delta_fvar(d, fvar_id.clone())
}

/// `zetaDelta`'s and `zetaDeltaAll`'s common tail: `fvarId.getDecl`'s `value?` (a `have`'s
/// value is not visible).
fn zeta_delta_fvar(d: &mut DSimpM<'_>, fvar_id: FVarId) -> Res<DResult> {
    let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(meta(d), fvar_id)?;
    match crate::data::vocab::local_context::value_q(&decl, false).get() {
        Some(value) => Ok(DResult::step(value.clone(), false)),
        None => Ok(DResult::rfl(false)),
    }
}

/// `zeta e`: the `let`/`have` telescope `e` with its values substituted.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.zeta", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn zeta(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    if !matches!(e.view(), ExprView::LetE { .. }) {
        return Ok(DResult::rfl(false));
    }
    zeta_go(d, e, LArray::from_vec(Vec::new()))
}

/// `zeta.go e subst` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.Reduce.0.Lean.Meta.Sym.DSimp.zeta.go", boxed, red_arg(x0, x1, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn zeta_go(d: &mut DSimpM<'_>, e: Expr, subst: LArray<Expr>) -> Res<DResult> {
    let mut e = e;
    let mut subst: Vec<Expr> = subst.iter().cloned().collect();
    loop {
        let next = match e.view() {
            ExprView::LetE { value, body, .. } => Some((value.clone(), body.clone())),
            _ => None,
        };
        match next {
            Some((v, b)) => {
                let v = instantiate_rev_s(sym(d), &v, &LArray::from_vec(subst.clone()))?;
                subst.push(v);
                e = b;
            }
            None => {
                let e = instantiate_rev_s(sym(d), &e, &LArray::from_vec(subst))?;
                return Ok(DResult::step(e, false));
            }
        }
    }
}

/// `dsimpProj e`: a projection function applied to a constructor, reduced (class projections
/// included, at the ambient transparency).
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.dsimpProj", boxed)]
pub fn dsimp_proj(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    let ExprView::Const { decl_name, .. } = e.get_app_fn().view() else {
        return Ok(DResult::rfl(false));
    };
    let env = meta(d).inner().env();
    if crate::core::proj_fns::get_projection_fn_info_q(env, decl_name.clone())
        .get()
        .is_none()
    {
        return Ok(DResult::rfl(false));
    }
    // `reduceProjCont? (← unfoldDefinition? e)`.
    let Some(e) = crate::meta::whnf::exports::unfold_definition_q(meta(d), e, false)?
        .get()
        .cloned()
    else {
        return Ok(DResult::rfl(false));
    };
    let head = e.get_app_fn().clone();
    let Some(f) = crate::meta::whnf::exports::reduce_proj_q(meta(d), head)?
        .get()
        .cloned()
    else {
        return Ok(DResult::rfl(false));
    };
    let mut r = f;
    for a in e.get_app_args() {
        r = Expr::app(r, a);
    }
    Ok(DResult::step(share_common(sym(d), r)?, false))
}

/// `dsimpMatch e`: a `match` or recursor application on constructors, iota-reduced (with the
/// kernel projections that struct-eta exposes folded).
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.dsimpMatch", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn dsimp_match(d: &mut DSimpM<'_>, e: &Expr) -> Res<DResult> {
    let Some(e2) = crate::meta::whnf::exports::reduce_rec_matcher_q(meta(d), e)?
        .get()
        .cloned()
    else {
        return Ok(DResult::rfl(false));
    };
    let e2 = crate::sym::sym_m::entry_fold_projs(meta(d), e2)?;
    Ok(DResult::step(share(sym(d), e2)?, false))
}

/// `unfold declNames e` (v4.36.0's, absent from v4.35.0): kept only for `Sym.DSimp.Rewrite`'s
/// port, deleted with it once its callers outside `sym` are gone.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.unfold", boxed, red_arg(x0 borrowed, x1, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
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
    if !crate::meta::whnf::exports::has_smart_unfolding_decl(env.clone(), decl_name.clone()) {
        let info = crate::env::environment::find_q(env, decl_name.clone(), false);
        let value = info.get().and_then(|i| {
            crate::data::vocab::declaration::value_q(i.clone(), false)
                .get()
                .cloned()
        });
        let Some(value) = value else {
            return Ok(DResult::rfl(false));
        };
        if crate::data::vocab::expr2::get_num_head_lambdas(&value)
            > lean_obj::Nat::small(e.get_app_num_args())
        {
            return Ok(DResult::rfl(false));
        }
    }
    let Some(e2) = crate::meta::whnf::exports::unfold_definition_q(meta(d), e, true)?
        .get()
        .cloned()
    else {
        return Ok(DResult::rfl(false));
    };
    Ok(DResult::step(share_common(sym(d), e2)?, false))
}
