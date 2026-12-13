//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Reduce.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): single definitional reduction steps on maximally shared terms
//! (beta, zeta, zeta-delta, projections of constructors, matchers and recursors), each `none`
//! when it does not apply.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries
//! are generated (`ports.txt`, `gen/exports.rs`).

use crate::alpha_share_builder::mk_app_n_s;
use crate::instantiate_s::{beta_rev_s, instantiate_rev_s};
use crate::sym_m::{share, share_common};
use lean_calls::lean::expr::{get_app_rev_args, is_head_beta_target_fn};
slean_version::if_lt_4_37! {
    use lean_calls::lean::meta::basic::f_var_id_get_decl;
}
use lean_calls::lean::meta::sym::sym_m::fold_projs;
use lean_calls::lean::meta::whnf::{reduce_proj_q, reduce_rec_matcher_q, unfold_definition_q};
use lean_calls::lean::proj_fns::environment_get_projection_fn_info_q;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Value};
use lean_types::Option as LOption;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
slean_version::if_lt_4_37! {
    use lean_types::lean::local_context::LocalDeclView;
}
use lean_types::monad::SymM;
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;
use slean_core::rt::views::ExprExt;
use slean_meta::basic::MetaOps;

type Res<T> = Result<T, Exception>;

/// `reduceBeta? e`: `e` beta-reduced when its head is a lambda.
pub fn reduce_beta_q(s: &mut SymM<'_>, e: &Expr) -> Res<LOption<Expr>> {
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(LOption::none());
    }
    let f = e.get_app_fn();
    if !is_head_beta_target_fn(false, f) {
        return Ok(LOption::none());
    }
    let f = f.clone();
    let rev = get_app_rev_args(e.clone());
    Ok(LOption::some(beta_rev_s(s, &f, &rev)?))
}

/// `reduceZeta? e`: the `let`/`have` telescope `e` with its values substituted.
pub fn reduce_zeta_q(s: &mut SymM<'_>, e: &Expr) -> Res<LOption<Expr>> {
    // v4.37 also reduces a telescope at the head of an application, `(let x := v; f[x]) a` to
    // `f[v] a` (spec 036 FR4).
    slean_version::if_ge_4_37! {
        if matches!(e.view(), ExprView::App { .. }) {
            let f = e.get_app_fn();
            if !matches!(f.view(), ExprView::LetE { .. }) {
                return Ok(LOption::none());
            }
            let Some(f) = reduce_zeta_q(s, &f)?.get().cloned() else {
                return Ok(LOption::none());
            };
            let args = LArray::from_vec(e.get_app_args());
            return Ok(LOption::some(mk_app_n_s(s, f, &args)?));
        }
    }
    if !matches!(e.view(), ExprView::LetE { .. }) {
        return Ok(LOption::none());
    }
    // `go e subst`.
    let mut e = e.clone();
    let mut subst: Vec<Expr> = Vec::new();
    loop {
        let next = match e.view() {
            ExprView::LetE { value, body, .. } => Some((value.clone(), body.clone())),
            _ => None,
        };
        match next {
            Some((v, b)) => {
                let v = instantiate_rev_s(s, &v, &LArray::from_vec(subst.clone()))?;
                subst.push(v);
                e = b;
            }
            None => {
                return Ok(LOption::some(instantiate_rev_s(
                    s,
                    &e,
                    &LArray::from_vec(subst),
                )?));
            }
        }
    }
}

/// `reduceZetaDelta? e unfold`: the value of the let-bound free variable at the head of `e`,
/// applied to `e`'s arguments, when `unfold` allows it.
pub fn reduce_zeta_delta_q(
    s: &mut SymM<'_>,
    e: &Expr,
    unfold: impl FnOnce(&FVarId) -> bool,
) -> Res<LOption<Expr>> {
    let ExprView::Fvar { fvar_id } = e.get_app_fn().view() else {
        return Ok(LOption::none());
    };
    if !unfold(fvar_id) {
        return Ok(LOption::none());
    }
    // v4.37 takes the value through `getLetValueS?`, maximally shared (spec 036 FR4).
    let value = slean_version::if_else_ge_4_37!({{
        match crate::v437::get_let_value_s_q(s, fvar_id.clone())?.get() {
            Some(v) => v.clone(),
            None => return Ok(LOption::none()),
        }
    }} else {{
        let decl = f_var_id_get_decl(s.inner_mut(), fvar_id.clone())?;
        match decl.view() {
            LocalDeclView::Ldecl { value, .. } => value.clone(),
            _ => return Ok(LOption::none()),
        }
    }});
    if matches!(e.view(), ExprView::App { .. }) {
        let args = LArray::from_vec(e.get_app_args());
        Ok(LOption::some(mk_app_n_s(s, value, &args)?))
    } else {
        Ok(LOption::some(value))
    }
}

/// `reduceProjApp? e`: a (non-class) projection function applied to a constructor, reduced.
pub fn reduce_proj_app_q(s: &mut SymM<'_>, e: &Expr) -> Res<LOption<Expr>> {
    let ExprView::Const { decl_name, .. } = e.get_app_fn().view() else {
        return Ok(LOption::none());
    };
    let env = s.inner().inner().env();
    let Some(info) = environment_get_projection_fn_info_q(env, decl_name.clone())
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    if info.from_class() {
        return Ok(LOption::none());
    }
    let Some(e) = unfold_definition_q(s.inner_mut(), e.clone(), false)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let head = e.get_app_fn().clone();
    let Some(f) = s
        .inner_mut()
        .with_reducible(|m| reduce_proj_q(m, head))?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let mut r = f;
    for a in e.get_app_args() {
        r = Expr::app(r, a);
    }
    Ok(LOption::some(share_common(s, r)?))
}

/// `reduceMatcherApp? e`: a `match` or recursor application on constructors, iota-reduced
/// (with the kernel projections that struct-eta exposes folded).
pub fn reduce_matcher_app_q(s: &mut SymM<'_>, e: &Expr) -> Res<LOption<Expr>> {
    let Some(e2) = reduce_rec_matcher_q(s.inner_mut(), e)?.get().cloned() else {
        return Ok(LOption::none());
    };
    let e2 = fold_projs(s.inner_mut(), e2)?;
    Ok(LOption::some(share(s, e2)?))
}

// ----- C entries (the compiled signatures' argument forms)

/// `reduceZetaDelta? e unfold`, `unfold` a Lean closure `FVarId → Bool`.
pub fn entry_reduce_zeta_delta_q(
    s: &mut SymM<'_>,
    e: Expr,
    unfold: lean_obj::Obj,
) -> Res<LOption<Expr>> {
    let unfold = Closure::from_obj(unfold);
    reduce_zeta_delta_q(s, &e, |fvar_id| {
        unfold.apply1(fvar_id.clone().into_obj()).unbox() == Some(1)
    })
}

/// `reduceBeta? e`.
pub fn entry_reduce_beta_q(s: &mut SymM<'_>, e: Expr) -> Res<LOption<Expr>> {
    reduce_beta_q(s, &e)
}

/// `reduceZeta? e`.
pub fn entry_reduce_zeta_q(s: &mut SymM<'_>, e: Expr) -> Res<LOption<Expr>> {
    reduce_zeta_q(s, &e)
}

/// `reduceProjApp? e`.
pub fn entry_reduce_proj_app_q(s: &mut SymM<'_>, e: Expr) -> Res<LOption<Expr>> {
    reduce_proj_app_q(s, &e)
}
