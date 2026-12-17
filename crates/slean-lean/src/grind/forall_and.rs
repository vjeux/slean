//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/ForallAnd.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): `∀ x₁ … xₙ, a ∧ b` split into `(∀ x₁ … xₙ, a) ∧ (∀ x₁ … xₙ, b)` when some binder
//! is dependent.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`, calling compiled Lean through
//! lean-calls; entries from export!.

use crate::grind::handles::Res;
use crate::grind::meta_calls::get_level;
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{LArray, Nat};
use lean_types::expr_data::ExprDataApi;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

name! {
    AND = "And",
    FORALL_AND = "Lean.Grind.forall_and",
    FORALL_CONGR = "forall_congr",
    IMPLIES_CONGR_RIGHT = "implies_congr_right",
}

fn konst(n: &lean_types::init::prelude::Name, us: Vec<Level>) -> Expr {
    Expr::r#const(n.clone(), List::from_vec(us))
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `hasDepBinder e`: some binder of the `∀` telescope is dependent.
fn has_dep_binder(e: &Expr) -> bool {
    let mut e = e;
    while let ExprView::ForallE { body, .. } = e.view() {
        if slean_leanobj::loose_bvars::has_loose_bvar_at(body, &Nat::small(0)) {
            return true;
        }
        e = body;
    }
    false
}

/// `isCandidate e`.
fn is_candidate(e: &Expr) -> bool {
    if !matches!(e.view(), ExprView::ForallE { .. }) {
        return false;
    }
    let body = crate::data::vocab::expr::get_forall_body(e);
    // `isAppOfArity` looks through no annotation.
    let plain = {
        let mut n = 0;
        let mut f = &body;
        while let ExprView::App { r#fn, .. } = f.view() {
            n += 1;
            f = r#fn;
        }
        n == 2 && matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == AND.get())
    };
    plain && has_dep_binder(e)
}

fn xs(x: &Expr) -> LArray<Expr> {
    LArray::from_vec(vec![x.clone()])
}

fn mk_forall_fvars(m: &mut MetaM<'_>, x: &Expr, e: Expr) -> Res<Expr> {
    crate::meta::binding::exports::mk_forall_fvars(
        m,
        &xs(x),
        e,
        false,
        true,
        true,
        BinderInfo::Implicit,
    )
}

fn mk_lambda_fvars(m: &mut MetaM<'_>, x: &Expr, e: Expr) -> Res<Expr> {
    crate::meta::binding::exports::mk_lambda_fvars(
        m,
        &xs(x),
        e,
        false,
        true,
        false,
        true,
        BinderInfo::Implicit,
    )
}

type GoResult = Option<(Expr, Expr, Option<Expr>, bool)>;

/// `go t` (`forallImpAnd?`'s helper).
fn go(m: &mut MetaM<'_>, t: &Expr) -> Res<GoResult> {
    let (head, args) = spine(t);
    if let Some([a, b]) = app_of(&head, &args, AND.get(), 2) {
        return Ok(Some((a.clone(), b.clone(), None, false)));
    }
    let ExprView::ForallE {
        binder_name: n,
        binder_type: p,
        body: rest,
        binder_info: bi,
    } = t.view()
    else {
        return Ok(None);
    };
    let (n, p, rest, bi) = (n.clone(), p.clone(), rest.clone(), bi);
    let u = get_level(m, p.clone())?;
    if rest.loose_bvar_range() > 0 {
        let t = t.clone();
        m.with_local_decl(n, bi, p.clone(), |m, x| {
            let rest = slean_leanobj::instantiate::instantiate1(&rest, &x);
            let Some((a, b, h, _)) = go(m, &rest)? else {
                return Ok(None);
            };
            let lhs = mk_forall_fvars(m, &x, a.clone())?;
            let rhs = mk_forall_fvars(m, &x, b.clone())?;
            let la = mk_lambda_fvars(m, &x, a.clone())?;
            let lb = mk_lambda_fvars(m, &x, b.clone())?;
            let h_and = apps(
                konst(FORALL_AND.get(), vec![u.clone()]),
                [p.clone(), la, lb],
            );
            let Some(h) = h else {
                return Ok(Some((lhs, rhs, Some(h_and), true)));
            };
            let lrest = mk_lambda_fvars(m, &x, rest.clone())?;
            let land = mk_lambda_fvars(
                m,
                &x,
                crate::data::vocab::expr3::mk_and(a.clone(), b.clone()),
            )?;
            let lh = mk_lambda_fvars(m, &x, h)?;
            let h_congr = apps(
                konst(FORALL_CONGR.get(), vec![u.clone()]),
                [p.clone(), lrest, land, lh],
            );
            let mid = mk_forall_fvars(m, &x, crate::data::vocab::expr3::mk_and(a, b))?;
            let r = crate::meta::app_builder::exports::mk_eq_trans_core_prop_e(
                t.clone(),
                mid,
                crate::data::vocab::expr3::mk_and(lhs.clone(), rhs.clone()),
                h_congr,
                h_and,
            );
            Ok(Some((lhs, rhs, Some(r), true)))
        })
    } else {
        let Some((a, b, h, dep)) = go(m, &rest)? else {
            return Ok(None);
        };
        let lhs = crate::data::vocab::expr::mk_forall(
            n.clone(),
            lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
            p.clone(),
            a.clone(),
        );
        let rhs = crate::data::vocab::expr::mk_forall(
            n.clone(),
            lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
            p.clone(),
            b.clone(),
        );
        let la = crate::data::vocab::expr::mk_lambda(
            n.clone(),
            lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
            p.clone(),
            a.clone(),
        );
        let lb = crate::data::vocab::expr::mk_lambda(
            n.clone(),
            lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
            p.clone(),
            b.clone(),
        );
        let h_and = apps(
            konst(FORALL_AND.get(), vec![u.clone()]),
            [p.clone(), la, lb],
        );
        let Some(h) = h else {
            return Ok(Some((lhs, rhs, Some(h_and), dep)));
        };
        let h_congr = apps(
            konst(IMPLIES_CONGR_RIGHT.get(), vec![u.clone(), Level::zero()]),
            [
                p.clone(),
                rest.clone(),
                crate::data::vocab::expr3::mk_and(a.clone(), b.clone()),
                h,
            ],
        );
        let mid = crate::data::vocab::expr::mk_forall(
            n,
            lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
            p,
            crate::data::vocab::expr3::mk_and(a, b),
        );
        let r = crate::meta::app_builder::exports::mk_eq_trans_core_prop_e(
            t.clone(),
            mid,
            crate::data::vocab::expr3::mk_and(lhs.clone(), rhs.clone()),
            h_congr,
            h_and,
        );
        Ok(Some((lhs, rhs, Some(r), dep)))
    }
}

/// `forallImpAnd? e`: `(∀ xs, a, ∀ xs, b, h : e = (… ∧ …))` when `e` ends in a conjunction under
/// a dependent binder.
#[lean_obj::lean_export("Lean.Meta.Grind.forallImpAnd?", boxed)]
pub fn forall_imp_and_q(m: &mut MetaM<'_>, e: Expr) -> Res<LOption<Prod<Expr, Prod<Expr, Expr>>>> {
    if !is_candidate(&e) {
        return Ok(LOption::none());
    }
    let Some((lhs, rhs, Some(h), true)) = go(m, &e)? else {
        return Ok(LOption::none());
    };
    Ok(LOption::some(Prod::new(lhs, Prod::new(rhs, h))))
}
