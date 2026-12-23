//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Simp/NNF.lean` (Copyright (c) 2026 Lean FRO, LLC,
//! Apache 2.0, new in 4.37): the simproc turning propositional formulas into negation normal form,
//! negations pushed in as far as possible.

use lean_obj::Nat;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultApi};
use lean_types::monad::SimpM;
use lean_types::prelude::*;

use crate::meta::expr_match::safe::app_args_m;
use crate::sym::alpha_share_builder as b;
use crate::sym::simp::simp_m::sym;
use crate::sym::util::{mk_and_s, mk_exists_s, mk_not_s, mk_or_s};
use slean_base::names::NameLit;

type Res<T> = Result<T, Exception>;

fn n(s: NameLit) -> Name {
    crate::data::names::of(s)
}

fn cnst(s: NameLit, us: Vec<Level>) -> Expr {
    Expr::r#const(n(s), lean_types::List::from_vec(us))
}

fn step(e: Expr, h: Expr) -> SResult {
    SResult::step(e, h, false, false)
}

fn rfl() -> SResult {
    SResult::rfl(false, false)
}

/// `nnf.mkArrowS p q`: the non-dependent `p → q`.
fn mk_arrow_s(d: &mut SimpM<'_>, p: Expr, q: Expr) -> Res<Expr> {
    b::mk_forall_s(sym(d), Name::anonymous(), BinderInfo::Default, p, q)
}

/// `nnf e`: one negation normal form step at the root.
pub fn nnf(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    use crate::data::vocab::expr::{mk_app, mk_app2, mk_app3, mk_app4};
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(a) = app_args_m(m, e, &n(name!("Not")), 1) {
        let p = a[0].clone();
        let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
        if app_args_m(m, &p, &n(name!("True")), 0).is_some() {
            let f = crate::sym::sym_m::get_false_expr(sym(d))?;
            return Ok(step(f, cnst(name!("Lean.Grind.not_true"), vec![])));
        }
        if app_args_m(m, &p, &n(name!("False")), 0).is_some() {
            let t = crate::sym::sym_m::get_true_expr(sym(d))?;
            return Ok(step(t, cnst(name!("Lean.Grind.not_false"), vec![])));
        }
        if let Some(a) = app_args_m(m, &p, &n(name!("And")), 2) {
            let (q, r) = (a[0].clone(), a[1].clone());
            let nq = mk_not_s(sym(d), q.clone())?;
            let nr = mk_not_s(sym(d), r.clone())?;
            let e2 = mk_or_s(sym(d), nq, nr)?;
            return Ok(step(
                e2,
                mk_app2(cnst(name!("Lean.Grind.not_and"), vec![]), q, r),
            ));
        }
        let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
        if let Some(a) = app_args_m(m, &p, &n(name!("Or")), 2) {
            let (q, r) = (a[0].clone(), a[1].clone());
            let nq = mk_not_s(sym(d), q.clone())?;
            let nr = mk_not_s(sym(d), r.clone())?;
            let e2 = mk_and_s(sym(d), nq, nr)?;
            return Ok(step(
                e2,
                mk_app2(cnst(name!("Lean.Grind.not_or"), vec![]), q, r),
            ));
        }
        let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
        if let Some(a) = app_args_m(m, &p, &n(name!("Not")), 1) {
            let q = a[0].clone();
            return Ok(step(
                q.clone(),
                mk_app(cnst(name!("Lean.Grind.not_not"), vec![]), q),
            ));
        }
        let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
        if let Some(a) = app_args_m(m, &p, &n(name!("Exists")), 2) {
            let (alpha, q) = (a[0].clone(), a[1].clone());
            let bv = b::mk_bvar_s(sym(d), Nat::small(0))?;
            let body = crate::sym::instantiate_s::beta_s(
                sym(d),
                &q,
                &lean_obj::LArray::from_vec(vec![bv]),
            )?;
            let nb = mk_not_s(sym(d), body)?;
            let e2 = b::mk_forall_s(
                sym(d),
                n(name!("a")),
                BinderInfo::Default,
                alpha.clone(),
                nb,
            )?;
            let u = crate::sym::infer_type::get_level(sym(d), alpha.clone())?;
            return Ok(step(
                e2,
                mk_app2(cnst(name!("Lean.Grind.not_exists"), vec![u]), alpha, q),
            ));
        }
        let ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = p.view()
        else {
            return Ok(rfl());
        };
        if !crate::data::vocab::expr::has_loose_bvars(body) {
            return Ok(rfl());
        }
        let (nm, alpha, body) = (binder_name.clone(), binder_type.clone(), body.clone());
        let info = BinderInfo::from_repr(binder_info as u8);
        let q = Expr::lam(nm.clone(), alpha.clone(), body.clone(), info);
        let nb = mk_not_s(sym(d), body)?;
        let not_q = b::mk_lambda_s(sym(d), nm, info, alpha.clone(), nb)?;
        let u = crate::sym::infer_type::get_level(sym(d), alpha.clone())?;
        let e2 = mk_exists_s(sym(d), u.clone(), alpha.clone(), not_q)?;
        return Ok(step(
            e2,
            mk_app2(cnst(name!("Lean.Grind.not_forall"), vec![u]), alpha, q),
        ));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(a) = app_args_m(m, e, &n(name!("Eq")), 3) {
        let (alpha, x, y) = (a[0].clone(), a[1].clone(), a[2].clone());
        if !crate::data::vocab::expr::is_prop(&alpha) {
            return Ok(rfl());
        }
        let l = mk_arrow_s(d, x.clone(), y.clone())?;
        let r = mk_arrow_s(d, y.clone(), x.clone())?;
        let e2 = mk_and_s(sym(d), l, r)?;
        return Ok(step(
            e2,
            mk_app2(cnst(name!("Lean.Sym.eq_prop_eq_and"), vec![]), x, y),
        ));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(a) = app_args_m(m, e, &n(name!("Iff")), 2) {
        let (x, y) = (a[0].clone(), a[1].clone());
        let l = mk_arrow_s(d, x.clone(), y.clone())?;
        let r = mk_arrow_s(d, y.clone(), x.clone())?;
        let e2 = mk_and_s(sym(d), l, r)?;
        return Ok(step(
            e2,
            mk_app2(cnst(name!("Lean.Sym.iff_eq_and"), vec![]), x, y),
        ));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(a) = app_args_m(m, e, &n(name!("ite")), 5) {
        let (alpha, c, inst, x, y) = (
            a[0].clone(),
            a[1].clone(),
            a[2].clone(),
            a[3].clone(),
            a[4].clone(),
        );
        if !crate::data::vocab::expr::is_prop(&alpha) {
            return Ok(rfl());
        }
        let l = mk_arrow_s(d, c.clone(), x.clone())?;
        let nc = mk_not_s(sym(d), c.clone())?;
        let r = mk_arrow_s(d, nc, y.clone())?;
        let e2 = mk_and_s(sym(d), l, r)?;
        return Ok(step(
            e2,
            mk_app4(cnst(name!("Lean.Sym.ite_eq_and"), vec![]), c, inst, x, y),
        ));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(a) = app_args_m(m, e, &n(name!("cond")), 4) {
        let (alpha, c, x, y) = (a[0].clone(), a[1].clone(), a[2].clone(), a[3].clone());
        if !crate::data::vocab::expr::is_prop(&alpha) {
            return Ok(rfl());
        }
        let eq = b::mk_const_s(
            sym(d),
            n(name!("Eq")),
            lean_types::List::from_vec(vec![Level::succ(Level::zero())]),
        )?;
        let bool_ = b::mk_const_s(sym(d), n(name!("Bool")), lean_types::List::nil())?;
        let t = crate::sym::sym_m::get_bool_true_expr(sym(d))?;
        let c_prop = b::mk_apps_s(sym(d), eq, &[bool_, c.clone(), t])?;
        let l = mk_arrow_s(d, c_prop.clone(), x.clone())?;
        let nc = mk_not_s(sym(d), c_prop)?;
        let r = mk_arrow_s(d, nc, y.clone())?;
        let e2 = mk_and_s(sym(d), l, r)?;
        return Ok(step(
            e2,
            mk_app3(cnst(name!("Lean.Sym.cond_eq_and"), vec![]), c, x, y),
        ));
    }
    let ExprView::ForallE {
        binder_type, body, ..
    } = e.view()
    else {
        return Ok(rfl());
    };
    let (alpha, body) = (binder_type.clone(), body.clone());
    if crate::data::vocab::expr::has_loose_bvars(&body) {
        return Ok(rfl());
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if !crate::meta::infer_type::is_prop(m, &alpha)? {
        return Ok(rfl());
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if !crate::meta::infer_type::is_prop(m, &body)? {
        return Ok(rfl());
    }
    let na = mk_not_s(sym(d), alpha.clone())?;
    let e2 = mk_or_s(sym(d), na, body.clone())?;
    Ok(step(
        e2,
        mk_app2(cnst(name!("Lean.Sym.imp_eq"), vec![]), alpha, body),
    ))
}

/// `nnf e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.nnf", boxed)]
pub fn entry_nnf(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    nnf(d, &e)
}
