//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Sym/Simp/NNF.lean` (Copyright (c) 2026 Lean FRO,
//! LLC, Apache 2.0): the simproc turning propositional formulas into negation normal form,
//! negations pushed in as far as possible (`Bool` equations with a literal side included).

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

type Res<T> = Result<T, Exception>;

fn n(s: &str) -> Name {
    crate::sym::names::make(s)
}

fn cnst(s: &str, us: Vec<Level>) -> Expr {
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

fn level_one() -> Level {
    Level::succ(Level::zero())
}

/// `e.isConstOf name`.
fn is_const_of(e: &Expr, name: &str) -> bool {
    crate::meta::expr_match::safe::is_const_of(e, &n(name))
}

/// `nnf.boolLit? e`.
fn bool_lit_q(e: &Expr) -> Option<bool> {
    if is_const_of(e, "Bool.true") {
        Some(true)
    } else if is_const_of(e, "Bool.false") {
        Some(false)
    } else {
        None
    }
}

/// `nnf.mkEqS a b`: `@Eq Bool a b`.
fn mk_eq_s(d: &mut SimpM<'_>, a: Expr, b_: Expr) -> Res<Expr> {
    let eq = b::mk_const_s(
        sym(d),
        n("Eq"),
        lean_types::List::from_vec(vec![level_one()]),
    )?;
    let bool_ = b::mk_const_s(sym(d), n("Bool"), lean_types::List::nil())?;
    b::mk_apps_s(sym(d), eq, &[bool_, a, b_])
}

/// `nnf.mkBoolEqS a b`: `a = b` for the literal `b`.
fn mk_bool_eq_s(d: &mut SimpM<'_>, a: Expr, b_: bool) -> Res<Expr> {
    let lit = if b_ {
        crate::sym::sym_m::get_bool_true_expr(sym(d))?
    } else {
        crate::sym::sym_m::get_bool_false_expr(sym(d))?
    };
    mk_eq_s(d, a, lit)
}

/// `nnf.boolEqComm a b`: a proof of `(a = b) = (b = a)` for `a b : Bool`.
fn bool_eq_comm(a: &Expr, b_: &Expr) -> Expr {
    use crate::data::vocab::expr::mk_app3;
    let bool_ = cnst("Bool", vec![]);
    let eq = |x: &Expr, y: &Expr| {
        mk_app3(
            cnst("Eq", vec![level_one()]),
            bool_.clone(),
            x.clone(),
            y.clone(),
        )
    };
    mk_app3(
        cnst("propext", vec![]),
        eq(a, b_),
        eq(b_, a),
        mk_app3(
            cnst("eq_comm", vec![level_one()]),
            bool_.clone(),
            a.clone(),
            b_.clone(),
        ),
    )
}

/// `nnf.boolEq a t`: the `Bool` connectives of `a = t`, for a literal `t`, as `Prop` ones (a
/// literal on the left moved right).
fn bool_eq(d: &mut SimpM<'_>, a: Expr, t: Expr) -> Res<SResult> {
    use crate::data::vocab::expr::{mk_app, mk_app2, mk_app3, mk_app4, mk_app5};
    let Some(tv) = bool_lit_q(&t) else {
        if bool_lit_q(&a).is_some() {
            let e2 = mk_eq_s(d, t.clone(), a.clone())?;
            return Ok(step(e2, bool_eq_comm(&a, &t)));
        }
        return Ok(rfl());
    };
    let lhs = mk_app3(
        cnst("Eq", vec![level_one()]),
        cnst("Bool", vec![]),
        a.clone(),
        t.clone(),
    );
    let of_iff =
        |rhs: &Expr, h: Expr| mk_app3(cnst("propext", vec![]), lhs.clone(), rhs.clone(), h);
    let mk_app_opt = |d: &mut SimpM<'_>, name: &str, alpha: &Expr, x: &Expr, y: &Expr| {
        crate::meta::app_builder::mk_app_opt_m(
            crate::core::rt::trace::MetaStack::meta_m_mut(d),
            &n(name),
            &[
                Some(alpha.clone()),
                None,
                None,
                Some(x.clone()),
                Some(y.clone()),
            ],
        )
    };
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(x) = app_args_m(m, &a, &n("Bool.not"), 1) {
        let x = x[0].clone();
        let thm = if tv {
            "Bool.not_eq_true'"
        } else {
            "Bool.not_eq_false'"
        };
        let e2 = mk_bool_eq_s(d, x.clone(), !tv)?;
        return Ok(step(e2, mk_app(cnst(thm, vec![]), x)));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(xy) = app_args_m(m, &a, &n("Bool.and"), 2) {
        let (x, y) = (xy[0].clone(), xy[1].clone());
        if tv {
            let l = mk_bool_eq_s(d, x.clone(), true)?;
            let r = mk_bool_eq_s(d, y.clone(), true)?;
            let e2 = mk_and_s(sym(d), l, r)?;
            return Ok(step(e2, mk_app2(cnst("Bool.and_eq_true", vec![]), x, y)));
        }
        let l = mk_bool_eq_s(d, x.clone(), false)?;
        let r = mk_bool_eq_s(d, y.clone(), false)?;
        let e2 = mk_or_s(sym(d), l, r)?;
        let proof = of_iff(&e2, mk_app2(cnst("Bool.and_eq_false_iff", vec![]), x, y));
        return Ok(step(e2, proof));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(xy) = app_args_m(m, &a, &n("Bool.or"), 2) {
        let (x, y) = (xy[0].clone(), xy[1].clone());
        if tv {
            let l = mk_bool_eq_s(d, x.clone(), true)?;
            let r = mk_bool_eq_s(d, y.clone(), true)?;
            let e2 = mk_or_s(sym(d), l, r)?;
            return Ok(step(e2, mk_app2(cnst("Bool.or_eq_true", vec![]), x, y)));
        }
        let l = mk_bool_eq_s(d, x.clone(), false)?;
        let r = mk_bool_eq_s(d, y.clone(), false)?;
        let e2 = mk_and_s(sym(d), l, r)?;
        let proof = of_iff(&e2, mk_app2(cnst("Bool.or_eq_false_iff", vec![]), x, y));
        return Ok(step(e2, proof));
    }
    // `Bool.xor` is reducible, so Sym never sees it.
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(args) = app_args_m(m, &a, &n("bne"), 4) {
        let (alpha, x, y) = (args[0].clone(), args[2].clone(), args[3].clone());
        if !is_const_of(&alpha, "Bool") {
            return Ok(rfl());
        }
        if tv {
            let eq = mk_eq_s(d, x.clone(), y.clone())?;
            let e2 = mk_not_s(sym(d), eq)?;
            let h = mk_app_opt(d, "bne_iff_ne", &alpha, &x, &y)?;
            return Ok(step(e2.clone(), of_iff(&e2, h)));
        }
        let e2 = mk_eq_s(d, x.clone(), y.clone())?;
        let h = mk_app_opt(d, "bne_eq_false_iff_eq", &alpha, &x, &y)?;
        return Ok(step(e2.clone(), of_iff(&e2, h)));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(args) = app_args_m(m, &a, &n("BEq.beq"), 4) {
        let (alpha, x, y) = (args[0].clone(), args[2].clone(), args[3].clone());
        if !is_const_of(&alpha, "Bool") {
            return Ok(rfl());
        }
        if tv {
            let e2 = mk_eq_s(d, x.clone(), y.clone())?;
            return Ok(step(e2, mk_app2(cnst("Bool.beq_to_eq", vec![]), x, y)));
        }
        let eq = mk_eq_s(d, x.clone(), y.clone())?;
        let e2 = mk_not_s(sym(d), eq)?;
        let h = mk_app_opt(d, "beq_eq_false_iff_ne", &alpha, &x, &y)?;
        return Ok(step(e2.clone(), of_iff(&e2, h)));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(args) = app_args_m(m, &a, &n("Decidable.decide"), 2) {
        let (p, inst) = (args[0].clone(), args[1].clone());
        if tv {
            return Ok(step(
                p.clone(),
                mk_app2(cnst("decide_eq_true_eq", vec![]), p, inst),
            ));
        }
        let e2 = mk_not_s(sym(d), p.clone())?;
        let proof = of_iff(
            &e2,
            mk_app2(cnst("decide_eq_false_iff_not", vec![]), p, inst),
        );
        return Ok(step(e2, proof));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(args) = app_args_m(m, &a, &n("cond"), 4) {
        let (c, x, y) = (args[1].clone(), args[2].clone(), args[3].clone());
        let c_false = mk_bool_eq_s(d, c.clone(), false)?;
        let x_t = mk_eq_s(d, x.clone(), t.clone())?;
        let l = mk_or_s(sym(d), c_false, x_t)?;
        let c_true = mk_bool_eq_s(d, c.clone(), true)?;
        let y_t = mk_eq_s(d, y.clone(), t.clone())?;
        let r = mk_or_s(sym(d), c_true, y_t)?;
        let e2 = mk_and_s(sym(d), l, r)?;
        return Ok(step(
            e2,
            mk_app4(cnst("Lean.Sym.cond_bool_eq", vec![]), c, x, y, t),
        ));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(args) = app_args_m(m, &a, &n("ite"), 5) {
        let (c, inst, x, y) = (
            args[1].clone(),
            args[2].clone(),
            args[3].clone(),
            args[4].clone(),
        );
        let nc = mk_not_s(sym(d), c.clone())?;
        let x_t = mk_eq_s(d, x.clone(), t.clone())?;
        let l = mk_or_s(sym(d), nc, x_t)?;
        let y_t = mk_eq_s(d, y.clone(), t.clone())?;
        let r = mk_or_s(sym(d), c.clone(), y_t)?;
        let e2 = mk_and_s(sym(d), l, r)?;
        return Ok(step(
            e2,
            mk_app5(cnst("Lean.Sym.ite_bool_eq", vec![]), c, inst, x, y, t),
        ));
    }
    Ok(rfl())
}

/// `nnf e`: one negation normal form step at the root.
pub fn nnf(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    use crate::data::vocab::expr::{mk_app, mk_app2, mk_app3, mk_app4};
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(a) = app_args_m(m, e, &n("Not"), 1) {
        let p = a[0].clone();
        let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
        if app_args_m(m, &p, &n("True"), 0).is_some() {
            let f = crate::sym::sym_m::get_false_expr(sym(d))?;
            return Ok(step(f, cnst("Lean.Grind.not_true", vec![])));
        }
        if app_args_m(m, &p, &n("False"), 0).is_some() {
            let t = crate::sym::sym_m::get_true_expr(sym(d))?;
            return Ok(step(t, cnst("Lean.Grind.not_false", vec![])));
        }
        if let Some(a) = app_args_m(m, &p, &n("And"), 2) {
            let (q, r) = (a[0].clone(), a[1].clone());
            let nq = mk_not_s(sym(d), q.clone())?;
            let nr = mk_not_s(sym(d), r.clone())?;
            let e2 = mk_or_s(sym(d), nq, nr)?;
            return Ok(step(e2, mk_app2(cnst("Lean.Grind.not_and", vec![]), q, r)));
        }
        let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
        if let Some(a) = app_args_m(m, &p, &n("Or"), 2) {
            let (q, r) = (a[0].clone(), a[1].clone());
            let nq = mk_not_s(sym(d), q.clone())?;
            let nr = mk_not_s(sym(d), r.clone())?;
            let e2 = mk_and_s(sym(d), nq, nr)?;
            return Ok(step(e2, mk_app2(cnst("Lean.Grind.not_or", vec![]), q, r)));
        }
        let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
        if let Some(a) = app_args_m(m, &p, &n("Not"), 1) {
            let q = a[0].clone();
            return Ok(step(
                q.clone(),
                mk_app(cnst("Lean.Grind.not_not", vec![]), q),
            ));
        }
        let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
        if let Some(a) = app_args_m(m, &p, &n("Exists"), 2) {
            let (alpha, q) = (a[0].clone(), a[1].clone());
            let bv = b::mk_bvar_s(sym(d), Nat::small(0))?;
            let body = crate::sym::instantiate_s::beta_s(
                sym(d),
                &q,
                &lean_obj::LArray::from_vec(vec![bv]),
            )?;
            let nb = mk_not_s(sym(d), body)?;
            let e2 = b::mk_forall_s(sym(d), n("a"), BinderInfo::Default, alpha.clone(), nb)?;
            let u = crate::sym::infer_type::get_level(sym(d), alpha.clone())?;
            return Ok(step(
                e2,
                mk_app2(cnst("Lean.Grind.not_exists", vec![u]), alpha, q),
            ));
        }
        let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
        if let Some(a) = app_args_m(m, &p, &n("Eq"), 3) {
            let (alpha, x, y) = (a[0].clone(), a[1].clone(), a[2].clone());
            if !is_const_of(&alpha, "Bool") {
                return Ok(rfl());
            }
            return match (bool_lit_q(&y), bool_lit_q(&x)) {
                (Some(true), _) => {
                    let e2 = mk_bool_eq_s(d, x.clone(), false)?;
                    Ok(step(e2, mk_app(cnst("Bool.not_eq_true", vec![]), x)))
                }
                (Some(false), _) => {
                    let e2 = mk_bool_eq_s(d, x.clone(), true)?;
                    Ok(step(e2, mk_app(cnst("Bool.not_eq_false", vec![]), x)))
                }
                (None, Some(_)) => {
                    let h = bool_eq_comm(&x, &y);
                    let p2 = mk_eq_s(d, y, x)?;
                    let e2 = mk_not_s(sym(d), p2.clone())?;
                    let prop = Expr::sort(Level::zero());
                    let proof = crate::data::vocab::expr::mk_app6(
                        cnst("congrArg", vec![level_one(), level_one()]),
                        prop.clone(),
                        prop,
                        p.clone(),
                        p2,
                        cnst("Not", vec![]),
                        h,
                    );
                    Ok(step(e2, proof))
                }
                (None, None) => Ok(rfl()),
            };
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
        // A non-dependent arrow out of a proposition is an implication.
        if !crate::data::vocab::expr::has_loose_bvars(body) {
            let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
            if crate::meta::infer_type::is_prop(m, binder_type)? {
                return Ok(rfl());
            }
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
            mk_app2(cnst("Lean.Grind.not_forall", vec![u]), alpha, q),
        ));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(a) = app_args_m(m, e, &n("Eq"), 3) {
        let (alpha, x, y) = (a[0].clone(), a[1].clone(), a[2].clone());
        if is_const_of(&alpha, "Bool") {
            return bool_eq(d, x, y);
        }
        if !crate::data::vocab::expr::is_prop(&alpha) {
            return Ok(rfl());
        }
        let l = mk_arrow_s(d, x.clone(), y.clone())?;
        let r = mk_arrow_s(d, y.clone(), x.clone())?;
        let e2 = mk_and_s(sym(d), l, r)?;
        return Ok(step(
            e2,
            mk_app2(cnst("Lean.Sym.eq_prop_eq_and", vec![]), x, y),
        ));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(a) = app_args_m(m, e, &n("Iff"), 2) {
        let (x, y) = (a[0].clone(), a[1].clone());
        let l = mk_arrow_s(d, x.clone(), y.clone())?;
        let r = mk_arrow_s(d, y.clone(), x.clone())?;
        let e2 = mk_and_s(sym(d), l, r)?;
        return Ok(step(e2, mk_app2(cnst("Lean.Sym.iff_eq_and", vec![]), x, y)));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(a) = app_args_m(m, e, &n("ite"), 5) {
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
            mk_app4(cnst("Lean.Sym.ite_eq_and", vec![]), c, inst, x, y),
        ));
    }
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    if let Some(a) = app_args_m(m, e, &n("cond"), 4) {
        let (alpha, c, x, y) = (a[0].clone(), a[1].clone(), a[2].clone(), a[3].clone());
        if !crate::data::vocab::expr::is_prop(&alpha) {
            return Ok(rfl());
        }
        let eq = b::mk_const_s(
            sym(d),
            n("Eq"),
            lean_types::List::from_vec(vec![Level::succ(Level::zero())]),
        )?;
        let bool_ = b::mk_const_s(sym(d), n("Bool"), lean_types::List::nil())?;
        let t = crate::sym::sym_m::get_bool_true_expr(sym(d))?;
        let c_prop = b::mk_apps_s(sym(d), eq, &[bool_, c.clone(), t])?;
        let l = mk_arrow_s(d, c_prop.clone(), x.clone())?;
        let nc = mk_not_s(sym(d), c_prop)?;
        let r = mk_arrow_s(d, nc, y.clone())?;
        let e2 = mk_and_s(sym(d), l, r)?;
        return Ok(step(
            e2,
            mk_app3(cnst("Lean.Sym.cond_eq_and", vec![]), c, x, y),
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
        mk_app2(cnst("Lean.Sym.imp_eq", vec![]), alpha, body),
    ))
}

/// `nnf e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.nnf", boxed)]
pub fn entry_nnf(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    nnf(d, &e)
}
