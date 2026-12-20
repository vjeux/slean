//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Sym/Simp/Prenex.lean` (Copyright (c) 2026 Lean FRO,
//! LLC, Apache 2.0): the simprocs of prenexing on NNF formulas: `minscope` pushes quantifiers in
//! (a vacuous one over a nonempty type dropped), `pullExists` and `pullForall` pull them out.

use lean_obj::Nat;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultApi, ResultView};
use lean_types::monad::SimpM;
use lean_types::prelude::*;

use crate::data::vocab::expr::{has_loose_bvars, mk_app3, mk_app4};
use crate::meta::expr_match::safe::app_args_m;
use crate::sym::alpha_share_builder as b;
use crate::sym::simp::simp_m::sym;
use crate::sym::util::{mk_and_s, mk_exists_s, mk_or_s};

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

fn level(d: &mut SimpM<'_>, alpha: &Expr) -> Res<Level> {
    crate::sym::infer_type::get_level(sym(d), alpha.clone())
}

fn app_arg(e: &Expr) -> Expr {
    crate::data::vocab::expr::app_arg_bang(e)
}

fn meta_is_prop(d: &mut SimpM<'_>, e: &Expr) -> Res<bool> {
    crate::meta::infer_type::is_prop(crate::core::rt::trace::MetaStack::meta_m_mut(d), e)
}

fn args(d: &mut SimpM<'_>, e: &Expr, name: &str, k: usize) -> Option<Vec<Expr>> {
    let m = crate::core::rt::trace::MetaStack::meta_m_mut(d);
    app_args_m(m, e, &n(name), k).map(|a| a.iter().map(|x| (*x).clone()).collect())
}

/// `synthNonempty? α`: a `Nonempty α` instance.
fn synth_nonempty_q(d: &mut SimpM<'_>, alpha: &Expr) -> Res<Option<Expr>> {
    let lvl = level(d, alpha)?;
    let c = b::mk_const_s(sym(d), n("Nonempty"), lean_types::List::from_vec(vec![lvl]))?;
    let q = b::mk_app_s(sym(d), c, alpha.clone())?;
    Ok(crate::sym::synth_instance::synth_instance_q(sym(d), q)?
        .get()
        .cloned())
}

/// `mkPropEqSymm lhs rhs h`: `h.symm` at `Prop`.
fn mk_prop_eq_symm(lhs: Expr, rhs: Expr, h: Expr) -> Expr {
    mk_app4(
        cnst("Eq.symm", vec![Level::succ(Level::zero())]),
        crate::data::vocab::expr::mk_sort(Level::zero()),
        rhs,
        lhs,
        h,
    )
}

/// `minscope e`: an `∃` (with `∧`/`∨` body) or `∀` (over `∧`/`∨`) pushed into the side that uses
/// its variable.
pub fn minscope(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    if let Some(a) = args(d, e, "Exists", 2) {
        let q = a[1].clone();
        let ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = q.view()
        else {
            return Ok(rfl());
        };
        let (nm, alpha, bd) = (binder_name.clone(), binder_type.clone(), body.clone());
        let info = BinderInfo::from_repr(binder_info as u8);
        let lvl = level(d, &alpha)?;
        let mk_ex = |d: &mut SimpM<'_>, p: Expr| -> Res<Expr> {
            let l = b::mk_lambda_s(sym(d), nm.clone(), info, alpha.clone(), p)?;
            mk_exists_s(sym(d), lvl.clone(), alpha.clone(), l)
        };
        if let Some(a) = args(d, &bd, "And", 2) {
            let (p, r) = (a[0].clone(), a[1].clone());
            if !has_loose_bvars(&r) {
                let p_ex = mk_ex(d, p)?;
                let expr = mk_and_s(sym(d), p_ex.clone(), r.clone())?;
                let h = mk_app3(
                    cnst("Lean.Sym.exists_and_eq", vec![lvl.clone()]),
                    alpha.clone(),
                    app_arg(&p_ex),
                    r,
                );
                return Ok(step(expr.clone(), mk_prop_eq_symm(e.clone(), expr, h)));
            } else if !has_loose_bvars(&p) {
                let r_ex = mk_ex(d, r)?;
                let expr = mk_and_s(sym(d), p.clone(), r_ex.clone())?;
                let h = mk_app3(
                    cnst("Lean.Sym.and_exists_eq", vec![lvl.clone()]),
                    alpha.clone(),
                    p,
                    app_arg(&r_ex),
                );
                return Ok(step(expr.clone(), mk_prop_eq_symm(e.clone(), expr, h)));
            }
            return Ok(rfl());
        }
        if let Some(a) = args(d, &bd, "Or", 2) {
            let (p, r) = (a[0].clone(), a[1].clone());
            if (!has_loose_bvars(&r) || !has_loose_bvars(&p))
                && let Some(inst) = synth_nonempty_q(d, &alpha)?
            {
                if !has_loose_bvars(&r) {
                    let p_ex = mk_ex(d, p)?;
                    let expr = mk_or_s(sym(d), p_ex.clone(), r.clone())?;
                    let h = mk_app4(
                        cnst("Lean.Sym.exists_or_eq", vec![lvl.clone()]),
                        alpha.clone(),
                        inst,
                        app_arg(&p_ex),
                        r,
                    );
                    return Ok(step(expr.clone(), mk_prop_eq_symm(e.clone(), expr, h)));
                }
                let r_ex = mk_ex(d, r)?;
                let expr = mk_or_s(sym(d), p.clone(), r_ex.clone())?;
                let h = mk_app4(
                    cnst("Lean.Sym.or_exists_eq", vec![lvl.clone()]),
                    alpha.clone(),
                    inst,
                    p,
                    app_arg(&r_ex),
                );
                return Ok(step(expr.clone(), mk_prop_eq_symm(e.clone(), expr, h)));
            }
            let p_ex = mk_ex(d, p)?;
            let r_ex = mk_ex(d, r)?;
            let expr = mk_or_s(sym(d), p_ex.clone(), r_ex.clone())?;
            let h = mk_app3(
                cnst("Lean.Sym.exists_or_exists_eq", vec![lvl.clone()]),
                alpha.clone(),
                app_arg(&p_ex),
                app_arg(&r_ex),
            );
            return Ok(step(expr.clone(), mk_prop_eq_symm(e.clone(), expr, h)));
        }
        return Ok(rfl());
    }
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    else {
        return Ok(rfl());
    };
    let (nm, alpha, bd) = (binder_name.clone(), binder_type.clone(), body.clone());
    let info = BinderInfo::from_repr(binder_info as u8);
    let lvl = level(d, &alpha)?;
    if !has_loose_bvars(&bd) {
        // `∀ _ : α, b` is `b` over a nonempty `α` (a proposition `α` makes an implication).
        if meta_is_prop(d, &alpha)? {
            return Ok(rfl());
        }
        let Some(inst) = synth_nonempty_q(d, &alpha)? else {
            return Ok(rfl());
        };
        let proof = mk_app3(
            cnst("propext", vec![]),
            e.clone(),
            bd.clone(),
            mk_app3(cnst("forall_const", vec![lvl]), bd.clone(), alpha, inst),
        );
        return Ok(step(bd, proof));
    }
    let lam = |x: &Expr| Expr::lam(nm.clone(), alpha.clone(), x.clone(), info);
    if let Some(a) = args(d, &bd, "And", 2) {
        let (p, r) = (a[0].clone(), a[1].clone());
        if !has_loose_bvars(&r) || !has_loose_bvars(&p) {
            if let Some(inst) = synth_nonempty_q(d, &alpha)? {
                if !has_loose_bvars(&r) {
                    let fp = b::mk_forall_s(sym(d), nm.clone(), info, alpha.clone(), p.clone())?;
                    let expr = mk_and_s(sym(d), fp, r.clone())?;
                    let h = mk_app4(
                        cnst("Lean.Sym.forall_and_eq", vec![lvl.clone()]),
                        alpha.clone(),
                        inst,
                        lam(&p),
                        r,
                    );
                    return Ok(step(expr.clone(), mk_prop_eq_symm(e.clone(), expr, h)));
                }
                let fr = b::mk_forall_s(sym(d), nm.clone(), info, alpha.clone(), r.clone())?;
                let expr = mk_and_s(sym(d), p.clone(), fr)?;
                let h = mk_app4(
                    cnst("Lean.Sym.and_forall_eq", vec![lvl.clone()]),
                    alpha.clone(),
                    inst,
                    p,
                    lam(&r),
                );
                return Ok(step(expr.clone(), mk_prop_eq_symm(e.clone(), expr, h)));
            }
            if meta_is_prop(d, &alpha)? {
                return Ok(rfl());
            }
        }
        let fp = b::mk_forall_s(sym(d), nm.clone(), info, alpha.clone(), p.clone())?;
        let fr = b::mk_forall_s(sym(d), nm.clone(), info, alpha.clone(), r.clone())?;
        let expr = mk_and_s(sym(d), fp, fr)?;
        let h = mk_app3(
            cnst("Lean.Sym.forall_and_forall_eq", vec![lvl.clone()]),
            alpha.clone(),
            lam(&p),
            lam(&r),
        );
        return Ok(step(expr.clone(), mk_prop_eq_symm(e.clone(), expr, h)));
    }
    if let Some(a) = args(d, &bd, "Or", 2) {
        let (p, r) = (a[0].clone(), a[1].clone());
        if !has_loose_bvars(&r) {
            let fp = b::mk_forall_s(sym(d), nm.clone(), info, alpha.clone(), p.clone())?;
            let expr = mk_or_s(sym(d), fp, r.clone())?;
            let h = mk_app3(
                cnst("Lean.Sym.forall_or_eq", vec![lvl.clone()]),
                alpha.clone(),
                lam(&p),
                r,
            );
            return Ok(step(expr.clone(), mk_prop_eq_symm(e.clone(), expr, h)));
        } else if !has_loose_bvars(&p) {
            let fr = b::mk_forall_s(sym(d), nm.clone(), info, alpha.clone(), r.clone())?;
            let expr = mk_or_s(sym(d), p.clone(), fr)?;
            let h = mk_app3(
                cnst("Lean.Sym.or_forall_eq", vec![lvl.clone()]),
                alpha.clone(),
                p,
                lam(&r),
            );
            return Ok(step(expr.clone(), mk_prop_eq_symm(e.clone(), expr, h)));
        }
        return Ok(rfl());
    }
    Ok(rfl())
}

/// `pullExists.beta0 e`: `e #0`, beta reduced.
fn beta0(d: &mut SimpM<'_>, e: &Expr) -> Res<Expr> {
    let bv = b::mk_bvar_s(sym(d), Nat::small(0))?;
    crate::sym::instantiate_s::beta_s(sym(d), e, &lean_obj::LArray::from_vec(vec![bv]))
}

/// `pullExists.matchExists? e`: the type, the predicate and the predicate's binder name
/// (anonymous unless it is a `fun`).
fn match_exists_q(d: &mut SimpM<'_>, e: &Expr) -> Option<(Expr, Expr, Name)> {
    args(d, e, "Exists", 2).map(|a| {
        let name = match a[1].view() {
            ExprView::Lam { binder_name, .. } => binder_name.clone(),
            _ => Name::anonymous(),
        };
        (a[0].clone(), a[1].clone(), name)
    })
}

/// `∃ name : α, body` with a default binder.
fn exists_named(d: &mut SimpM<'_>, lvl: Level, alpha: &Expr, name: Name, body: Expr) -> Res<Expr> {
    let l = b::mk_lambda_s(sym(d), name, BinderInfo::Default, alpha.clone(), body)?;
    mk_exists_s(sym(d), lvl, alpha.clone(), l)
}

/// `pullExists e`: an `∃` of a conjunct or disjunct pulled out of the `∧`/`∨`.
pub fn pull_exists(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    if let Some(a) = args(d, e, "And", 2) {
        let (q, r) = (a[0].clone(), a[1].clone());
        if let Some((alpha, bq, name)) = match_exists_q(d, &q) {
            let lvl = level(d, &alpha)?;
            let b0 = beta0(d, &bq)?;
            let body = mk_and_s(sym(d), b0, r.clone())?;
            let expr = exists_named(d, lvl.clone(), &alpha, name, body)?;
            return Ok(step(
                expr,
                mk_app3(cnst("Lean.Sym.exists_and_eq", vec![lvl]), alpha, bq, r),
            ));
        }
        if let Some((alpha, br, name)) = match_exists_q(d, &r) {
            let lvl = level(d, &alpha)?;
            let b0 = beta0(d, &br)?;
            let body = mk_and_s(sym(d), q.clone(), b0)?;
            let expr = exists_named(d, lvl.clone(), &alpha, name, body)?;
            return Ok(step(
                expr,
                mk_app3(cnst("Lean.Sym.and_exists_eq", vec![lvl]), alpha, q, br),
            ));
        }
        return Ok(rfl());
    }
    if let Some(a) = args(d, e, "Or", 2) {
        let (q, r) = (a[0].clone(), a[1].clone());
        let try_left = |d: &mut SimpM<'_>, qa: &Expr, qb: &Expr, qn: Name| -> Res<SResult> {
            let Some(ne) = synth_nonempty_q(d, qa)? else {
                return Ok(rfl());
            };
            let lvl = level(d, qa)?;
            let b0 = beta0(d, qb)?;
            let body = mk_or_s(sym(d), b0, r.clone())?;
            let expr = exists_named(d, lvl.clone(), qa, qn, body)?;
            Ok(step(
                expr,
                mk_app4(
                    cnst("Lean.Sym.exists_or_eq", vec![lvl]),
                    qa.clone(),
                    ne,
                    qb.clone(),
                    r.clone(),
                ),
            ))
        };
        let try_right = |d: &mut SimpM<'_>, ra: &Expr, rb: &Expr, rn: Name| -> Res<SResult> {
            let Some(ne) = synth_nonempty_q(d, ra)? else {
                return Ok(rfl());
            };
            let lvl = level(d, ra)?;
            let b0 = beta0(d, rb)?;
            let body = mk_or_s(sym(d), q.clone(), b0)?;
            let expr = exists_named(d, lvl.clone(), ra, rn, body)?;
            Ok(step(
                expr,
                mk_app4(
                    cnst("Lean.Sym.or_exists_eq", vec![lvl]),
                    ra.clone(),
                    ne,
                    q.clone(),
                    rb.clone(),
                ),
            ))
        };
        return match (match_exists_q(d, &q), match_exists_q(d, &r)) {
            (Some((qa, qb, qn)), Some((ra, rb, rn))) => {
                if !slean_leanobj::expr_eq::expr_eqv(&qa, &ra) {
                    let left = try_left(d, &qa, &qb, qn)?;
                    if matches!(left.view(), ResultView::Step { .. }) {
                        return Ok(left);
                    }
                    return try_right(d, &ra, &rb, rn);
                }
                let lvl = level(d, &qa)?;
                let lq = beta0(d, &qb)?;
                let lr = beta0(d, &rb)?;
                let body = mk_or_s(sym(d), lq, lr)?;
                let expr = exists_named(d, lvl.clone(), &qa, qn, body)?;
                Ok(step(
                    expr,
                    mk_app3(cnst("Lean.Sym.exists_or_exists_eq", vec![lvl]), qa, qb, rb),
                ))
            }
            (Some((qa, qb, qn)), None) => try_left(d, &qa, &qb, qn),
            (None, Some((ra, rb, rn))) => try_right(d, &ra, &rb, rn),
            (None, None) => Ok(rfl()),
        };
    }
    Ok(rfl())
}

/// `pullForall.matchForall? e`: a binder (not a non-dependent implication between
/// propositions).
fn match_forall_q(d: &mut SimpM<'_>, e: &Expr) -> Res<Option<(Name, Expr, Expr, BinderInfo)>> {
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    else {
        return Ok(None);
    };
    let (nm, alpha, bd) = (binder_name.clone(), binder_type.clone(), body.clone());
    let info = BinderInfo::from_repr(binder_info as u8);
    if !has_loose_bvars(&bd) && meta_is_prop(d, &alpha)? {
        return Ok(None);
    }
    Ok(Some((nm, alpha, bd, info)))
}

/// `pullForall e`: a `∀` of a conjunct or disjunct pulled out of the `∧`/`∨`.
pub fn pull_forall(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    if let Some(a) = args(d, e, "And", 2) {
        let (q, r) = (a[0].clone(), a[1].clone());
        let try_left =
            |d: &mut SimpM<'_>, qn: &Name, qa: &Expr, qb: &Expr, qi: BinderInfo| -> Res<SResult> {
                let Some(ne) = synth_nonempty_q(d, qa)? else {
                    return Ok(rfl());
                };
                let lvl = level(d, qa)?;
                let qlam = Expr::lam(qn.clone(), qa.clone(), qb.clone(), qi);
                let body = mk_and_s(sym(d), qb.clone(), r.clone())?;
                let expr = b::mk_forall_s(sym(d), qn.clone(), qi, qa.clone(), body)?;
                Ok(step(
                    expr,
                    mk_app4(
                        cnst("Lean.Sym.forall_and_eq", vec![lvl]),
                        qa.clone(),
                        ne,
                        qlam,
                        r.clone(),
                    ),
                ))
            };
        let try_right =
            |d: &mut SimpM<'_>, rn: &Name, ra: &Expr, rb: &Expr, ri: BinderInfo| -> Res<SResult> {
                let Some(ne) = synth_nonempty_q(d, ra)? else {
                    return Ok(rfl());
                };
                let lvl = level(d, ra)?;
                let rlam = Expr::lam(rn.clone(), ra.clone(), rb.clone(), ri);
                let body = mk_and_s(sym(d), q.clone(), rb.clone())?;
                let expr = b::mk_forall_s(sym(d), rn.clone(), ri, ra.clone(), body)?;
                Ok(step(
                    expr,
                    mk_app4(
                        cnst("Lean.Sym.and_forall_eq", vec![lvl]),
                        ra.clone(),
                        ne,
                        q.clone(),
                        rlam,
                    ),
                ))
            };
        let mq = match_forall_q(d, &q)?;
        let mr = match_forall_q(d, &r)?;
        return match (mq, mr) {
            (Some((qn, qa, qb, qi)), Some((rn, ra, rb, ri))) => {
                if !slean_leanobj::expr_eq::expr_eqv(&qa, &ra) {
                    let left = try_left(d, &qn, &qa, &qb, qi)?;
                    if matches!(left.view(), ResultView::Step { .. }) {
                        return Ok(left);
                    }
                    return try_right(d, &rn, &ra, &rb, ri);
                }
                let lvl = level(d, &qa)?;
                let qlam = Expr::lam(qn.clone(), qa.clone(), qb.clone(), qi);
                let rlam = Expr::lam(rn, ra, rb.clone(), ri);
                let body = mk_and_s(sym(d), qb, rb)?;
                let expr = b::mk_forall_s(sym(d), qn, qi, qa.clone(), body)?;
                Ok(step(
                    expr,
                    mk_app3(
                        cnst("Lean.Sym.forall_and_forall_eq", vec![lvl]),
                        qa,
                        qlam,
                        rlam,
                    ),
                ))
            }
            (Some((qn, qa, qb, qi)), None) => try_left(d, &qn, &qa, &qb, qi),
            (None, Some((rn, ra, rb, ri))) => try_right(d, &rn, &ra, &rb, ri),
            (None, None) => Ok(rfl()),
        };
    }
    if let Some(a) = args(d, e, "Or", 2) {
        let (q, r) = (a[0].clone(), a[1].clone());
        if let Some((qn, qa, qb, qi)) = match_forall_q(d, &q)? {
            let lvl = level(d, &qa)?;
            let qlam = Expr::lam(qn.clone(), qa.clone(), qb.clone(), qi);
            let body = mk_or_s(sym(d), qb, r.clone())?;
            let expr = b::mk_forall_s(sym(d), qn, qi, qa.clone(), body)?;
            return Ok(step(
                expr,
                mk_app3(cnst("Lean.Sym.forall_or_eq", vec![lvl]), qa, qlam, r),
            ));
        }
        if let Some((rn, ra, rb, ri)) = match_forall_q(d, &r)? {
            let lvl = level(d, &ra)?;
            let rlam = Expr::lam(rn.clone(), ra.clone(), rb.clone(), ri);
            let body = mk_or_s(sym(d), q.clone(), rb)?;
            let expr = b::mk_forall_s(sym(d), rn, ri, ra.clone(), body)?;
            return Ok(step(
                expr,
                mk_app3(cnst("Lean.Sym.or_forall_eq", vec![lvl]), ra, q, rlam),
            ));
        }
        return Ok(rfl());
    }
    Ok(rfl())
}

/// `minscope e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.minscope", boxed)]
pub fn entry_minscope(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    minscope(d, &e)
}

/// `pullExists e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.pullExists", boxed)]
pub fn entry_pull_exists(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    pull_exists(d, &e)
}

/// `pullForall e`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Simp.pullForall",
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void),
    red_arg_boxed
)]
pub fn entry_pull_forall(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    pull_forall(d, &e)
}
