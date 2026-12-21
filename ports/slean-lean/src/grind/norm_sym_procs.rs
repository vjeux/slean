//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/NormSymProcs.lean`: the simprocs of
//! grind's normalizer on the `Sym` simplifier: `eraseMData`, `etaReduce`, `preMatchCond`, `simpEq`
//! (with `isBoolEqTarget`), `simpDIte`, `pushNot`, `simpOr`, `simpExists`, `reduceCtorEq`,
//! `isForallOrNot?`, `simpMatchDiscrsOnly` and `simpForall` (with `forallOrCore?`/`forallOr?`).
//!
//! Terms are built shared (`Sym.Internal`'s `mkConstS`, `mkAppS`, …). Safe code over lean-types
//! handles (`Sym.Simp`'s `SimpM`); entries from export!.

use crate::grind::handles::Res;
use crate::meta::expr_match::safe::{app_of, spine};
use crate::name;
use crate::sym::alpha_share_builder::{
    mk_app_s, mk_bvar_s, mk_const_s, mk_forall_s, mk_lambda_s, mk_sort_s,
};
use crate::sym::sym_m::{get_bool_false_expr, get_bool_true_expr, get_false_expr, get_true_expr};
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::simp::simp_m::Result as SResult;
use lean_types::monad::{MetaM, SimpM, SymM};
use lean_types::prelude::*;

name! {
    NOT = "Not",
    AND = "And",
    OR = "Or",
    EXISTS = "Exists",
    SUBTYPE = "Subtype",
    EQ = "Eq",
    BOOL = "Bool",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
    BOOL_AND = "Bool.and",
    BOOL_OR = "Bool.or",
    BOOL_NOT = "Bool.not",
    BEQ_BEQ = "BEq.beq",
    DECIDE = "Decidable.decide",
    TRUE = "True",
    FALSE = "False",
    PRE_MATCH_COND = "Lean.Grind.PreMatchCond",
    FLIP_BOOL_EQ = "Lean.Grind.flip_bool_eq",
    BOOL_EQ_TO_PROP = "Lean.Grind.bool_eq_to_prop",
    EQ_SELF = "eq_self",
    EQ_TRUE_EQ = "Lean.Grind.eq_true_eq",
    EQ_FALSE_EQ = "Lean.Grind.eq_false_eq",
    DITE = "dite",
    ITE = "ite",
    DITE_EQ_ITE = "dite_eq_ite",
    NOT_TRUE = "Lean.Grind.not_true",
    NOT_FALSE = "Lean.Grind.not_false",
    NOT_AND = "Lean.Grind.not_and",
    NOT_OR = "Lean.Grind.not_or",
    NOT_NOT = "Lean.Grind.not_not",
    NOT_EQ_PROP = "Lean.Grind.not_eq_prop",
    NOT_EQ_TRUE = "Bool.not_eq_true",
    NOT_EQ_FALSE = "Bool.not_eq_false",
    NOT_ITE = "Lean.Grind.not_ite",
    NOT_EXISTS = "Lean.Grind.not_exists",
    NOT_IMPLIES = "Lean.Grind.not_implies",
    NOT_FORALL = "Lean.Grind.not_forall",
    TRUE_OR = "true_or",
    FALSE_OR = "false_or",
    OR_ASSOC = "Lean.Grind.or_assoc",
    OR_SWAP12 = "Lean.Grind.or_swap12",
    OR_SWAP13 = "Lean.Grind.or_swap13",
    OR_TRUE = "or_true",
    OR_FALSE = "or_false",
    EXISTS_OR = "Lean.Grind.exists_or",
    EXISTS_AND_LEFT = "Lean.Grind.exists_and_left",
    EXISTS_AND_RIGHT = "Lean.Grind.exists_and_right",
    EXISTS_PROP = "Lean.Grind.exists_prop",
    EXISTS_CONST = "Lean.Grind.exists_const",
    NONEMPTY = "Nonempty",
    A = "a",
}

fn sym<'b, 'a>(d: &'b mut SimpM<'a>) -> &'b mut SymM<'a> {
    crate::sym::simp::simp_m::sym(d)
}

fn meta<'b, 'a>(d: &'b mut SimpM<'a>) -> &'b mut MetaM<'a> {
    sym(d).inner_mut()
}

fn konst(n: &Name, us: List<Level>) -> Expr {
    Expr::r#const(n.clone(), us)
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
}

fn rfl() -> SResult {
    SResult::rfl(false, false)
}

fn step(e: Expr, h: Expr) -> SResult {
    SResult::step(e, h, false, false)
}

fn step_done(e: Expr, h: Expr) -> SResult {
    SResult::step(e, h, true, false)
}

fn const_s(d: &mut SimpM<'_>, n: &Name, us: List<Level>) -> Res<Expr> {
    mk_const_s(sym(d), n.clone(), us)
}

fn app_s(d: &mut SimpM<'_>, f: Expr, args: &[Expr]) -> Res<Expr> {
    let mut r = f;
    for a in args {
        r = mk_app_s(sym(d), r, a.clone())?;
    }
    Ok(r)
}

/// `mkNotS p` (private).
fn mk_not_s(d: &mut SimpM<'_>, p: Expr) -> Res<Expr> {
    let n = const_s(d, NOT.get(), List::nil())?;
    app_s(d, n, &[p])
}

/// `mkAndS p q` (private).
fn mk_and_s(d: &mut SimpM<'_>, p: Expr, q: Expr) -> Res<Expr> {
    let n = const_s(d, AND.get(), List::nil())?;
    app_s(d, n, &[p, q])
}

/// `mkOrS p q` (private).
fn mk_or_s(d: &mut SimpM<'_>, p: Expr, q: Expr) -> Res<Expr> {
    let n = const_s(d, OR.get(), List::nil())?;
    app_s(d, n, &[p, q])
}

/// `mkExistsS u α p` (private).
fn mk_exists_s(d: &mut SimpM<'_>, u: Level, alpha: Expr, p: Expr) -> Res<Expr> {
    let n = const_s(d, EXISTS.get(), List::from_vec(vec![u]))?;
    app_s(d, n, &[alpha, p])
}

fn app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

fn num_args(e: &Expr) -> usize {
    let mut f = e;
    let mut n = 0;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
        n += 1;
    }
    n
}

fn const_name(e: &Expr) -> Option<&Name> {
    match e.view() {
        ExprView::Const { decl_name, .. } => Some(decl_name),
        _ => None,
    }
}

fn const_levels(e: &Expr) -> List<Level> {
    match e.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    }
}

/// `eraseMData e`.
#[lean_obj::lean_export("Lean.Meta.Grind.NormSym.eraseMData", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn erase_m_data(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let ExprView::Mdata { expr, .. } = e.view() else {
        return Ok(rfl());
    };
    let b = expr.clone();
    let h = crate::sym::infer_type::mk_eq_refl(sym(d), b.clone())?;
    Ok(step(b, h))
}

/// `etaReduce e`: the lambda arguments of an application eta-reduced before they are visited
/// (rewriting a body first would hide the redex: `fun x => Nat.succ x` would become
/// `fun x => x + 1`); the body of a binder notation (`∃ y, q y`, `{x // p x}`) keeps its binder.
/// Only a lambda that eta-reduces to a constant or a free variable is reduced: `grind` propagates
/// `f a = b[x := a]` for `f = fun x => b` only when the class of `f` contains a lambda, so
/// `fun x y => x + y` must not become the partial application `HAdd.hAdd`.
#[lean_obj::lean_export("Lean.Meta.Grind.NormSym.etaReduce", boxed)]
pub fn eta_reduce(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(rfl());
    }
    let (f, _) = spine(&e);
    if let ExprView::Const { decl_name, .. } = f.view() {
        if decl_name == EXISTS.get() || decl_name == SUBTYPE.get() {
            return Ok(rfl());
        }
    }
    if !has_eta_reducible_arg(&e) {
        return Ok(rfl());
    }
    let e2 = eta_reduce_go(d, &e)?;
    let h = crate::sym::infer_type::mk_eq_refl(sym(d), e2.clone())?;
    Ok(step(e2, h))
}

/// `etaReduce.reduceArg a`: `a` eta-reduced when that gives a constant or a free variable, else
/// `a` itself.
fn reduce_arg(a: &Expr) -> Expr {
    let a2 = crate::sym::eta::eta_reduce(a);
    if matches!(a2.view(), ExprView::Const { .. } | ExprView::Fvar { .. }) {
        a2
    } else {
        a.clone()
    }
}

/// `etaReduce.hasEtaReducibleArg e`: some argument of the application spine is changed by
/// `reduceArg` (`!isSameExpr a (reduceArg a)`).
fn has_eta_reducible_arg(e: &Expr) -> bool {
    let mut c = e;
    while let ExprView::App { r#fn, arg } = c.view() {
        if !crate::sym::expr_ptr::is_same_expr(&reduce_arg(arg), arg) {
            return true;
        }
        c = r#fn;
    }
    false
}

/// `etaReduce.go e`: the application rebuilt shared with every argument eta-reduced.
fn eta_reduce_go(d: &mut SimpM<'_>, e: &Expr) -> Res<Expr> {
    match e.view() {
        ExprView::App { r#fn, arg } => {
            let (f, a) = (r#fn.clone(), arg.clone());
            let f2 = eta_reduce_go(d, &f)?;
            mk_app_s(sym(d), f2, reduce_arg(&a))
        }
        _ => Ok(e.clone()),
    }
}

/// `preMatchCond e`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.NormSym.preMatchCond",
    boxed,
    red_arg(x0 borrowed, void),
    red_arg_boxed
)]
pub fn pre_match_cond(_d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let (h, a) = spine(e);
    if app_of(&h, &a, PRE_MATCH_COND.get(), 1).is_none() {
        return Ok(rfl());
    }
    Ok(SResult::rfl(true, false))
}

/// `isBoolEqTarget declName` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.NormSymProcs.0.Lean.Meta.Grind.NormSym.isBoolEqTarget",
    boxed
)]
pub fn is_bool_eq_target(decl_name: &Name) -> bool {
    [
        BOOL_AND.get(),
        BOOL_OR.get(),
        BOOL_NOT.get(),
        BEQ_BEQ.get(),
        DECIDE.get(),
    ]
    .contains(&decl_name)
}

/// `simpEq e`.
#[lean_obj::lean_export("Lean.Meta.Grind.NormSym.simpEq", boxed)]
pub fn simp_eq(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let e = e.clone();
    let (f, a) = spine(&e);
    let Some([alpha, lhs, rhs]) = app_of(&f, &a, EQ.get(), 3) else {
        return Ok(rfl());
    };
    let (alpha, lhs, rhs) = (alpha.clone(), lhs.clone(), rhs.clone());
    let (ah, aa) = spine(&alpha);
    if app_of(&ah, &aa, BOOL.get(), 0).is_some() {
        let Some(rhs_name) = const_name(app_fn(&rhs)).cloned() else {
            return Ok(rfl());
        };
        if &rhs_name == BOOL_TRUE.get() || &rhs_name == BOOL_FALSE.get() {
            return Ok(rfl());
        }
        let Some(lhs_name) = const_name(app_fn(&lhs)).cloned() else {
            return Ok(rfl());
        };
        if &lhs_name == BOOL_TRUE.get() || &lhs_name == BOOL_FALSE.get() {
            let e2 = app_s(d, f.clone(), &[alpha, rhs.clone(), lhs.clone()])?;
            return Ok(step(
                e2,
                app_n(konst(FLIP_BOOL_EQ.get(), List::nil()), &[lhs, rhs]),
            ));
        }
        if is_bool_eq_target(&lhs_name) || is_bool_eq_target(&rhs_name) {
            let tr = get_bool_true_expr(sym(d))?;
            let sort0 = mk_sort_s(sym(d), Level::zero())?;
            let l = app_s(d, f.clone(), &[alpha.clone(), lhs.clone(), tr.clone()])?;
            let r = app_s(d, f.clone(), &[alpha, rhs.clone(), tr])?;
            let e2 = app_s(d, f, &[sort0, l, r])?;
            return Ok(step(
                e2,
                app_n(konst(BOOL_EQ_TO_PROP.get(), List::nil()), &[lhs, rhs]),
            ));
        }
        return Ok(rfl());
    }
    if lhs.ptr_eq(&rhs) {
        let t = get_true_expr(sym(d))?;
        let h = app_n(konst(EQ_SELF.get(), const_levels(&f)), &[alpha, lhs]);
        return Ok(step_done(t, h));
    }
    if crate::grind::types_misc::expr_is_true(&rhs) {
        return Ok(step_done(
            lhs.clone(),
            Expr::app(konst(EQ_TRUE_EQ.get(), List::nil()), lhs),
        ));
    }
    if crate::grind::types_misc::expr_is_false(&rhs) {
        let n = mk_not_s(d, lhs.clone())?;
        return Ok(step(
            n,
            Expr::app(konst(EQ_FALSE_EQ.get(), List::nil()), lhs),
        ));
    }
    Ok(rfl())
}

/// `simpDIte e`: a `dite` whose branches ignore their hypothesis as an `ite`.
#[lean_obj::lean_export("Lean.Meta.Grind.NormSym.simpDIte", boxed)]
pub fn simp_d_ite(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let e = e.clone();
    let (f, args) = spine(&e);
    let Some([alpha, c, inst, a, b]) = app_of(&f, &args, DITE.get(), 5) else {
        return Ok(rfl());
    };
    let ExprView::Lam { body: a_body, .. } = a.view() else {
        return Ok(rfl());
    };
    if a_body.loose_bvar_range() > 0 {
        return Ok(rfl());
    }
    let ExprView::Lam { body: b_body, .. } = b.view() else {
        return Ok(rfl());
    };
    if b_body.loose_bvar_range() > 0 {
        return Ok(rfl());
    }
    let (alpha, c, inst, a_body, b_body) = (
        alpha.clone(),
        c.clone(),
        inst.clone(),
        a_body.clone(),
        b_body.clone(),
    );
    let us = const_levels(&f);
    let ite = const_s(d, ITE.get(), us.clone())?;
    let e2 = app_s(
        d,
        ite,
        &[
            alpha.clone(),
            c.clone(),
            inst.clone(),
            a_body.clone(),
            b_body.clone(),
        ],
    )?;
    Ok(step(
        e2,
        app_n(
            konst(DITE_EQ_ITE.get(), us),
            &[c, alpha, a_body, b_body, inst],
        ),
    ))
}

/// `pushNot e`: `¬` pushed through the connectives, equalities, `ite`, quantifiers.
#[lean_obj::lean_export("Lean.Meta.Grind.NormSym.pushNot", boxed)]
pub fn push_not(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let e = e.clone();
    let (h, a) = spine(&e);
    let Some([p]) = app_of(&h, &a, NOT.get(), 1) else {
        return Ok(rfl());
    };
    let p = p.clone();
    let (ph, pa) = spine(&p);
    if app_of(&ph, &pa, TRUE.get(), 0).is_some() {
        let f = get_false_expr(sym(d))?;
        return Ok(step(f, konst(NOT_TRUE.get(), List::nil())));
    }
    if app_of(&ph, &pa, FALSE.get(), 0).is_some() {
        let t = get_true_expr(sym(d))?;
        return Ok(step(t, konst(NOT_FALSE.get(), List::nil())));
    }
    if let Some([q, r]) = app_of(&ph, &pa, AND.get(), 2) {
        let (q, r) = (q.clone(), r.clone());
        let nq = mk_not_s(d, q.clone())?;
        let nr = mk_not_s(d, r.clone())?;
        let o = mk_or_s(d, nq, nr)?;
        return Ok(step(o, app_n(konst(NOT_AND.get(), List::nil()), &[q, r])));
    }
    if let Some([q, r]) = app_of(&ph, &pa, OR.get(), 2) {
        let (q, r) = (q.clone(), r.clone());
        let nq = mk_not_s(d, q.clone())?;
        let nr = mk_not_s(d, r.clone())?;
        let o = mk_and_s(d, nq, nr)?;
        return Ok(step(o, app_n(konst(NOT_OR.get(), List::nil()), &[q, r])));
    }
    if let Some([q]) = app_of(&ph, &pa, NOT.get(), 1) {
        let q = q.clone();
        return Ok(step(
            q.clone(),
            Expr::app(konst(NOT_NOT.get(), List::nil()), q),
        ));
    }
    if let Some([alpha, x, y]) = app_of(&ph, &pa, EQ.get(), 3) {
        let (alpha, x, y) = (alpha.clone(), x.clone(), y.clone());
        if crate::data::vocab::expr::is_prop(&alpha) {
            let ny = mk_not_s(d, y.clone())?;
            let e2 = app_s(d, ph.clone(), &[alpha, x.clone(), ny])?;
            return Ok(step(
                e2,
                app_n(konst(NOT_EQ_PROP.get(), List::nil()), &[x, y]),
            ));
        }
        let (bh, ba) = spine(&y);
        if app_of(&bh, &ba, BOOL_TRUE.get(), 0).is_some() {
            let bf = get_bool_false_expr(sym(d))?;
            let e2 = app_s(d, ph.clone(), &[alpha, x.clone(), bf])?;
            return Ok(step(
                e2,
                Expr::app(konst(NOT_EQ_TRUE.get(), List::nil()), x),
            ));
        }
        if app_of(&bh, &ba, BOOL_FALSE.get(), 0).is_some() {
            let bt = get_bool_true_expr(sym(d))?;
            let e2 = app_s(d, ph.clone(), &[alpha, x.clone(), bt])?;
            return Ok(step(
                e2,
                Expr::app(konst(NOT_EQ_FALSE.get(), List::nil()), x),
            ));
        }
        return Ok(rfl());
    }
    if let Some([alpha, c, inst, x, y]) = app_of(&ph, &pa, ITE.get(), 5) {
        let (alpha, c, inst, x, y) = (alpha.clone(), c.clone(), inst.clone(), x.clone(), y.clone());
        let nx = mk_not_s(d, x.clone())?;
        let ny = mk_not_s(d, y.clone())?;
        let e2 = app_s(d, ph.clone(), &[alpha, c.clone(), inst.clone(), nx, ny])?;
        return Ok(step(
            e2,
            app_n(konst(NOT_ITE.get(), List::nil()), &[c, inst, x, y]),
        ));
    }
    if let Some([alpha, q]) = app_of(&ph, &pa, EXISTS.get(), 2) {
        let (alpha, q) = (alpha.clone(), q.clone());
        let b0 = mk_bvar_s(sym(d), Nat::small(0))?;
        let body = crate::sym::instantiate_s::beta_s(sym(d), &q, &LArray::from_vec(vec![b0]))?;
        let nb = mk_not_s(d, body)?;
        let e2 = mk_forall_s(
            sym(d),
            A.get().clone(),
            BinderInfo::Default,
            alpha.clone(),
            nb,
        )?;
        let u = crate::sym::infer_type::get_level(sym(d), alpha.clone())?;
        return Ok(step(
            e2,
            app_n(
                konst(NOT_EXISTS.get(), List::from_vec(vec![u])),
                &[alpha, q],
            ),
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
    let (n, alpha, b, info) = (
        binder_name.clone(),
        binder_type.clone(),
        body.clone(),
        binder_info,
    );
    if b.loose_bvar_range() == 0 && crate::grind::meta_calls::is_prop(meta(d), alpha.clone())? {
        let nb = mk_not_s(d, b.clone())?;
        let a2 = mk_and_s(d, alpha.clone(), nb)?;
        return Ok(step(
            a2,
            app_n(konst(NOT_IMPLIES.get(), List::nil()), &[alpha, b]),
        ));
    }
    let q = Expr::lam(n.clone(), alpha.clone(), b.clone(), info);
    let nb = mk_not_s(d, b)?;
    let not_q = mk_lambda_s(sym(d), n, info, alpha.clone(), nb)?;
    let u = crate::sym::infer_type::get_level(sym(d), alpha.clone())?;
    let ex = mk_exists_s(d, u.clone(), alpha.clone(), not_q)?;
    Ok(step(
        ex,
        app_n(
            konst(NOT_FORALL.get(), List::from_vec(vec![u])),
            &[alpha, q],
        ),
    ))
}

fn is_forall(e: &Expr) -> bool {
    matches!(e.view(), ExprView::ForallE { .. })
}

/// `simpOr e`: `True`/`False` disjuncts, reassociation, and quantified disjuncts first.
#[lean_obj::lean_export("Lean.Meta.Grind.NormSym.simpOr", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn simp_or(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let e = e.clone();
    let (h, a) = spine(&e);
    let Some([p, q]) = app_of(&h, &a, OR.get(), 2) else {
        return Ok(rfl());
    };
    let (p, q) = (p.clone(), q.clone());
    let (ph, pa) = spine(&p);
    if app_of(&ph, &pa, TRUE.get(), 0).is_some() {
        return Ok(step(p, Expr::app(konst(TRUE_OR.get(), List::nil()), q)));
    }
    if app_of(&ph, &pa, FALSE.get(), 0).is_some() {
        return Ok(step(
            q.clone(),
            Expr::app(konst(FALSE_OR.get(), List::nil()), q),
        ));
    }
    if let Some([p1, p2]) = app_of(&ph, &pa, OR.get(), 2) {
        let (p1, p2) = (p1.clone(), p2.clone());
        let inner = mk_or_s(d, p2.clone(), q.clone())?;
        let o = mk_or_s(d, p1.clone(), inner)?;
        return Ok(step(
            o,
            app_n(konst(OR_ASSOC.get(), List::nil()), &[p1, p2, q]),
        ));
    }
    let (qh, qa) = spine(&q);
    if let Some([q1, r]) = app_of(&qh, &qa, OR.get(), 2) {
        let (q1, r) = (q1.clone(), r.clone());
        if is_forall(&p) {
            return Ok(rfl());
        }
        if is_forall(&q1) {
            let inner = mk_or_s(d, p.clone(), r.clone())?;
            let o = mk_or_s(d, q1.clone(), inner)?;
            return Ok(step(
                o,
                app_n(konst(OR_SWAP12.get(), List::nil()), &[p, q1, r]),
            ));
        }
        if is_forall(&r) {
            let inner = mk_or_s(d, q1.clone(), p.clone())?;
            let o = mk_or_s(d, r.clone(), inner)?;
            return Ok(step(
                o,
                app_n(konst(OR_SWAP13.get(), List::nil()), &[p, q1, r]),
            ));
        }
        return Ok(rfl());
    }
    if app_of(&qh, &qa, TRUE.get(), 0).is_some() {
        return Ok(step(q, Expr::app(konst(OR_TRUE.get(), List::nil()), p)));
    }
    if app_of(&qh, &qa, FALSE.get(), 0).is_some() {
        return Ok(step(
            p.clone(),
            Expr::app(konst(OR_FALSE.get(), List::nil()), p),
        ));
    }
    Ok(rfl())
}

/// `simpExists e`: `∃` distributed over `∨`, pulled out of `∧` sides it does not mention, and
/// dropped when its body does not mention it.
#[lean_obj::lean_export("Lean.Meta.Grind.NormSym.simpExists", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn simp_exists(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let e = e.clone();
    let (ex, args) = spine(&e);
    let Some([alpha, fun_]) = app_of(&ex, &args, EXISTS.get(), 2) else {
        return Ok(rfl());
    };
    let (alpha, fun_) = (alpha.clone(), fun_.clone());
    let ExprView::Lam {
        binder_name: x,
        body: b,
        ..
    } = fun_.view()
    else {
        return Ok(rfl());
    };
    let (x, b) = (x.clone(), b.clone());
    let u = const_levels(&ex);
    if matches!(b.view(), ExprView::App { .. }) && num_args(&b) == 2 {
        let ExprView::App {
            r#fn: bf,
            arg: q_raw,
        } = b.view()
        else {
            unreachable!()
        };
        let ExprView::App {
            r#fn: bff,
            arg: p_raw,
        } = bf.view()
        else {
            unreachable!()
        };
        let Some(b_decl_name) = const_name(bff).cloned() else {
            return Ok(rfl());
        };
        let (p_raw, q_raw) = (p_raw.clone(), q_raw.clone());
        if &b_decl_name == OR.get() {
            let p = mk_lambda_s(sym(d), x.clone(), BinderInfo::Default, alpha.clone(), p_raw)?;
            let q = mk_lambda_s(sym(d), x.clone(), BinderInfo::Default, alpha.clone(), q_raw)?;
            let ep = app_s(d, ex.clone(), &[alpha.clone(), p.clone()])?;
            let eq = app_s(d, ex.clone(), &[alpha.clone(), q.clone()])?;
            let e2 = mk_or_s(d, ep, eq)?;
            return Ok(step(e2, app_n(konst(EXISTS_OR.get(), u), &[alpha, p, q])));
        } else if &b_decl_name == AND.get() {
            if p_raw.loose_bvar_range() == 0 {
                let bb = p_raw;
                let p = mk_lambda_s(sym(d), x.clone(), BinderInfo::Default, alpha.clone(), q_raw)?;
                let ep = app_s(d, ex.clone(), &[alpha.clone(), p.clone()])?;
                let e2 = mk_and_s(d, bb.clone(), ep)?;
                return Ok(step(
                    e2,
                    app_n(konst(EXISTS_AND_LEFT.get(), u), &[alpha, p, bb]),
                ));
            } else if q_raw.loose_bvar_range() == 0 {
                let p = mk_lambda_s(sym(d), x.clone(), BinderInfo::Default, alpha.clone(), p_raw)?;
                let bb = q_raw;
                let ep = app_s(d, ex.clone(), &[alpha.clone(), p.clone()])?;
                let e2 = mk_and_s(d, ep, bb.clone())?;
                return Ok(step(
                    e2,
                    app_n(konst(EXISTS_AND_RIGHT.get(), u), &[alpha, p, bb]),
                ));
            }
        }
    }
    if b.loose_bvar_range() == 0 {
        if crate::grind::meta_calls::is_prop(meta(d), alpha.clone())? {
            let a2 = mk_and_s(d, alpha.clone(), b.clone())?;
            return Ok(step(
                a2,
                app_n(konst(EXISTS_PROP.get(), List::nil()), &[alpha, b]),
            ));
        }
        let ne = const_s(d, NONEMPTY.get(), u.clone())?;
        let nonempty = app_s(d, ne, &[alpha.clone()])?;
        if let Some(inst) = crate::sym::synth_instance::synth_instance_q(sym(d), nonempty)?
            .get()
            .cloned()
        {
            return Ok(step(
                b.clone(),
                app_n(konst(EXISTS_CONST.get(), u), &[alpha, inst, b]),
            ));
        }
    }
    Ok(rfl())
}

name! {
    H_NAME = "h",
    A_NAME = "a",
}

/// `reduceCtorEq e`: `c₁ … = c₂ …` for distinct constructors `c₁` and `c₂` is `False`, by
/// `noConfusion`. Only `mkEqFalse'` runs under `withDefault` (the nested actions run first).
#[lean_obj::lean_export("Lean.Meta.Grind.NormSym.reduceCtorEq", boxed)]
pub fn reduce_ctor_eq(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    use crate::meta::basic::MetaOps;
    use lean_types::init::meta_types::TransparencyMode;
    use lean_types::lean::declaration::{ConstantValApi, ConstructorValApi};
    let (f, a) = spine(&e);
    let Some([_, lhs, rhs]) = app_of(&f, &a, EQ.get(), 3) else {
        return Ok(rfl());
    };
    let (lhs, rhs) = (lhs.clone(), rhs.clone());
    let Some(c1) = crate::meta::dec_level::exports::is_constructor_app_q(meta(d), lhs)?
        .get()
        .cloned()
    else {
        return Ok(rfl());
    };
    let Some(c2) = crate::meta::dec_level::exports::is_constructor_app_q(meta(d), rhs)?
        .get()
        .cloned()
    else {
        return Ok(rfl());
    };
    if c1.to_constant_val().name() == c2.to_constant_val().name() {
        return Ok(rfl());
    }
    let h = meta(d).with_local_decl(H_NAME.get().clone(), BinderInfo::Default, e, |m, h| {
        let nc = crate::meta::app_builder::exports::mk_no_confusion(
            m,
            konst(FALSE.get(), List::nil()),
            h.clone(),
        )?;
        let lam = crate::meta::binding::mk_lambda_fvars(
            m,
            &LArray::from_vec(vec![h]),
            nc,
            false,
            true,
            false,
            true,
            BinderInfo::Implicit,
        )?;
        m.with_transparency(TransparencyMode::Default, |m| {
            crate::meta::app_builder::exports::mk_eq_false_prime(m, lam)
        })
    })?;
    let fls = get_false_expr(sym(d))?;
    Ok(step_done(fls, h))
}

/// `isForallOrNot e` (private): `e` is a `∀` or a `¬ p`.
fn is_forall_or_not(e: &Expr) -> bool {
    if matches!(e.view(), ExprView::ForallE { .. }) {
        return true;
    }
    let (f, a) = spine(e);
    app_of(&f, &a, NOT.get(), 1).is_some()
}

/// `forallOrNot? e` (private): a `∀`'s binder name, domain and body, or `¬ p` as `a : p` to
/// `False`, with maximally shared components.
fn forall_or_not_q(d: &mut SimpM<'_>, e: &Expr) -> Res<Option<(Name, Expr, Expr)>> {
    if let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        ..
    } = e.view()
    {
        return Ok(Some((
            binder_name.clone(),
            binder_type.clone(),
            body.clone(),
        )));
    }
    let (f, a) = spine(e);
    if app_of(&f, &a, NOT.get(), 1).is_some() {
        let fls = get_false_expr(sym(d))?;
        return Ok(Some((A_NAME.get().clone(), a[0].clone(), fls)));
    }
    Ok(None)
}

name! {
    SIMP_MATCH_DISCRS_ONLY = "Lean.Grind.simpMatchDiscrsOnly",
}

/// `simpMatchDiscrsOnly e`: under the `Grind.simpMatchDiscrsOnly` marker, only the match's
/// discriminants are simplified; the result is done either way.
#[lean_obj::lean_export("Lean.Meta.Grind.NormSym.simpMatchDiscrsOnly", boxed)]
pub fn simp_match_discrs_only(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
    use lean_types::lean::meta::sym::simp::simp_m::ResultView;
    let ExprView::App { r#fn: f, arg: m } = e.view() else {
        return Ok(rfl());
    };
    let (f, m) = (f.clone(), m.clone());
    let (hf, ha) = spine(&e);
    if app_of(&hf, &ha, SIMP_MATCH_DISCRS_ONLY.get(), 2).is_none() {
        return Ok(rfl());
    }
    let decl_name = match app_fn(&m).view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => return Ok(SResult::rfl(true, false)),
    };
    let env = crate::core::rt::core_m::CoreOps::env(meta(d).inner_mut()).clone();
    let Some(info) = crate::meta::imports::get_matcher_info_q(&env, &decl_name) else {
        return Ok(SResult::rfl(true, false));
    };
    let start = info
        .num_params()
        .to_small()
        .unwrap_or(usize::MAX)
        .saturating_add(1);
    let stop = start.saturating_add(info.num_discrs().to_small().unwrap_or(usize::MAX));
    let r = crate::sym::simp::app::simp_app_arg_range(d, &m, start, stop)?;
    let c = crate::sym::simp::app::mk_congr_arg(sym(d), &e, &f, &m, &r)?;
    Ok(match c.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => SResult::rfl(true, context_dependent),
        ResultView::Step {
            e_prime,
            proof,
            context_dependent,
            ..
        } => SResult::step(e_prime.clone(), proof.clone(), true, context_dependent),
        _ => unreachable!(),
    })
}

name! {
    TRUE_IMP_EQ = "Lean.Grind.true_imp_eq",
    FALSE_IMP_EQ = "Lean.Grind.false_imp_eq",
    IMPLIES_TRUE = "implies_true",
    IMP_FALSE_EQ = "Lean.Grind.imp_false_eq",
    IMP_SELF_EQ = "Lean.Grind.imp_self_eq",
    TRUE_INTRO = "True.intro",
    FORALL_TRUE = "Lean.Grind.forall_true",
    FORALL_FALSE = "forall_false",
    FORALL_FORALL_OR = "Lean.Grind.forall_forall_or",
    FORALL_OR_FORALL = "Lean.Grind.forall_or_forall",
}

/// A `match_expr` scrutinee in a `do` block: `instantiateMVarsIfMVarApp`, then
/// `cleanupAnnotations`.
fn match_expr_scrutinee(d: &mut SimpM<'_>, e: &Expr) -> Expr {
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(d), e);
    crate::data::vocab::expr2::cleanup_annotations(e)
}

/// `e.isConstOf n`.
fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `isProp e` (`Meta.isProp`).
fn is_prop_m(d: &mut SimpM<'_>, e: &Expr) -> Res<bool> {
    crate::grind::meta_calls::is_prop(meta(d), e.clone())
}

/// `forallOrCore? e` (private): `Grind.forall_or_forall` and `Grind.forall_forall_or` at
/// `e := ∀ x, p ∨ ∀ b, q` or `e := ∀ x, (∀ b, q) ∨ p`, where `¬q` counts as `q → False`: returns
/// `(∀ x b, p ∨ q, h)` with `h : e = ∀ x b, p ∨ q`.
fn forall_or_core_q(d: &mut SimpM<'_>, e: &Expr) -> Res<Option<(Expr, Expr)>> {
    use crate::meta::basic::MetaOps;
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    else {
        return Ok(None);
    };
    let (var_name, alpha, info) = (binder_name.clone(), binder_type.clone(), binder_info);
    let bm = match_expr_scrutinee(d, body);
    let (bf, bargs) = spine(&bm);
    let Some([left, right]) = app_of(&bf, &bargs, OR.get(), 2) else {
        return Ok(None);
    };
    let (left, right) = (left.clone(), right.clone());
    let (quantified_left, (b_name, beta_raw, q_raw), p_raw) =
        if let Some(t) = forall_or_not_q(d, &left)? {
            (true, t, right)
        } else if let Some(t) = forall_or_not_q(d, &right)? {
            (false, t, left)
        } else {
            return Ok(None);
        };
    let p = Expr::lam(var_name.clone(), alpha.clone(), p_raw.clone(), info);
    let q = Expr::lam(
        var_name.clone(),
        alpha.clone(),
        Expr::lam(
            b_name.clone(),
            beta_raw.clone(),
            q_raw.clone(),
            BinderInfo::Default,
        ),
        info,
    );
    let beta = Expr::lam(var_name.clone(), alpha.clone(), beta_raw.clone(), info);
    let u = crate::sym::infer_type::get_level(sym(d), alpha.clone())?;
    let v = meta(d).with_local_decl(
        var_name.clone(),
        BinderInfo::Default,
        alpha.clone(),
        |m, a| {
            let t = slean_leanobj::instantiate::instantiate1(&beta_raw, &a);
            crate::grind::meta_calls::get_level(m, t)
        },
    )?;
    let lifted = slean_leanobj::loose_bvars::lift(&p_raw, &Nat::small(0), &Nat::small(1));
    let lifted = crate::sym::sym_m::share(sym(d), lifted)?;
    let body = if quantified_left {
        mk_or_s(d, q_raw, lifted)?
    } else {
        mk_or_s(d, lifted, q_raw)?
    };
    let inner = mk_forall_s(sym(d), b_name, BinderInfo::Default, beta_raw, body)?;
    let e2 = mk_forall_s(sym(d), var_name, info, alpha.clone(), inner)?;
    let thm = if quantified_left {
        FORALL_FORALL_OR.get()
    } else {
        FORALL_OR_FORALL.get()
    };
    let h = app_n(konst(thm, List::from_vec(vec![u, v])), &[alpha, beta, p, q]);
    Ok(Some((e2, h)))
}

/// `e.getForallBody`: the body under every leading `∀`.
fn get_forall_body(e: &Expr) -> &Expr {
    let mut c = e;
    while let ExprView::ForallE { body, .. } = c.view() {
        c = body;
    }
    c
}

/// `forallOr? e` (private): `forallOrCore?` at the innermost binder of the telescope
/// `e := ∀ x₁ … xₙ, p ∨ ∀ b, q` (`Sym.simp` simplifies a telescope of dependent binders as one
/// term). The test is syntactic; the binders are instantiated only when the rule applies, and the
/// outer ones with a single congruence step.
fn forall_or_q(d: &mut SimpM<'_>, e: &Expr) -> Res<Option<(Expr, Expr)>> {
    let bm = match_expr_scrutinee(d, get_forall_body(e));
    let (bf, bargs) = spine(&bm);
    let Some([left, right]) = app_of(&bf, &bargs, OR.get(), 2) else {
        return Ok(None);
    };
    if !is_forall_or_not(left) && !is_forall_or_not(right) {
        return Ok(None);
    }
    forall_or_go(d, Vec::new(), e)
}

/// `forallOr?.go xs e`.
fn forall_or_go(d: &mut SimpM<'_>, xs: Vec<Expr>, e: &Expr) -> Res<Option<(Expr, Expr)>> {
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    else {
        return Ok(None);
    };
    if matches!(body.view(), ExprView::ForallE { .. }) {
        let (n, bi, b) = (binder_name.clone(), binder_info, body.clone());
        let dom = crate::sym::instantiate_s::instantiate_rev_s(
            sym(d),
            binder_type,
            &LArray::from_vec(xs.clone()),
        )?;
        crate::sym::simp::simp_m::with_local_decl_s(d, n, bi, dom, move |d, x| {
            let mut xs = xs;
            xs.push(x);
            forall_or_go(d, xs, &b)
        })
    } else if xs.is_empty() {
        forall_or_core_q(d, e)
    } else {
        let xs = LArray::from_vec(xs);
        let e = crate::sym::instantiate_s::instantiate_rev_s(sym(d), e, &xs)?;
        let Some((e2, h)) = forall_or_core_q(d, &e)? else {
            return Ok(None);
        };
        let hcongr = crate::sym::simp::forall::mk_forall_congr_for(meta(d), &xs)?;
        let lam = |d: &mut SimpM<'_>, b: Expr| {
            crate::meta::binding::exports::mk_lambda_fvars(
                meta(d),
                &xs,
                b,
                false,
                true,
                false,
                true,
                BinderInfo::from_repr(0),
            )
        };
        let (le, le2, lh) = (lam(d, e)?, lam(d, e2.clone())?, lam(d, h)?);
        let h = app_n(hcongr, &[le, le2, lh]);
        let e2 = crate::sym::abstract_s::mk_forall_fvars_s(sym(d), &xs, &e2)?;
        Ok(Some((e2, h)))
    }
}

/// `simpForall e`: implications from or to `True`/`False`, `p → p`, quantifiers over `True` and
/// `False`, quantified disjuncts at the innermost binder of a telescope (`forallOr?`) and
/// `∀ xs, a ∧ b` splits (`forallImpAnd?`).
#[lean_obj::lean_export("Lean.Meta.Grind.NormSym.simpForall", boxed)]
pub fn simp_forall(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    else {
        return Ok(rfl());
    };
    let (var_name, dom, b, info) = (
        binder_name.clone(),
        binder_type.clone(),
        body.clone(),
        binder_info,
    );
    if b.loose_bvar_range() == 0 {
        let dm = match_expr_scrutinee(d, &dom);
        if is_const_of(&dm, TRUE.get()) {
            if is_prop_m(d, &b)? {
                let h = Expr::app(konst(TRUE_IMP_EQ.get(), List::nil()), b.clone());
                return Ok(step_done(b, h));
            }
        } else if is_const_of(&dm, FALSE.get()) {
            if is_prop_m(d, &b)? {
                let t = get_true_expr(sym(d))?;
                return Ok(step_done(
                    t,
                    Expr::app(konst(FALSE_IMP_EQ.get(), List::nil()), b),
                ));
            }
        } else {
            let bm = match_expr_scrutinee(d, &b);
            if is_const_of(&bm, TRUE.get()) {
                // `d` may be a type, e.g. after `∀ t : α, p t`'s body became `True`.
                let t = get_true_expr(sym(d))?;
                let lvl = crate::grind::meta_calls::get_level(meta(d), dom.clone())?;
                return Ok(step_done(
                    t,
                    Expr::app(konst(IMPLIES_TRUE.get(), List::from_vec(vec![lvl])), dom),
                ));
            } else if is_const_of(&bm, FALSE.get()) {
                if is_prop_m(d, &dom)? {
                    let n = mk_not_s(d, dom.clone())?;
                    return Ok(step(
                        n,
                        Expr::app(konst(IMP_FALSE_EQ.get(), List::nil()), dom),
                    ));
                }
            } else if {
                // `isProp d` runs first (the do block lifts `(← isProp d)` out of the condition).
                let is_p = is_prop_m(d, &dom)?;
                // Maximally shared terms: structural equality is pointer equality.
                dom.ptr_eq(&b) && is_p
            } {
                let t = get_true_expr(sym(d))?;
                return Ok(step_done(
                    t,
                    Expr::app(konst(IMP_SELF_EQ.get(), List::nil()), dom),
                ));
            }
        }
    } else {
        let dm = match_expr_scrutinee(d, &dom);
        if is_const_of(&dm, TRUE.get()) {
            let ti = const_s(d, TRUE_INTRO.get(), List::nil())?;
            let p_true = crate::sym::instantiate_s::instantiate_rev_beta_s(
                sym(d),
                &b,
                &LArray::from_vec(vec![ti]),
            )?;
            if is_prop_m(d, &p_true)? {
                let p = Expr::lam(var_name.clone(), dom.clone(), b.clone(), info);
                return Ok(step_done(
                    p_true,
                    Expr::app(konst(FORALL_TRUE.get(), List::nil()), p),
                ));
            }
        } else if is_const_of(&dm, FALSE.get()) {
            let p = Expr::lam(var_name.clone(), dom.clone(), b.clone(), info);
            let ty = crate::grind::meta_calls::infer_type(meta(d), p.clone())?;
            let expected = Expr::forall_e(
                var_name.clone(),
                dom.clone(),
                Expr::sort(Level::zero()),
                info,
            );
            if crate::meta::meta_basic::exports::is_expr_def_eq(meta(d), ty, expected)? {
                let t = get_true_expr(sym(d))?;
                return Ok(step_done(
                    t,
                    Expr::app(konst(FORALL_FALSE.get(), List::nil()), p),
                ));
            }
        }
    }
    if let Some((e2, h)) = forall_or_q(d, &e)? {
        return Ok(step(e2, h));
    }
    if let Some(t) = crate::grind::forall_and::forall_imp_and_q(meta(d), e)?.get() {
        use lean_types::ProdApi;
        let (lhs, rest) = (t.fst().clone(), t.snd().clone());
        let (rhs, h) = (rest.fst().clone(), rest.snd().clone());
        let lhs = crate::sym::sym_m::share(sym(d), lhs)?;
        let rhs = crate::sym::sym_m::share(sym(d), rhs)?;
        let a = mk_and_s(d, lhs, rhs)?;
        return Ok(step(a, h));
    }
    Ok(rfl())
}
