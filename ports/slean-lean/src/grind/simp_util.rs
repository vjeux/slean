//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/SimpUtil.lean`, part one: the legacy
//! normalizer's simprocs on `Meta.Simp` (`simpEq` with `isBoolEqTarget`, `simpDIte`, `pushNot`,
//! `simpOr`, `reduceCtorEqCheap`, `unfoldReducibleSimproc`), and the normalizer's set-up: `getNormTheorems`,
//! `getSimprocs` and (tactic-meta track) `getSimpContext`. `registerNormTheorems` stays Lean's.
//!
//! Safe code over the `MetaSimpM` handle and lean-types views; entries from export!.

use crate::grind::handles::Res;
use crate::meta::basic::MetaOps;
use crate::meta::expr_match::safe::{app_of, spine};
use crate::name;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::simp::types::{Result as SResult, ResultApi, Step, StepApi};
use lean_types::lean::meta::transform::TransformStep;
use lean_types::monad::{MetaM, MetaSimpM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

name! {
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
    NOT = "Not",
    AND = "And",
    OR = "Or",
    EXISTS = "Exists",
    ITE = "ite",
    DITE = "dite",
    LE_LE = "LE.le",
    INT = "Int",
    NAT = "Nat",
    FLIP_BOOL_EQ = "Lean.Grind.flip_bool_eq",
    BOOL_EQ_TO_PROP = "Lean.Grind.bool_eq_to_prop",
    EQ_SELF = "eq_self",
    EQ_TRUE_EQ = "Lean.Grind.eq_true_eq",
    EQ_FALSE_EQ = "Lean.Grind.eq_false_eq",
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
    INT_NOT_LE_EQ = "Int.not_le_eq",
    NAT_NOT_LE_EQ = "Nat.not_le_eq",
    NOT_IMPLIES = "Lean.Grind.not_implies",
    NOT_FORALL = "Lean.Grind.not_forall",
    TRUE_OR = "true_or",
    FALSE_OR = "false_or",
    OR_ASSOC = "Lean.Grind.or_assoc",
    OR_SWAP12 = "Lean.Grind.or_swap12",
    OR_SWAP13 = "Lean.Grind.or_swap13",
    OR_TRUE = "or_true",
    OR_FALSE = "or_false",
    A = "a",
    H = "h",
}

fn meta<'b, 'a>(m: &'b mut MetaSimpM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut()
}

fn c(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
}

fn const_levels(f: &Expr) -> List<Level> {
    match f.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    }
}

fn cont() -> Step {
    Step::r#continue(LOption::none())
}

fn done(expr: Expr, proof: Option<Expr>) -> Step {
    Step::done(SResult::mk(expr, LOption::from_option(proof), true))
}

fn visit(expr: Expr, proof: Option<Expr>) -> Step {
    Step::visit(SResult::mk(expr, LOption::from_option(proof), true))
}

fn mk_not(p: Expr) -> Expr {
    Expr::app(c(NOT.get()), p)
}

fn mk_or(p: Expr, q: Expr) -> Expr {
    app_n(c(OR.get()), &[p, q])
}

fn app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

fn const_name(e: &Expr) -> Option<&Name> {
    match e.view() {
        ExprView::Const { decl_name, .. } => Some(decl_name),
        _ => None,
    }
}

fn is_const_of(e: &Expr, n: &Name) -> bool {
    const_name(e).is_some_and(|d| d == n)
}

/// `match_expr e with | n args…` for a full application of the constant `n`.
fn match_app(e: &Expr, n: &Name, arity: usize) -> Option<(Expr, Vec<Expr>)> {
    let (f, args) = spine(e);
    app_of(&f, &args, n, arity).map(|a| (f.clone(), a.to_vec()))
}

fn is_forall(e: &Expr) -> bool {
    matches!(e.view(), ExprView::ForallE { .. })
}

/// `isBoolEqTarget declName` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.SimpUtil.0.Lean.Meta.Grind.isBoolEqTarget",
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

/// `let_expr … ← e`: `e` with its metavariable head instantiated.
fn discr(m: &mut MetaSimpM<'_>, e: &Expr) -> Expr {
    crate::meta::offset::instantiate_mvars_if_mvar_app(meta(m), e)
}

/// A nested `match_expr x with` discriminant: `x` instantiated (when its head is a metavariable)
/// and cleaned of annotations; the branches keep using `x` itself.
fn mdiscr(m: &mut MetaSimpM<'_>, x: &Expr) -> Expr {
    crate::data::vocab::expr2::cleanup_annotations(discr(m, x))
}

/// `simpEq e`: `Bool` equalities oriented and split into propositions, `a = a`, `p = True` and
/// `p = False` simplified.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.simpEq",
    lean_src = "Lean/Meta/Tactic/Grind/SimpUtil.lean:40",
    keys = "c:Eq:3 * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.simpEq", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn simp_eq(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    let e = discr(m, &e);
    let Some((f, args)) = match_app(&e, EQ.get(), 3) else {
        return Ok(cont());
    };
    let (alpha, lhs, rhs) = (args[0].clone(), args[1].clone(), args[2].clone());
    if is_const_of(&mdiscr(m, &alpha), BOOL.get()) {
        let Some(rhs_name) = const_name(app_fn(&rhs)).cloned() else {
            return Ok(cont());
        };
        if &rhs_name == BOOL_TRUE.get() || &rhs_name == BOOL_FALSE.get() {
            return Ok(cont());
        }
        let Some(lhs_name) = const_name(app_fn(&lhs)).cloned() else {
            return Ok(cont());
        };
        if &lhs_name == BOOL_TRUE.get() || &lhs_name == BOOL_FALSE.get() {
            let e2 = app_n(f, &[alpha, rhs.clone(), lhs.clone()]);
            return Ok(visit(e2, Some(app_n(c(FLIP_BOOL_EQ.get()), &[lhs, rhs]))));
        }
        if is_bool_eq_target(&lhs_name) || is_bool_eq_target(&rhs_name) {
            let tr = c(BOOL_TRUE.get());
            let l = app_n(f.clone(), &[alpha.clone(), lhs.clone(), tr.clone()]);
            let r = app_n(f, &[alpha, rhs.clone(), tr]);
            let e2 = crate::grind::meta_calls::mk_eq(meta(m), l, r)?;
            return Ok(visit(
                e2,
                Some(app_n(c(BOOL_EQ_TO_PROP.get()), &[lhs, rhs])),
            ));
        }
        return Ok(cont());
    }
    if lhs == rhs {
        let u = const_levels(&f);
        let h = app_n(Expr::r#const(EQ_SELF.get().clone(), u), &[alpha, lhs]);
        return Ok(done(c(TRUE.get()), Some(h)));
    } else if rhs == c(TRUE.get()) {
        return Ok(done(lhs.clone(), Some(Expr::app(c(EQ_TRUE_EQ.get()), lhs))));
    } else if rhs == c(FALSE.get()) {
        return Ok(visit(
            mk_not(lhs.clone()),
            Some(Expr::app(c(EQ_FALSE_EQ.get()), lhs)),
        ));
    }
    Ok(cont())
}

/// `simpDIte e`: a `dite` whose branches ignore their hypothesis as an `ite`.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.simpDIte",
    lean_src = "Lean/Meta/Tactic/Grind/SimpUtil.lean:67",
    keys = "c:dite:5 * * * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.simpDIte", boxed, red_arg(x0, x5 borrowed, void), red_arg_boxed)]
pub fn simp_d_ite(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    let e = discr(m, &e);
    let Some((f, args)) = match_app(&e, DITE.get(), 5) else {
        return Ok(cont());
    };
    let (alpha, cond, inst, a, b) = (&args[0], &args[1], &args[2], &args[3], &args[4]);
    let ExprView::Lam { body: a_body, .. } = a.view() else {
        return Ok(cont());
    };
    if has_loose_bvars(a_body) {
        return Ok(cont());
    }
    let ExprView::Lam { body: b_body, .. } = b.view() else {
        return Ok(cont());
    };
    if has_loose_bvars(b_body) {
        return Ok(cont());
    }
    let us = const_levels(&f);
    let expr = app_n(
        Expr::r#const(ITE.get().clone(), us.clone()),
        &[
            alpha.clone(),
            cond.clone(),
            inst.clone(),
            a_body.clone(),
            b_body.clone(),
        ],
    );
    let h = app_n(
        Expr::r#const(DITE_EQ_ITE.get().clone(), us),
        &[
            cond.clone(),
            alpha.clone(),
            a_body.clone(),
            b_body.clone(),
            inst.clone(),
        ],
    );
    Ok(visit(expr, Some(h)))
}

fn has_loose_bvars(e: &Expr) -> bool {
    use lean_types::expr_data::ExprDataApi;
    e.loose_bvar_range() > 0
}

/// `pushNot e`: a negation pushed into its proposition.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.pushNot",
    lean_src = "Lean/Meta/Tactic/Grind/SimpUtil.lean:77",
    keys = "c:Not:1 *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.pushNot", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn push_not(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    let e = discr(m, &e);
    let Some((_, args)) = match_app(&e, NOT.get(), 1) else {
        return Ok(cont());
    };
    let p = args[0].clone();
    let pd = mdiscr(m, &p);
    if is_const_of(&pd, TRUE.get()) {
        return Ok(visit(c(FALSE.get()), Some(c(NOT_TRUE.get()))));
    }
    if is_const_of(&pd, FALSE.get()) {
        return Ok(visit(c(TRUE.get()), Some(c(NOT_FALSE.get()))));
    }
    if let Some((_, a)) = match_app(&pd, AND.get(), 2) {
        let (q, r) = (a[0].clone(), a[1].clone());
        let expr = app_n(c(OR.get()), &[mk_not(q.clone()), mk_not(r.clone())]);
        return Ok(visit(expr, Some(app_n(c(NOT_AND.get()), &[q, r]))));
    }
    if let Some((_, a)) = match_app(&pd, OR.get(), 2) {
        let (q, r) = (a[0].clone(), a[1].clone());
        let expr = app_n(c(AND.get()), &[mk_not(q.clone()), mk_not(r.clone())]);
        return Ok(visit(expr, Some(app_n(c(NOT_OR.get()), &[q, r]))));
    }
    if let Some((_, a)) = match_app(&pd, NOT.get(), 1) {
        let q = a[0].clone();
        return Ok(visit(q.clone(), Some(Expr::app(c(NOT_NOT.get()), q))));
    }
    if let Some((f, a)) = match_app(&pd, EQ.get(), 3) {
        let (alpha, x, b) = (a[0].clone(), a[1].clone(), a[2].clone());
        if crate::data::vocab::expr::is_prop(&alpha) {
            let expr = app_n(f, &[alpha, x.clone(), mk_not(b.clone())]);
            return Ok(visit(expr, Some(app_n(c(NOT_EQ_PROP.get()), &[x, b]))));
        }
        let bd = mdiscr(m, &b);
        if is_const_of(&bd, BOOL_TRUE.get()) {
            let expr = app_n(f, &[alpha, x.clone(), c(BOOL_FALSE.get())]);
            return Ok(visit(expr, Some(Expr::app(c(NOT_EQ_TRUE.get()), x))));
        }
        if is_const_of(&bd, BOOL_FALSE.get()) {
            let expr = app_n(f, &[alpha, x.clone(), c(BOOL_TRUE.get())]);
            return Ok(visit(expr, Some(Expr::app(c(NOT_EQ_FALSE.get()), x))));
        }
        return Ok(cont());
    }
    if let Some((f, a)) = match_app(&pd, ITE.get(), 5) {
        let (alpha, cond, inst, x, y) = (
            a[0].clone(),
            a[1].clone(),
            a[2].clone(),
            a[3].clone(),
            a[4].clone(),
        );
        let expr = app_n(
            f,
            &[
                alpha,
                cond.clone(),
                inst.clone(),
                mk_not(x.clone()),
                mk_not(y.clone()),
            ],
        );
        return Ok(visit(
            expr,
            Some(app_n(c(NOT_ITE.get()), &[cond, inst, x, y])),
        ));
    }
    if let Some((_, a)) = match_app(&pd, EXISTS.get(), 2) {
        let (alpha, q) = (a[0].clone(), a[1].clone());
        let body = mk_not(Expr::app(q.clone(), Expr::bvar(lean_obj::Nat::small(0))));
        let expr = Expr::forall_e(A.get().clone(), alpha.clone(), body, BinderInfo::Default);
        let u = crate::grind::meta_calls::get_level(meta(m), alpha.clone())?;
        let h = app_n(
            Expr::r#const(NOT_EXISTS.get().clone(), List::from_vec(vec![u])),
            &[alpha, q],
        );
        return Ok(visit(expr, Some(h)));
    }
    if let Some((_, a)) = match_app(&pd, LE_LE.get(), 4) {
        let (alpha, x, b) = (a[0].clone(), a[2].clone(), a[3].clone());
        let ad = mdiscr(m, &alpha);
        if is_const_of(&ad, INT.get()) {
            let one = crate::data::vocab::expr3::mk_int_lit(&lean_obj::Int::from_i64(1));
            let expr = crate::data::vocab::expr3::mk_int_le(
                crate::data::vocab::expr3::mk_int_add(b.clone(), one),
                x.clone(),
            );
            return Ok(visit(expr, Some(app_n(c(INT_NOT_LE_EQ.get()), &[x, b]))));
        }
        if is_const_of(&ad, NAT.get()) {
            let one = crate::data::vocab::expr::mk_nat_lit(lean_obj::Nat::small(1));
            let expr = crate::data::vocab::expr3::mk_nat_le(
                crate::data::vocab::expr3::mk_nat_add(b.clone(), one),
                x.clone(),
            );
            return Ok(visit(expr, Some(app_n(c(NAT_NOT_LE_EQ.get()), &[x, b]))));
        }
        return Ok(cont());
    }
    if let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = p.view()
    {
        let (n, alpha, b, info) = (
            binder_name.clone(),
            binder_type.clone(),
            body.clone(),
            binder_info.clone(),
        );
        if !has_loose_bvars(&b) && crate::grind::meta_calls::is_prop(meta(m), alpha.clone())? {
            let expr = app_n(c(AND.get()), &[alpha.clone(), mk_not(b.clone())]);
            return Ok(visit(expr, Some(app_n(c(NOT_IMPLIES.get()), &[alpha, b]))));
        }
        let q = Expr::lam(n.clone(), alpha.clone(), b.clone(), info);
        let not_p = Expr::lam(n, alpha.clone(), mk_not(b), info);
        let u = crate::grind::meta_calls::get_level(meta(m), alpha.clone())?;
        let us = List::from_vec(vec![u]);
        let expr = app_n(
            Expr::r#const(EXISTS.get().clone(), us.clone()),
            &[alpha.clone(), not_p],
        );
        let h = app_n(Expr::r#const(NOT_FORALL.get().clone(), us), &[alpha, q]);
        return Ok(visit(expr, Some(h)));
    }
    Ok(cont())
}

/// `simpOr e`: `True`/`False` disjuncts, right association, and universal disjuncts moved first.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.simpOr",
    lean_src = "Lean/Meta/Tactic/Grind/SimpUtil.lean:115",
    keys = "c:Or:2 * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.simpOr", boxed, red_arg(x0, x5 borrowed, void), red_arg_boxed)]
pub fn simp_or(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    let e = discr(m, &e);
    let Some((_, args)) = match_app(&e, OR.get(), 2) else {
        return Ok(cont());
    };
    let (p, q) = (args[0].clone(), args[1].clone());
    let pd = mdiscr(m, &p);
    if is_const_of(&pd, TRUE.get()) {
        return Ok(visit(p, Some(Expr::app(c(TRUE_OR.get()), q))));
    }
    if is_const_of(&pd, FALSE.get()) {
        return Ok(visit(q.clone(), Some(Expr::app(c(FALSE_OR.get()), q))));
    }
    if let Some((_, a)) = match_app(&pd, OR.get(), 2) {
        let (p1, p2) = (a[0].clone(), a[1].clone());
        let expr = mk_or(p1.clone(), mk_or(p2.clone(), q.clone()));
        return Ok(visit(expr, Some(app_n(c(OR_ASSOC.get()), &[p1, p2, q]))));
    }
    let qd = mdiscr(m, &q);
    if let Some((_, a)) = match_app(&qd, OR.get(), 2) {
        let (q1, r) = (a[0].clone(), a[1].clone());
        if is_forall(&p) {
            return Ok(cont());
        }
        if is_forall(&q1) {
            let expr = mk_or(q1.clone(), mk_or(p.clone(), r.clone()));
            return Ok(visit(expr, Some(app_n(c(OR_SWAP12.get()), &[p, q1, r]))));
        }
        if is_forall(&r) {
            let expr = mk_or(r.clone(), mk_or(q1.clone(), p.clone()));
            return Ok(visit(expr, Some(app_n(c(OR_SWAP13.get()), &[p, q1, r]))));
        }
        return Ok(cont());
    }
    if is_const_of(&qd, TRUE.get()) {
        return Ok(visit(q, Some(Expr::app(c(OR_TRUE.get()), p))));
    }
    if is_const_of(&qd, FALSE.get()) {
        return Ok(visit(p.clone(), Some(Expr::app(c(OR_FALSE.get()), p))));
    }
    Ok(cont())
}

/// `reduceCtorEqCheap e`: an equality between applications of distinct constructors is `False`.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.reduceCtorEqCheap",
    lean_src = "Lean/Meta/Tactic/Grind/SimpUtil.lean:132",
    keys = "c:Eq:3 * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.reduceCtorEqCheap", boxed)]
pub fn reduce_ctor_eq_cheap(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    use lean_types::lean::declaration::{ConstantValApi, ConstructorValApi};
    let e = discr(m, &e);
    let Some((_, args)) = match_app(&e, EQ.get(), 3) else {
        return Ok(cont());
    };
    let (lhs, rhs) = (args[1].clone(), args[2].clone());
    let Some(c1) = crate::meta::dec_level::exports::is_constructor_app_q(meta(m), lhs)?
        .get()
        .cloned()
    else {
        return Ok(cont());
    };
    let Some(c2) = crate::meta::dec_level::exports::is_constructor_app_q(meta(m), rhs)?
        .get()
        .cloned()
    else {
        return Ok(cont());
    };
    if c1.to_constant_val().name() == c2.to_constant_val().name() {
        return Ok(cont());
    }
    meta(m).with_local_decl(H.get().clone(), BinderInfo::Default, e, |m, h| {
        let nc = crate::meta::app_builder::exports::mk_no_confusion(m, c(FALSE.get()), h.clone())?;
        let lam = crate::meta::binding::exports::mk_lambda_fvars(
            m,
            &lean_obj::LArray::from_vec(vec![h]),
            nc,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(0),
        )?;
        let pf = m.with_transparency(
            lean_types::init::meta_types::TransparencyMode::Default,
            |m| crate::meta::app_builder::exports::mk_eq_false_prime(m, lam),
        )?;
        Ok(done(c(FALSE.get()), Some(pf)))
    })
}

/// `unfoldReducibleSimproc e` (a `dsimproc`): `Sym.unfoldReducibleStep e`.
#[lean_obj::builtin_dsimproc(
    decl = "Lean.Meta.Grind.unfoldReducibleSimproc",
    lean_src = "Lean/Meta/Tactic/Grind/SimpUtil.lean:140",
    keys = "*",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.unfoldReducibleSimproc", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn unfold_reducible_simproc(m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
    crate::sym::sym_m::unfold_reducible_step(meta(m), e)
}

name! {
    UNFOLD_GE = "GE.ge",
    UNFOLD_GT = "GT.gt",
    UNFOLD_NAT_CAST = "Nat.cast",
    UNFOLD_BOOL_XOR = "Bool.xor",
    UNFOLD_NE = "Ne",
}

/// `getNormTheorems`: the `[grind norm]` theorems, with `GE.ge`, `GT.gt`, `Nat.cast`, `Bool.xor`
/// and `Ne` unfolded.
#[lean_obj::lean_export("Lean.Meta.Grind.getNormTheorems", boxed)]
pub fn get_norm_theorems(
    m: &mut MetaM<'_>,
) -> Res<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems> {
    let ext = crate::lean_globals::lean::meta::tactic::grind::attr::NORM_EXT
        .get()
        .clone();
    let mut thms =
        crate::simp::simp_theorems::exports::simp_extension_get_theorems(m.inner_mut(), &ext)?;
    let env = m.inner_mut().with_state(|s| s.env().clone());
    for n in [
        UNFOLD_GE.get(),
        UNFOLD_GT.get(),
        UNFOLD_NAT_CAST.get(),
        UNFOLD_BOOL_XOR.get(),
        UNFOLD_NE.get(),
    ] {
        if crate::env::environment::contains(env.clone(), n.clone(), false) {
            thms = crate::simp::simp_theorems::exports::add_decl_to_unfold(m, thms, n.clone())?;
        }
    }
    Ok(thms)
}

/// `Grind.getSimprocs`: the `seval` simprocs without `List.reduceReplicate` and `reduceCtorEq`,
/// with grind's (match-discriminant, pre-match-condition, arithmetic, quantifier, equality,
/// disjunction, `dite`, negation and reducible-unfolding simprocs) added in order.
///
/// The result depends on the environment only through `simprocSEvalExtension`'s state: every
/// simproc added is an imported builtin whose procedure (`getSimprocFromDecl`) and keys
/// (`getSimprocDeclKeys?`, the defining module's entries) the current module cannot change. So the
/// last result is kept per thread with that state (by identity, the state kept alive) and returned
/// while the environment's state is the same object: `[grind]` attributes and the normalizer call
/// this once per theorem, and each rebuild re-inserted some 30 simprocs into their discrimination
/// trees.
#[lean_obj::lean_export("Lean.Meta.Grind.getSimprocs", boxed, red_arg(x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn get_simprocs(
    m: &mut MetaM<'_>,
) -> Res<lean_obj::LArray<lean_types::lean::meta::tactic::simp::types::Simprocs>> {
    type Procs = lean_obj::LArray<lean_types::lean::meta::tactic::simp::types::Simprocs>;
    type Seval = lean_types::lean::meta::tactic::simp::types::Simprocs;
    thread_local! {
        static LAST: std::cell::RefCell<Option<(Seval, Procs)>> =
            const { std::cell::RefCell::new(None) };
    }
    let seval = crate::simp::simproc::exports::get_seval_simprocs(m.inner_mut())?;
    let hit = LAST.with(|c| {
        c.borrow().as_ref().and_then(|(k, v)| {
            (lean_obj::Value::as_obj(k).addr() == lean_obj::Value::as_obj(&seval).addr())
                .then(|| v.clone())
        })
    });
    if let Some(v) = hit {
        return Ok(v);
    }
    let v = build_simprocs(m, seval.clone())?;
    LAST.with(|c| *c.borrow_mut() = Some((seval, v.clone())));
    Ok(v)
}

/// `Grind.getSimprocs`'s construction from the `seval` simprocs.
fn build_simprocs(
    m: &mut MetaM<'_>,
    s: lean_types::lean::meta::tactic::simp::types::Simprocs,
) -> Res<lean_obj::LArray<lean_types::lean::meta::tactic::simp::types::Simprocs>> {
    let nm = |parts: &[&str]| {
        parts.iter().fold(Name::anonymous(), |p, s| {
            Name::str(p, lean_obj::LString::new(s))
        })
    };
    let g = |n: &str| nm(&["Lean", "Meta", "Grind", n]);
    let core = m.inner_mut();
    let s = crate::simp::simproc::exports::simprocs_erase(s, nm(&["List", "reduceReplicate"]));
    let s = crate::simp::simproc::exports::simprocs_erase(s, nm(&["reduceCtorEq"]));
    let s = crate::simp::simproc::simprocs_add(core, s, g("reduceCtorEqCheap"), true)?;
    let s = crate::grind::match_discr_only::add_simp_match_discrs_only(core, s)?;
    let s = crate::grind::util::add_pre_match_cond_simproc(core, s)?;
    let s = crate::grind::arith::simproc::add_simproc(core, s)?;
    let s = crate::grind::forall_prop::add_forall_simproc(core, s)?;
    let s = crate::simp::simproc::simprocs_add(core, s, g("simpEq"), true)?;
    let s = crate::simp::simproc::simprocs_add(core, s, g("simpOr"), true)?;
    let s = crate::simp::simproc::simprocs_add(core, s, g("simpDIte"), true)?;
    let s = crate::simp::simproc::simprocs_add(core, s, g("pushNot"), false)?;
    let s = crate::simp::simproc::simprocs_add(core, s, g("unfoldReducibleSimproc"), false)?;
    Ok(lean_obj::LArray::from_vec(vec![s]))
}

/// `Grind.getSimpContext config` (tactic-meta track): the normalizer's `Simp.Context` — the
/// normalization theorems, simp's congruence theorems, and arithmetic on, `zeta`/`zetaDelta` from
/// `config`, `bitVecOfNat`, `catchRuntime`, `warnExponents` and `implicitDefEqProofs` off (the
/// other fields at their defaults).
#[lean_obj::lean_export("Lean.Meta.Grind.getSimpContext", boxed)]
pub fn get_simp_context(
    m: &mut MetaM<'_>,
    config: &lean_types::init::grind::config::Config,
) -> Res<lean_types::lean::meta::tactic::simp::types::Context> {
    use lean_types::init::grind::config::ConfigApi as _;
    use lean_types::init::meta_types::{EtaStructMode, SimpConfig, SimpConfigApi as _};
    let thms = get_norm_theorems(m)?;
    let congr =
        crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.inner_mut())?;
    let cfg = SimpConfig::mk(
        lean_obj::Nat::small(100000),
        lean_obj::Nat::small(2),
        false, // contextual
        true,  // memoize
        false, // singlePass
        config.zeta(),
        true, // beta
        true, // eta
        EtaStructMode::All,
        true,  // iota
        true,  // proj
        false, // decide
        true,  // arith
        false, // autoUnfold
        true,  // dsimp
        true,  // failIfUnchanged
        false, // ground
        false, // unfoldPartialApp
        config.zeta_delta(),
        true,  // index
        false, // implicitDefEqProofs
        true,  // zetaUnused
        false, // catchRuntime
        true,  // zetaHave
        true,  // letToHave
        true,  // congrConsts
        false, // bitVecOfNat
        false, // warnExponents
        false, // suggestions
        LOption::none(),
        false, // locals
        false, // instances
    );
    crate::simp::types::exports::mk_context(
        m,
        cfg,
        lean_obj::LArray::from_vec(vec![thms]),
        congr,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    )
}

/// `registerNormTheorems preDeclNames postDeclNames` (tactic-meta track): the `grind`
/// normalizer's pre and post theorems, registered once (`init_grind_norm`) in `normExt` and
/// `normSymExt`, with the `Sym.simp` normalizer's `Nat.not_le_eq`/`Int.not_le_eq` rewrite rules
/// (the legacy `pushNot` simproc uses them only as proofs) and the declarations
/// `getNormTheorems` unfolds.
#[lean_obj::lean_export("Lean.Meta.Grind.registerNormTheorems", boxed)]
pub fn register_norm_theorems(
    m: &mut MetaM<'_>,
    pre_decl_names: &lean_obj::LArray<Name>,
    post_decl_names: &lean_obj::LArray<Name>,
) -> Res<()> {
    use lean_obj::Value as _;
    use lean_types::lean::meta::tactic::grind::attr::{NormSymEntry, NormSymEntryApi as _};
    use lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheoremsApi as _;
    let norm_ext = crate::lean_globals::lean::meta::tactic::grind::attr::NORM_EXT.get();
    let thms =
        crate::simp::simp_theorems::exports::simp_extension_get_theorems(m.inner_mut(), norm_ext)?;
    if !crate::simp::simp_theorems::simp_lemma_names_is_empty(thms.lemma_names()) {
        return crate::meta::synth_instance::throw_error(
            m,
            crate::m!("`grind` normalization theorems have already been initialized"),
        );
    }
    let global = || lean_types::lean::attributes::AttributeKind::from_repr(0);
    for (names, post) in [(pre_decl_names, false), (post_decl_names, true)] {
        for decl_name in names.iter() {
            crate::grind::attr::add_norm_theorem(
                m,
                decl_name.clone(),
                post,
                false,
                global(),
                lean_obj::Nat::small(1000),
            )?;
        }
    }
    let norm_sym_ext = crate::lean_globals::lean::meta::tactic::grind::attr::NORM_SYM_EXT
        .get()
        .clone();
    for decl_name in [NAT_NOT_LE_EQ.get(), INT_NOT_LE_EQ.get()] {
        let thm = crate::sym::simp::theorems::mk_theorem_from_decl(m, decl_name)?;
        crate::grind::handles::scoped_env_extension_add(
            m,
            &norm_sym_ext,
            NormSymEntry::pre(thm).into_obj(),
            global(),
        )?;
    }
    for decl_name in [
        UNFOLD_GE.get(),
        UNFOLD_GT.get(),
        UNFOLD_NAT_CAST.get(),
        UNFOLD_BOOL_XOR.get(),
        UNFOLD_NE.get(),
    ] {
        crate::grind::attr::add_norm_sym_decl_to_unfold(m, decl_name.clone(), global())?;
    }
    Ok(())
}
