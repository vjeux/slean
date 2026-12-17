//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Propagate.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): grind's builtin propagators for the logical connectives, `Eq`,
//! `HEq`, `BEq.beq`, `EqMatch`, `ite`/`dite`, `decide` and the `Bool` connectives. Their
//! registrations stay Lean's initializers, which bind the ported functions.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`, calling compiled Lean through
//! lean-calls; entries from export!.

use crate::grind::handles::{Res, get_enode, meta, sym};
use crate::grind::meta_calls::{mk_eq, mk_eq_refl};
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::LArray;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

name! {
    AND = "And",
    OR = "Or",
    NOT = "Not",
    EQ = "Eq",
    HEQ = "HEq",
    BOOL = "Bool",
    LIST = "List",
    BEQ_BEQ = "BEq.beq",
    LAWFUL_BEQ = "LawfulBEq",
    EQ_MATCH = "Lean.Grind.EqMatch",
    DECIDE = "Decidable.decide",
    TRUE = "Bool.true",
    FALSE = "Bool.false",
    BOOL_AND = "Bool.and",
    BOOL_OR = "Bool.or",
    BOOL_NOT = "Bool.not",
    EQ_FALSE = "eq_false",
    ITE_EQ_LEFT_OF_EQ_TRUE = "ite_eq_left_of_eq_true",
    ITE_EQ_RIGHT_OF_EQ_FALSE = "ite_eq_right_of_eq_false",
    AND_EQ_OF_EQ_TRUE_LEFT = "Lean.Grind.and_eq_of_eq_true_left",
    AND_EQ_OF_EQ_TRUE_RIGHT = "Lean.Grind.and_eq_of_eq_true_right",
    AND_EQ_OF_EQ_FALSE_LEFT = "Lean.Grind.and_eq_of_eq_false_left",
    AND_EQ_OF_EQ_FALSE_RIGHT = "Lean.Grind.and_eq_of_eq_false_right",
    EQ_TRUE_OF_AND_EQ_TRUE_LEFT = "Lean.Grind.eq_true_of_and_eq_true_left",
    EQ_TRUE_OF_AND_EQ_TRUE_RIGHT = "Lean.Grind.eq_true_of_and_eq_true_right",
    OR_EQ_OF_EQ_FALSE_LEFT = "Lean.Grind.or_eq_of_eq_false_left",
    OR_EQ_OF_EQ_FALSE_RIGHT = "Lean.Grind.or_eq_of_eq_false_right",
    OR_EQ_OF_EQ_TRUE_LEFT = "Lean.Grind.or_eq_of_eq_true_left",
    OR_EQ_OF_EQ_TRUE_RIGHT = "Lean.Grind.or_eq_of_eq_true_right",
    EQ_FALSE_OF_OR_EQ_FALSE_LEFT = "Lean.Grind.eq_false_of_or_eq_false_left",
    EQ_FALSE_OF_OR_EQ_FALSE_RIGHT = "Lean.Grind.eq_false_of_or_eq_false_right",
    NOT_EQ_OF_EQ_FALSE = "Lean.Grind.not_eq_of_eq_false",
    NOT_EQ_OF_EQ_TRUE = "Lean.Grind.not_eq_of_eq_true",
    FALSE_OF_NOT_EQ_SELF = "Lean.Grind.false_of_not_eq_self",
    EQ_TRUE_OF_NOT_EQ_FALSE = "Lean.Grind.eq_true_of_not_eq_false",
    EQ_FALSE_OF_NOT_EQ_TRUE = "Lean.Grind.eq_false_of_not_eq_true",
    B_EQ_TRUE_OF_NOT_EQ_FALSE_P = "Lean.Grind.Bool.eq_true_of_not_eq_false'",
    B_EQ_FALSE_OF_NOT_EQ_TRUE_P = "Lean.Grind.Bool.eq_false_of_not_eq_true'",
    EQ_EQ_OF_EQ_TRUE_LEFT = "Lean.Grind.eq_eq_of_eq_true_left",
    EQ_EQ_OF_EQ_TRUE_RIGHT = "Lean.Grind.eq_eq_of_eq_true_right",
    B_NE_OF_EQ_TRUE_OF_EQ_FALSE = "Lean.Grind.Bool.ne_of_eq_true_of_eq_false",
    B_NE_OF_EQ_FALSE_OF_EQ_TRUE = "Lean.Grind.Bool.ne_of_eq_false_of_eq_true",
    BEQ_EQ_TRUE_OF_EQ = "Lean.Grind.beq_eq_true_of_eq",
    BEQ_EQ_FALSE_OF_DISEQ = "Lean.Grind.beq_eq_false_of_diseq",
    EQ_OF_BEQ_EQ_TRUE = "Lean.Grind.eq_of_beq_eq_true",
    NE_OF_BEQ_EQ_FALSE = "Lean.Grind.ne_of_beq_eq_false",
    DITE_COND_EQ_TRUE = "Lean.Grind.dite_cond_eq_true'",
    DITE_COND_EQ_FALSE = "Lean.Grind.dite_cond_eq_false'",
    OF_DECIDE_EQ_TRUE = "Lean.Grind.of_decide_eq_true",
    OF_DECIDE_EQ_FALSE = "Lean.Grind.of_decide_eq_false",
    DECIDE_EQ_TRUE = "Lean.Grind.decide_eq_true",
    DECIDE_EQ_FALSE = "Lean.Grind.decide_eq_false",
    B_AND_EQ_OF_EQ_TRUE_LEFT = "Lean.Grind.Bool.and_eq_of_eq_true_left",
    B_AND_EQ_OF_EQ_TRUE_RIGHT = "Lean.Grind.Bool.and_eq_of_eq_true_right",
    B_AND_EQ_OF_EQ_FALSE_LEFT = "Lean.Grind.Bool.and_eq_of_eq_false_left",
    B_AND_EQ_OF_EQ_FALSE_RIGHT = "Lean.Grind.Bool.and_eq_of_eq_false_right",
    B_EQ_TRUE_OF_AND_EQ_TRUE_LEFT = "Lean.Grind.Bool.eq_true_of_and_eq_true_left",
    B_EQ_TRUE_OF_AND_EQ_TRUE_RIGHT = "Lean.Grind.Bool.eq_true_of_and_eq_true_right",
    B_OR_EQ_OF_EQ_FALSE_LEFT = "Lean.Grind.Bool.or_eq_of_eq_false_left",
    B_OR_EQ_OF_EQ_FALSE_RIGHT = "Lean.Grind.Bool.or_eq_of_eq_false_right",
    B_OR_EQ_OF_EQ_TRUE_LEFT = "Lean.Grind.Bool.or_eq_of_eq_true_left",
    B_OR_EQ_OF_EQ_TRUE_RIGHT = "Lean.Grind.Bool.or_eq_of_eq_true_right",
    B_EQ_FALSE_OF_OR_EQ_FALSE_LEFT = "Lean.Grind.Bool.eq_false_of_or_eq_false_left",
    B_EQ_FALSE_OF_OR_EQ_FALSE_RIGHT = "Lean.Grind.Bool.eq_false_of_or_eq_false_right",
    B_NOT_EQ_OF_EQ_FALSE = "Lean.Grind.Bool.not_eq_of_eq_false",
    B_NOT_EQ_OF_EQ_TRUE = "Lean.Grind.Bool.not_eq_of_eq_true",
    B_FALSE_OF_NOT_EQ_SELF = "Lean.Grind.Bool.false_of_not_eq_self",
    B_EQ_TRUE_OF_NOT_EQ_FALSE = "Lean.Grind.Bool.eq_true_of_not_eq_false",
    B_EQ_FALSE_OF_NOT_EQ_TRUE = "Lean.Grind.Bool.eq_false_of_not_eq_true",
    H = "h",
}

fn c(n: &lean_types::init::prelude::Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn cu(n: &lean_types::init::prelude::Name, us: List<Level>) -> Expr {
    Expr::r#const(n.clone(), us)
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `let_expr F a₁ … aₙ := e` (annotations cleaned up first).
fn args_of<const N: usize>(e: &Expr, f: &lean_types::init::prelude::Name) -> Option<[Expr; N]> {
    let (head, args) = spine(e);
    app_of(&head, &args, f, N).map(|a| std::array::from_fn(|i| a[i].clone()))
}

/// The universe levels of the head constant of `let_expr f@F … := e`.
fn head_levels(e: &Expr) -> List<Level> {
    let (head, _) = spine(e);
    match head.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    }
}

fn app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

fn app_args(e: &Expr) -> Vec<Expr> {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    args
}

fn is_const_of(e: &Expr, n: &lean_types::init::prelude::Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

fn const_levels(e: &Expr) -> List<Level> {
    match e.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    }
}

/// `propagateAndUp` (`↑And`).
#[lean_obj::builtin_grind_propagator(
    "And",
    decl = "Lean.Meta.Grind.propagateAndUp",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:25",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateAndUp", boxed)]
pub fn propagate_and_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some([a, b]) = args_of(&e, AND.get()) else {
        return Ok(());
    };
    if crate::grind::goal_types::entry_is_eq_true(g, a.clone())? {
        let h = crate::grind::goal_types::mk_eq_true_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq(
            g,
            e,
            b.clone(),
            apps(c(AND_EQ_OF_EQ_TRUE_LEFT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_true(g, b.clone())? {
        let h = crate::grind::goal_types::mk_eq_true_proof(g, b.clone())?;
        crate::grind::goal_types::push_eq(
            g,
            e,
            a.clone(),
            apps(c(AND_EQ_OF_EQ_TRUE_RIGHT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_false(g, a.clone())? {
        let h = crate::grind::goal_types::mk_eq_false_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq_false(
            g,
            e,
            apps(c(AND_EQ_OF_EQ_FALSE_LEFT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_false(g, b.clone())? {
        let h = crate::grind::goal_types::mk_eq_false_proof(g, b.clone())?;
        crate::grind::goal_types::push_eq_false(
            g,
            e,
            apps(c(AND_EQ_OF_EQ_FALSE_RIGHT.get()), [a, b, h]),
        )?;
    }
    Ok(())
}

/// `propagateAndDown` (`↓And`).
#[lean_obj::builtin_grind_propagator(
    "And",
    decl = "Lean.Meta.Grind.propagateAndDown",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:44",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateAndDown", boxed)]
pub fn propagate_and_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        let Some([a, b]) = args_of(&e, AND.get()) else {
            return Ok(());
        };
        let h = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
        crate::grind::goal_types::push_eq_true(
            g,
            a.clone(),
            apps(
                c(EQ_TRUE_OF_AND_EQ_TRUE_LEFT.get()),
                [a.clone(), b.clone(), h.clone()],
            ),
        )?;
        crate::grind::goal_types::push_eq_true(
            g,
            b.clone(),
            apps(c(EQ_TRUE_OF_AND_EQ_TRUE_RIGHT.get()), [a, b, h]),
        )?;
    }
    Ok(())
}

/// `propagateOrUp` (`↑Or`).
#[lean_obj::builtin_grind_propagator(
    "Or",
    decl = "Lean.Meta.Grind.propagateOrUp",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:61",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateOrUp", boxed)]
pub fn propagate_or_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some([a, b]) = args_of(&e, OR.get()) else {
        return Ok(());
    };
    if crate::grind::goal_types::entry_is_eq_false(g, a.clone())? {
        let h = crate::grind::goal_types::mk_eq_false_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq(
            g,
            e,
            b.clone(),
            apps(c(OR_EQ_OF_EQ_FALSE_LEFT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_false(g, b.clone())? {
        let h = crate::grind::goal_types::mk_eq_false_proof(g, b.clone())?;
        crate::grind::goal_types::push_eq(
            g,
            e,
            a.clone(),
            apps(c(OR_EQ_OF_EQ_FALSE_RIGHT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_true(g, a.clone())? {
        let h = crate::grind::goal_types::mk_eq_true_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq_true(
            g,
            e,
            apps(c(OR_EQ_OF_EQ_TRUE_LEFT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_true(g, b.clone())? {
        let h = crate::grind::goal_types::mk_eq_true_proof(g, b.clone())?;
        crate::grind::goal_types::push_eq_true(
            g,
            e,
            apps(c(OR_EQ_OF_EQ_TRUE_RIGHT.get()), [a, b, h]),
        )?;
    }
    Ok(())
}

/// `propagateOrDown` (`↓Or`).
#[lean_obj::builtin_grind_propagator(
    "Or",
    decl = "Lean.Meta.Grind.propagateOrDown",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:80",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateOrDown", boxed)]
pub fn propagate_or_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
        let Some([a, b]) = args_of(&e, OR.get()) else {
            return Ok(());
        };
        let h = crate::grind::goal_types::mk_eq_false_proof(g, e.clone())?;
        crate::grind::goal_types::push_eq_false(
            g,
            a.clone(),
            apps(
                c(EQ_FALSE_OF_OR_EQ_FALSE_LEFT.get()),
                [a.clone(), b.clone(), h.clone()],
            ),
        )?;
        crate::grind::goal_types::push_eq_false(
            g,
            b.clone(),
            apps(c(EQ_FALSE_OF_OR_EQ_FALSE_RIGHT.get()), [a, b, h]),
        )?;
    }
    Ok(())
}

/// `propagateNotUp` (`↑Not`).
#[lean_obj::builtin_grind_propagator(
    "Not",
    decl = "Lean.Meta.Grind.propagateNotUp",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:94",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateNotUp", boxed)]
pub fn propagate_not_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some([a]) = args_of(&e, NOT.get()) else {
        return Ok(());
    };
    if crate::grind::goal_types::entry_is_eq_false(g, a.clone())? {
        let h = crate::grind::goal_types::mk_eq_false_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq_true(g, e, apps(c(NOT_EQ_OF_EQ_FALSE.get()), [a, h]))?;
    } else if crate::grind::goal_types::entry_is_eq_true(g, a.clone())? {
        let h = crate::grind::goal_types::mk_eq_true_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq_false(g, e, apps(c(NOT_EQ_OF_EQ_TRUE.get()), [a, h]))?;
    } else if crate::grind::goal_types::is_eqv(g, &e, &a)? {
        let h = crate::grind::proof::mk_eq_proof(g, e.clone(), a.clone())?;
        crate::grind::types_misc::close_goal(g, apps(c(FALSE_OF_NOT_EQ_SELF.get()), [a, h]))?;
    }
    Ok(())
}

/// `propagateNotDown` (`↓Not`).
#[lean_obj::builtin_grind_propagator(
    "Not",
    decl = "Lean.Meta.Grind.propagateNotDown",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:112",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateNotDown", boxed)]
pub fn propagate_not_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some([a]) = args_of(&e, NOT.get()) else {
        return Ok(());
    };
    if crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
        let h = crate::grind::goal_types::mk_eq_false_proof(g, e.clone())?;
        crate::grind::goal_types::push_eq_true(
            g,
            a.clone(),
            apps(c(EQ_TRUE_OF_NOT_EQ_FALSE.get()), [a, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        let h = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
        crate::grind::goal_types::push_eq_false(
            g,
            a.clone(),
            apps(c(EQ_FALSE_OF_NOT_EQ_TRUE.get()), [a, h]),
        )?;
    } else if crate::grind::goal_types::is_eqv(g, &e, &a)? {
        let h = crate::grind::proof::mk_eq_proof(g, e.clone(), a.clone())?;
        crate::grind::types_misc::close_goal(g, apps(c(FALSE_OF_NOT_EQ_SELF.get()), [a, h]))?;
    }
    Ok(())
}

/// `propagateBoolDiseq eq a b`: `a ≠ b` for booleans, one side known.
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBoolDiseq", boxed)]
pub fn propagate_bool_diseq(g: &mut GoalM<'_>, eq: Expr, a: Expr, b: Expr) -> Res<()> {
    let tt = crate::sym::sym_m::get_bool_true_expr(sym(g))?;
    let ff = crate::sym::sym_m::get_bool_false_expr(sym(g))?;
    if crate::grind::goal_types::is_eqv(g, &b, &ff)? {
        let h = crate::grind::diseq::mk_diseq_proof_using(g, a.clone(), ff, eq)?;
        crate::grind::goal_types::push_eq_bool_true(
            g,
            a.clone(),
            apps(c(B_EQ_TRUE_OF_NOT_EQ_FALSE_P.get()), [a, h]),
        )?;
    } else if crate::grind::goal_types::is_eqv(g, &b, &tt)? {
        let h = crate::grind::diseq::mk_diseq_proof_using(g, a.clone(), tt, eq)?;
        crate::grind::goal_types::push_eq_bool_false(
            g,
            a.clone(),
            apps(c(B_EQ_FALSE_OF_NOT_EQ_TRUE_P.get()), [a, h]),
        )?;
    } else if crate::grind::goal_types::is_eqv(g, &a, &ff)? {
        let h = crate::grind::diseq::mk_diseq_proof_using(g, b.clone(), ff, eq)?;
        crate::grind::goal_types::push_eq_bool_true(
            g,
            b.clone(),
            apps(c(B_EQ_TRUE_OF_NOT_EQ_FALSE_P.get()), [b, h]),
        )?;
    } else if crate::grind::goal_types::is_eqv(g, &a, &tt)? {
        let h = crate::grind::diseq::mk_diseq_proof_using(g, b.clone(), tt, eq)?;
        crate::grind::goal_types::push_eq_bool_false(
            g,
            b.clone(),
            apps(c(B_EQ_FALSE_OF_NOT_EQ_TRUE_P.get()), [b, h]),
        )?;
    }
    Ok(())
}

/// `mkNe aCtor bCtor` of `propagateEqUp`: `a ≠ b` from distinct constructors in their classes.
fn mk_ne(g: &mut GoalM<'_>, a: &Expr, b: &Expr, a_ctor: &Expr, b_ctor: &Expr) -> Res<Expr> {
    let ty = mk_eq(meta(g), a.clone(), b.clone())?;
    let (a, b, a_ctor, b_ctor) = (a.clone(), b.clone(), a_ctor.clone(), b_ctor.clone());
    crate::grind::handles::with_local_decl_goal(
        g,
        H.get().clone(),
        BinderInfo::Default,
        ty,
        |g, hab| {
            let same_a =
                crate::grind::goal_types::has_same_type(meta(g), a.clone(), a_ctor.clone())?;
            let same_b =
                crate::grind::goal_types::has_same_type(meta(g), b.clone(), b_ctor.clone())?;
            let hf = if same_a && same_b {
                let h1 = crate::grind::proof::mk_eq_proof(g, a_ctor.clone(), a.clone())?;
                let hf = crate::meta::app_builder::exports::mk_eq_trans(meta(g), h1, hab.clone())?;
                let h2 = crate::grind::proof::mk_eq_proof(g, b.clone(), b_ctor.clone())?;
                crate::meta::app_builder::exports::mk_eq_trans(meta(g), hf, h2)?
            } else {
                let h1 = crate::grind::proof::mk_heq_proof(g, a_ctor.clone(), a.clone())?;
                let h2 = crate::meta::app_builder::exports::mk_heq_of_eq(meta(g), hab.clone())?;
                let hf = crate::meta::app_builder::exports::mk_heq_trans(meta(g), h1, h2)?;
                let h3 = crate::grind::proof::mk_heq_proof(g, b.clone(), b_ctor.clone())?;
                let hf = crate::meta::app_builder::exports::mk_heq_trans(meta(g), hf, h3)?;
                crate::meta::app_builder::exports::mk_eq_of_heq(meta(g), hf, true)?
            };
            let false_expr = crate::sym::sym_m::get_false_expr(sym(g))?;
            let hf = crate::meta::app_builder::exports::mk_no_confusion(meta(g), false_expr, hf)?;
            crate::meta::binding::exports::mk_lambda_fvars(
                meta(g),
                &LArray::from_vec(vec![hab]),
                hf,
                false,
                true,
                false,
                true,
                BinderInfo::Implicit,
            )
        },
    )
}

/// `propagateEqUp` (`↑Eq`).
#[lean_obj::builtin_grind_propagator(
    "Eq",
    decl = "Lean.Meta.Grind.propagateEqUp",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:134",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateEqUp", boxed)]
pub fn propagate_eq_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some([alpha, a, b]) = args_of(&e, EQ.get()) else {
        return Ok(());
    };
    let a_root = crate::grind::goal_types::entry_get_root_enode(g, a.clone())?;
    let b_root = crate::grind::goal_types::entry_get_root_enode(g, b.clone())?;
    let a2 = a_root.self_().clone();
    let b2 = b_root.self_().clone();
    let true_expr = crate::sym::sym_m::get_true_expr(sym(g))?;
    if a2.ptr_eq(&true_expr) {
        if !crate::grind::goal_types::entry_get_root(g, e.clone())?.ptr_eq(&b2) {
            let h = crate::grind::proof::mk_eq_proof(g, a.clone(), true_expr.clone())?;
            crate::grind::goal_types::push_eq(
                g,
                e.clone(),
                b.clone(),
                apps(c(EQ_EQ_OF_EQ_TRUE_LEFT.get()), [a.clone(), b.clone(), h]),
            )?;
        }
    } else if b2.ptr_eq(&true_expr) {
        if !crate::grind::goal_types::entry_get_root(g, e.clone())?.ptr_eq(&a2) {
            let h = crate::grind::proof::mk_eq_proof(g, b.clone(), true_expr.clone())?;
            crate::grind::goal_types::push_eq(
                g,
                e.clone(),
                a.clone(),
                apps(c(EQ_EQ_OF_EQ_TRUE_RIGHT.get()), [a.clone(), b.clone(), h]),
            )?;
        }
    } else if a2.ptr_eq(&b2)
        && !crate::grind::goal_types::entry_get_root(g, e.clone())?.ptr_eq(&true_expr)
    {
        let h = crate::grind::proof::mk_eq_proof(g, a.clone(), b.clone())?;
        crate::grind::goal_types::push_eq(
            g,
            e.clone(),
            true_expr.clone(),
            crate::meta::app_builder::exports::mk_eq_true_core_e(e.clone(), h),
        )?;
    }
    if is_const_of(&alpha, BOOL.get()) {
        if crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
            propagate_bool_diseq(g, e, a, b)?;
        } else {
            let tt = crate::sym::sym_m::get_bool_true_expr(sym(g))?;
            let ff = crate::sym::sym_m::get_bool_false_expr(sym(g))?;
            if a2.ptr_eq(&tt) && b2.ptr_eq(&ff) {
                let ha = crate::grind::goal_types::mk_eq_bool_true_proof(g, a.clone())?;
                let hb = crate::grind::goal_types::mk_eq_bool_false_proof(g, b.clone())?;
                crate::grind::goal_types::push_eq_false(
                    g,
                    e,
                    apps(c(B_NE_OF_EQ_TRUE_OF_EQ_FALSE.get()), [a, b, ha, hb]),
                )?;
            } else if a2.ptr_eq(&ff) && b2.ptr_eq(&tt) {
                let ha = crate::grind::goal_types::mk_eq_bool_false_proof(g, a.clone())?;
                let hb = crate::grind::goal_types::mk_eq_bool_true_proof(g, b.clone())?;
                crate::grind::goal_types::push_eq_false(
                    g,
                    e,
                    apps(c(B_NE_OF_EQ_FALSE_OF_EQ_TRUE.get()), [a, b, ha, hb]),
                )?;
            }
        }
    } else if !crate::grind::goal_types::entry_is_eq_false(g, e.clone())?
        && a_root.ctor()
        && b_root.ctor()
        && !lean_glue::instances::lean_expr_eqv(app_fn(&a2).obj(), app_fn(&b2).obj())
    {
        if crate::grind::goal_types::has_same_type(meta(g), a2.clone(), b2.clone())? {
            let hne = mk_ne(g, &a, &b, &a2, &b2)?;
            crate::grind::goal_types::push_eq_false(
                g,
                e.clone(),
                apps(c(EQ_FALSE.get()), [e, hne]),
            )?;
        } else {
            // `findEqc a fun aNode' => … findEqc b fun bNode' => …`.
            let mut curr_a = a.clone();
            'outer: loop {
                let na = get_enode(g, curr_a.clone())?;
                if na.ctor() {
                    let mut curr_b = b.clone();
                    loop {
                        let nb = get_enode(g, curr_b.clone())?;
                        if nb.ctor()
                            && !lean_glue::instances::lean_expr_eqv(
                                app_fn(na.self_()).obj(),
                                app_fn(nb.self_()).obj(),
                            )
                            && crate::grind::goal_types::has_same_type(
                                meta(g),
                                na.self_().clone(),
                                nb.self_().clone(),
                            )?
                        {
                            let hne = mk_ne(g, &a, &b, na.self_(), nb.self_())?;
                            crate::grind::goal_types::push_eq_false(
                                g,
                                e.clone(),
                                apps(c(EQ_FALSE.get()), [e.clone(), hne]),
                            )?;
                            break 'outer;
                        }
                        if nb.next().ptr_eq(&b) {
                            break;
                        }
                        curr_b = nb.next().clone();
                    }
                }
                if na.next().ptr_eq(&a) {
                    break;
                }
                curr_a = na.next().clone();
            }
        }
    }
    Ok(())
}

/// `propagateEqDown` (`↓Eq`).
#[lean_obj::builtin_grind_propagator(
    "Eq",
    decl = "Lean.Meta.Grind.propagateEqDown",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:209",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateEqDown", boxed)]
pub fn propagate_eq_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        let Some([_, a, b]) = args_of(&e, EQ.get()) else {
            return Ok(());
        };
        if !crate::grind::goal_types::is_eqv(g, &a, &b)? {
            let h = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
            crate::grind::goal_types::push_eq(
                g,
                a,
                b,
                crate::meta::app_builder::exports::mk_of_eq_true_core_e(e, h),
            )?;
        }
    } else if crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
        let Some([alpha, lhs, rhs]) = args_of(&e, EQ.get()) else {
            return Ok(());
        };
        if is_const_of(&alpha, BOOL.get()) {
            propagate_bool_diseq(g, e.clone(), lhs.clone(), rhs.clone())?;
        }
        crate::grind::types_solvers::entry_solvers_propagate_diseqs(g, lhs.clone(), rhs.clone())?;
        let thms = crate::grind::types_misc::get_ext_theorems(g, alpha.clone())?;
        if !thms.is_empty() {
            if is_const_of(app_fn(&alpha), LIST.get())
                && (crate::grind::goal_types::entry_get_root_enode(g, lhs.clone())?.ctor()
                    || crate::grind::goal_types::entry_get_root_enode(g, rhs.clone())?.ctor())
            {
                return Ok(());
            }
            let thms = crate::grind::types_misc::get_ext_theorems(g, alpha)?;
            for thm in thms.iter() {
                crate::grind::ext::instantiate_ext_theorem(g, thm, e.clone())?;
            }
        }
    }
    Ok(())
}

/// `getLawfulBEqInst? u α binst` (private).
fn get_lawful_beq_inst_q(
    g: &mut GoalM<'_>,
    u: &List<Level>,
    alpha: &Expr,
    binst: &Expr,
) -> Res<Option<Expr>> {
    let ty = apps(
        cu(LAWFUL_BEQ.get(), u.clone()),
        [alpha.clone(), binst.clone()],
    );
    Ok(
        crate::meta::synth_instance::exports::synth_instance_q(meta(g), ty, LOption::none())?
            .get()
            .cloned(),
    )
}

/// `propagateBEqUp` (`↑BEq.beq`).
#[lean_obj::builtin_grind_propagator(
    "BEq.beq",
    decl = "Lean.Meta.Grind.propagateBEqUp",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:247",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBEqUp", boxed)]
pub fn propagate_beq_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some([alpha, binst, a, b]) = args_of(&e, BEQ_BEQ.get()) else {
        return Ok(());
    };
    let u = head_levels(&e);
    if crate::grind::goal_types::is_eqv(g, &a, &b)? {
        let Some(linst) = get_lawful_beq_inst_q(g, &u, &alpha, &binst)? else {
            return Ok(());
        };
        let h = crate::grind::proof::mk_eq_proof(g, a.clone(), b.clone())?;
        crate::grind::goal_types::push_eq_bool_true(
            g,
            e,
            apps(
                cu(BEQ_EQ_TRUE_OF_EQ.get(), u),
                [alpha, binst, linst, a, b, h],
            ),
        )?;
    } else if let Some(h) = crate::grind::diseq::mk_diseq_proof_q(g, a.clone(), b.clone())?
        .get()
        .cloned()
    {
        let Some(linst) = get_lawful_beq_inst_q(g, &u, &alpha, &binst)? else {
            return Ok(());
        };
        crate::grind::goal_types::push_eq_bool_false(
            g,
            e,
            apps(
                cu(BEQ_EQ_FALSE_OF_DISEQ.get(), u),
                [alpha, binst, linst, a, b, h],
            ),
        )?;
    }
    Ok(())
}

/// `propagateBEqDown` (`↓BEq.beq`).
#[lean_obj::builtin_grind_propagator(
    "BEq.beq",
    decl = "Lean.Meta.Grind.propagateBEqDown",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:263",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBEqDown", boxed)]
pub fn propagate_beq_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some([alpha, binst, a, b]) = args_of(&e, BEQ_BEQ.get()) else {
        return Ok(());
    };
    let u = head_levels(&e);
    if crate::grind::goal_types::entry_is_eq_bool_true(g, e.clone())? {
        let Some(linst) = get_lawful_beq_inst_q(g, &u, &alpha, &binst)? else {
            return Ok(());
        };
        let tt = crate::sym::sym_m::get_bool_true_expr(sym(g))?;
        let h = crate::grind::proof::mk_eq_proof(g, e.clone(), tt)?;
        crate::grind::goal_types::push_eq(
            g,
            a.clone(),
            b.clone(),
            apps(
                cu(EQ_OF_BEQ_EQ_TRUE.get(), u),
                [alpha, binst, linst, a, b, h],
            ),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_bool_false(g, e.clone())? {
        let Some(linst) = get_lawful_beq_inst_q(g, &u, &alpha, &binst)? else {
            return Ok(());
        };
        // `u.head!.succ`
        let Some(u0) = u.iter().next().cloned() else {
            return crate::grind::handles::panic_m(
                "PANIC at List.head! Init.Data.List.BasicAux:30:12: head of empty list",
            );
        };
        let eq = apps(
            cu(EQ.get(), List::from_vec(vec![Level::succ(u0)])),
            [alpha.clone(), a.clone(), b.clone()],
        );
        let eq = crate::sym::sym_m::share_common(sym(g), eq)?;
        let gen_a = crate::grind::goal_types::get_generation(g, &a)?;
        crate::grind::internalize::internalize_impl(g, eq.clone(), gen_a, LOption::none())?;
        let ff = crate::sym::sym_m::get_bool_false_expr(sym(g))?;
        let h = crate::grind::proof::mk_eq_proof(g, e.clone(), ff)?;
        crate::grind::goal_types::push_eq_false(
            g,
            eq,
            apps(
                cu(NE_OF_BEQ_EQ_FALSE.get(), u),
                [alpha, binst, linst, a, b, h],
            ),
        )?;
    }
    Ok(())
}

/// `propagateEqMatchDown` (`↓Grind.EqMatch`).
#[lean_obj::builtin_grind_propagator(
    "Lean.Grind.EqMatch",
    decl = "Lean.Meta.Grind.propagateEqMatchDown",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:277",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateEqMatchDown", boxed)]
pub fn propagate_eq_match_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        let Some([_, a, b, origin]) = args_of(&e, EQ_MATCH.get()) else {
            return Ok(());
        };
        crate::grind::split_info::mark_case_split_as_resolved(g, origin)?;
        let h = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
        crate::grind::goal_types::push_eq(
            g,
            a,
            b,
            crate::meta::app_builder::exports::mk_of_eq_true_core_e(e, h),
        )?;
    }
    Ok(())
}

/// `propagateHEqDown` (`↓HEq`).
#[lean_obj::builtin_grind_propagator(
    "HEq",
    decl = "Lean.Meta.Grind.propagateHEqDown",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:284",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateHEqDown", boxed)]
pub fn propagate_heq_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        let Some([_, a, _, b]) = args_of(&e, HEQ.get()) else {
            return Ok(());
        };
        let h = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
        crate::grind::goal_types::push_heq(
            g,
            a,
            b,
            crate::meta::app_builder::exports::mk_of_eq_true_core_e(e, h),
        )?;
    }
    Ok(())
}

/// `propagateHEqUp` (`↑HEq`).
#[lean_obj::builtin_grind_propagator(
    "HEq",
    decl = "Lean.Meta.Grind.propagateHEqUp",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:290",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateHEqUp", boxed)]
pub fn propagate_heq_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some([_, a, _, b]) = args_of(&e, HEQ.get()) else {
        return Ok(());
    };
    if crate::grind::goal_types::is_eqv(g, &a, &b)? {
        let h = crate::grind::proof::mk_heq_proof(g, a, b)?;
        crate::grind::goal_types::push_eq_true(
            g,
            e.clone(),
            crate::meta::app_builder::exports::mk_eq_true_core_e(e, h),
        )?;
    }
    Ok(())
}

/// `applyCongrFun e rhs h prefixSize args ite` (private): `e = rhs`, `rhs` extended by `e`'s
/// trailing arguments when it is over-applied.
fn apply_congr_fun(
    g: &mut GoalM<'_>,
    e: &Expr,
    rhs: Expr,
    h: Expr,
    prefix_size: usize,
    args: &[Expr],
    ite: bool,
) -> Res<()> {
    let (mut rhs, mut h) = (rhs, h);
    if prefix_size != args.len() {
        for arg in &args[prefix_size..] {
            rhs = Expr::app(rhs, arg.clone());
            h = crate::meta::app_builder::exports::mk_congr_fun(meta(g), h, arg.clone())?;
        }
        rhs = crate::grind::simp::preprocess_light(g, rhs)?;
    }
    let generation = crate::grind::goal_types::get_generation(g, e)?;
    crate::grind::internalize::internalize_impl(
        g,
        rhs.clone(),
        generation,
        LOption::some(e.clone()),
    )?;
    if ite {
        crate::grind::goal_types::entry_register_parent(g, e.clone(), rhs.clone())?;
    }
    crate::grind::goal_types::push_eq(g, e.clone(), rhs, h)?;
    Ok(())
}

/// `mkAppRange f i j args`.
fn app_range(f: Expr, i: usize, j: usize, args: &[Expr]) -> Expr {
    apps(f, args[i..j].iter().cloned())
}

fn arg_bang(args: &[Expr], i: usize) -> Res<Expr> {
    match args.get(i) {
        Some(a) => Ok(a.clone()),
        None => crate::grind::handles::panic_m(
            "PANIC at Array.get!Internal Init.GetElem:242:14: index out of bounds",
        ),
    }
}

/// `propagateIte` (`↑ite`).
#[lean_obj::builtin_grind_propagator(
    "ite",
    decl = "Lean.Meta.Grind.propagateIte",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:341",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateIte", boxed)]
pub fn propagate_ite(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let args = app_args(&e);
    if args.len() < 5 {
        return Ok(());
    }
    let cond = args[1].clone();
    let f = app_fn(&e).clone();
    if crate::grind::goal_types::entry_is_eq_true(g, cond.clone())? {
        let rhs = arg_bang(&args, 3)?;
        let hc = crate::grind::goal_types::mk_eq_true_proof(g, cond)?;
        let h = Expr::app(
            app_range(
                cu(ITE_EQ_LEFT_OF_EQ_TRUE.get(), const_levels(&f)),
                0,
                5,
                &args,
            ),
            hc,
        );
        apply_congr_fun(g, &e, rhs, h, 5, &args, true)?;
    } else if crate::grind::goal_types::entry_is_eq_false(g, cond.clone())? {
        let rhs = arg_bang(&args, 4)?;
        let hc = crate::grind::goal_types::mk_eq_false_proof(g, cond)?;
        let h = Expr::app(
            app_range(
                cu(ITE_EQ_RIGHT_OF_EQ_FALSE.get(), const_levels(&f)),
                0,
                5,
                &args,
            ),
            hc,
        );
        apply_congr_fun(g, &e, rhs, h, 5, &args, true)?;
    }
    Ok(())
}

/// `r.getProof` of a `Simp.Result`.
fn simp_result_parts(
    g: &mut GoalM<'_>,
    r: &lean_types::lean::meta::tactic::simp::types::Result,
) -> Res<(Expr, Expr)> {
    let ex = r.expr().clone();
    let pf = match r.proof_q().get().cloned() {
        Some(p) => p,
        None => mk_eq_refl(meta(g), ex.clone())?,
    };
    Ok((ex, pf))
}

/// `propagateDIte` (`↑dite`).
#[lean_obj::builtin_grind_propagator(
    "dite",
    decl = "Lean.Meta.Grind.propagateDIte",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:359",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateDIte", boxed)]
pub fn propagate_dite(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let args = app_args(&e);
    if args.len() < 5 {
        return Ok(());
    }
    let cond = args[1].clone();
    let f = app_fn(&e).clone();
    if crate::grind::goal_types::entry_is_eq_true(g, cond.clone())? {
        let h1 = crate::grind::goal_types::mk_eq_true_proof(g, cond.clone())?;
        let ah1 = Expr::app(
            arg_bang(&args, 3)?,
            crate::meta::app_builder::exports::mk_of_eq_true_core_e(cond, h1.clone()),
        );
        let p = crate::grind::simp::preprocess_impl(g, ah1)?;
        let (r, h2) = simp_result_parts(g, &p)?;
        let h = apps(
            app_range(cu(DITE_COND_EQ_TRUE.get(), const_levels(&f)), 0, 5, &args),
            [r.clone(), h1, h2],
        );
        apply_congr_fun(g, &e, r, h, 5, &args, false)?;
    } else if crate::grind::goal_types::entry_is_eq_false(g, cond.clone())? {
        let h1 = crate::grind::goal_types::mk_eq_false_proof(g, cond.clone())?;
        let bh1 = Expr::app(
            arg_bang(&args, 4)?,
            crate::meta::app_builder::exports::mk_of_eq_false_core_e(cond, h1.clone()),
        );
        let p = crate::grind::simp::preprocess_impl(g, bh1)?;
        let (r, h2) = simp_result_parts(g, &p)?;
        let h = apps(
            app_range(cu(DITE_COND_EQ_FALSE.get(), const_levels(&f)), 0, 5, &args),
            [r.clone(), h1, h2],
        );
        apply_congr_fun(g, &e, r, h, 5, &args, false)?;
    }
    Ok(())
}

/// `propagateDecideDown` (`↓decide`).
#[lean_obj::builtin_grind_propagator(
    "Decidable.decide",
    decl = "Lean.Meta.Grind.propagateDecideDown",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:384",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateDecideDown", boxed)]
pub fn propagate_decide_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let root = crate::grind::goal_types::entry_get_root_enode(g, e.clone())?;
    if !root.ctor() {
        return Ok(());
    }
    let Some([p, h]) = args_of(&e, DECIDE.get()) else {
        return Ok(());
    };
    let r = root.self_().clone();
    if is_const_of(&r, TRUE.get()) {
        let pr = crate::grind::proof::mk_eq_proof(g, e.clone(), r)?;
        crate::grind::goal_types::push_eq_true(
            g,
            p.clone(),
            apps(c(OF_DECIDE_EQ_TRUE.get()), [p, h, pr]),
        )?;
    } else if is_const_of(&r, FALSE.get()) {
        let pr = crate::grind::proof::mk_eq_proof(g, e.clone(), r)?;
        crate::grind::goal_types::push_eq_false(
            g,
            p.clone(),
            apps(c(OF_DECIDE_EQ_FALSE.get()), [p, h, pr]),
        )?;
    }
    Ok(())
}

/// `propagateDecideUp` (`↑decide`).
#[lean_obj::builtin_grind_propagator(
    "Decidable.decide",
    decl = "Lean.Meta.Grind.propagateDecideUp",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:393",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateDecideUp", boxed)]
pub fn propagate_decide_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some([p, h]) = args_of(&e, DECIDE.get()) else {
        return Ok(());
    };
    if crate::grind::goal_types::entry_is_eq_true(g, p.clone())? {
        let tt = crate::sym::sym_m::get_bool_true_expr(sym(g))?;
        let hp = crate::grind::goal_types::mk_eq_true_proof(g, p.clone())?;
        crate::grind::goal_types::push_eq(g, e, tt, apps(c(DECIDE_EQ_TRUE.get()), [p, h, hp]))?;
    } else if crate::grind::goal_types::entry_is_eq_false(g, p.clone())? {
        let ff = crate::sym::sym_m::get_bool_false_expr(sym(g))?;
        let hp = crate::grind::goal_types::mk_eq_false_proof(g, p.clone())?;
        crate::grind::goal_types::push_eq(g, e, ff, apps(c(DECIDE_EQ_FALSE.get()), [p, h, hp]))?;
    }
    Ok(())
}

/// `propagateBoolAndUp` (`↑Bool.and`).
#[lean_obj::builtin_grind_propagator(
    "Bool.and",
    decl = "Lean.Meta.Grind.propagateBoolAndUp",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:401",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBoolAndUp", boxed)]
pub fn propagate_bool_and_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some([a, b]) = args_of(&e, BOOL_AND.get()) else {
        return Ok(());
    };
    if crate::grind::goal_types::entry_is_eq_bool_true(g, a.clone())? {
        let h = crate::grind::goal_types::mk_eq_bool_true_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq(
            g,
            e,
            b.clone(),
            apps(c(B_AND_EQ_OF_EQ_TRUE_LEFT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_bool_true(g, b.clone())? {
        let h = crate::grind::goal_types::mk_eq_bool_true_proof(g, b.clone())?;
        crate::grind::goal_types::push_eq(
            g,
            e,
            a.clone(),
            apps(c(B_AND_EQ_OF_EQ_TRUE_RIGHT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_bool_false(g, a.clone())? {
        let h = crate::grind::goal_types::mk_eq_bool_false_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq_bool_false(
            g,
            e,
            apps(c(B_AND_EQ_OF_EQ_FALSE_LEFT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_bool_false(g, b.clone())? {
        let h = crate::grind::goal_types::mk_eq_bool_false_proof(g, b.clone())?;
        crate::grind::goal_types::push_eq_bool_false(
            g,
            e,
            apps(c(B_AND_EQ_OF_EQ_FALSE_RIGHT.get()), [a, b, h]),
        )?;
    }
    Ok(())
}

/// `propagateBoolAndDown` (`↓Bool.and`).
#[lean_obj::builtin_grind_propagator(
    "Bool.and",
    decl = "Lean.Meta.Grind.propagateBoolAndDown",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:413",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBoolAndDown", boxed)]
pub fn propagate_bool_and_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if crate::grind::goal_types::entry_is_eq_bool_true(g, e.clone())? {
        let Some([a, b]) = args_of(&e, BOOL_AND.get()) else {
            return Ok(());
        };
        let h = crate::grind::goal_types::mk_eq_bool_true_proof(g, e.clone())?;
        crate::grind::goal_types::push_eq_bool_true(
            g,
            a.clone(),
            apps(
                c(B_EQ_TRUE_OF_AND_EQ_TRUE_LEFT.get()),
                [a.clone(), b.clone(), h.clone()],
            ),
        )?;
        crate::grind::goal_types::push_eq_bool_true(
            g,
            b.clone(),
            apps(c(B_EQ_TRUE_OF_AND_EQ_TRUE_RIGHT.get()), [a, b, h]),
        )?;
    }
    Ok(())
}

/// `propagateBoolOrUp` (`↑Bool.or`).
#[lean_obj::builtin_grind_propagator(
    "Bool.or",
    decl = "Lean.Meta.Grind.propagateBoolOrUp",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:421",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBoolOrUp", boxed)]
pub fn propagate_bool_or_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some([a, b]) = args_of(&e, BOOL_OR.get()) else {
        return Ok(());
    };
    if crate::grind::goal_types::entry_is_eq_bool_false(g, a.clone())? {
        let h = crate::grind::goal_types::mk_eq_bool_false_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq(
            g,
            e,
            b.clone(),
            apps(c(B_OR_EQ_OF_EQ_FALSE_LEFT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_bool_false(g, b.clone())? {
        let h = crate::grind::goal_types::mk_eq_bool_false_proof(g, b.clone())?;
        crate::grind::goal_types::push_eq(
            g,
            e,
            a.clone(),
            apps(c(B_OR_EQ_OF_EQ_FALSE_RIGHT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_bool_true(g, a.clone())? {
        let h = crate::grind::goal_types::mk_eq_bool_true_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq_bool_true(
            g,
            e,
            apps(c(B_OR_EQ_OF_EQ_TRUE_LEFT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_bool_true(g, b.clone())? {
        let h = crate::grind::goal_types::mk_eq_bool_true_proof(g, b.clone())?;
        crate::grind::goal_types::push_eq_bool_true(
            g,
            e,
            apps(c(B_OR_EQ_OF_EQ_TRUE_RIGHT.get()), [a, b, h]),
        )?;
    }
    Ok(())
}

/// `propagateBoolOrDown` (`↓Bool.or`).
#[lean_obj::builtin_grind_propagator(
    "Bool.or",
    decl = "Lean.Meta.Grind.propagateBoolOrDown",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:433",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBoolOrDown", boxed)]
pub fn propagate_bool_or_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if crate::grind::goal_types::entry_is_eq_bool_false(g, e.clone())? {
        let Some([a, b]) = args_of(&e, BOOL_OR.get()) else {
            return Ok(());
        };
        let h = crate::grind::goal_types::mk_eq_bool_false_proof(g, e.clone())?;
        crate::grind::goal_types::push_eq_bool_false(
            g,
            a.clone(),
            apps(
                c(B_EQ_FALSE_OF_OR_EQ_FALSE_LEFT.get()),
                [a.clone(), b.clone(), h.clone()],
            ),
        )?;
        crate::grind::goal_types::push_eq_bool_false(
            g,
            b.clone(),
            apps(c(B_EQ_FALSE_OF_OR_EQ_FALSE_RIGHT.get()), [a, b, h]),
        )?;
    }
    Ok(())
}

/// `propagateBoolNotUp` (`↑Bool.not`).
#[lean_obj::builtin_grind_propagator(
    "Bool.not",
    decl = "Lean.Meta.Grind.propagateBoolNotUp",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:441",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBoolNotUp", boxed)]
pub fn propagate_bool_not_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some([a]) = args_of(&e, BOOL_NOT.get()) else {
        return Ok(());
    };
    if crate::grind::goal_types::entry_is_eq_bool_false(g, a.clone())? {
        let h = crate::grind::goal_types::mk_eq_bool_false_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq_bool_true(
            g,
            e,
            apps(c(B_NOT_EQ_OF_EQ_FALSE.get()), [a, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_bool_true(g, a.clone())? {
        let h = crate::grind::goal_types::mk_eq_bool_true_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq_bool_false(
            g,
            e,
            apps(c(B_NOT_EQ_OF_EQ_TRUE.get()), [a, h]),
        )?;
    } else if crate::grind::goal_types::is_eqv(g, &e, &a)? {
        let h = crate::grind::proof::mk_eq_proof(g, e.clone(), a.clone())?;
        crate::grind::types_misc::close_goal(g, apps(c(B_FALSE_OF_NOT_EQ_SELF.get()), [a, h]))?;
    }
    Ok(())
}

/// `propagateBoolNotDown` (`↓Bool.not`).
#[lean_obj::builtin_grind_propagator(
    "Bool.not",
    decl = "Lean.Meta.Grind.propagateBoolNotDown",
    lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:451",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBoolNotDown", boxed)]
pub fn propagate_bool_not_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some([a]) = args_of(&e, BOOL_NOT.get()) else {
        return Ok(());
    };
    if crate::grind::goal_types::entry_is_eq_bool_false(g, e.clone())? {
        let h = crate::grind::goal_types::mk_eq_bool_false_proof(g, e.clone())?;
        crate::grind::goal_types::push_eq_bool_true(
            g,
            a.clone(),
            apps(c(B_EQ_TRUE_OF_NOT_EQ_FALSE.get()), [a, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_bool_true(g, e.clone())? {
        let h = crate::grind::goal_types::mk_eq_bool_true_proof(g, e.clone())?;
        crate::grind::goal_types::push_eq_bool_false(
            g,
            a.clone(),
            apps(c(B_EQ_FALSE_OF_NOT_EQ_TRUE.get()), [a, h]),
        )?;
    } else if crate::grind::goal_types::is_eqv(g, &e, &a)? {
        let h = crate::grind::proof::mk_eq_proof(g, e.clone(), a.clone())?;
        crate::grind::types_misc::close_goal(g, apps(c(B_FALSE_OF_NOT_EQ_SELF.get()), [a, h]))?;
    }
    Ok(())
}
