//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/LeCnstr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's inequalities `p ≤ 0`: normalization,
//! substitution of eliminated variables, equalities found from opposite bounds, refinement with
//! disequalities, storage as bounds, and the inequalities the core propagates.
//!
//! The constraints and the rules that make one of others are the engine's ([`slean_meta_arena::grind::cutsat`]); they stand in the goal's
//! state as [`super::store`] says. A function that a program calls by name is given Lean's constraints and gives Lean's.

use super::eq_cnstr::eq_assert;
use super::known::{Eqn, Given, Known, Le, eqn, le, normal};
use super::nat::nat_to_int;
use super::norm::to_linear_expr;
use super::proof::set_inconsistent;
use super::store::{change, known, read};
use super::util::{
    eq_pp, find_var_to_subst, get_var, inconsistent, le_pp, le_unexpected, poly_norm_comm_ring,
    poly_satisfied_le, poly_update_occs, reset_assignment_from,
};
use super::var::to_poly;
use crate::core::rt::message::indent_expr;
use crate::grind::handles::{
    Res, called, config, meta, once, report_issue, trace, with_inc_rec_depth,
};
use crate::m;
use crate::meta::inst_testers;
use crate::sym::expr_match::safe::{app_of, spine, spine_m};
use lean_obj::{Int, Nat};
use lean_types::List;
use lean_types::init::data::int::linear::{Poly as LPoly, PolyView};
use lean_types::init::prelude::Name;
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{EqCnstr, LeCnstr};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_base::linear::Poly;
use slean_base::number::{Integer, Natural};
use slean_base::sync::Arc;
use slean_init::arith::init::data::int::linear::{block, difference};
use slean_meta_arena::grind::cutsat::beats;
use slean_meta_arena::grind::cutsat::cnstr::{
    EqWhy, LeWhy, Unsat, Why, le_and_not_eq, le_apply_eq, le_norm,
};

names! {
    CLS_SUBST = "grind.lia.subst";
    CLS_EQ = "grind.debug.lia.eq";
    CLS_ASSERT = "grind.lia.assert";
    CLS_UNSAT = "grind.lia.assert.unsat";
    CLS_TRIVIAL = "grind.lia.assert.trivial";
    CLS_STORE = "grind.lia.assert.store";
    LE = "LE.le";
    LT = "LT.lt";
    NAT = "Nat";
    INT = "Int";
    OF_LE = "Nat.ToInt.of_le";
    OF_NOT_LE = "Nat.ToInt.of_not_le";
}

/// `LeCnstr.norm c`: the polynomial sorted, then divided by the gcd of its coefficients.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.norm")]
pub fn norm(c: LeCnstr) -> LeCnstr {
    Known::on_le(&c, le_norm)
}

/// `LeCnstr.applyEq a x c₁ b c₂`: `x` eliminated from `c₂` (coefficient `b`) with the equation
/// `c₁` (coefficient `a`).
pub(super) fn apply_eq(
    g: &mut GoalM<'_>,
    a: &Integer,
    x: &Natural,
    c1: &Eqn,
    b: &Integer,
    c2: Le,
) -> Res<Le> {
    trace(g, CLS_SUBST.get(), |g| {
        let v = get_var(g, x)?;
        let p1 = eq_pp(g, &c1.p)?;
        let p2 = le_pp(g, &c2.p)?;
        Ok(m!(v, ", ", p1, ", ", p2))
    })?;
    called(beats::applied(c2.p.terms().len(), c1.p.terms().len()));
    Ok(le_apply_eq(a, x, c1, b, c2))
}

/// `LeCnstr.applyEq`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.applyEq", boxed)]
pub fn entry_apply_eq(
    g: &mut GoalM<'_>,
    a: &Int,
    x: Nat,
    c1: EqCnstr,
    b: &Int,
    c2: LeCnstr,
) -> Res<LeCnstr> {
    let (c1, c2) = known(g, |known| (known.eq_of(&c1), known.le_of(&c2)));
    let c = once(apply_eq(g, &a.into(), &(&x).into(), &c1, &b.into(), c2))?;
    Ok(known(g, |known| known.lean_le(&c)))
}

/// `LeCnstr.applySubsts c`: every eliminated variable of `c` substituted.
fn apply_substs(g: &mut GoalM<'_>, c: Le) -> Res<Le> {
    with_inc_rec_depth(g, |g| {
        let Some((b, x, c1)) = find_var_to_subst(g, &c.p)? else {
            return Ok(c);
        };
        let a = c1.p.coeff(&x);
        let c = apply_eq(g, &a, &x, &c1, &b, c)?;
        apply_substs(g, c)
    })
}

/// `LeCnstr.applySubsts`' entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.applySubsts", owned_slots = [8], boxed)]
pub fn entry_apply_substs(g: &mut GoalM<'_>, c: LeCnstr) -> Res<LeCnstr> {
    let c = known(g, |known| known.le_of(&c));
    let c = once(apply_substs(g, c))?;
    Ok(known(g, |known| known.lean_le(&c)))
}

/// `Poly.isNegEq p₁ p₂`: `p₁ = -p₂`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isNegEq", boxed)]
pub fn is_neg_eq(p1: &LPoly, p2: &LPoly) -> bool {
    let (mut p1, mut p2) = (p1, p2);
    loop {
        match (p1.view(), p2.view()) {
            (PolyView::Num { k: k1 }, PolyView::Num { k: k2 }) => return *k1 == k2.neg(),
            (PolyView::Add { k: a1, v: x, p: q1 }, PolyView::Add { k: a2, v: y, p: q2 }) => {
                if !(*a1 == a2.neg() && x == y) {
                    return false;
                }
                p1 = q1;
                p2 = q2;
            }
            _ => return false,
        }
    }
}

/// `LeCnstr.erase c`: `c` removed from its variable's bounds.
pub(super) fn erase(g: &mut GoalM<'_>, p: &Poly) -> Res<()> {
    let Some((a, x, _)) = p.split() else {
        return le_unexpected(g, p);
    };
    let lower = a.is_below_zero();
    change(g, |s| s.bounds_mut(lower).remove(x, |c| c.p == *p))
}

/// `LeCnstr.erase`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.erase", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_erase(g: &mut GoalM<'_>, c: LeCnstr) -> Res<()> {
    erase(g, &block(c.p()))
}

/// `findEq c` (private): an opposite bound `c'` with `c.p = -c'.p` turned into an equality.
fn find_eq(g: &mut GoalM<'_>, c: &Le) -> Res<bool> {
    let Some((a, x, _)) = c.p.split() else {
        return le_unexpected(g, &c.p);
    };
    let lower = a.is_below_zero();
    let cs = read(g, |s| s.bounds(!lower).get(x))?;
    let Some(c2) = cs.iter().find(|c2| c.p.is_neg_eq(&c2.p)) else {
        return Ok(false);
    };
    erase(g, &c2.p)?;
    let why = EqWhy::OfLeGe(Arc::clone(c), Arc::clone(c2));
    let eq = eqn(c.p.clone(), why);
    trace(g, CLS_EQ.get(), |g| {
        let pp = eq_pp(g, &eq.p)?;
        Ok(m!("new eq: ", pp))
    })?;
    eq_assert(g, eq)?;
    Ok(true)
}

/// Whether `p ≠ 0` says of `q ≤ 0` that it's no equation.
pub(super) fn refines(p: &Poly, q: &Poly) -> bool {
    p == q || p.is_neg_eq(q)
}

/// `refineWithDiseq c` (private): `p ≤ 0 → p ≠ 0 → p + 1 ≤ 0` while a disequality applies.
fn refine_with_diseq(g: &mut GoalM<'_>, mut c: Le) -> Res<Le> {
    let Some((_, x, _)) = c.p.split() else {
        return le_unexpected(g, &c.p);
    };
    let x = x.clone();
    loop {
        let cs = read(g, |s| s.diseqs.get(&x))?;
        let Some(c2) = cs.iter().find(|c2| refines(&c.p, &c2.p)) else {
            return Ok(c);
        };
        change(g, |s| s.diseqs.remove(&x, |c3| c3.p == c2.p))?;
        c = le_and_not_eq(c, Arc::clone(c2));
    }
}

/// `LeCnstr.assert c`
pub(super) fn assert(g: &mut GoalM<'_>, c: Le) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    called(beats::LE);
    trace(g, CLS_ASSERT.get(), |g| le_pp(g, &c.p))?;
    let c = apply_substs(g, normal(c, le_norm))?;
    if c.p.is_unsat_le() {
        trace(g, CLS_UNSAT.get(), |g| le_pp(g, &c.p))?;
        return set_inconsistent(g, Unsat::Le(c));
    }
    if c.p.is_valid_le() {
        return trace(g, CLS_TRIVIAL.get(), |g| le_pp(g, &c.p));
    }
    let Some((a, x, _)) = c.p.split() else {
        return le_unexpected(g, &c.p);
    };
    let (lower, x) = (a.is_below_zero(), x.clone());
    if find_eq(g, &c)? {
        return Ok(());
    }
    let c = refine_with_diseq(g, c)?;
    called(beats::le_kept(c.p.terms().len()));
    trace(g, CLS_STORE.get(), |g| le_pp(g, &c.p))?;
    poly_update_occs(g, &c.p)?;
    change(g, |s| s.bounds_mut(lower).push(&x, Arc::clone(&c)))?;
    if poly_satisfied_le(g, &c.p)? == LBool::False {
        reset_assignment_from(g, &x)?;
    }
    Ok(())
}

/// `LeCnstr.assert c` (`assertImpl`, exported as `lean_grind_cutsat_assert_le`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.assertImpl", symbol = "lean_grind_cutsat_assert_le", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn entry_assert(g: &mut GoalM<'_>, c: LeCnstr) -> Res<()> {
    let c = known(g, |known| known.le_of(&c));
    once(assert(g, c))
}

/// `reportNonNormalized e` (private).
fn report_non_normalized(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    report_issue(
        g,
        m!(
            "unexpected non normalized inequality constraint found",
            indent_expr(e)
        ),
    )
}

/// `toPolyLe? e` (private): `p` when `e` is `a ≤ 0` on `Int` with `a`'s polynomial `p`.
fn to_poly_le_q(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<Poly>> {
    let (head, args) = spine_m(meta(g), e);
    let Some([_, inst, a, b]) = app_of(&head, &args, LE.get(), 4) else {
        return Ok(None);
    };
    if !inst_testers::is_inst(meta(g), &inst_testers::int::LE, inst) {
        return Ok(None);
    }
    let Some(k) = crate::meta::lit_values::exports::get_int_value_q(meta(g), b.clone())?
        .get()
        .cloned()
    else {
        report_non_normalized(g, e)?;
        return Ok(None);
    };
    if k != Int::from_i64(0) {
        report_non_normalized(g, e)?;
        return Ok(None);
    }
    Ok(Some(to_poly(g, a.clone())?))
}

/// `LeCnstr.assertCore c` (private): asserted after normalizing a nonlinear polynomial with the
/// `CommRing` solver.
fn assert_core(g: &mut GoalM<'_>, c: Le) -> Res<()> {
    let c = match poly_norm_comm_ring(g, &c.p)? {
        Some(((e, rp), p)) => le(p, LeWhy::Common(Why::CommRingNorm(c, Given::Ring(e, rp)))),
        None => c,
    };
    assert(g, c)
}

/// `propagateIntLe e eqTrue`: the core says `e` (an `Int` inequality) is true or false.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.propagateIntLe", boxed)]
pub fn propagate_int_le(g: &mut GoalM<'_>, e: Expr, eq_true: bool) -> Res<()> {
    let Some(p) = to_poly_le_q(g, &e)? else {
        return Ok(());
    };
    let (p, given) = if eq_true {
        (p, Given::Core(e))
    } else {
        let one = Integer::ONE;
        (p.mul(&-&one).add_const(&one), Given::CoreNeg { e, p })
    };
    assert_core(g, le(p, LeWhy::Common(Why::Given(given))))
}

fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// `propagateNatLe e eqTrue`: a `Nat` inequality through `natToInt`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.propagateNatLe", boxed)]
pub fn propagate_nat_le(g: &mut GoalM<'_>, e: Expr, eq_true: bool) -> Res<()> {
    let (head, args) = spine(&e);
    let Some([_, _, a, b]) = app_of(&head, &args, LE.get(), 4) else {
        return Ok(());
    };
    let thm = konst(if eq_true {
        OF_LE.get()
    } else {
        OF_NOT_LE.get()
    });
    let generation = crate::grind::goal_types::get_generation(g, &e)?;
    let ra = nat_to_int(g, a.clone())?;
    let rb = nat_to_int(g, b.clone())?;
    let (a2, h1) = (ra.fst().clone(), ra.snd().clone());
    let (b2, h2) = (rb.fst().clone(), rb.snd().clone());
    let thm = [a.clone(), b.clone(), a2.clone(), b2.clone(), h1, h2]
        .into_iter()
        .fold(thm, Expr::app);
    let (a2, b2) = if eq_true {
        (a2, b2)
    } else {
        (
            crate::data::vocab::expr3::mk_int_add(
                b2,
                crate::data::vocab::expr3::mk_int_lit(&Int::from_i64(1)),
            ),
            a2,
        )
    };
    let lhs = to_linear_expr(g, a2, generation.clone())?;
    let rhs = to_linear_expr(g, b2, generation)?;
    let p = difference(&lhs, &rhs);
    let (pos, sides) = (eq_true, [lhs, rhs]);
    let given = Given::LeToInt { e, pos, thm, sides };
    assert_core(g, le(p, LeWhy::Common(Why::Given(given))))
}

/// The constraint of `a ≤ b` (`lt`: `a < b`) or its negation over a `ToInt` type, from the
/// translations of `a` and `b` (`propagateToIntLe` and `propagateLt`'s shared steps).
fn to_int_cmp_cnstr(
    m: &mut super::to_int::ToIntM<'_, '_>,
    e: &Expr,
    thm: Expr,
    a: &Expr,
    b: &Expr,
    eq_true: bool,
    lt: bool,
) -> Res<Le> {
    use crate::data::vocab::expr3::{mk_int_add, mk_int_lit};
    let generation = crate::grind::goal_types::get_generation(m.g, e)?;
    let (a2, h1) = super::to_int::to_int(m, a)?;
    let (b2, h2) = super::to_int::to_int(m, b)?;
    let thm = [a.clone(), b.clone(), a2.clone(), b2.clone(), h1, h2]
        .into_iter()
        .fold(thm, Expr::app);
    let (a2, b2) = match (lt, eq_true) {
        (false, true) => (a2, b2),
        (false, false) => (mk_int_add(b2, mk_int_lit(&Int::from_i64(1))), a2),
        (true, true) => (mk_int_add(a2, mk_int_lit(&Int::from_i64(1))), b2),
        (true, false) => (b2, a2),
    };
    let lhs = to_linear_expr(m.g, a2, generation.clone())?;
    let rhs = to_linear_expr(m.g, b2, generation)?;
    let p = difference(&lhs, &rhs);
    let given = Given::LeToInt {
        e: e.clone(),
        pos: eq_true,
        thm,
        sides: [lhs, rhs],
    };
    Ok(le(p, LeWhy::Common(Why::Given(given))))
}

/// `propagateToIntLe e eqTrue`: an inequality over a `ToInt` type through `toInt`.
pub fn propagate_to_int_le(
    m: &mut super::to_int::ToIntM<'_, '_>,
    e: &Expr,
    eq_true: bool,
) -> Res<()> {
    let thm = if eq_true {
        super::to_int::get_of_le_q(m)?
    } else {
        super::to_int::get_of_not_le_q(m)?
    };
    let Some(thm) = thm else {
        return Ok(());
    };
    let (head, args) = spine(e);
    let Some([_, _, a, b]) = app_of(&head, &args, LE.get(), 4) else {
        return Ok(());
    };
    let (a, b) = (a.clone(), b.clone());
    let c = to_int_cmp_cnstr(m, e, thm, &a, &b, eq_true, false)?;
    assert_core(m.g, c)
}

/// `propagateLe e eqTrue`: dispatches on the inequality's type when cutsat is on.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.propagateLe", boxed)]
pub fn propagate_le(g: &mut GoalM<'_>, e: Expr, eq_true: bool) -> Res<()> {
    if !config(g).lia() {
        return Ok(());
    }
    let (head, args) = spine(&e);
    let Some([alpha, _, _, _]) = app_of(&head, &args, LE.get(), 4) else {
        return Ok(());
    };
    let alpha = alpha.clone();
    let is_const =
        |n: &Name| matches!(alpha.view(), ExprView::Const { decl_name, .. } if decl_name == n);
    if is_const(NAT.get()) {
        propagate_nat_le(g, e, eq_true)
    } else if is_const(INT.get()) {
        propagate_int_le(g, e, eq_true)
    } else {
        super::to_int::run(g, &alpha, |m| propagate_to_int_le(m, &e, eq_true))
    }
}

/// `propagateLt e eqTrue`: a strict inequality over a `ToInt` type through `toInt`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.propagateLt", boxed)]
pub fn propagate_lt(g: &mut GoalM<'_>, e: Expr, eq_true: bool) -> Res<()> {
    if !config(g).lia() {
        return Ok(());
    }
    let (head, args) = spine(&e);
    let Some([alpha, _, a, b]) = app_of(&head, &args, LT.get(), 4) else {
        return Ok(());
    };
    let (alpha, a, b) = (alpha.clone(), a.clone(), b.clone());
    super::to_int::run(g, &alpha, |m| {
        let thm = if eq_true {
            super::to_int::get_of_lt_q(m)?
        } else {
            super::to_int::get_of_not_lt_q(m)?
        };
        let Some(thm) = thm else {
            return Ok(());
        };
        let c = to_int_cmp_cnstr(m, &e, thm, &a, &b, eq_true, true)?;
        assert(m.g, c)
    })
}
