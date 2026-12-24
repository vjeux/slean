//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/LeCnstr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's inequalities `p ≤ 0`: normalization,
//! substitution of eliminated variables, equalities found from opposite bounds, refinement with
//! disequalities, storage as bounds, and the inequalities the core propagates.
//!
//! Safe code over lean-types handles and lean-containers;
//! entries from export!.

use super::nat::nat_to_int;
use super::norm::to_linear_expr;
use super::types::{eq_cnstr, le_cnstr};
use super::util::poly_norm_comm_ring_q as norm_comm_ring_q;
use super::util::{
    at, eq_pp, gcd_coeffs_prime, get, get_var, idx, inconsistent, le_is_trivial, le_is_unsat,
    le_pp, le_satisfied, modify, poly_find_var_to_subst, poly_is_sorted, poly_update_occs,
    reset_assignment_from,
};
use crate::grind::handles::{Res, config, meta, trace, with_inc_rec_depth};
use crate::m;
use crate::meta::inst_testers;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Int, Nat, Value};
use lean_types::List;
use lean_types::init::data::int::linear::{Poly, PolyView};
use lean_types::init::prelude::Name;
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    DiseqCnstr, EqCnstr, EqCnstrProof, LeCnstr, LeCnstrProof, UnsatProof,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_init::arith::init::data::int::linear as poly_ops;
use slean_rt::containers::PersistentArrayExt;

names! {
    CLS_SUBST = "grind.lia.subst";
    CLS_EQ = "grind.debug.lia.eq";
    CLS_ASSERT = "grind.lia.assert";
    CLS_UNSAT = "grind.lia.assert.unsat";
    CLS_TRIVIAL = "grind.lia.assert.trivial";
    CLS_STORE = "grind.lia.assert.store";
    CLS_NORM = "grind.debug.lia.norm";
    LE = "LE.le";
    NAT = "Nat";
    INT = "Int";
    OF_LE = "Nat.ToInt.of_le";
    OF_NOT_LE = "Nat.ToInt.of_not_le";
}

fn int(n: i64) -> Int {
    Int::from_i64(n)
}

type Bounds = PersistentArray<PersistentArray<LeCnstr>>;
type Diseqs = PersistentArray<PersistentArray<DiseqCnstr>>;

/// `LeCnstr.norm c`: the polynomial sorted, then divided by the gcd of its coefficients.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.norm")]
pub fn norm(c: LeCnstr) -> LeCnstr {
    let c = if poly_is_sorted(c.p()) {
        c
    } else {
        le_cnstr(poly_ops::poly_norm(c.p().clone()), LeCnstrProof::norm(c))
    };
    let k = gcd_coeffs_prime(c.p());
    if k != Nat::small(1) {
        le_cnstr(
            poly_ops::div(&k.to_int(), c.p().clone()),
            LeCnstrProof::div_coeffs(c),
        )
    } else {
        c
    }
}

/// `LeCnstr.applyEq a x c₁ b c₂`: `x` eliminated from `c₂` (coefficient `b`) with the equation
/// `c₁` (coefficient `a`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.applyEq", boxed)]
pub fn apply_eq(
    g: &mut GoalM<'_>,
    a: &Int,
    x: Nat,
    c1: EqCnstr,
    b: &Int,
    c2: LeCnstr,
) -> Res<LeCnstr> {
    let p = c1.p().clone();
    let q = c2.p().clone();
    let p = if *a >= int(0) {
        poly_ops::combine(poly_ops::mul(q, a), poly_ops::mul(p, &b.neg()))
    } else {
        poly_ops::combine(poly_ops::mul(p, b), poly_ops::mul(q, &a.neg()))
    };
    trace(g, CLS_SUBST.get(), |g| {
        let v = get_var(g, &x)?;
        let p1 = eq_pp(g, c1.clone())?;
        let p2 = le_pp(g, c2.clone())?;
        Ok(m!(v, ", ", p1, ", ", p2))
    })?;
    Ok(le_cnstr(p, LeCnstrProof::subst(x, c1, c2)))
}

/// `LeCnstr.applySubsts c`: every eliminated variable of `c` substituted.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.applySubsts", owned_slots = [8], boxed)]
pub fn apply_substs(g: &mut GoalM<'_>, c: LeCnstr) -> Res<LeCnstr> {
    with_inc_rec_depth(g, |g| {
        let Some(r) = poly_find_var_to_subst(g, c.p().clone())?.get().cloned() else {
            return Ok(c);
        };
        let (b, rest) = (r.fst().clone(), r.snd().clone());
        let (x, c1) = (rest.fst().clone(), rest.snd().clone());
        let a = poly_ops::coeff(c1.p(), &x);
        let c = apply_eq(g, &a, x, c1, &b, c)?;
        apply_substs(g, c)
    })
}

/// `Poly.isNegEq p₁ p₂`: `p₁ = -p₂`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isNegEq", boxed)]
pub fn is_neg_eq(p1: &Poly, p2: &Poly) -> bool {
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

/// `cs.filter p` of a persistent array (a fold pushing into `{}`).
fn parray_filter<T: Value>(
    cs: &PersistentArray<T>,
    keep: impl Fn(&T) -> bool,
) -> PersistentArray<T> {
    cs.foldl(PersistentArray::empty(), |acc, c| {
        if keep(c) { acc.push(c.clone()) } else { acc }
    })
}

/// `a.modify x f` of an array of arrays.
fn modify_at<T: Value>(
    a: PersistentArray<PersistentArray<T>>,
    x: &Nat,
    f: impl FnOnce(PersistentArray<T>) -> PersistentArray<T>,
) -> PersistentArray<PersistentArray<T>> {
    let cs = at(&a, idx(x));
    crate::data::data::persistent_array::set(a, x, f(cs))
}

/// `LeCnstr.erase c`: `c` removed from its variable's bounds.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.erase", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn erase(g: &mut GoalM<'_>, c: LeCnstr) -> Res<()> {
    let PolyView::Add { k: a, v: x, .. } = c.p().view() else {
        super::util::le_throw_unexpected(g, c.clone())?;
        return Ok(());
    };
    let (lower, x) = (*a < int(0), x.clone());
    let p = c.p().clone();
    modify(g, |s| {
        let keep = |c2: &LeCnstr| !lean_types::derive::beq(c2.p(), &p);
        if lower {
            let b = modify_at(Bounds::from_obj(s.lowers().clone()), &x, |cs| {
                parray_filter(&cs, keep)
            });
            s.with_lowers(b.into_obj())
        } else {
            let b = modify_at(Bounds::from_obj(s.uppers().clone()), &x, |cs| {
                parray_filter(&cs, keep)
            });
            s.with_uppers(b.into_obj())
        }
    });
    Ok(())
}

/// `findEq c` (private): an opposite bound `c'` with `c.p = -c'.p` turned into an equality.
fn find_eq(g: &mut GoalM<'_>, c: &LeCnstr) -> Res<bool> {
    let PolyView::Add { k: a, v: x, .. } = c.p().view() else {
        super::util::le_throw_unexpected(g, c.clone())?;
        return Ok(false);
    };
    let s = get(g)?;
    let cs = if *a < int(0) {
        at(Bounds::cast_ref(s.uppers()), idx(x))
    } else {
        at(Bounds::cast_ref(s.lowers()), idx(x))
    };
    let found = cs.foldl(None, |found, c2: &LeCnstr| {
        found.or_else(|| is_neg_eq(c.p(), c2.p()).then(|| c2.clone()))
    });
    let Some(c2) = found else {
        return Ok(false);
    };
    erase(g, c2.clone())?;
    let eq = eq_cnstr(c.p().clone(), EqCnstrProof::of_le_ge(c.clone(), c2));
    trace(g, CLS_EQ.get(), |g| {
        let pp = eq_pp(g, eq.clone())?;
        Ok(m!("new eq: ", pp))
    })?;
    crate::grind::arith::cutsat::eq_cnstr::eq_assert(g, eq)?;
    Ok(true)
}

/// `refineWithDiseq c` (private): `p ≤ 0 → p ≠ 0 → p + 1 ≤ 0` while a disequality applies.
fn refine_with_diseq(g: &mut GoalM<'_>, c: LeCnstr) -> Res<LeCnstr> {
    let PolyView::Add { v: x, .. } = c.p().view() else {
        super::util::le_throw_unexpected(g, c.clone())?;
        return Ok(c);
    };
    let x = x.clone();
    let mut c = c;
    loop {
        let s = get(g)?;
        let cs = at(Diseqs::cast_ref(s.diseqs()), idx(&x));
        drop(s);
        let found = cs.foldl(None, |found, c2: &DiseqCnstr| {
            found.or_else(|| {
                (lean_types::derive::beq(c.p(), c2.p()) || is_neg_eq(c.p(), c2.p()))
                    .then(|| c2.clone())
            })
        });
        let Some(c2) = found else {
            return Ok(c);
        };
        let p2 = c2.p().clone();
        modify(g, |s| {
            let d = modify_at(Diseqs::from_obj(s.diseqs().clone()), &x, |cs| {
                parray_filter(&cs, |c3: &DiseqCnstr| !lean_types::derive::beq(c3.p(), &p2))
            });
            s.with_diseqs(d.into_obj())
        });
        c = le_cnstr(
            poly_ops::add_const(c.p().clone(), &int(1)),
            LeCnstrProof::of_le_diseq(c, c2),
        );
    }
}

/// `LeCnstr.assert c` (`assertImpl`, exported as `lean_grind_cutsat_assert_le`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.assertImpl", symbol = "lean_grind_cutsat_assert_le", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn assert(g: &mut GoalM<'_>, c: LeCnstr) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    trace(g, CLS_ASSERT.get(), |g| le_pp(g, c.clone()))?;
    let c = apply_substs(g, norm(c))?;
    if le_is_unsat(&c) {
        trace(g, CLS_UNSAT.get(), |g| le_pp(g, c.clone()))?;
        crate::grind::arith::cutsat::proof::set_inconsistent_safe(g, UnsatProof::le(c))?;
        return Ok(());
    }
    if le_is_trivial(&c) {
        trace(g, CLS_TRIVIAL.get(), |g| le_pp(g, c.clone()))?;
        return Ok(());
    }
    let PolyView::Add { k: a, v: x, .. } = c.p().view() else {
        super::util::le_throw_unexpected(g, c.clone())?;
        return Ok(());
    };
    let (lower, x) = (*a < int(0), x.clone());
    if find_eq(g, &c)? {
        return Ok(());
    }
    let c = refine_with_diseq(g, c)?;
    let c = super::util::le_mark_stored(g, c)?;
    trace(g, CLS_STORE.get(), |g| le_pp(g, c.clone()))?;
    poly_update_occs(g, c.p().clone())?;
    let c2 = c.clone();
    modify(g, |s| {
        if lower {
            let b = modify_at(Bounds::from_obj(s.lowers().clone()), &x, |cs| cs.push(c2));
            s.with_lowers(b.into_obj())
        } else {
            let b = modify_at(Bounds::from_obj(s.uppers().clone()), &x, |cs| cs.push(c2));
            s.with_uppers(b.into_obj())
        }
    });
    if le_satisfied(g, c)? == LBool::False {
        reset_assignment_from(g, x)?;
    }
    Ok(())
}

/// `LeCnstr.assertCore c` (private): asserted after normalizing a nonlinear polynomial with the
/// `CommRing` solver.
fn assert_core(g: &mut GoalM<'_>, c: LeCnstr) -> Res<()> {
    match norm_comm_ring_q(g, c.p().clone())?.get().cloned() {
        Some(r) => {
            let (re, rest) = (r.fst().clone(), r.snd().clone());
            let (rp, p) = (rest.fst().clone(), rest.snd().clone());
            assert(g, le_cnstr(p, LeCnstrProof::comm_ring_norm(c, re, rp)))
        }
        None => assert(g, c),
    }
}

/// `propagateIntLe e eqTrue`: the core says `e` (an `Int` inequality) is true or false. The
/// preprocessor normalizes inequalities to `a ≤ 0` with `a` in normal form (`toPoly?`); one in a
/// dependent position may not be, and is normalized here.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.propagateIntLe", boxed)]
pub fn propagate_int_le(g: &mut GoalM<'_>, e: Expr, eq_true: bool) -> Res<()> {
    let ei = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(g), &e);
    let (head, args) = spine(&ei);
    let Some([_, inst, a, b]) = app_of(&head, &args, LE.get(), 4) else {
        return Ok(());
    };
    let (inst, a, b) = (inst.clone(), a.clone(), b.clone());
    if !inst_testers::is_inst(meta(g), &inst_testers::int::LE, &inst) {
        return Ok(());
    }
    let b_zero = matches!(
        crate::meta::lit_values::exports::get_int_value_q(meta(g), b.clone())?.get(),
        Some(k) if *k == int(0)
    );
    if b_zero && let Some(p) = super::var::to_poly_q(g, a.clone())?.get().cloned() {
        trace(g, CLS_NORM.get(), |_| Ok(m!("normalized: ", e.clone())))?;
        let c = if eq_true {
            le_cnstr(p, LeCnstrProof::core(e))
        } else {
            let p2 = poly_ops::add_const(poly_ops::mul(p.clone(), &int(-1)), &int(1));
            le_cnstr(p2, LeCnstrProof::core_neg(e, p))
        };
        return assert_core(g, c);
    }
    trace(g, CLS_NORM.get(), |_| Ok(m!("not normalized: ", e.clone())))?;
    let generation = crate::grind::goal_types::get_generation(g, &e)?;
    let lhs = to_linear_expr(g, a, generation.clone())?;
    let rhs = to_linear_expr(g, b, generation)?;
    let p = poly_ops::expr_norm(&lean_types::init::data::int::linear::Expr::sub(
        lhs.clone(),
        rhs.clone(),
    ));
    let p = if eq_true {
        p
    } else {
        poly_ops::add_const(poly_ops::mul(p, &int(-1)), &int(1))
    };
    assert_core(
        g,
        le_cnstr(p, LeCnstrProof::core_expr(e, eq_true, lhs, rhs)),
    )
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
                crate::data::vocab::expr3::mk_int_lit(&int(1)),
            ),
            a2,
        )
    };
    let lhs = to_linear_expr(g, a2, generation.clone())?;
    let rhs = to_linear_expr(g, b2, generation)?;
    let p = poly_ops::expr_norm(&lean_types::init::data::int::linear::Expr::sub(
        lhs.clone(),
        rhs.clone(),
    ));
    let c = le_cnstr(p, LeCnstrProof::core_to_int(e, eq_true, thm, lhs, rhs));
    assert_core(g, c)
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
    let is_const =
        |n: &Name| matches!(alpha.view(), ExprView::Const { decl_name, .. } if decl_name == n);
    if is_const(NAT.get()) {
        propagate_nat_le(g, e, eq_true)
    } else if is_const(INT.get()) {
        propagate_int_le(g, e, eq_true)
    } else {
        Ok(())
    }
}
