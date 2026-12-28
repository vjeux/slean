//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/PropagateEq.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): linarith's equalities (as pairs of
//! inequalities in ordered modules, else as elimination equations substituted into every bound
//! and disequality mentioning the eliminated variable) and disequalities.

use super::den;
use super::ineq_cnstr::{self, difference, ignore, in_envelope, norm, reify, reify_at, ring_reify};
use super::known::{Diseq, Eqn, Given, Ineq, Unsat};
use super::linear_m::{
    get_struct, get_term_struct_id_q, get_var, has_no_nat_zero_divisors, inconsistent,
    is_comm_ring, is_ordered_add, modify_struct_with, run, say, say_cnstr,
    update_occs as record_occs, var_to_subst,
};
use super::of_nat_module::norm_nat_module_diseq;
use super::store;
use super::var::{denote_diseq, denote_eq, denote_ineq, denote_poly, to_int_module_expr};
use crate::core::rt::message::of_text;
use crate::data::panic::persistent_elem;
use crate::grind::handles::{Res, charge, panic_goal, trace, with_inc_rec_depth};
use crate::m;
use lean_obj::monad::MonadHandle;
use lean_obj::{Nat, Value};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::arith::linear::of_nat_module::Context as NatContext;
use lean_types::lean::meta::tactic::grind::arith::linear::types::Struct;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, LinearM, OfNatModuleM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_base::heartbeats::{as_int, nat_abs};
use slean_base::linarith::Poly;
use slean_base::number::{Integer, Natural};
use slean_base::rational::Rational;
use slean_base::ring::Modulo;
use slean_meta_arena::grind::linear::beats;
use slean_meta_arena::grind::linear::cnstr::{
    DiseqCnstr, DiseqWhy, EqCnstr, EqWhy, IneqCnstr, IneqWhy, RingDiseqCnstr, RingEqCnstr, RingWhy,
    diseq_without, eq_divided, eq_negated, eq_without, ineq_without,
};
use slean_meta_arena::grind::shared::shared;
use slean_rt::containers::TreeSetExt as _;

names! {
    CLS_DEBUG_SUBST = "grind.debug.linarith.subst";
    CLS_SUBST = "grind.linarith.subst";
    CLS_ASSERT = "grind.linarith.assert";
    CLS_UNSAT = "grind.linarith.unsat";
    CLS_STORE = "grind.linarith.assert.store";
    CLS_IGNORED = "grind.linarith.assert.ignored";
    CLS_TRIVIAL = "grind.linarith.trivial";
    CLS_META_DEBUG = "Meta.debug";
}

/// `withIncRecDepth` from `LinearM`.
fn with_inc_rec_depth_l<R>(
    m: &mut LinearM<'_>,
    x: impl FnOnce(&mut LinearM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = m.ctx().clone();
    with_inc_rec_depth(m.inner_mut(), |g| {
        let mut m2 = LinearM::new(&ctx, g.reborrow());
        x(&mut m2)
    })
}

/// `trace[cls] "{← getVar x}, {← c₁.denoteExpr}, …"`, `c₂` by `denote`.
fn say_subst<C>(
    m: &mut LinearM<'_>,
    x: &Natural,
    c1: &Eqn,
    c2: &C,
    denote: fn(&mut LinearM<'_>, &C) -> Res<Expr>,
) -> Res<()> {
    say(m, CLS_SUBST.get(), |m| {
        let x = get_var(m, &Nat::from(x))?;
        let c1 = denote_eq(m, c1)?;
        let c2 = denote(m, c2)?;
        Ok(m!(x, ", ", c1, ", ", c2))
    })
}

/// `c₂.applyEq? a x c₁ b` (private).
fn without(
    m: &mut LinearM<'_>,
    (a, x, c1): (&Integer, &Natural, &Eqn),
    b: &Integer,
    c2: &Diseq,
) -> Res<Option<Diseq>> {
    say_subst(m, x, c1, c2, denote_diseq)?;
    // (Lean asks for the instance where `a` doesn't divide `b`; that throws where the structure is gone, which it isn't)
    let no_zero_divisors = has_no_nat_zero_divisors(m)?;
    let new = diseq_without(a, c1, b, c2, no_zero_divisors);
    if let Some(c) = &new {
        let whole = matches!(c.why, DiseqWhy::Subst(..));
        charge(beats::combined(
            c1.p.len(),
            if whole { c2.p.len() } else { 0 },
        ));
    }
    Ok(new)
}

/// `inSameStruct? a b` (private).
pub fn in_same_struct_q(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<LOption<Nat>> {
    let Some(s1) = get_term_struct_id_q(g, a)?.get().cloned() else {
        return Ok(LOption::none());
    };
    let Some(s2) = get_term_struct_id_q(g, b)?.get().cloned() else {
        return Ok(LOption::none());
    };
    if s1 != s2 {
        return Ok(LOption::none());
    }
    Ok(LOption::some(s1))
}

fn max_generation(m: &mut LinearM<'_>, a: &Expr, b: &Expr) -> Res<Nat> {
    let ga = crate::grind::goal_types::get_generation(m.inner_mut(), a)?;
    let gb = crate::grind::goal_types::get_generation(m.inner_mut(), b)?;
    Ok(if ga >= gb { ga } else { gb })
}

/// `processNewCommRingEq' a b` (private): `a = b` in an ordered commutative ring, as `a - b ≤ 0`
/// and `b - a ≤ 0`.
fn process_new_comm_ring_eq_prime(m: &mut LinearM<'_>, a: Expr, b: Expr) -> Res<()> {
    let Some(ra) = ring_reify(m, a.clone())? else {
        return Ok(());
    };
    let Some(rb) = ring_reify(m, b.clone())? else {
        return Ok(());
    };
    let generation = max_generation(m, &a, &b)?;
    let p = den::difference(&ra, &rb);
    let why = RingWhy::Given(Given::RingTwo { a, b, ra, rb });
    let c = den::eq(m, shared(RingEqCnstr { p, why }))?;
    let lhs = to_int_module_expr(m, &c.p, generation.clone())?;
    let Some(lhs) = reify(m, lhs, generation.clone())? else {
        return Ok(());
    };
    let p = norm(&lhs);
    if p.is_nil() {
        return Ok(());
    }
    let minus = -Integer::ONE;
    let back = p.mul(&minus);
    let strict = false;
    let why = IneqWhy::RingEq(c.clone(), Given::Lhs(lhs));
    ineq_cnstr::assert(m, shared(IneqCnstr { p, strict, why }))?;
    let p = c.p.mul_const(&minus, Modulo(None));
    let why = RingWhy::Symm(c);
    let c = shared(RingEqCnstr { p, why });
    let lhs = to_int_module_expr(m, &c.p, generation.clone())?;
    let Some(lhs) = reify(m, lhs, generation)? else {
        return Ok(());
    };
    let why = IneqWhy::RingEq(c, Given::Lhs(lhs));
    ineq_cnstr::assert(
        m,
        shared(IneqCnstr {
            p: back,
            strict,
            why,
        }),
    )
}

/// `a = b` in a module, whose difference is `p`: as `p ≤ 0` by `there`, and `-p ≤ 0` by `back`.
fn assert_both(
    m: &mut LinearM<'_>,
    p: slean_base::linarith::Poly,
    there: Given,
    back: Given,
) -> Res<()> {
    if p.is_nil() {
        return Ok(());
    }
    let q = p.mul(&-Integer::ONE);
    let strict = false;
    let why = IneqWhy::Given(there);
    ineq_cnstr::assert(m, shared(IneqCnstr { p, strict, why }))?;
    let why = IneqWhy::Given(back);
    ineq_cnstr::assert(m, shared(IneqCnstr { p: q, strict, why }))
}

/// `processNewIntModuleEq' a b` (private).
fn process_new_int_module_eq_prime(m: &mut LinearM<'_>, a: Expr, b: Expr) -> Res<()> {
    let Some(lhs) = reify_at(m, a.clone(), &a)? else {
        return Ok(());
    };
    let Some(rhs) = reify_at(m, b.clone(), &b)? else {
        return Ok(());
    };
    let p = difference(&lhs, &rhs);
    let (there, back) = (
        Given::two(&a, &b, &lhs, &rhs),
        Given::two(&b, &a, &rhs, &lhs),
    );
    assert_both(m, p, there, back)
}

/// `c.norm` (private): divided by its coefficients' gcd (no zero divisors), oriented so that the variable to eliminate has a positive
/// coefficient: that coefficient, the variable, and the equation.
fn normalized(m: &mut LinearM<'_>, c: Eqn) -> Res<(Natural, Natural, Eqn)> {
    let c = match has_no_nat_zero_divisors(m)? {
        true => eq_divided(c),
        false => c,
    };
    let Some((k, x)) = c.p.pick_var_to_elim().cloned() else {
        return panic_goal(
            m.inner_mut(),
            "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.Linear.PropagateEq.0.Lean.Meta.Grind.Arith.Linear.EqCnstr.norm Lean.Meta.Tactic.Grind.Arith.Linear.PropagateEq:87:42: unreachable code has been reached",
        );
    };
    charge(beats::normal(c.p.len(), k.is_below_zero()));
    let c = if k.is_below_zero() { eq_negated(c) } else { c };
    Ok((nat_abs(&k).clone(), x, c))
}

/// `c.applySubsts` (private): every eliminated variable substituted.
fn substituted(m: &mut LinearM<'_>, c: Eqn) -> Res<Eqn> {
    with_inc_rec_depth_l(m, |m| {
        let found = var_to_subst(m, &c.p)?;
        charge(beats::substitute(c.p.len(), found.is_some()));
        let Some((a, x, c1)) = found else {
            return Ok(c);
        };
        let new = eq_without(&a, &x, &c1, &c);
        charge(beats::combined(c.p.len(), c1.p.len()));
        say(m, CLS_DEBUG_SUBST.get(), |m| {
            let p = denote_poly(m, &c.p)?;
            let xe = get_var(m, &Nat::from(&x))?;
            let c1e = denote_eq(m, &c1)?;
            let q = denote_poly(m, &new.p)?;
            let (a, b) = (
                of_text(&a.to_string()),
                of_text(&c1.p.coeff(&x).to_string()),
            );
            Ok(m!(p, ", ", a, ", ", xe, ", ", c1e, ", ", b, ", ", q))
        })?;
        say(m, CLS_DEBUG_SUBST.get(), |m| {
            let xe = get_var(m, &Nat::from(&x))?;
            let ce = denote_eq(m, &c)?;
            let c1e = denote_eq(m, &c1)?;
            Ok(m!(xe, ", ", ce, ", ", c1e))
        })?;
        substituted(m, new)
    })
}

/// The coefficient of `x` in `p`, if it has one that isn't 0.
fn with(p: &Poly, x: &Natural) -> Option<Integer> {
    Some(p.coeff(x)).filter(|k| !k.is_zero())
}

/// `updateLowers` and `updateUppers` `a x c y` (private): `y`'s bounds mentioning `x` rewritten with
/// `c`.
fn update_bounds(
    m: &mut LinearM<'_>,
    (a, x, c): (&Natural, &Natural, &Eqn),
    y: &Natural,
    lower: bool,
) -> Res<()> {
    if inconsistent(m)? {
        return Ok(());
    }
    charge(beats::OCCURRENCES);
    let has_x = |c: &Ineq| with(&c.p, x);
    let todo = store::change(m, |all| all.bounds_mut(lower).take(y, has_x))?;
    for (b, c2) in todo {
        say_subst(m, x, c, &c2, denote_ineq)?;
        let c2: Ineq = ineq_without(a, x, c, &b, &c2);
        charge(beats::combined(c.p.len(), c2.p.len()));
        ineq_cnstr::assert(m, c2)?;
        if inconsistent(m)? {
            return Ok(());
        }
    }
    Ok(())
}

/// `c.ignore` (private).
fn ignore_diseq(m: &mut LinearM<'_>, c: &Diseq) -> Res<()> {
    say_cnstr(m, CLS_IGNORED.get(), c, denote_diseq)?;
    let c = denote_diseq(m, c)?;
    ignore(m, c);
    Ok(())
}

/// `c.applySubsts?`: every eliminated variable substituted, `None` (and the
/// disequality ignored) when a substitution is impossible.
fn diseq_substituted(m: &mut LinearM<'_>, c: Diseq) -> Res<Option<Diseq>> {
    with_inc_rec_depth_l(m, |m| {
        let found = var_to_subst(m, &c.p)?;
        charge(beats::substitute(c.p.len(), found.is_some()));
        let Some((b, x, c1)) = found else {
            return Ok(Some(c));
        };
        let a = c1.p.coeff(&x);
        if let Some(c) = without(m, (&a, &x, &c1), &b, &c)? {
            return diseq_substituted(m, c);
        }
        ignore_diseq(m, &c)?;
        Ok(None)
    })
}

/// `c.assert` (private).
fn assert_diseq(m: &mut LinearM<'_>, c: Diseq) -> Res<()> {
    say_cnstr(m, CLS_ASSERT.get(), &c, denote_diseq)?;
    let Some(c) = diseq_substituted(m, c)? else {
        return Ok(());
    };
    let Some((_, x, _)) = c.p.split() else {
        say_cnstr(m, CLS_UNSAT.get(), &c, denote_diseq)?;
        return super::proof::set_inconsistent(m, Unsat::Diseq(c));
    };
    let x = x.clone();
    say_cnstr(m, CLS_STORE.get(), &c, denote_diseq)?;
    record_occs(m, &c.p)?;
    charge(beats::DISEQ + beats::eval(c.p.len()));
    store::change(m, |all| {
        if all.eval(&c.p).is_some_and(|v| v == Rational::ZERO) {
            all.values.keep(&x);
        }
        all.diseqs.push(&x, c);
    })
}

/// `updateDiseqs a x c y` (private).
fn update_diseqs(
    m: &mut LinearM<'_>,
    (a, x, c): (&Natural, &Natural, &Eqn),
    y: &Natural,
) -> Res<()> {
    if inconsistent(m)? {
        return Ok(());
    }
    charge(beats::OCCURRENCES);
    let a = Integer::from(as_int(a).clone());
    let has_x = |c: &Diseq| with(&c.p, x);
    let todo = store::change(m, |all| all.diseqs.take(y, has_x))?;
    for (b, c2) in todo {
        let Some(c2) = without(m, (&a, x, c), &b, &c2)? else {
            ignore_diseq(m, &c2)?;
            continue;
        };
        assert_diseq(m, c2)?;
        if inconsistent(m)? {
            return Ok(());
        }
    }
    Ok(())
}

/// `updateOccs a x c` (private): `x`'s occurrences rewritten with its elimination equation.
fn update_occs(m: &mut LinearM<'_>, by: (&Natural, &Natural, &Eqn)) -> Res<()> {
    let x = Nat::from(by.1);
    let s = get_struct(m)?;
    let occurs = PersistentArray::<TreeSet<Nat>>::cast_ref(s.occurs());
    let ys = persistent_elem(occurs, &x, TreeSet::empty);
    drop(s);
    modify_struct_with(m, |s: Struct| {
        let occurs = PersistentArray::<TreeSet<Nat>>::cast_ref(s.occurs()).clone();
        let s = s.with_occurs(lean_obj::Obj::boxed(0));
        let occurs = crate::data::data::persistent_array::set(occurs, &x, TreeSet::empty());
        s.with_occurs(occurs.into_obj())
    });
    let all = ys.foldl(vec![by.1.clone()], |mut all, y| {
        all.push(Natural::from(y));
        all
    });
    for y in all {
        update_bounds(m, by, &y, true)?;
        update_bounds(m, by, &y, false)?;
        update_diseqs(m, by, &y)?;
    }
    Ok(())
}

/// `isImpliedEq c` (private): `x - y = 0` (or `y - x = 0`) between terms not yet equal.
fn is_implied_eq(m: &mut LinearM<'_>, c: &Eqn) -> Res<bool> {
    let [(k, x), (l, y)] = c.p.terms() else {
        return Ok(false);
    };
    let one = |k: &Integer| *k.magnitude() == Natural::ONE;
    if !one(k) || !one(l) || k.is_below_zero() == l.is_below_zero() {
        return Ok(false);
    }
    let x = get_var(m, &Nat::from(x))?;
    let y = get_var(m, &Nat::from(y))?;
    Ok(!crate::grind::goal_types::is_eqv(m.inner_mut(), &x, &y)?)
}

/// `c.assert` (private): an elimination equation for its chosen variable, substituted
/// everywhere that variable occurs.
fn assert_eq(m: &mut LinearM<'_>, c: Eqn) -> Res<()> {
    say_cnstr(m, CLS_ASSERT.get(), &c, denote_eq)?;
    let c = substituted(m, c)?;
    if c.p.is_nil() {
        return say_cnstr(m, CLS_TRIVIAL.get(), &c, denote_eq);
    }
    let (a, x, c) = normalized(m, c)?;
    say(m, CLS_DEBUG_SUBST.get(), |m| {
        let x = get_var(m, &Nat::from(&x))?;
        Ok(m!(">> ", x, ", ", denote_eq(m, &c)?))
    })?;
    say_cnstr(m, CLS_STORE.get(), &c, denote_eq)?;
    if !get_struct(m)?.case_splits() && is_implied_eq(m, &c)? {
        // (`ensureLeadCoeffPos`)
        let of = match c.p.lead_coeff().is_below_zero() {
            true => eq_negated(c.clone()),
            false => c.clone(),
        };
        super::proof::propagate_imp_eq(m, &of)?;
    }
    charge(beats::EQ);
    store::change(m, |all| all.elims.set(&x, Some(c.clone())))?;
    modify_struct_with(m, |s: Struct| {
        let stack = List::cons(Nat::from(&x), s.elim_stack().clone());
        s.with_elim_stack(stack)
    });
    update_occs(m, (&a, &x, &c))
}

/// `processNewCommRingEq a b` (private): only traced (a non-ordered commutative ring's equalities
/// are the ring module's).
fn process_new_comm_ring_eq(m: &mut LinearM<'_>, a: Expr, b: Expr) -> Res<()> {
    trace(m.inner_mut(), CLS_META_DEBUG.get(), |_| {
        Ok(m!(a.clone(), ", ", b.clone()))
    })
}

/// `processNewIntModuleEq a b` (private).
fn process_new_int_module_eq(m: &mut LinearM<'_>, a: Expr, b: Expr) -> Res<()> {
    let Some(lhs) = reify_at(m, a.clone(), &a)? else {
        return Ok(());
    };
    let Some(rhs) = reify_at(m, b.clone(), &b)? else {
        return Ok(());
    };
    let p = difference(&lhs, &rhs);
    if p.is_nil() {
        return Ok(());
    }
    let why = EqWhy::Given(Given::Two { a, b, lhs, rhs });
    assert_eq(m, shared(EqCnstr { p, why }))
}

/// `processNewNatModuleEq' a b` (private).
fn process_new_nat_module_eq_prime(m: &mut OfNatModuleM<'_>, a: Expr, b: Expr) -> Res<()> {
    in_envelope(m, a.clone(), b.clone(), |m, id, lhs, rhs| {
        let p = difference(&lhs, &rhs);
        let there = Given::two_of_nat(&a, &b, &id, &lhs, &rhs);
        let back = Given::two_of_nat(&b, &a, &id, &rhs, &lhs);
        assert_both(m, p, there, back)
    })
}

/// `processNewNatModuleEq a b` (private).
fn process_new_nat_module_eq(m: &mut OfNatModuleM<'_>, a: Expr, b: Expr) -> Res<()> {
    in_envelope(m, a.clone(), b.clone(), |m, id, lhs, rhs| {
        let p = difference(&lhs, &rhs);
        if p.is_nil() {
            return Ok(());
        }
        let why = EqWhy::Given(Given::TwoOfNat { a, b, id, lhs, rhs });
        assert_eq(m, shared(EqCnstr { p, why }))
    })
}

/// `processNewEq a b`: an equality between linarith terms of the same structure or `Nat` module.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.processNewEq", boxed)]
pub fn process_new_eq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    if a.ptr_eq(&b) {
        return Ok(());
    }
    if let Some(sid) = in_same_struct_q(g, &a, &b)?.get().cloned() {
        return run(g, sid, |m| {
            if is_ordered_add(m)? {
                if is_comm_ring(m)? {
                    process_new_comm_ring_eq_prime(m, a.clone(), b.clone())
                } else {
                    process_new_int_module_eq_prime(m, a.clone(), b.clone())
                }
            } else if is_comm_ring(m)? {
                process_new_comm_ring_eq(m, a.clone(), b.clone())
            } else {
                process_new_int_module_eq(m, a.clone(), b.clone())
            }
        });
    }
    let Some(nid) = crate::grind::arith::linear::of_nat_module::in_same_nat_struct_q(g, &a, &b)?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    let ctx = NatContext::mk(nid);
    let mut m = OfNatModuleM::new(&ctx, g.reborrow());
    let ns = crate::grind::arith::linear::of_nat_module::get_nat_struct(&mut m)?;
    if ns.ordered_add_inst_q().get().is_some() {
        process_new_nat_module_eq_prime(&mut m, a, b)
    } else {
        process_new_nat_module_eq(&mut m, a, b)
    }
}

/// `processNewCommRingDiseq a b` (private).
fn process_new_comm_ring_diseq(m: &mut LinearM<'_>, a: Expr, b: Expr) -> Res<()> {
    let Some(ra) = ring_reify(m, a.clone())? else {
        return Ok(());
    };
    let Some(rb) = ring_reify(m, b.clone())? else {
        return Ok(());
    };
    let p = den::difference(&ra, &rb);
    let why = RingWhy::Given(Given::ring_two(&a, &b, &ra, &rb));
    let c = den::diseq(m, shared(RingDiseqCnstr { p, why }))?;
    let generation = max_generation(m, &a, &b)?;
    let lhs = to_int_module_expr(m, &c.p, generation.clone())?;
    let Some(lhs) = reify(m, lhs, generation)? else {
        return Ok(());
    };
    let p = norm(&lhs);
    let why = DiseqWhy::Ring(c, Given::Lhs(lhs));
    assert_diseq(m, shared(DiseqCnstr { p, why }))
}

/// `processNewIntModuleDiseq a b` (private).
fn process_new_int_module_diseq(m: &mut LinearM<'_>, a: Expr, b: Expr) -> Res<()> {
    let Some(lhs) = reify_at(m, a.clone(), &a)? else {
        return Ok(());
    };
    let Some(rhs) = reify_at(m, b.clone(), &b)? else {
        return Ok(());
    };
    let p = difference(&lhs, &rhs);
    let why = DiseqWhy::Given(Given::Two { a, b, lhs, rhs });
    assert_diseq(m, shared(DiseqCnstr { p, why }))
}

/// `processNewNatModuleDiseq a b` (private).
fn process_new_nat_module_diseq(m: &mut OfNatModuleM<'_>, a: Expr, b: Expr) -> Res<()> {
    let ns = super::of_nat_module::get_nat_struct(m)?;
    if ns.add_right_cancel_inst_q().get().is_none() {
        return norm_nat_module_diseq(m, a, b).map(|_| ());
    }
    in_envelope(m, a.clone(), b.clone(), |m, id, lhs, rhs| {
        let p = difference(&lhs, &rhs);
        let why = DiseqWhy::Given(Given::TwoOfNat { a, b, id, lhs, rhs });
        assert_diseq(m, shared(DiseqCnstr { p, why }))
    })
}

/// `processNewDiseq a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.processNewDiseq", boxed)]
pub fn process_new_diseq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    if let Some(sid) = in_same_struct_q(g, &a, &b)?.get().cloned() {
        return run(g, sid, |m| {
            if is_comm_ring(m)? {
                process_new_comm_ring_diseq(m, a.clone(), b.clone())
            } else {
                process_new_int_module_diseq(m, a.clone(), b.clone())
            }
        });
    }
    let Some(nid) = crate::grind::arith::linear::of_nat_module::in_same_nat_struct_q(g, &a, &b)?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    let ctx = NatContext::mk(nid);
    let mut m = OfNatModuleM::new(&ctx, g.reborrow());
    process_new_nat_module_diseq(&mut m, a, b)
}
