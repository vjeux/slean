//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/DvdCnstr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's divisibility constraints `d ∣ p`.
//! It normalizes them, substitutes solved variables, asserts them (combining two constraints
//! on the same variable), and propagates `∣` facts on `Int` and `Nat` from the core.
//!
//! Safe code over lean-types handles and lean-containers;
//! entries from export!.

use super::types::{dvd_cnstr, eq_cnstr};
use super::util::{
    at, dvd_is_trivial, dvd_pp, dvd_satisfied, dvd_throw_unexpected, eq_pp, get, get_var, idx,
    inconsistent, modify, poly_find_var_to_subst, poly_update_occs, reset_assignment_from,
};
use crate::grind::arith::util::gcd_ext;
use crate::grind::handles::{Res, config, meta, report_issue, trace, with_inc_rec_depth};
use crate::name;
use crate::sym::expr_match::safe::{app_of, is_const_of, spine};
use lean_obj::{Int, Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::data::int::linear::{Poly, PolyView};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    DvdCnstr, DvdCnstrProof, EqCnstr, EqCnstrProof, UnsatProof,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_init::arith::init::data::int::linear as poly_ops;

name! {
    CLS_SUBST = "grind.debug.lia.subst",
    CLS_ASSERT = "grind.lia.assert",
    CLS_UNSAT = "grind.lia.assert.unsat",
    CLS_TRIVIAL = "grind.lia.assert.trivial",
    CLS_STORE = "grind.lia.assert.store",
    DVD = "Dvd.dvd",
    NAT = "Nat",
    OF_NOT_DVD = "Int.Internal.Linear.of_not_dvd",
    NAT_TO_INT_OF_DVD = "Nat.ToInt.of_dvd",
    EMOD_POS_OF_NOT_DVD = "Nat.emod_pos_of_not_dvd",
}

fn int(n: i64) -> Int {
    Int::from_i64(n)
}

/// `mkConst n` (no universe levels).
fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

/// `mkAppN f args`.
fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `eagerReflBoolTrue` (Lean/Expr.lean), the compiled constant.
fn eager_refl_bool_true() -> Expr {
    Expr::cast_ref(lean_glue::globals::EAGER_REFL_BOOL_TRUE.get()).clone()
}

// ----- `DvdCnstr.bmodCoeffs` and `DvdCnstr.norm`

/// `DvdCnstr.bmodCoeffs c`: the coefficients of `c.p` reduced modulo `c.d` with balanced residues,
/// `c.p` first multiplied by the inverse of its leading coefficient modulo `c.d` when they are
/// coprime (so that the leading coefficient becomes `±1`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.bmodCoeffs")]
pub fn bmod_coeffs(c: DvdCnstr) -> DvdCnstr {
    let d = c.d().nat_abs();
    if d <= Nat::small(1) {
        return c;
    }
    let a = match c.p().view() {
        PolyView::Add { k, .. } => {
            if k.nat_abs() == Nat::small(1) {
                int(1)
            } else {
                let r = gcd_ext(k, &d.to_int());
                if *r.fst() == int(1) {
                    r.snd().fst().clone()
                } else {
                    int(1)
                }
            }
        }
        PolyView::Num { .. } => int(1),
    };
    let q = if a == int(1) {
        c.p().clone()
    } else {
        poly_ops::mul(c.p().clone(), &a)
    };
    let p = poly_ops::bmod_coeffs(d, q);
    if lean_types::derive::beq(&p, c.p()) {
        c
    } else {
        dvd_cnstr(c.d().clone(), p, DvdCnstrProof::bmod_coeffs(c, a))
    }
}

/// `DvdCnstr.norm c`: the polynomial sorted, then the constraint divided by the gcd of its
/// coefficients and `d` (sign of `d`) when that divides the constant, then its coefficients
/// reduced modulo `d` (`bmodCoeffs`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.norm")]
pub fn norm(c: DvdCnstr) -> DvdCnstr {
    let c = if super::util::poly_is_sorted(c.p()) {
        c
    } else {
        let p = poly_ops::poly_norm(c.p().clone());
        dvd_cnstr(c.d().clone(), p, DvdCnstrProof::norm(c))
    };
    let g = poly_ops::gcd_coeffs(c.p(), c.d().clone());
    let g = if *c.d() < int(0) { g.neg() } else { g };
    let c = if poly_ops::get_const(c.p()).emod(&g) == int(0) && g != int(1) {
        let d = c.d().div(&g);
        let p = poly_ops::div(&g, c.p().clone());
        dvd_cnstr(d, p, DvdCnstrProof::div_coeffs(c))
    } else {
        c
    };
    bmod_coeffs(c)
}

// ----- `DvdCnstr.applyEq`

/// `DvdCnstr.applyEq a x c₁ b c₂`: `x` eliminated from `c₂` (coefficient `b`) with the
/// equation `c₁` (coefficient `a`).
pub fn apply_eq(
    g: &mut GoalM<'_>,
    a: &Int,
    x: &Nat,
    c1: &EqCnstr,
    b: &Int,
    c2: &DvdCnstr,
) -> Res<DvdCnstr> {
    let d = a.mul(c2.d()).nat_abs().to_int();
    let qa = poly_ops::mul(c2.p().clone(), a);
    let pb = poly_ops::mul(c1.p().clone(), &b.neg());
    let p = poly_ops::combine(qa, pb);
    trace(g, CLS_SUBST.get(), |g| {
        let v = get_var(g, x)?;
        let p1 = eq_pp(g, c1.clone())?;
        let p2 = dvd_pp(g, c2.clone())?;
        Ok(crate::m!(v, ", ", p1, ", ", p2))
    })?;
    Ok(dvd_cnstr(
        d,
        p,
        DvdCnstrProof::subst(x.clone(), c1.clone(), c2.clone()),
    ))
}

// ----- `DvdCnstr.applySubsts`

/// `DvdCnstr.applySubsts c`: `applyEq` while the polynomial has a variable to substitute.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.applySubsts", owned_slots = [8], boxed)]
pub fn apply_substs(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<DvdCnstr> {
    with_inc_rec_depth(g, |g| {
        let r = poly_find_var_to_subst(g, c.p().clone())?;
        let Some(found) = r.get() else {
            return Ok(c);
        };
        let (b, rest) = (found.fst(), found.snd());
        let (x, c1) = (rest.fst(), rest.snd());
        let a = poly_ops::coeff(c1.p(), x);
        let c = apply_eq(g, &a, x, c1, b, &c)?;
        apply_substs(g, c)
    })
}

// ----- `DvdCnstr.assert`

/// `DvdCnstr.isUnsat c` (`Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.isUnsat`, inlined in Lean's
/// compiled module): `c.p.isUnsatDvd c.d`.
fn is_unsat(c: &DvdCnstr) -> bool {
    poly_ops::is_unsat_dvd(c.d().clone(), c.p())
}

/// The `.add a x p` form of a stored or asserted constraint's polynomial, or Lean's
/// `throwUnexpected` for a constant one.
fn add_view(g: &mut GoalM<'_>, c: &DvdCnstr) -> Res<(Int, Nat, Poly)> {
    match c.p().view() {
        PolyView::Add { k, v, p } => Ok((k.clone(), v.clone(), p.clone())),
        PolyView::Num { .. } => {
            dvd_throw_unexpected(g, c.clone()).map(|_| unreachable!("throwUnexpected returned"))
        }
    }
}

/// `{ s with dvds := s.dvds.set x v }` through `modify'`.
fn set_dvd(g: &mut GoalM<'_>, x: &Nat, v: LOption<DvdCnstr>) -> Res<()> {
    let x = x.clone();
    modify(g, |s| {
        let dvds = Dvds::from_obj(s.dvds().clone());
        s.with_dvds(crate::data::data::persistent_array::set(dvds, &x, v).into_obj())
    });
    Ok(())
}

type Dvds = lean_types::lean::data::persistent_array::PersistentArray<LOption<DvdCnstr>>;

/// `(← get').dvds[x]!`.
fn stored_dvd(g: &mut GoalM<'_>, x: &Nat) -> Res<LOption<DvdCnstr>> {
    Ok(at(Dvds::cast_ref(get(g)?.dvds()), idx(x)))
}

/// `DvdCnstr.assert c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.assert", owned_slots = [8], boxed)]
pub fn assert(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<()> {
    with_inc_rec_depth(g, |g| assert_body(g, c))
}

fn assert_body(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    trace(g, CLS_ASSERT.get(), |g| dvd_pp(g, c.clone()))?;
    // Substitutions may reintroduce large coefficients, so we normalize again afterwards.
    let c = norm(apply_substs(g, norm(c))?);
    if is_unsat(&c) {
        trace(g, CLS_UNSAT.get(), |g| dvd_pp(g, c.clone()))?;
        crate::grind::arith::cutsat::proof::set_inconsistent_safe(g, UnsatProof::dvd(c))?;
        return Ok(());
    }
    if dvd_is_trivial(&c) {
        trace(g, CLS_TRIVIAL.get(), |g| dvd_pp(g, c.clone()))?;
        return Ok(());
    }
    if *c.d() == int(0) {
        // `0 ∣ p` is `p = 0`: the model search assumes `d ≠ 0` for stored constraints.
        let c2 = eq_cnstr(c.p().clone(), EqCnstrProof::of_zero_dvd(c));
        crate::grind::arith::cutsat::eq_cnstr::eq_assert(g, c2)?;
        return Ok(());
    }
    let d1 = c.d().clone();
    let (a1, x, p1) = add_view(g, &c)?;
    if dvd_satisfied(g, c.clone())? == lean_types::lean::data::l_bool::LBool::False {
        reset_assignment_from(g, x.clone())?;
    }
    let stored = stored_dvd(g, &x)?;
    if let Some(c2) = stored.get().cloned() {
        let d2 = c2.d().clone();
        let (a2, _, p2) = add_view(g, &c2)?;
        let ext = gcd_ext(&a1.mul(&d2), &a2.mul(&d1));
        let d = ext.fst().clone();
        let (alpha, beta) = (ext.snd().fst().clone(), ext.snd().snd().clone());
        // `d = α*a₁*d₂ + β*a₂*d₁ = gcd (a₁*d₂) (a₂*d₁)`, and two implied constraints:
        // `d₁*d₂ ∣ d*x + α*d₂*p₁ + β*d₁*p₂` and `d ∣ a₂*p₁ - a₁*p₂`.
        let alpha_d2_p1 = poly_ops::mul(p1.clone(), &alpha.mul(&d2));
        let beta_d1_p2 = poly_ops::mul(p2.clone(), &beta.mul(&d1));
        let combine = dvd_cnstr(
            d1.mul(&d2),
            Poly::add(
                d.clone(),
                x.clone(),
                poly_ops::combine(alpha_d2_p1, beta_d1_p2),
            ),
            DvdCnstrProof::solve_combine(c.clone(), c2.clone()),
        );
        set_dvd(g, &x, LOption::none())?;
        assert(g, combine)?;
        let a2_p1 = poly_ops::mul(p1, &a2);
        let a1_p2 = poly_ops::mul(p2, &a1.neg());
        let elim = dvd_cnstr(
            d,
            poly_ops::combine(a2_p1, a1_p2),
            DvdCnstrProof::solve_elim(c, c2),
        );
        assert(g, elim)
    } else {
        let c = super::util::dvd_mark_stored(g, c)?;
        trace(g, CLS_STORE.get(), |g| dvd_pp(g, c.clone()))?;
        poly_update_occs(g, c.p().clone())?;
        set_dvd(g, &x, LOption::some(c))
    }
}

/// `DvdCnstr.assertCore c` (private): the polynomial normalized by the commutative ring
/// solver first, when it applies.
fn assert_core(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<()> {
    let r = super::util::poly_norm_comm_ring_q(g, c.p().clone())?;
    match r.get() {
        Some(r) => {
            let (re, rest) = (r.fst().clone(), r.snd());
            let (rp, p) = (rest.fst().clone(), rest.snd().clone());
            let d = c.d().clone();
            assert(g, dvd_cnstr(d, p, DvdCnstrProof::comm_ring_norm(c, re, rp)))
        }
        None => assert(g, c),
    }
}

// ----- the propagators

/// `reportIssue! "non-linear divisibility constraint found{indentExpr e}"` (when `verbose`).
fn report_non_linear(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    report_issue(
        g,
        crate::m!(
            "non-linear divisibility constraint found",
            crate::core::rt::message::indent_expr(e)
        ),
    )
}

/// `mkOfEqFalseCore e (← mkEqFalseProof e)`.
fn eq_false_fact(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    let h = crate::grind::goal_types::mk_eq_false_proof(g, e.clone())?;
    Ok(crate::meta::app_builder::exports::mk_of_eq_false_core_e(
        e.clone(),
        h,
    ))
}

/// `propagateIntDvd e`.
pub fn propagate_int_dvd(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let ei = crate::meta::scoped::exports::instantiate_mvars_if_mvar_app(meta(g), e.clone())?;
    let (head, args) = spine(&ei);
    let Some([_, inst, a, b]) = app_of(&head, &args, DVD.get(), 4) else {
        return Ok(());
    };
    if !crate::meta::inst_testers::exports::int_s_is_inst_dvd_int(meta(g), inst.clone())? {
        return Ok(());
    }
    let d = crate::meta::lit_values::exports::get_int_value_q(meta(g), a.clone())?;
    let Some(d) = d.get().cloned() else {
        return report_non_linear(g, e);
    };
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        let p = super::var::to_poly(g, b.clone())?;
        assert_core(g, dvd_cnstr(d, p, DvdCnstrProof::core(e.clone())))
    } else if crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
        let h = eq_false_fact(g, e)?;
        let fact = apps(
            konst(OF_NOT_DVD.get()),
            [a.clone(), b.clone(), eager_refl_bool_true(), h],
        );
        crate::grind::simp::push_new_fact(g, fact, Nat::small(0)).map(drop)
    } else {
        Ok(())
    }
}

/// `propagateNatDvd e`.
pub fn propagate_nat_dvd(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let (head, args) = spine(e);
    let Some([_, inst, d0, a]) = app_of(&head, &args, DVD.get(), 4) else {
        return Ok(());
    };
    if !crate::meta::inst_testers::exports::nat_s_is_inst_dvd_nat(meta(g), inst.clone())? {
        return Ok(());
    }
    let d = crate::meta::lit_values::exports::get_nat_value_q(meta(g), d0)?;
    let Some(d) = d.get().cloned() else {
        return report_non_linear(g, e);
    };
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        let r1 = super::nat::nat_to_int(g, d0.clone())?;
        let r2 = super::nat::nat_to_int(g, a.clone())?;
        let (d_prime, h1) = (r1.fst().clone(), r1.snd().clone());
        let (a_prime, h2) = (r2.fst().clone(), r2.snd().clone());
        let generation = crate::grind::goal_types::get_generation(g, e)?;
        let e_prime = super::norm::to_linear_expr(g, a_prime.clone(), generation)?;
        let p = poly_ops::expr_norm(&e_prime);
        let thm = apps(
            konst(NAT_TO_INT_OF_DVD.get()),
            [d0.clone(), a.clone(), d_prime, a_prime, h1, h2],
        );
        let h = DvdCnstrProof::core_of_nat(e.clone(), thm, d.clone(), e_prime);
        assert_core(g, dvd_cnstr(d.to_int(), p, h))
    } else if crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
        let h = eq_false_fact(g, e)?;
        let fact = apps(konst(EMOD_POS_OF_NOT_DVD.get()), [d0.clone(), a.clone(), h]);
        crate::grind::simp::push_new_fact(g, fact, Nat::small(0)).map(drop)
    } else {
        Ok(())
    }
}

/// `propagateDvd e`: `∣` on `Nat` or `Int`, when `lia` is on.
pub fn propagate_dvd(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    if !config(g).lia() {
        return Ok(());
    }
    let ei = crate::meta::scoped::exports::instantiate_mvars_if_mvar_app(meta(g), e.clone())?;
    let (head, args) = spine(&ei);
    let Some([ty, _, _, _]) = app_of(&head, &args, DVD.get(), 4) else {
        return Ok(());
    };
    if is_const_of(ty, NAT.get()) {
        propagate_nat_dvd(g, e)
    } else {
        propagate_int_dvd(g, e)
    }
}

/// `DvdCnstr.applyEq`'s C entry signature (its `#[lean_export]` attribute).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.applyEq", boxed)]
pub fn entry_apply_eq(
    g: &mut GoalM<'_>,
    a: &Int,
    x: Nat,
    c1: EqCnstr,
    b: &Int,
    c2: DvdCnstr,
) -> Res<DvdCnstr> {
    apply_eq(g, a, &x, &c1, b, &c2)
}

/// `propagateIntDvd`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.propagateIntDvd", boxed)]
pub fn entry_propagate_int_dvd(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    propagate_int_dvd(g, &e)
}

/// `propagateNatDvd`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.propagateNatDvd", boxed)]
pub fn entry_propagate_nat_dvd(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    propagate_nat_dvd(g, &e)
}

/// `propagateDvd`'s C entry signature.
#[lean_obj::builtin_grind_propagator(
    "Dvd.dvd",
    decl = "Lean.Meta.Grind.Arith.Cutsat.propagateDvd",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Cutsat/DvdCnstr.lean:158",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.propagateDvd", boxed)]
pub fn entry_propagate_dvd(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    propagate_dvd(g, &e)
}
