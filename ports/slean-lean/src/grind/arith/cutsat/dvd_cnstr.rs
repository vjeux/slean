//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/DvdCnstr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's divisibility constraints `d ∣ p`.
//! It normalizes them, substitutes solved variables, asserts them (combining two constraints
//! on the same variable), and propagates `∣` facts on `Int` and `Nat` from the core. The constraints and the rules that make one of others
//! are the engine's ([`slean_meta_arena::grind::cutsat`]); they stand in the goal's state as [`super::store`] says.

use super::eq_cnstr::eq_assert;
use super::known::{Dvd, Eqn, Given, Known, dvd, eqn, normal};
use super::proof::set_inconsistent;
use super::store::{change, read};
use super::util::{
    dvd_is_trivial, dvd_pp, dvd_satisfied, dvd_unexpected, eq_pp, find_var_to_subst, get_var,
    inconsistent, mark_stored, poly_norm_comm_ring, poly_update_occs, reset_assignment_from,
};
use crate::grind::handles::{Res, called, config, meta, report_issue, trace, with_inc_rec_depth};
use crate::grind::util::apps;
use crate::meta::inst_testers;
use crate::sym::expr_match::safe::{app_of, is_const_of, spine};
use lean_obj::{Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::DvdCnstr;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_base::number::{Integer, Natural};
use slean_init::arith::init::data::int::linear::normalized;
use slean_meta_arena::grind::cutsat::beats;
use slean_meta_arena::grind::cutsat::cnstr::{
    DvdWhy, EqWhy, Unsat, Why, dvd_apply_eq, dvd_bmod_coeffs, dvd_norm, dvd_solved,
};

names! {
    CLS_SUBST = "grind.debug.lia.subst";
    CLS_ASSERT = "grind.lia.assert";
    CLS_UNSAT = "grind.lia.assert.unsat";
    CLS_TRIVIAL = "grind.lia.assert.trivial";
    CLS_STORE = "grind.lia.assert.store";
    DVD = "Dvd.dvd";
    NAT = "Nat";
    OF_NOT_DVD = "Int.Internal.Linear.of_not_dvd";
    NAT_TO_INT_OF_DVD = "Nat.ToInt.of_dvd";
    EMOD_POS_OF_NOT_DVD = "Nat.emod_pos_of_not_dvd";
}

/// `mkConst n` (no universe levels).
fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

/// `eagerReflBoolTrue` (Lean/Expr.lean), the compiled constant.
fn eager_refl_bool_true() -> Expr {
    Expr::cast_ref(lean_glue::globals::EAGER_REFL_BOOL_TRUE.get()).clone()
}

/// `DvdCnstr.bmodCoeffs c`: the coefficients of `c.p` modulo `c.d`, by balanced residues, `c.p` first multiplied by the inverse of its leading
/// coefficient where that has one.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.bmodCoeffs")]
pub fn bmod_coeffs(c: DvdCnstr) -> DvdCnstr {
    Known::on_dvd(&c, dvd_bmod_coeffs)
}

/// `DvdCnstr.applyEq a x c₁ b c₂`: `x` eliminated from `c₂` (coefficient `b`) with the
/// equation `c₁` (coefficient `a`).
pub(super) fn apply_eq(
    g: &mut GoalM<'_>,
    a: &Integer,
    x: &Natural,
    c1: &Eqn,
    b: &Integer,
    c2: Dvd,
) -> Res<Dvd> {
    trace(g, CLS_SUBST.get(), |g| {
        let v = get_var(g, x)?;
        let p1 = eq_pp(g, &c1.p)?;
        let p2 = dvd_pp(g, &c2.d, &c2.p)?;
        Ok(crate::m!(v, ", ", p1, ", ", p2))
    })?;
    called(beats::applied(c2.p.terms().len(), c1.p.terms().len()));
    Ok(dvd_apply_eq(a, x, c1, b, c2))
}

/// `DvdCnstr.applySubsts c`: `applyEq` while the polynomial has a variable to substitute.
fn apply_substs(g: &mut GoalM<'_>, c: Dvd) -> Res<Dvd> {
    with_inc_rec_depth(g, |g| {
        let Some((b, x, c1)) = find_var_to_subst(g, &c.p)? else {
            return Ok(c);
        };
        let a = c1.p.coeff(&x);
        let c = apply_eq(g, &a, &x, &c1, &b, c)?;
        apply_substs(g, c)
    })
}

/// `DvdCnstr.assert c`.
pub(super) fn assert(g: &mut GoalM<'_>, c: Dvd) -> Res<()> {
    with_inc_rec_depth(g, |g| assert_body(g, c))
}

fn assert_body(g: &mut GoalM<'_>, c: Dvd) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    called(beats::DVD);
    trace(g, CLS_ASSERT.get(), |g| dvd_pp(g, &c.d, &c.p))?;
    // (what comes in for a variable may have large coefficients again)
    let c = normal(apply_substs(g, normal(c, dvd_norm))?, dvd_norm);
    if c.p.is_unsat_dvd(&c.d) {
        trace(g, CLS_UNSAT.get(), |g| dvd_pp(g, &c.d, &c.p))?;
        return set_inconsistent(g, Unsat::Dvd(c));
    }
    if dvd_is_trivial(&c.d, &c.p) {
        return trace(g, CLS_TRIVIAL.get(), |g| dvd_pp(g, &c.d, &c.p));
    }
    if c.d.is_zero() {
        // `0 ∣ p` is `p = 0`: the model search assumes `d ≠ 0` for stored constraints.
        return eq_assert(g, eqn(c.p.clone(), EqWhy::OfZeroDvd(c)));
    }
    let Some((_, x, _)) = c.p.split() else {
        return dvd_unexpected(g, &c.d, &c.p);
    };
    let x = x.clone();
    if dvd_satisfied(g, &c.d, &c.p)? == LBool::False {
        reset_assignment_from(g, &x)?;
    }
    called(beats::dvd_kept(c.p.terms().len()));
    if let Some(c2) = read(g, |s| s.dvds.get(&x).cloned())? {
        let Some((combined, elim)) = dvd_solved(&c, &c2) else {
            return dvd_unexpected(g, &c2.d, &c2.p);
        };
        change(g, |s| s.dvds.set(&x, None))?;
        assert(g, combined)?;
        assert(g, elim())
    } else {
        let c = mark_stored(g, c)?;
        trace(g, CLS_STORE.get(), |g| dvd_pp(g, &c.d, &c.p))?;
        poly_update_occs(g, &c.p)?;
        change(g, |s| s.dvds.set(&x, Some(c)))
    }
}

/// `DvdCnstr.assertCore c` (private): the polynomial normalized by the commutative ring
/// solver first, when it applies.
fn assert_core(g: &mut GoalM<'_>, c: Dvd) -> Res<()> {
    let c = match poly_norm_comm_ring(g, &c.p)? {
        Some(((e, rp), p)) => {
            let (d, ring) = (c.d.clone(), Given::Ring(e, rp));
            dvd(d, p, DvdWhy::Common(Why::CommRingNorm(c, ring)))
        }
        None => c,
    };
    assert(g, c)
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
    if !inst_testers::is_inst(meta(g), &inst_testers::int::DVD, inst) {
        return Ok(());
    }
    let d = crate::meta::lit_values::exports::get_int_value_q(meta(g), a.clone())?;
    let Some(d) = d.get().cloned() else {
        return report_non_linear(g, e);
    };
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        let p = super::var::to_poly(g, b.clone())?;
        let why = DvdWhy::Common(Why::Given(Given::Core(e.clone())));
        assert_core(g, dvd((&d).into(), p, why))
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
    if !inst_testers::is_inst(meta(g), &inst_testers::nat::DVD, inst) {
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
        let p = normalized(&e_prime);
        let thm = apps(
            konst(NAT_TO_INT_OF_DVD.get()),
            [d0.clone(), a.clone(), d_prime, a_prime, h1, h2],
        );
        let (e, d, a) = (e.clone(), Natural::from(&d), e_prime);
        let k = Integer::from(d.clone());
        let given = Given::DvdOfNat { e, thm, d, a };
        assert_core(g, dvd(k, p, DvdWhy::Common(Why::Given(given))))
    } else if crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
        let h = eq_false_fact(g, e)?;
        let fact = apps(konst(EMOD_POS_OF_NOT_DVD.get()), [d0.clone(), a.clone(), h]);
        crate::grind::simp::push_new_fact(g, fact, Nat::small(0)).map(drop)
    } else {
        Ok(())
    }
}

/// `propagateDvd e`: `∣` on `Nat` or `Int`, when `lia` is on.
#[lean_obj::builtin_grind_propagator(
    "Dvd.dvd",
    decl = "Lean.Meta.Grind.Arith.Cutsat.propagateDvd",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Cutsat/DvdCnstr.lean:158",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.propagateDvd", boxed)]
pub fn propagate_dvd(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if !config(g).lia() {
        return Ok(());
    }
    let ei = crate::meta::scoped::exports::instantiate_mvars_if_mvar_app(meta(g), e.clone())?;
    let (head, args) = spine(&ei);
    let Some([ty, _, _, _]) = app_of(&head, &args, DVD.get(), 4) else {
        return Ok(());
    };
    if is_const_of(ty, NAT.get()) {
        propagate_nat_dvd(g, &e)
    } else {
        propagate_int_dvd(g, &e)
    }
}
