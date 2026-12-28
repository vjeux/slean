//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Inv.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the ring solver's invariants, checked when
//! `grind.debug` is set.
//!
//! Safe code over lean-types handles; entries from export!.

use super::ring_m::{get_comm_ring, get_prime};
use super::store::read;
use super::types::ring_m_run;
use crate::grind::handles::{Res, grind, panic_goal};
use lean_obj::{Nat, Value};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRingApi as _, RingApi as _,
};
use lean_types::monad::{GoalM, RingM};
use lean_types::prelude::*;
use slean_base::ring::Poly;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.CommRing.Inv";

/// `assert! cond` at `decl`: the panic message when `cond` fails, then `GoalM`'s `default`.
fn assert_at(m: &mut RingM<'_>, cond: bool, decl: &str, line: u32, col: u32, src: &str) -> Res<()> {
    if cond {
        return Ok(());
    }
    panic_goal(
        m.inner_mut(),
        &format!("PANIC at {decl} {MODULE}:{line}:{col}: assertion violation: {src}"),
    )
}

fn private(name: &str) -> String {
    format!("_private.{MODULE}.0.Lean.Meta.Grind.Arith.CommRing.{name}")
}

/// `checkVars` (private): `varMap` and `vars` agree.
pub fn check_vars(m: &mut RingM<'_>) -> Res<()> {
    let s = get_comm_ring(m)?.to_ring().clone();
    let vars = PersistentArray::<Expr>::cast_ref(s.vars()).clone();
    let entries: Vec<(Expr, Nat)> = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.var_map()).foldl(
        Vec::new(),
        |mut v, k, x| {
            v.push((k.expr().clone(), x.clone()));
            v
        },
    );
    let mut num = 0usize;
    for (expr, var) in entries {
        let default = crate::data::vocab::expr_consts::inst_inhabited_expr;
        match crate::data::data::persistent_array::get_elem_q(&vars, &var, default) {
            Some(expr2) => {
                let same = expr.ptr_eq(&expr2);
                assert_at(
                    m,
                    same,
                    &private("checkVars"),
                    19,
                    6,
                    "isSameExpr expr expr'\n    ",
                )?;
            }
            None => {
                super::eq_cnstr::unreachable_at(
                    m.inner_mut(),
                    MODULE,
                    &private("checkVars"),
                    21,
                    6,
                )?;
            }
        }
        num += 1;
    }
    assert_at(
        m,
        *PersistentArrayExt::size(&vars) == Nat::small(num),
        &private("checkVars"),
        23,
        2,
        "s.vars.size == num\n\n",
    )
}

/// `checkPoly p` (private): `p` is sorted, its coefficients and monomials normalized, and not a
/// constant.
fn check_poly(m: &mut RingM<'_>, p: &Poly) -> Res<()> {
    let d = private("checkPoly");
    let checks = [
        (p.is_sorted(), "p.isSorted\n  "),
        (p.check_coeffs(), "p.checkCoeffs\n  "),
        (p.check_no_unit_mon(), "p.checkNoUnitMon\n  "),
        (p.as_num().is_none(), "!(p matches .num _)\n\n"),
    ];
    for (line, (ok, text)) in (26..).zip(checks) {
        assert_at(m, ok, &d, line, 2, text)?;
    }
    Ok(())
}

/// `checkBasis`, `checkQueue` and `checkDiseqs` (private).
fn check_constraints(m: &mut RingM<'_>) -> Res<()> {
    let all: Vec<Poly> = read(m, |s| {
        let eqs = s.basis().iter().chain(s.queue()).map(|c| c.p.clone());
        eqs.chain(s.diseqs().iter().map(|c| c.d.p.clone()))
            .collect()
    })?;
    all.iter().try_for_each(|p| check_poly(m, p))
}

/// `checkRingInvs` (private).
pub fn check_ring_invs(m: &mut RingM<'_>) -> Res<()> {
    check_vars(m)?;
    check_constraints(m)
}

/// `checkInvariants`: every ring's invariants, when `grind.debug` is set.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.checkInvariants", boxed)]
pub fn check_invariants(g: &mut GoalM<'_>) -> Res<()> {
    if crate::grind::types_misc::is_debug_enabled(grind(g))? {
        let n = get_prime(g)?.rings().len();
        for ring_id in 0..n {
            ring_m_run(g, Nat::small(ring_id), |m| {
                let same = *m.ctx().ring_id() == Nat::small(ring_id);
                assert_at(
                    m,
                    same,
                    "Lean.Meta.Grind.Arith.CommRing.checkInvariants",
                    55,
                    6,
                    "( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.CommRing.Inv.3119225764._hygCtx._hyg.60.0 ) == ringId\n      ",
                )?;
                check_ring_invs(m)
            })?;
        }
    }
    Ok(())
}
