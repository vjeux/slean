//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Inv.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the ring solver's invariants, checked when
//! `grind.debug` is set.
//!
//! Safe code over lean-types handles; entries from export!.

use super::eq_cnstr::panic_goal;
use super::ring_m::{get_comm_ring_state, get_prime};
use super::types::{poly_derivation_p, ring_m_run};
use crate::handles::{Res, grind};
use slean_init::tactics::init::grind::ring::comm_solver::is_sorted;
use lean_containers::{PersistentArrayExt, PersistentHashMapExt, TreeSetExt};
use lean_obj::{Nat, Value};
use lean_types::init::grind::ring::comm_solver::{Poly, PolyView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::DiseqCnstr;
use lean_types::monad::{GoalM, RingM};
use lean_types::prelude::*;
use slean_sym::arith::poly::{poly_check_coeffs, poly_check_no_unit_mon};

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
    slean_version::if_4_35! { if true { return held_4_35_check_vars(m).map(drop); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    let s =
        crate::arith::comm_ring::types::comm_ring_state_to_ring(&get_comm_ring_state(m)?).clone();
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
        match var.to_small().and_then(|i| vars.get(i)) {
            Some(expr2) => {
                let same = expr.ptr_eq(expr2);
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
        PersistentArrayExt::size(&vars) == num,
        &private("checkVars"),
        23,
        2,
        "s.vars.size == num\n\n",
    )
}

/// `checkPoly p` (private): `p` is sorted, its coefficients and monomials normalized, and not a
/// constant.
pub fn check_poly(m: &mut RingM<'_>, p: &Poly) -> Res<()> {
    let d = private("checkPoly");
    assert_at(m, is_sorted(p), &d, 26, 2, "p.isSorted\n  ")?;
    assert_at(m, poly_check_coeffs(p), &d, 27, 2, "p.checkCoeffs\n  ")?;
    assert_at(
        m,
        poly_check_no_unit_mon(p),
        &d,
        28,
        2,
        "p.checkNoUnitMon\n  ",
    )?;
    assert_at(
        m,
        !matches!(p.view(), PolyView::Num { .. }),
        &d,
        29,
        2,
        "!(p matches .num _)\n\n",
    )
}

/// `checkBasis` (private).
pub fn check_basis(m: &mut RingM<'_>) -> Res<()> {
    slean_version::if_4_35! { if true { return held_4_35_check_basis(m).map(drop); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    let basis = get_comm_ring_state(m)?.basis().clone();
    for c in basis.iter() {
        check_poly(m, c.p())?;
    }
    Ok(())
}

/// `checkQueue` (private).
pub fn check_queue(m: &mut RingM<'_>) -> Res<()> {
    slean_version::if_4_35! { if true { return held_4_35_check_queue(m).map(drop); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    let queue = get_comm_ring_state(m)?.queue().clone();
    let cs = queue.foldl(Vec::new(), |mut v, c| {
        v.push(c.clone());
        v
    });
    for c in cs {
        check_poly(m, c.p())?;
    }
    Ok(())
}

/// `checkDiseqs` (private).
pub fn check_diseqs(m: &mut RingM<'_>) -> Res<()> {
    slean_version::if_4_35! { if true { return held_4_35_check_diseqs(m).map(drop); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    let diseqs = PersistentArray::<DiseqCnstr>::cast_ref(get_comm_ring_state(m)?.diseqs()).clone();
    for i in 0..PersistentArrayExt::size(&diseqs) {
        if let Some(c) = diseqs.get(i).cloned() {
            check_poly(m, &poly_derivation_p(c.d()))?;
        }
    }
    Ok(())
}

/// `checkRingInvs` (private).
pub fn check_ring_invs(m: &mut RingM<'_>) -> Res<()> {
    check_vars(m)?;
    check_basis(m)?;
    check_queue(m)?;
    check_diseqs(m)
}

/// `checkInvariants`: every ring's invariants, when `grind.debug` is set.
pub fn check_invariants(g: &mut GoalM<'_>) -> Res<()> {
    if crate::types_misc::is_debug_enabled(grind(g))? {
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
                    "(← getRingId) == ringId\n      ",
                )?;
                check_ring_invs(m)
            })?;
        }
    }
    Ok(())
}

// ---- port-drift --route v4.35: the compiled originals of this file's ports held there ----
slean_version::if_4_35! {
    lean_obj::import! {
        /// `_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Inv.0.Lean.Meta.Grind.Arith.CommRing.checkBasis` on v4.35: its compiled original.
        fn held_4_35_check_basis(m: & mut RingM < '_ >) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Inv_0__Lean_Meta_Grind_Arith_CommRing_checkBasis"(m..11);
        /// `_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Inv.0.Lean.Meta.Grind.Arith.CommRing.checkDiseqs` on v4.35: its compiled original.
        fn held_4_35_check_diseqs(m: & mut RingM < '_ >) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Inv_0__Lean_Meta_Grind_Arith_CommRing_checkDiseqs"(m..11);
        /// `_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Inv.0.Lean.Meta.Grind.Arith.CommRing.checkQueue` on v4.35: its compiled original.
        fn held_4_35_check_queue(m: & mut RingM < '_ >) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Inv_0__Lean_Meta_Grind_Arith_CommRing_checkQueue"(m..11);
        /// `_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Inv.0.Lean.Meta.Grind.Arith.CommRing.checkVars` on v4.35: its compiled original.
        fn held_4_35_check_vars(m: & mut RingM < '_ >) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Inv_0__Lean_Meta_Grind_Arith_CommRing_checkVars"(m..11);
    }
}
// ---- end of port-drift --route v4.35 ----
