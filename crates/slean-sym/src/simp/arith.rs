//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Arith.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0), its `Nat` relation simproc (`simpNatRel`: `a + (k+1) = 0`,
//! `0 = a + (k+1)`, `0 ≤ a`, `a + (k+1) ≤ 0` decided).
//!
//! `simpArith` runs the monad-generic `Arith.normalize?` and stays Lean's. Safe code over
//! lean-types handles; its C entries are generated (`ports.txt`, `gen/exports.rs`).

use crate::expr_match::safe::{app_of, spine};
use crate::lit_values::get_nat_value;
use crate::name;
use crate::simp::simp_m::{Res, mk_app_n, mk_const, sym};
use crate::sym_m::{get_false_expr, get_true_expr};
use lean_calls::lean::expr::mk_raw_nat_lit;
use lean_obj::Nat;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::simp::simp_m::Result as SResult;
use lean_types::monad::SimpM;
use lean_types::prelude::*;

name! {
    EQ = "Eq",
    LE = "LE.le",
    HADD = "HAdd.hAdd",
    NAT = "Nat",
    ADD_SUCC_EQ_ZERO_EQ_FALSE = "Lean.Grind.Nat.add_succ_eq_zero_eq_false",
    ZERO_EQ_ADD_SUCC_EQ_FALSE = "Lean.Grind.Nat.zero_eq_add_succ_eq_false",
    ZERO_LE_EQ_TRUE = "Lean.Grind.Nat.zero_le_eq_true",
    ADD_SUCC_LE_ZERO_EQ_FALSE = "Lean.Grind.Nat.add_succ_le_zero_eq_false",
}

/// `isNatAddSucc? e` (private): `(a, k - 1)` for `e = a + k` with a numeral `k > 0`.
fn is_nat_add_succ_q(e: &Expr) -> Option<(Expr, Nat)> {
    let (f, args) = spine(e);
    let [_, _, _, _, a, k] = app_of(&f, &args, HADD.get(), 6)? else {
        return None;
    };
    let k = get_nat_value(k)?;
    if k.is_zero() {
        None
    } else {
        Some((a.clone(), k.sub(&Nat::small(1))))
    }
}

/// `isNatZero e` (private).
fn is_nat_zero(e: &Expr) -> bool {
    get_nat_value(e).is_some_and(|n| n.is_zero())
}

/// `e` is the constant `Nat` (`let .const ``Nat _ := α`).
fn is_nat_const(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == NAT.get())
}

/// `simpNatRel e`.
pub fn simp_nat_rel(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let (f, args) = spine(&e);
    if let Some([alpha, lhs, rhs]) = app_of(&f, &args, EQ.get(), 3) {
        if !is_nat_const(alpha) {
            return Ok(SResult::rfl(false, false));
        }
        if is_nat_zero(rhs) {
            if let Some((a, k)) = is_nat_add_succ_q(lhs) {
                let fl = get_false_expr(sym(d))?;
                let h = mk_app_n(
                    mk_const(ADD_SUCC_EQ_ZERO_EQ_FALSE.get(), vec![]),
                    vec![a, mk_raw_nat_lit(k)],
                );
                return Ok(SResult::step(fl, h, true, false));
            }
        } else if is_nat_zero(lhs)
            && let Some((a, k)) = is_nat_add_succ_q(rhs)
        {
            let fl = get_false_expr(sym(d))?;
            let h = mk_app_n(
                mk_const(ZERO_EQ_ADD_SUCC_EQ_FALSE.get(), vec![]),
                vec![a, mk_raw_nat_lit(k)],
            );
            return Ok(SResult::step(fl, h, true, false));
        }
        return Ok(SResult::rfl(false, false));
    }
    if let Some([alpha, _, lhs, rhs]) = app_of(&f, &args, LE.get(), 4) {
        if !is_nat_const(alpha) {
            return Ok(SResult::rfl(false, false));
        }
        if is_nat_zero(lhs) {
            let t = get_true_expr(sym(d))?;
            let h = Expr::app(mk_const(ZERO_LE_EQ_TRUE.get(), vec![]), rhs.clone());
            return Ok(SResult::step(t, h, true, false));
        } else if is_nat_zero(rhs)
            && let Some((a, k)) = is_nat_add_succ_q(lhs)
        {
            let fl = get_false_expr(sym(d))?;
            let h = mk_app_n(
                mk_const(ADD_SUCC_LE_ZERO_EQ_FALSE.get(), vec![]),
                vec![a, mk_raw_nat_lit(k)],
            );
            return Ok(SResult::step(fl, h, true, false));
        }
        return Ok(SResult::rfl(false, false));
    }
    Ok(SResult::rfl(false, false))
}
