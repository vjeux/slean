//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/ToIntInfo.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the symbolic bounds and intervals of a
//! `ToInt` type, and `SymbolicIntInterval.wrap` (the structures are lean-types').
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::handles::{Res, meta, throw_error};
use lean_obj::Int;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::arith::cutsat::to_int_info::SymbolicBoundApi;
use lean_types::lean::meta::tactic::grind::arith::cutsat::to_int_info::{
    SymbolicBound, SymbolicIntInterval, SymbolicIntIntervalView,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;

/// `SymbolicBound.isNumeral b`: its value is a cached numeral.
pub fn bound_is_numeral(b: &SymbolicBound) -> bool {
    b.ival_q().get().is_some()
}

/// `SymbolicIntInterval.isFinite i`: both bounds known (`.co`).
pub fn interval_is_finite(i: &SymbolicIntInterval) -> bool {
    matches!(i.view(), SymbolicIntIntervalView::Co { .. })
}

/// `SymbolicIntInterval.lo? i`.
pub fn interval_lo_q(i: &SymbolicIntInterval) -> Option<SymbolicBound> {
    match i.view() {
        SymbolicIntIntervalView::Co { lo, .. } | SymbolicIntIntervalView::Ci { lo } => {
            Some(lo.clone())
        }
        _ => None,
    }
}

/// `SymbolicIntInterval.hi? i`.
pub fn interval_hi_q(i: &SymbolicIntInterval) -> Option<SymbolicBound> {
    match i.view() {
        SymbolicIntIntervalView::Co { hi, .. } | SymbolicIntIntervalView::Io { hi } => {
            Some(hi.clone())
        }
        _ => None,
    }
}

/// `SymbolicIntInterval.wrap i x`: `x` wrapped into the interval `[lo, hi)` (`(x - lo) % (hi - lo)
/// + lo`, folded when the bounds or `x` are numerals); the unbounded `.ii` leaves `x` as is.
pub fn interval_wrap(g: &mut GoalM<'_>, i: &SymbolicIntInterval, x: Expr) -> Res<Expr> {
    use crate::data::vocab::expr3::{mk_int_add, mk_int_lit, mk_int_mod, mk_int_sub};
    match i.view() {
        SymbolicIntIntervalView::Co { lo, hi } => {
            if let Some(lo2) = lo.ival_q().get() {
                if let Some(hi2) = hi.ival_q().get() {
                    if let Some(x) = crate::meta::lit_values::get_int_value_q(meta(g), &x)? {
                        return Ok(mk_int_lit(&x.sub(lo2).emod(&hi2.sub(lo2)).add(lo2)));
                    } else if *lo2 == Int::from_i64(0) {
                        return Ok(mk_int_mod(x, hi.val().clone()));
                    } else {
                        return Ok(mk_int_add(
                            mk_int_mod(mk_int_sub(x, mk_int_lit(lo2)), mk_int_lit(&hi2.sub(lo2))),
                            mk_int_lit(lo2),
                        ));
                    }
                }
                if *lo2 == Int::from_i64(0) {
                    return Ok(mk_int_mod(x, hi.val().clone()));
                }
            }
            Ok(mk_int_add(
                mk_int_mod(
                    mk_int_sub(x, lo.val().clone()),
                    mk_int_sub(hi.val().clone(), lo.val().clone()),
                ),
                lo.val().clone(),
            ))
        }
        SymbolicIntIntervalView::Ci { .. } => throw_error(
            g,
            crate::m!(
                "`grind` internal error, `.ci` interval support has not been implemented yet"
            ),
        ),
        SymbolicIntIntervalView::Io { .. } => throw_error(
            g,
            crate::m!(
                "`grind` internal error, `.io` interval support has not been implemented yet"
            ),
        ),
        SymbolicIntIntervalView::Ii => Ok(x),
    }
}
