//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/CheckResult.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the order `.none < .progress < .propagated < .closed` of
//! satisfiability-check results. The derived `BEq`, `Inhabited` and `Repr` instances and the
//! constructor eliminators stay Lean's.
//!
//! Safe code over lean-types; its C entries are generated (by its `#[lean_export]` attributes).

use lean_types::lean::meta::tactic::grind::check_result::CheckResult;

/// The constructor's position in the order.
fn rank(r: CheckResult) -> u8 {
    match r {
        CheckResult::None => 0,
        CheckResult::Progress => 1,
        CheckResult::Propagated => 2,
        CheckResult::Closed => 3,
    }
}

/// `CheckResult.lt r₁ r₂`.
#[lean_obj::lean_export("Lean.Meta.Grind.CheckResult.lt", boxed, repr(x0 = u8, x1 = u8))]
pub fn lt(r1: CheckResult, r2: CheckResult) -> bool {
    rank(r1) < rank(r2)
}

/// `CheckResult.le r₁ r₂`: `r₁ == r₂ || r₁.lt r₂`.
#[lean_obj::lean_export("Lean.Meta.Grind.CheckResult.le", boxed, repr(x0 = u8, x1 = u8))]
pub fn le(r1: CheckResult, r2: CheckResult) -> bool {
    rank(r1) <= rank(r2)
}

/// `CheckResult.join r₁ r₂`: the larger of the two.
#[lean_obj::lean_export("Lean.Meta.Grind.CheckResult.join", boxed, repr(x0 = u8, x1 = u8), ret_repr = u8)]
pub fn join(r1: CheckResult, r2: CheckResult) -> CheckResult {
    if rank(r1) < rank(r2) { r2 } else { r1 }
}
