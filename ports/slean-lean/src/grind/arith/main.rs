//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Main.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the built-in downward propagators of `≤` and `<` into the
//! cutsat and linarith solvers, and of disjunctions into cutsat's hulls. Their registrations stay
//! Lean's initializers, which bind the ported functions.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::grind::handles::Res;
use lean_types::lean::expr::Expr;
use lean_types::monad::GoalM;

/// `propagateLE` (`↓LE.le`): a `≤` known true or false goes to cutsat and linarith.
#[lean_obj::builtin_grind_propagator(
    "LE.le",
    decl = "Lean.Meta.Grind.Arith.propagateLE",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Main.lean:16",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.propagateLE", boxed)]
pub fn propagate_le(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        crate::grind::arith::cutsat::le_cnstr::propagate_le(g, e.clone(), true)?;
        crate::grind::arith::linear::ineq_cnstr::propagate_ineq(g, e, true)?;
    } else if crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
        crate::grind::arith::cutsat::le_cnstr::propagate_le(g, e.clone(), false)?;
        crate::grind::arith::linear::ineq_cnstr::propagate_ineq(g, e, false)?;
    }
    Ok(())
}

/// `propagateOrHull` (`↓Or`, new in Lean v4.37): a disjunction known true gives cutsat its hull
/// constraints.
#[lean_obj::builtin_grind_propagator(
    "Or",
    decl = "Lean.Meta.Grind.Arith.propagateOrHull",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Main.lean:24",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.propagateOrHull", boxed)]
pub fn propagate_or_hull(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        crate::grind::arith::cutsat::or_hull::assert_or_hull(g, e)?;
    }
    Ok(())
}

/// `propagateLT` (`↓LT.lt`): a `<` known true or false goes to linarith.
#[lean_obj::builtin_grind_propagator(
    "LT.lt",
    decl = "Lean.Meta.Grind.Arith.propagateLT",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Main.lean:28",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.propagateLT", boxed)]
pub fn propagate_lt(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        crate::grind::arith::linear::ineq_cnstr::propagate_ineq(g, e, true)?;
    } else if crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
        crate::grind::arith::linear::ineq_cnstr::propagate_ineq(g, e, false)?;
    }
    Ok(())
}
