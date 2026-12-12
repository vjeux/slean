//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Main.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the built-in downward propagators of `≤` and `<` into the
//! cutsat and linarith solvers. Their registrations stay Lean's initializers, which bind the
//! ported functions.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use crate::handles::Res;
use lean_calls::lean::meta::tactic::grind::arith::cutsat::le_cnstr::propagate_le as cutsat_propagate_le;
use lean_calls::lean::meta::tactic::grind::arith::linear::ineq_cnstr::propagate_ineq;
use lean_calls::lean::meta::tactic::grind::types::{is_eq_false, is_eq_true};
use lean_types::lean::expr::Expr;
use lean_types::monad::GoalM;

/// `propagateLE` (`↓LE.le`): a `≤` known true or false goes to cutsat and linarith.
#[lean_obj::builtin_grind_propagator(
    "LE.le",
    decl = "Lean.Meta.Grind.Arith.propagateLE",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Main.lean:15",
    down
)]
pub fn propagate_le(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if is_eq_true(g, e.clone())? {
        cutsat_propagate_le(g, e.clone(), true)?;
        propagate_ineq(g, e, true)?;
    } else if is_eq_false(g, e.clone())? {
        cutsat_propagate_le(g, e.clone(), false)?;
        propagate_ineq(g, e, false)?;
    }
    Ok(())
}

/// `propagateLT` (`↓LT.lt`): a `<` known true or false goes to linarith.
#[lean_obj::builtin_grind_propagator(
    "LT.lt",
    decl = "Lean.Meta.Grind.Arith.propagateLT",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Main.lean:23",
    down
)]
pub fn propagate_lt(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if is_eq_true(g, e.clone())? {
        propagate_ineq(g, e, true)?;
    } else if is_eq_false(g, e.clone())? {
        propagate_ineq(g, e, false)?;
    }
    Ok(())
}
