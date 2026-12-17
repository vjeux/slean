//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/MBTC.lean`, its `mbtc`: the
//! generic model-based theory combination over cutsat's model (whose callbacks, `hasTheoryVar`,
//! `isInterpreted` and `eqAssignment`, are in `model.rs`).
//!
//! Safe code over the `GoalM` handle; entries from export!.

use crate::grind::arith::cutsat::model;
use crate::grind::handles::Res;
use lean_types::lean::expr::Expr;
use lean_types::monad::GoalM;

struct CutsatCtx;

impl crate::grind::mbtc::MbtcCtx for CutsatCtx {
    fn is_interpreted(&self, g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
        model::is_interpreted(g, e.clone())
    }
    fn has_theory_var(&self, g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
        model::has_theory_var(g, e.clone())
    }
    fn eq_assignment(&self, g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<bool> {
        model::eq_assignment(g, a.clone(), b.clone())
    }
}

/// `mbtc`: model-based theory combination over cutsat's model.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.mbtc", boxed)]
pub fn mbtc(g: &mut GoalM<'_>) -> Res<bool> {
    crate::grind::mbtc::mbtc_with(g, &CutsatCtx)
}
