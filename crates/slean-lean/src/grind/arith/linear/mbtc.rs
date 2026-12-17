//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/MBTC.lean`, its `mbtc`: the
//! generic model-based theory combination over linarith's models (whose callbacks,
//! `hasTheoryVar`, `isInterpreted` and `eqAssignment`, are in `model.rs`).
//!
//! Safe code over the `GoalM` handle; entries from export!.

// v4.37 builds leave out this module's functions that only held ports reach (spec 036 FR4).
#![cfg_attr(slean_non_default_abi, allow(unused_imports, dead_code))]
use crate::grind::arith::linear::model;
use crate::grind::handles::Res;
use lean_types::lean::expr::Expr;
use lean_types::monad::GoalM;

struct LinearCtx;

impl crate::grind::mbtc::MbtcCtx for LinearCtx {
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

/// `mbtc`: model-based theory combination over linarith's models.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mbtc", boxed)]
pub fn mbtc(g: &mut GoalM<'_>) -> Res<bool> {
    crate::grind::mbtc::mbtc_with(g, &LinearCtx)
}
