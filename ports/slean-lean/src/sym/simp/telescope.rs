//! Port of Lean v4.35.0's `src/Lean/Meta/Sym/Simp/Telescope.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): simplifying the binders of a telescope (`have` values
//! and arrow hypotheses), not its final body.
//!
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes).

use crate::sym::simp::forall::{simp_arrow_telescope, simp_forall_prime};
use crate::sym::simp::have::simp_let_prime;
use crate::sym::simp::lambda::simp_lambda_prime;
use crate::sym::simp::simp_m::Res;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::simp::simp_m::Result as SResult;
use lean_types::monad::SimpM;
use lean_types::prelude::*;

/// `simpTelescope e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpTelescope", boxed)]
pub fn simp_telescope(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    match e.view() {
        ExprView::LetE { .. } => simp_let_prime(
            d,
            &mut |d, b| simp_lambda_prime(d, &mut simp_telescope, &b),
            &e,
        ),
        ExprView::ForallE { .. } => simp_forall_prime(
            d,
            &mut |d, b| simp_arrow_telescope(d, &mut simp_telescope, &b),
            &mut |d, b| simp_lambda_prime(d, &mut simp_telescope, &b),
            &e,
        ),
        _ => Ok(SResult::rfl(false, false)),
    }
}
