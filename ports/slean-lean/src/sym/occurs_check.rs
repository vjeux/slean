//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/OccursCheck.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `occursCheck mvarId e`, the `SymM` counterpart of `Lean.occursCheck`.
//! It skips the subterms without metavariables, and uses pointer equality to visit each shared
//! subterm once: its cost is `O(1)` for ground terms, and linear in the number of subterms of `e`
//! containing metavariables otherwise.
//!
//! Safe code over lean-types handles; its C entries are generated (by its `#[lean_export]`
//! attributes).

use crate::data::vocab::expr::has_expr_mvar;
use crate::meta::basic::MetaOps;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::monad::SymM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// The subterms `occursIn` visited, by pointer (`Std.HashSet ExprPtr`), kept alive while the set
/// holds their addresses.
#[derive(Default)]
struct Visited {
    addrs: slean_base::hash::table::FxHashSet<usize>,
    keep: Vec<Expr>,
}

/// An assigned value of `mvarId'` that `occursIn` follows: its assignment, or its delayed
/// assignment's pending metavariable.
fn assigned_value(s: &mut SymM<'_>, mvar_id: &MVarId) -> Option<Expr> {
    use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi as _;
    s.inner_mut().with_mctx_ref(|mctx| {
        if let Some(v) = crate::meta::meta_basic::mctx_expr_assignment(mctx, mvar_id) {
            return Some(v.clone());
        }
        crate::meta::meta_basic::mctx_delayed_assignment(mctx, mvar_id)
            .map(|d| Expr::mvar(d.mvar_id_pending().clone()))
    })
}

/// `occursIn mvarId e` (private): `mvarId` occurs in `e`, through assignments and delayed
/// assignments.
fn occurs_in(s: &mut SymM<'_>, mvar_id: &MVarId, e: &Expr, visited: &mut Visited) -> Res<bool> {
    if !has_expr_mvar(e) {
        return Ok(false);
    }
    if let ExprView::Mvar { mvar_id: m2 } = e.view() {
        if m2 == mvar_id {
            return Ok(true);
        }
        return match assigned_value(s, m2) {
            Some(v) => occurs_in(s, mvar_id, &v, visited),
            None => Ok(false),
        };
    }
    let addr = e.obj().addr();
    if visited.addrs.contains(&addr) {
        return Ok(false);
    }
    visited.addrs.insert(addr);
    visited.keep.push(e.clone());
    Ok(match e.view() {
        ExprView::App { r#fn, arg } => {
            occurs_in(s, mvar_id, r#fn, visited)? || occurs_in(s, mvar_id, arg, visited)?
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => occurs_in(s, mvar_id, binder_type, visited)? || occurs_in(s, mvar_id, body, visited)?,
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            occurs_in(s, mvar_id, r#type, visited)?
                || occurs_in(s, mvar_id, value, visited)?
                || occurs_in(s, mvar_id, body, visited)?
        }
        ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
            occurs_in(s, mvar_id, expr, visited)?
        }
        _ => false,
    })
}

/// `occursCheck mvarId e`: `mvarId` does **not** occur in `e`, directly or indirectly, through
/// assignments and delayed assignments.
pub fn occurs_check(s: &mut SymM<'_>, mvar_id: &MVarId, e: &Expr) -> Res<bool> {
    if !has_expr_mvar(e) {
        return Ok(true);
    }
    Ok(!occurs_in(s, mvar_id, e, &mut Visited::default())?)
}

/// The export of `occursCheck mvarId e`.
#[lean_obj::lean_export("Lean.Meta.Sym.occursCheck", boxed)]
pub fn entry_occurs_check(s: &mut SymM<'_>, mvar_id: &MVarId, e: Expr) -> Res<bool> {
    occurs_check(s, mvar_id, &e)
}
