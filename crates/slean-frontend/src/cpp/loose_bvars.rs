//! C exports of the loose bound variable functions of Lean v4.36.0's `src/kernel/expr.cpp`
//! ported in [`slean_leanobj::loose_bvars`] (arguments borrowed), cross-checked against the C++
//! originals under `SLEAN_CROSSCHECK`.

use lean_obj::{Nat, Value};
use slean_leanobj::crosscheck::{self, ExportShape};
use slean_leanobj::loose_bvars::{has_loose_bvar, lift_loose_bvars, lower_loose_bvars};
use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_expr_has_loose_bvar(e: &Expr, i: &Nat) -> bool = crate::cpp::loose_bvars::has_loose_bvar_at;
    native fn lean_expr_lower_loose_bvars(e: &Expr, s: &Nat, d: &Nat) -> Expr = crate::cpp::loose_bvars::lower;
    native fn lean_expr_lift_loose_bvars(e: &Expr, s: &Nat, d: &Nat) -> Expr = crate::cpp::loose_bvars::lift;
}

/// `Expr.hasLooseBVar e i` (false for a big `i`).
pub fn has_loose_bvar_at(e: &Expr, i: &Nat) -> bool {
    crosscheck::borrowed_bool_call("lean_expr_has_loose_bvar", e.obj(), i.as_obj(), || {
        i.as_obj()
            .unbox()
            .is_some_and(|i| has_loose_bvar(e, i as u32))
    })
}

/// `Expr.lowerLooseBVars e s d` (`e` itself for big arguments or `s < d`).
pub fn lower(e: &Expr, s: &Nat, d: &Nat) -> Expr {
    crosscheck::borrowed_object_call(
        "lean_expr_lower_loose_bvars",
        ExportShape::DiffFrom(e.obj()),
        &[e.obj(), s.as_obj(), d.as_obj()],
        || match (s.as_obj().unbox(), d.as_obj().unbox()) {
            (Some(s), Some(d)) if s >= d => lower_loose_bvars(e, s as u32, d as u32),
            _ => e.clone(),
        },
    )
}

/// `Expr.liftLooseBVars e s d` (`e` itself for big arguments).
pub fn lift(e: &Expr, s: &Nat, d: &Nat) -> Expr {
    crosscheck::borrowed_object_call(
        "lean_expr_lift_loose_bvars",
        ExportShape::DiffFrom(e.obj()),
        &[e.obj(), s.as_obj(), d.as_obj()],
        || match (s.as_obj().unbox(), d.as_obj().unbox()) {
            (Some(s), Some(d)) => lift_loose_bvars(e, s as u32, d as u32),
            _ => e.clone(),
        },
    )
}
