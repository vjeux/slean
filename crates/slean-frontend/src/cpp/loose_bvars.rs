//! C exports of the loose bound variable functions of Lean's `src/kernel/expr.cpp` ported in
//! [`slean_leanobj::loose_bvars`] (arguments borrowed). Up to v4.36 the C++ takes the indices as
//! `unsigned`, so a `Nat` index past 32 bits is truncated; from v4.37 as `size_t` (lean4#12746).

use lean_obj::{Nat, Value};
use slean_leanobj::loose_bvars::{has_loose_bvar, lift_loose_bvars, lower_loose_bvars};
use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_expr_has_loose_bvar(e: &Expr, i: &Nat) -> bool = crate::cpp::loose_bvars::has_loose_bvar_at;
    native fn lean_expr_lower_loose_bvars(e: &Expr, s: &Nat, d: &Nat) -> Expr = crate::cpp::loose_bvars::lower;
    native fn lean_expr_lift_loose_bvars(e: &Expr, s: &Nat, d: &Nat) -> Expr = crate::cpp::loose_bvars::lift;
}

/// Whether the target keeps an index's high bits (v4.37's `size_t`), not truncating it to 32.
fn wide() -> bool {
    slean_version::TARGET.minor() >= 37
}

/// The index as the C++ takes it: truncated to 32 bits up to v4.36; from v4.37 `None` past 32
/// bits, where no expression's loose bound variable range reaches (the call is then the identity).
fn narrow(v: usize) -> Option<u32> {
    if wide() {
        u32::try_from(v).ok()
    } else {
        Some(v as u32)
    }
}

/// `Expr.hasLooseBVar e i` (false for a big `i`).
pub fn has_loose_bvar_at(e: &Expr, i: &Nat) -> bool {
    i.as_obj()
        .unbox()
        .and_then(narrow)
        .is_some_and(|i| has_loose_bvar(e, i))
}

/// `Expr.lowerLooseBVars e s d` (`e` itself for big arguments or `s < d`).
pub fn lower(e: &Expr, s: &Nat, d: &Nat) -> Expr {
    match (s.as_obj().unbox(), d.as_obj().unbox()) {
        (Some(s), Some(d)) if s >= d => match (narrow(s), narrow(d)) {
            (Some(s), Some(d)) => lower_loose_bvars(e, s, d),
            _ => e.clone(),
        },
        _ => e.clone(),
    }
}

/// `Expr.liftLooseBVars e s d` (`e` itself for big arguments).
pub fn lift(e: &Expr, s: &Nat, d: &Nat) -> Expr {
    match (s.as_obj().unbox(), d.as_obj().unbox()) {
        (Some(s), Some(d)) => match (narrow(s), narrow(d)) {
            (Some(s), Some(d)) => lift_loose_bvars(e, s, d),
            (None, _) => e.clone(),
            (Some(s), None) => lift_wide(e, s, d),
        },
        _ => e.clone(),
    }
}

/// v4.37's `lift_loose_bvars(e, s, d)` for a shift `d` past 32 bits: the loose bound variables
/// `>= s` move up by `d`, their indices as big `Nat`s.
fn lift_wide(e: &Expr, s: u32, d: usize) -> Expr {
    use slean_leanobj::obj::*;
    if s >= e.loose_bvar_range() {
        return e.clone();
    }
    let d = Nat::from_u64(d as u64);
    slean_leanobj::replace::replace(e, |e, offset| {
        let s1 = s.wrapping_add(offset);
        if s1 < s || s1 >= e.loose_bvar_range() {
            return Some(e.clone());
        }
        let idx = e.bvar_idx();
        if e.kind() == ExprKind::BVar && idx.unbox().is_none_or(|v| v >= s1 as usize) {
            Some(mk_bvar(&Nat::add(Nat::cast_ref(idx), &d).into_obj()))
        } else {
            None
        }
    })
}
