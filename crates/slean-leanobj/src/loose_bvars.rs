//! Port of the loose bound variable functions of Lean v4.36.0's `src/kernel/expr.cpp`
//! (Copyright Microsoft Corporation, Apache 2.0): `Expr.hasLooseBVar`, `lowerLooseBVars` and
//! `liftLooseBVars`.

use crate::for_each::for_each_offset;
use crate::obj::*;
use crate::replace::replace_keeping;
use lean_obj::{Nat, Value};

/// `bvar_idx(e) >= k` for a `Nat` index (a big number is larger).
#[inline]
fn idx_ge(idx: &ObjRef, k: u32) -> bool {
    idx.unbox().is_none_or(|v| v >= k as usize)
}

/// `bvar_idx(e) + d` or `- d` as a new `Nat`.
fn idx_offset(idx: &ObjRef, d: u32, add: bool) -> ObjRef {
    let (i, d) = (Nat::cast_ref(idx), Nat::from_u64(u64::from(d)));
    if add {
        Nat::add(i, &d)
    } else {
        Nat::sub(i, &d)
    }
    .into_obj()
}

/// C++ `has_loose_bvar(e, i)`.
pub fn has_loose_bvar(e: &Expr, i: u32) -> bool {
    if !e.has_loose_bvars() {
        return false;
    }
    let mut found = false;
    for_each_offset(e, |e, offset| {
        if found {
            return false; // already found
        }
        let n_i = i.wrapping_add(offset);
        if n_i < i {
            return false; // overflow, vidx can't be >= max unsigned
        }
        let en = ExprNode::of(e);
        if n_i >= en.loose_bvar_range() {
            return false; // e has no loose bound variables with idx >= n_i
        }
        if en.kind == ExprKind::BVar {
            let vidx = &en.fields[0];
            if vidx.unbox() == Some(n_i as usize) {
                found = true;
            }
        }
        true // continue search
    });
    found
}

/// The subterms lower's and lift's callbacks return unchanged: no loose bound variable at or
/// above `s + offset` (or that sum overflows).
fn keep_below(s: u32) -> impl Fn(&Expr, u32) -> bool {
    move |e, offset| {
        let s1 = s.wrapping_add(offset);
        s1 < s || s1 >= e.loose_bvar_range()
    }
}

/// C++ `lower_loose_bvars(e, s, d)`: loose bound variables `>= s` move down by `d`.
pub fn lower_loose_bvars(e: &Expr, s: u32, d: u32) -> Expr {
    if d == 0 || s >= e.loose_bvar_range() {
        return e.clone();
    }
    replace_keeping(e, keep_below(s), |e, offset| {
        let s1 = s.wrapping_add(offset);
        if s1 < s {
            return Some(e.clone()); // overflow, vidx can't be >= max unsigned
        }
        let en = ExprNode::of(e);
        if s1 >= en.loose_bvar_range() {
            return Some(e.clone()); // e has no loose bound variables with idx >= s1
        }
        if en.kind == ExprKind::BVar && idx_ge(&en.fields[0], s1) {
            Some(mk_bvar(&idx_offset(&en.fields[0], d, false)))
        } else {
            None
        }
    })
}

/// C++ `lift_loose_bvars(e, s, d)`: loose bound variables `>= s` move up by `d`.
pub fn lift_loose_bvars(e: &Expr, s: u32, d: u32) -> Expr {
    if d == 0 || s >= e.loose_bvar_range() {
        return e.clone();
    }
    replace_keeping(e, keep_below(s), |e, offset| {
        let s1 = s.wrapping_add(offset);
        if s1 < s {
            return Some(e.clone()); // overflow, vidx can't be >= max unsigned
        }
        let en = ExprNode::of(e);
        if s1 >= en.loose_bvar_range() {
            return Some(e.clone()); // e has no loose bound variables with idx >= s1
        }
        // C++ compares with `s + offset`, which is `s1`.
        if en.kind == ExprKind::BVar && idx_ge(&en.fields[0], s1) {
            Some(mk_bvar(&idx_offset(&en.fields[0], d, true)))
        } else {
            None
        }
    })
}

// The C entries' functions (slean-frontend's `native fn` lines name them, and Rust callers call
// them directly instead of through lean-calls). Up to v4.36 C++ takes indices as `unsigned`, so a
// `Nat` index past 32 bits is truncated; from v4.37 as `size_t` (lean4#12746, spec 036 FR2).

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
    if s >= e.loose_bvar_range() {
        return e.clone();
    }
    let d = Nat::from_u64(d as u64);
    replace_keeping(e, keep_below(s), |e, offset| {
        let s1 = s.wrapping_add(offset);
        if s1 < s {
            return Some(e.clone());
        }
        let en = ExprNode::of(e);
        if s1 >= en.loose_bvar_range() {
            return Some(e.clone());
        }
        if en.kind == ExprKind::BVar && idx_ge(&en.fields[0], s1) {
            Some(mk_bvar(
                &Nat::add(Nat::cast_ref(&en.fields[0]), &d).into_obj(),
            ))
        } else {
            None
        }
    })
}
