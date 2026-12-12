//! Port of the loose bound variable functions of Lean v4.36.0's `src/kernel/expr.cpp`
//! (Copyright Microsoft Corporation, Apache 2.0): `Expr.hasLooseBVar`, `lowerLooseBVars` and
//! `liftLooseBVars`.

use crate::for_each::for_each_offset;
use crate::obj::*;
use crate::replace::replace;
use slean_rt::lean::*;

/// `bvar_idx(e) >= k` for a `Nat` index (a big number is larger).
#[inline]
fn idx_ge(idx: &ObjRef, k: u32) -> bool {
    !idx.is_scalar() || lean_unbox(idx.raw()) >= k as usize
}

/// `bvar_idx(e) + d` or `- d` as a new `Nat`.
fn idx_offset(idx: &ObjRef, d: u32, add: bool) -> ObjRef {
    // SAFETY: `idx` is a `Nat`; the arithmetic borrows its arguments.
    unsafe {
        let d = lean_unsigned_to_nat(d);
        let r = if add {
            lean_nat_add(idx.raw(), d)
        } else {
            lean_nat_sub(idx.raw(), d)
        };
        lean_dec(d);
        ObjRef::from_owned(r)
    }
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
        if n_i >= e.loose_bvar_range() {
            return false; // e has no loose bound variables with idx >= n_i
        }
        if e.kind() == ExprKind::BVar {
            let vidx = e.bvar_idx();
            if vidx.is_scalar() && lean_unbox(vidx.raw()) == n_i as usize {
                found = true;
            }
        }
        true // continue search
    });
    found
}

/// C++ `lower_loose_bvars(e, s, d)`: loose bound variables `>= s` move down by `d`.
pub fn lower_loose_bvars(e: &Expr, s: u32, d: u32) -> Expr {
    if d == 0 || s >= e.loose_bvar_range() {
        return e.clone();
    }
    replace(e, |e, offset| {
        let s1 = s.wrapping_add(offset);
        if s1 < s {
            return Some(e.clone()); // overflow, vidx can't be >= max unsigned
        }
        if s1 >= e.loose_bvar_range() {
            return Some(e.clone()); // e has no loose bound variables with idx >= s1
        }
        if e.kind() == ExprKind::BVar && idx_ge(e.bvar_idx(), s1) {
            Some(mk_bvar(&idx_offset(e.bvar_idx(), d, false)))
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
    replace(e, |e, offset| {
        let s1 = s.wrapping_add(offset);
        if s1 < s {
            return Some(e.clone()); // overflow, vidx can't be >= max unsigned
        }
        if s1 >= e.loose_bvar_range() {
            return Some(e.clone()); // e has no loose bound variables with idx >= s1
        }
        // C++ compares with `s + offset`, which is `s1`.
        if e.kind() == ExprKind::BVar && idx_ge(e.bvar_idx(), s1) {
            Some(mk_bvar(&idx_offset(e.bvar_idx(), d, true)))
        } else {
            None
        }
    })
}
