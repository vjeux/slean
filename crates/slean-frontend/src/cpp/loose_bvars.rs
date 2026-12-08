//! Port of the loose bound variable functions of Lean v4.36.0's `src/kernel/expr.cpp`
//! (Copyright Microsoft Corporation, Apache 2.0): `Expr.hasLooseBVar`, `lowerLooseBVars` and
//! `liftLooseBVars`.

use super::crosscheck;
use super::for_each::for_each_offset;
use super::obj::*;
use super::replace::replace;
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

/// `Expr.hasLooseBVar` (`lean_expr_has_loose_bvar`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_has_loose_bvar(e: *mut lean_object, i: *mut lean_object) -> u8 {
    let r = if !lean_is_scalar(i) {
        0
    } else {
        // SAFETY: a borrowed `Expr`. C++ passes the index as `unsigned`.
        has_loose_bvar(unsafe { Expr::borrow(&e) }, lean_unbox(i) as u32) as u8
    };
    if crosscheck::enabled() {
        type F = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> u8;
        if let Some(f) = unsafe { crosscheck::original::<F>("lean_expr_has_loose_bvar") } {
            let c = unsafe { f(e, i) };
            crosscheck::check(
                "lean_expr_has_loose_bvar",
                format_args!("{e:p}, {i:p}"),
                r,
                c,
            );
        }
    }
    r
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

type F3 =
    unsafe extern "C" fn(*mut lean_object, *mut lean_object, *mut lean_object) -> *mut lean_object;

/// `Expr.lowerLooseBVars` (`lean_expr_lower_loose_bvars`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_lower_loose_bvars(
    e: *mut lean_object,
    s: *mut lean_object,
    d: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call(
        "lean_expr_lower_loose_bvars",
        || {
            // SAFETY: a borrowed `Expr`.
            let e_ref = unsafe { Expr::borrow(&e) };
            if !lean_is_scalar(s) || !lean_is_scalar(d) || lean_unbox(s) < lean_unbox(d) {
                e_ref.clone().into_raw()
            } else {
                lower_loose_bvars(e_ref, lean_unbox(s) as u32, lean_unbox(d) as u32).into_raw()
            }
        },
        // SAFETY: `F3` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F3>("lean_expr_lower_loose_bvars").map(|f| f(e, s, d)) },
    )
}

/// `Expr.liftLooseBVars` (`lean_expr_lift_loose_bvars`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_lift_loose_bvars(
    e: *mut lean_object,
    s: *mut lean_object,
    d: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call(
        "lean_expr_lift_loose_bvars",
        || {
            // SAFETY: a borrowed `Expr`.
            let e_ref = unsafe { Expr::borrow(&e) };
            if !lean_is_scalar(s) || !lean_is_scalar(d) {
                e_ref.clone().into_raw()
            } else {
                lift_loose_bvars(e_ref, lean_unbox(s) as u32, lean_unbox(d) as u32).into_raw()
            }
        },
        // SAFETY: `F3` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F3>("lean_expr_lift_loose_bvars").map(|f| f(e, s, d)) },
    )
}
