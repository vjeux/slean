//! Port of Lean v4.36.0's `src/kernel/instantiate.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): `Expr.instantiate`, `instantiate1`, `instantiateRev`, `instantiateRange` and
//! `instantiateRevRange`, which substitute loose bound variables.

use super::crosscheck;
use super::loose_bvars::lift_loose_bvars;
use super::obj::*;
use super::replace::replace;
use crate::abi::internal_panic;
use slean_rt::lean::*;

/// `bvar_idx(m) - n` as a `Nat` (C++ `vidx - nat(n)`).
fn nat_sub(idx: &ObjRef, n: usize) -> ObjRef {
    // SAFETY: `idx` is a `Nat`; `lean_nat_sub` borrows both arguments.
    unsafe {
        let n = lean_usize_to_nat(n);
        let r = lean_nat_sub(idx.raw(), n);
        lean_dec(n);
        ObjRef::from_owned(r)
    }
}

/// The small value of a `Nat`, if it is one (C++ `nat::is_small`, `get_small_value`).
#[inline]
fn small_nat(n: &ObjRef) -> Option<usize> {
    if n.is_scalar() {
        Some(lean_unbox(n.raw()))
    } else {
        None
    }
}

/// C++ `instantiate(a, s, n, subst)` (used by `instantiate1`): `subst` has `n` entries,
/// substituted for loose bound variables `s .. s+n`.
pub fn instantiate(a: &Expr, s: u32, subst: &[&Expr]) -> Expr {
    let n = subst.len() as u32;
    if s >= a.loose_bvar_range() || n == 0 {
        return a.clone();
    }
    replace(a, |m, offset| {
        let s1 = s.wrapping_add(offset);
        if s1 < s {
            return Some(m.clone()); // overflow, vidx can't be >= max unsigned
        }
        if s1 >= m.loose_bvar_range() {
            return Some(m.clone()); // m has no loose bound variables with idx >= s1
        }
        if m.kind() == ExprKind::BVar {
            let vidx = m.bvar_idx();
            // C++ compares the `nat` with an `unsigned`: a big number is larger.
            let ge = small_nat(vidx).is_none_or(|v| v >= s1 as usize);
            if ge {
                let h = s1.wrapping_add(n);
                let lt_h = small_nat(vidx).is_some_and(|v| v < h as usize);
                if h < s1 || lt_h {
                    let v = small_nat(vidx).unwrap();
                    return Some(lift_loose_bvars(subst[v - s1 as usize], 0, offset));
                } else {
                    return Some(mk_bvar(&nat_sub(vidx, n as usize)));
                }
            }
        }
        None
    })
}

/// `Expr.instantiate1` (`lean_expr_instantiate1`): `a` and `e` borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_instantiate1(
    a0: *mut lean_object,
    e0: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call(
        "lean_expr_instantiate1",
        || {
            // SAFETY: borrowed `Expr`s.
            let a = unsafe { Expr::borrow(&a0) };
            if !a.has_loose_bvars() {
                a.clone().into_raw()
            } else {
                let e = unsafe { Expr::borrow(&e0) };
                instantiate(a, 0, &[e]).into_raw()
            }
        },
        // SAFETY: `F2` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F2>("lean_expr_instantiate1").map(|f| f(a0, e0)) },
    )
}

/// C++ `lean_expr_instantiate_core`: `subst[0..n]` replaces loose bound variables `0..n`
/// (`bvar i` at depth `d` gets `subst[i - d]`); `rev` reverses the order (`instantiateRev`).
fn instantiate_core(
    a0: *mut lean_object,
    subst: &[*mut lean_object],
    rev: bool,
) -> *mut lean_object {
    // SAFETY: `a0` is a borrowed `Expr`; the substitution entries are borrowed `Expr`s.
    let a = unsafe { Expr::borrow(&a0) };
    let n = subst.len();
    // `instantiate` also returns early on an empty substitution; `instantiateRev` does not.
    if !a.has_loose_bvars() || (!rev && n == 0) {
        return a.clone().into_raw();
    }
    let r = replace(a, |m, offset| {
        if offset >= m.loose_bvar_range() {
            return Some(m.clone()); // m has no loose bound variables with idx >= offset
        }
        if m.kind() == ExprKind::BVar {
            let vidx = m.bvar_idx();
            let ge = small_nat(vidx).is_none_or(|v| v >= offset as usize);
            if ge {
                let h = (offset as usize).wrapping_add(n);
                let small = small_nat(vidx);
                if h < offset as usize || small.is_some_and(|v| v < h) {
                    let v = small.unwrap();
                    let i = if rev {
                        n - (v - offset as usize) - 1
                    } else {
                        v - offset as usize
                    };
                    // SAFETY: a borrowed entry of the substitution array.
                    let s = unsafe { Expr::borrow(&subst[i]) };
                    return Some(lift_loose_bvars(s, 0, offset));
                } else {
                    return Some(mk_bvar(&nat_sub(vidx, n)));
                }
            }
        }
        None
    });
    r.into_raw()
}

/// The entries `begin..end` of a Lean `Array`, as a slice of borrowed pointers.
unsafe fn array_slice<'a>(
    arr: *mut lean_object,
    begin: usize,
    end: usize,
) -> &'a [*mut lean_object] {
    unsafe { std::slice::from_raw_parts(lean_array_cptr(arr).add(begin), end - begin) }
}

/// The range checks of `lean_expr_instantiate_range`/`_rev_range`.
fn check_range(
    begin: *mut lean_object,
    end: *mut lean_object,
    size: usize,
    msg: &std::ffi::CStr,
) -> (usize, usize) {
    if !lean_is_scalar(begin) || !lean_is_scalar(end) {
        internal_panic(msg);
    }
    let (b, e) = (lean_unbox(begin), lean_unbox(end));
    if b > e || e > size {
        internal_panic(msg);
    }
    (b, e)
}

type F2 = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;
type F4 = unsafe extern "C" fn(
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
) -> *mut lean_object;

/// `Expr.instantiate` (`lean_expr_instantiate`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_instantiate(
    a: *mut lean_object,
    subst: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call(
        "lean_expr_instantiate",
        // SAFETY: `subst` is a borrowed `Array Expr`.
        || {
            instantiate_core(
                a,
                unsafe { array_slice(subst, 0, lean_array_size(subst)) },
                false,
            )
        },
        // SAFETY: `F2` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F2>("lean_expr_instantiate").map(|f| f(a, subst)) },
    )
}

/// `Expr.instantiateRange` (`lean_expr_instantiate_range`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_instantiate_range(
    a: *mut lean_object,
    begin: *mut lean_object,
    end: *mut lean_object,
    subst: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call(
        "lean_expr_instantiate_range",
        || {
            // SAFETY: `subst` is a borrowed `Array Expr`.
            let size = unsafe { lean_array_size(subst) };
            let (b, e) = check_range(begin, end, size, c"invalid range for Expr.instantiateRange");
            instantiate_core(a, unsafe { array_slice(subst, b, e) }, false)
        },
        // SAFETY: `F4` is the C++ signature; arguments borrowed.
        || unsafe {
            crosscheck::original::<F4>("lean_expr_instantiate_range")
                .map(|f| f(a, begin, end, subst))
        },
    )
}

/// `Expr.instantiateRev` (`lean_expr_instantiate_rev`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_instantiate_rev(
    a: *mut lean_object,
    subst: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call(
        "lean_expr_instantiate_rev",
        // SAFETY: `subst` is a borrowed `Array Expr`.
        || {
            instantiate_core(
                a,
                unsafe { array_slice(subst, 0, lean_array_size(subst)) },
                true,
            )
        },
        // SAFETY: `F2` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F2>("lean_expr_instantiate_rev").map(|f| f(a, subst)) },
    )
}

/// `Expr.instantiateRevRange` (`lean_expr_instantiate_rev_range`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_instantiate_rev_range(
    a: *mut lean_object,
    begin: *mut lean_object,
    end: *mut lean_object,
    subst: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call(
        "lean_expr_instantiate_rev_range",
        || {
            // SAFETY: `subst` is a borrowed `Array Expr`.
            let size = unsafe { lean_array_size(subst) };
            let (b, e) = check_range(
                begin,
                end,
                size,
                c"invalid range for Expr.instantiateRevRange",
            );
            instantiate_core(a, unsafe { array_slice(subst, b, e) }, true)
        },
        // SAFETY: `F4` is the C++ signature; arguments borrowed.
        || unsafe {
            crosscheck::original::<F4>("lean_expr_instantiate_rev_range")
                .map(|f| f(a, begin, end, subst))
        },
    )
}
