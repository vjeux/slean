//! Port of Lean v4.36.0's `src/kernel/instantiate.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): `Expr.instantiate`, `instantiate1`, `instantiateRev`, `instantiateRange` and
//! `instantiateRevRange`, which substitute loose bound variables.

use crate::abi::internal_panic;
use crate::loose_bvars::lift_loose_bvars;
use crate::obj::*;
use crate::replace::replace;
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

/// C++ `lean_expr_instantiate_core`: `subst[0..n]` replaces loose bound variables `0..n`
/// (`bvar i` at depth `d` gets `subst[i - d]`); `rev` reverses the order (`instantiateRev`).
pub fn instantiate_core(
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
pub unsafe fn array_slice<'a>(
    arr: *mut lean_object,
    begin: usize,
    end: usize,
) -> &'a [*mut lean_object] {
    unsafe { std::slice::from_raw_parts(lean_array_cptr(arr).add(begin), end - begin) }
}

/// The range checks of `lean_expr_instantiate_range`/`_rev_range`.
pub fn check_range(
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

fn refs(s: &[Expr]) -> Vec<&Expr> {
    s.iter().collect()
}

/// C++ `apply_beta_rec`: `e` is taken by value like in the C++, which keeps the same
/// references alive while it instantiates.
fn apply_beta_rec(e: Expr, i: usize, rev_args: &[Expr], preserve_data: bool, zeta: bool) -> Expr {
    let num_rev_args = rev_args.len();

    let fallback = |e: &Expr| {
        let n = num_rev_args - i;
        mk_rev_app(
            &instantiate(e, 0, &refs(&rev_args[n..n + i])),
            &rev_args[..n],
        )
    };
    match e.kind() {
        ExprKind::Lambda => {
            if i + 1 < num_rev_args {
                apply_beta_rec(
                    e.binding_body().clone(),
                    i + 1,
                    rev_args,
                    preserve_data,
                    zeta,
                )
            } else {
                instantiate(e.binding_body(), 0, &refs(rev_args))
            }
        }
        ExprKind::Let => {
            if zeta && i < num_rev_args {
                let body = instantiate(e.let_body(), 0, &[e.let_value()]);
                apply_beta_rec(body, i, rev_args, preserve_data, zeta)
            } else {
                fallback(&e)
            }
        }
        ExprKind::MData => {
            if preserve_data {
                fallback(&e)
            } else {
                apply_beta_rec(e.mdata_expr().clone(), i, rev_args, preserve_data, zeta)
            }
        }
        _ => fallback(&e),
    }
}

/// C++ `apply_beta(f, num_rev_args, rev_args, preserve_data, zeta)` (`src/kernel/instantiate.cpp`):
/// `f` applied to the arguments `rev_args` (in reverse order), beta-reducing (and zeta-reducing
/// `let`s when `zeta`) as long as `f` is a lambda.
pub fn apply_beta(f: Expr, rev_args: &[Expr], preserve_data: bool, zeta: bool) -> Expr {
    if rev_args.is_empty() {
        return f;
    }
    apply_beta_rec(f, 0, rev_args, preserve_data, zeta)
}
