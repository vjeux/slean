//! Port of Lean v4.36.0's `src/kernel/abstract.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): `Expr.abstract` and `abstractRange`, which replace free variables or
//! metavariables by loose bound variables (the inverse of `instantiate`).

use super::crosscheck;
use super::obj::*;
use super::replace::replace;
use slean_rt::lean::*;

/// C++ `lean_expr_abstract_core`: the first `n` entries of the array `subst` (fvars or mvars,
/// outermost first) become loose bound variables. `e0` and `subst` borrowed.
fn abstract_core(e0: *mut lean_object, n: usize, subst: *mut lean_object) -> Expr {
    // SAFETY: a borrowed `Expr`.
    let e = unsafe { Expr::borrow(&e0) };
    if !e.has_fvar() && !e.has_mvar() {
        return e.clone();
    }
    replace(e, |m, offset| {
        if !m.has_fvar() && !m.has_mvar() {
            return Some(m.clone()); // m contains no free/meta variables
        }
        let fv = m.kind() == ExprKind::FVar;
        let mv = m.kind() == ExprKind::MVar;
        if fv || mv {
            let mut i = n;
            while i > 0 {
                i -= 1;
                // SAFETY: `i < n <= size(subst)`; entries are borrowed `Expr`s.
                let v = unsafe { Expr::borrow(&*lean_array_cptr(subst).add(i)) };
                let same = |a: &ObjRef, b: &ObjRef| unsafe { lean_name_eq(a.raw(), b.raw()) != 0 };
                if (fv && v.kind() == ExprKind::FVar && same(v.fvar_name(), m.fvar_name()))
                    || (mv && v.kind() == ExprKind::MVar && same(v.mvar_name(), m.mvar_name()))
                {
                    // SAFETY: a small natural number.
                    let idx = unsafe {
                        ObjRef::from_owned(lean_usize_to_nat(offset as usize + n - i - 1))
                    };
                    return Some(mk_bvar(&idx));
                }
            }
            return None;
        }
        None
    })
}

type F2 = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;
type F3 =
    unsafe extern "C" fn(*mut lean_object, *mut lean_object, *mut lean_object) -> *mut lean_object;

/// `Expr.abstractRange` (`lean_expr_abstract_range`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_abstract_range(
    e: *mut lean_object,
    n: *mut lean_object,
    subst: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call(
        "lean_expr_abstract_range",
        || {
            // SAFETY: `subst` is a borrowed `Array Expr`.
            let size = unsafe { lean_array_size(subst) };
            let n_ = if !lean_is_scalar(n) {
                size
            } else {
                lean_unbox(n).min(size)
            };
            abstract_core(e, n_, subst).into_raw()
        },
        // SAFETY: `F3` is the C++ signature; arguments borrowed.
        || unsafe {
            crosscheck::original::<F3>("lean_expr_abstract_range").map(|f| f(e, n, subst))
        },
    )
}

/// `Expr.abstract` (`lean_expr_abstract`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_abstract(
    e: *mut lean_object,
    subst: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call(
        "lean_expr_abstract",
        // SAFETY: `subst` is a borrowed `Array Expr`.
        || abstract_core(e, unsafe { lean_array_size(subst) }, subst).into_raw(),
        // SAFETY: `F2` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F2>("lean_expr_abstract").map(|f| f(e, subst)) },
    )
}
