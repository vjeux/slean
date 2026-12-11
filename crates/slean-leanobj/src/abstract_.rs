//! Port of Lean v4.36.0's `src/kernel/abstract.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): `Expr.abstract` and `abstractRange`, which replace free variables or
//! metavariables by loose bound variables (the inverse of `instantiate`).

use crate::obj::*;
use crate::replace::replace;
use slean_rt::lean::*;

/// C++ `lean_expr_abstract_core`: the first `n` entries of the array `subst` (fvars or mvars,
/// outermost first) become loose bound variables. `e0` and `subst` borrowed.
pub unsafe fn abstract_core(e0: *mut lean_object, n: usize, subst: *mut lean_object) -> Expr {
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
