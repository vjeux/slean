//! C exports of the functions of Lean v4.36.0's `src/kernel/instantiate.cpp` ported in
//! [`slean_leanobj::instantiate`] (arguments borrowed), cross-checked against the C++ originals
//! under `SLEAN_CROSSCHECK`.

use lean_obj::{LArray, Nat, Value};
use slean_leanobj::crosscheck::{self, ExportShape};
use slean_leanobj::instantiate::{check_range, instantiate, instantiate_core};
use slean_leanobj::obj::{Expr, ExprExt};

lean_obj::export! {
    native fn lean_expr_instantiate1(a: &Expr, e: &Expr) -> Expr = crate::cpp::instantiate::instantiate1;
    native fn lean_expr_instantiate(a: &Expr, subst: &LArray<Expr>) -> Expr = crate::cpp::instantiate::instantiate_all;
    native fn lean_expr_instantiate_range(a: &Expr, begin: &Nat, end: &Nat, subst: &LArray<Expr>) -> Expr = crate::cpp::instantiate::instantiate_range;
    native fn lean_expr_instantiate_rev(a: &Expr, subst: &LArray<Expr>) -> Expr = crate::cpp::instantiate::instantiate_rev;
    native fn lean_expr_instantiate_rev_range(a: &Expr, begin: &Nat, end: &Nat, subst: &LArray<Expr>) -> Expr = crate::cpp::instantiate::instantiate_rev_range;
}

/// `Expr.instantiate1 a e`.
pub fn instantiate1(a: &Expr, e: &Expr) -> Expr {
    crosscheck::borrowed_object_call(
        "lean_expr_instantiate1",
        ExportShape::DiffFrom(a.obj()),
        &[a.obj(), e.obj()],
        || {
            if !a.has_loose_bvars() {
                a.clone()
            } else {
                instantiate(a, 0, &[e])
            }
        },
    )
}

/// `Expr.instantiate a subst`.
pub fn instantiate_all(a: &Expr, subst: &LArray<Expr>) -> Expr {
    crosscheck::borrowed_object_call(
        "lean_expr_instantiate",
        ExportShape::DiffFrom(a.obj()),
        &[a.obj(), subst.as_obj()],
        || instantiate_core(a, subst.as_slice(), false),
    )
}

/// `Expr.instantiateRange a begin end subst`.
pub fn instantiate_range(a: &Expr, begin: &Nat, end: &Nat, subst: &LArray<Expr>) -> Expr {
    crosscheck::borrowed_object_call(
        "lean_expr_instantiate_range",
        ExportShape::DiffFrom(a.obj()),
        &[a.obj(), begin.as_obj(), end.as_obj(), subst.as_obj()],
        || {
            let s = subst.as_slice();
            let (b, e) = check_range(
                begin,
                end,
                s.len(),
                c"invalid range for Expr.instantiateRange",
            );
            instantiate_core(a, &s[b..e], false)
        },
    )
}

/// `Expr.instantiateRev a subst`.
pub fn instantiate_rev(a: &Expr, subst: &LArray<Expr>) -> Expr {
    crosscheck::borrowed_object_call(
        "lean_expr_instantiate_rev",
        ExportShape::DiffFrom(a.obj()),
        &[a.obj(), subst.as_obj()],
        || instantiate_core(a, subst.as_slice(), true),
    )
}

/// `Expr.instantiateRevRange a begin end subst`.
pub fn instantiate_rev_range(a: &Expr, begin: &Nat, end: &Nat, subst: &LArray<Expr>) -> Expr {
    crosscheck::borrowed_object_call(
        "lean_expr_instantiate_rev_range",
        ExportShape::DiffFrom(a.obj()),
        &[a.obj(), begin.as_obj(), end.as_obj(), subst.as_obj()],
        || {
            let s = subst.as_slice();
            let (b, e) = check_range(
                begin,
                end,
                s.len(),
                c"invalid range for Expr.instantiateRevRange",
            );
            instantiate_core(a, &s[b..e], true)
        },
    )
}
