//! C exports of the functions of Lean v4.36.0's `src/kernel/expr_eq_fn.cpp` ported in
//! [`slean_leanobj::expr_eq`] (arguments borrowed), cross-checked against the C++ originals
//! under `SLEAN_CROSSCHECK`.

use slean_leanobj::crosscheck;
use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_expr_eqv(a: &Expr, b: &Expr) -> bool = crate::cpp::expr_eq::eqv;
    native fn lean_expr_equal(a: &Expr, b: &Expr) -> bool = crate::cpp::expr_eq::equal;
}

/// `Expr.eqv` (`lean_expr_eqv`): alpha equivalence.
pub fn eqv(a: &Expr, b: &Expr) -> bool {
    crosscheck::borrowed_bool_call("lean_expr_eqv", a.obj(), b.obj(), || {
        slean_leanobj::expr_eq::expr_eqv(a, b)
    })
}

/// `Expr.equal` (`lean_expr_equal`): also compares binder names and infos.
pub fn equal(a: &Expr, b: &Expr) -> bool {
    crosscheck::borrowed_bool_call("lean_expr_equal", a.obj(), b.obj(), || {
        slean_leanobj::expr_eq::expr_equal(a, b)
    })
}
