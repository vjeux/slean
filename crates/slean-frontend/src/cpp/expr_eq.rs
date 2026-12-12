//! C exports of the functions of Lean v4.36.0's `src/kernel/expr_eq_fn.cpp` ported in
//! [`slean_leanobj::expr_eq`] (arguments borrowed).

use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_expr_eqv(a: &Expr, b: &Expr) -> bool = slean_leanobj::expr_eq::expr_eqv;
    native fn lean_expr_equal(a: &Expr, b: &Expr) -> bool = slean_leanobj::expr_eq::expr_equal;
}
