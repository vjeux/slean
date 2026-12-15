//! C exports of the functions of Lean v4.36.0's `src/library/expr_lt.cpp` ported in
//! [`slean_leanobj::expr_lt`] (arguments borrowed).

use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_expr_quick_lt(a: &Expr, b: &Expr) -> bool = slean_leanobj::expr_lt::quick_lt;
    native fn lean_expr_lt(a: &Expr, b: &Expr) -> bool = slean_leanobj::expr_lt::lt;
}
