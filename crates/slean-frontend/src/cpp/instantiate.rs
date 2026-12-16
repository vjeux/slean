//! C exports of the functions of Lean v4.36.0's `src/kernel/instantiate.cpp` ported in
//! [`slean_leanobj::instantiate`] (arguments borrowed).

use lean_obj::{LArray, Nat};
use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_expr_instantiate1(a: &Expr, e: &Expr) -> Expr = slean_leanobj::instantiate::instantiate1;
    native fn lean_expr_instantiate(a: &Expr, subst: &LArray<Expr>) -> Expr = slean_leanobj::instantiate::instantiate_all;
    native fn lean_expr_instantiate_range(a: &Expr, begin: &Nat, end: &Nat, subst: &LArray<Expr>) -> Expr = slean_leanobj::instantiate::instantiate_range;
    native fn lean_expr_instantiate_rev(a: &Expr, subst: &LArray<Expr>) -> Expr = slean_leanobj::instantiate::instantiate_rev;
    native fn lean_expr_instantiate_rev_range(a: &Expr, begin: &Nat, end: &Nat, subst: &LArray<Expr>) -> Expr = slean_leanobj::instantiate::instantiate_rev_range;
}
