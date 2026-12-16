//! C exports of the functions of Lean v4.36.0's `src/kernel/expr_eq_fn.cpp` ported in
//! [`slean_leanobj::expr_eq`] (arguments borrowed).

use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_expr_eqv(a: &Expr, b: &Expr) -> bool = slean_leanobj::expr_eq::expr_eqv;
    native fn lean_expr_equal(a: &Expr, b: &Expr) -> bool = slean_leanobj::expr_eq::expr_equal;
}

// v4.37's budgeted equality (`Expr.eqvBudgeted`/`equalBudgeted`, a `BaseIO LBool` whose C
// function takes no world and returns the `LBool`), ported in
// [`slean_leanobj::expr_eq_budgeted`].
slean_version::if_ge_4_37! {
    lean_obj::export! {
        native fn lean_expr_eqv_budgeted(a: &Expr, b: &Expr, budget: usize) -> u8 = slean_leanobj::expr_eq_budgeted::expr_eqv_budgeted;
        native fn lean_expr_equal_budgeted(a: &Expr, b: &Expr, budget: usize) -> u8 = slean_leanobj::expr_eq_budgeted::expr_equal_budgeted;
    }
}
