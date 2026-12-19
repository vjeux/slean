//! C exports of the loose bound variable functions of Lean v4.36.0's `src/kernel/expr.cpp`
//! ported in [`slean_leanobj::loose_bvars`] (arguments borrowed).

use lean_obj::Nat;
use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_expr_has_loose_bvar(e: &Expr, i: &Nat) -> bool = slean_leanobj::loose_bvars::has_loose_bvar_at;
    native fn lean_expr_lower_loose_bvars(e: &Expr, s: &Nat, d: &Nat) -> Expr = slean_leanobj::loose_bvars::lower;
    native fn lean_expr_lift_loose_bvars(e: &Expr, s: &Nat, d: &Nat) -> Expr = slean_leanobj::loose_bvars::lift;
}
