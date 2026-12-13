//! C export of `Expr.dbgToString` (`lean_expr_dbg_to_string`, Lean v4.36.0's
//! `src/library/print.cpp`), ported in [`slean_leanobj::print`] (argument borrowed).

use slean_leanobj::obj::*;

lean_obj::export! {
    native fn lean_expr_dbg_to_string(e: &Expr) -> LString = slean_leanobj::print::dbg_to_string;
}
