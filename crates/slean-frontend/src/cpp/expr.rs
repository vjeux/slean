//! C exports of the `Expr.Data` constructors of Lean v4.36.0's `src/kernel/expr.cpp`, ported in
//! [`slean_leanobj::expr`].

use lean_obj::{Nat, Value};
use slean_leanobj::abi::internal_panic;

lean_obj::export! {
    native fn lean_expr_mk_data(hash: u64, bvar_range: &Nat, approx_depth: u32, has_fvar: u8, has_expr_mvar: u8, has_level_mvar: u8, has_level_param: u8) -> u64 = crate::cpp::expr::mk_data;
    native fn lean_expr_mk_app_data(f_data: u64, a_data: u64) -> u64 = slean_leanobj::expr::mk_app_data;
}

/// `Expr.mkData` (`lean_expr_mk_data`), panicking as Lean's on out-of-range fields.
pub fn mk_data(
    hash: u64,
    bvar_range: &Nat,
    approx_depth: u32,
    has_fvar: u8,
    has_expr_mvar: u8,
    has_level_mvar: u8,
    has_level_param: u8,
) -> u64 {
    slean_leanobj::expr::mk_data(
        hash,
        bvar_range.as_obj(),
        approx_depth,
        has_fvar,
        has_expr_mvar,
        has_level_mvar,
        has_level_param,
    )
    .unwrap_or_else(|msg| internal_panic(msg))
}
