//! C exports of the `Expr.Data` constructors of Lean v4.36.0's (and v4.37's) `src/kernel/expr.cpp`, ported in
//! [`slean_leanobj::expr`].

use lean_obj::{Nat, Value};
use slean_leanobj::abi::internal_panic;

// `lean_expr_mk_data`'s hash: a `uint64_t` until v4.36, a `uint32_t` from v4.37 (spec 036 FR3).
slean_version::if_else_ge_4_37!({
    lean_obj::export! {
        native fn lean_expr_mk_data(hash: u32, bvar_range: &Nat, approx_depth: u32, has_fvar: u8, has_expr_mvar: u8, has_level_mvar: u8, has_level_param: u8) -> u64 = crate::cpp::expr::mk_data;
    }
} else {
    lean_obj::export! {
        native fn lean_expr_mk_data(hash: u64, bvar_range: &Nat, approx_depth: u32, has_fvar: u8, has_expr_mvar: u8, has_level_mvar: u8, has_level_param: u8) -> u64 = crate::cpp::expr::mk_data;
    }
});

lean_obj::export! {
    native fn lean_expr_mk_app_data(f_data: u64, a_data: u64) -> u64 = slean_leanobj::expr::mk_app_data;
}

/// `Expr.mkData` (`lean_expr_mk_data`), panicking as Lean's on out-of-range fields; its hash is a
/// `uint32_t` from v4.37 (spec 036 FR3, a small interface change in the frontend's crate by runtime).
pub fn mk_data(
    hash: slean_leanobj::expr::DataHash,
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
