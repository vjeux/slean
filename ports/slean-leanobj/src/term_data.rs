//! The C functions that make the word `data` of a level or an expression, `Level.mkData`, `Expr.mkData` and
//! `Expr.mkAppData` (Lean v4.36.0's `src/kernel/level.cpp` and `src/kernel/expr.cpp`), over
//! [`slean_base::term_data`]. Here, like `lean_level_eq` in [`crate::level`], every binary with Lean's objects links
//! them.

use lean_obj::Nat;
use slean_base::term_data::{self, TooBig};

lean_obj::export! {
    native fn lean_level_mk_data(hash: u64, depth: &Nat, has_mvar: u8, has_param: u8) -> u64 = crate::term_data::level_mk_data;
    // (the hash is a `uint32_t` from v4.37 on: spec 036 FR3)
    native fn lean_expr_mk_data(hash: u64, bvar_range: &Nat, approx_depth: u32, has_fvar: u8, has_expr_mvar: u8, has_level_mvar: u8, has_level_param: u8) -> u64 = crate::term_data::expr_mk_data;
    native fn lean_expr_mk_app_data(f: u64, a: u64) -> u64 = crate::term_data::expr_mk_app_data;
}

/// The word, or the end of the process where the term is too big for one, as in Lean.
fn fits(word: Result<u64, TooBig>) -> u64 {
    word.unwrap_or_else(|TooBig(why)| slean_rt::object::internal_panic(why.as_bytes()))
}

/// `Level.mkData`.
pub fn level_mk_data(hash: u64, depth: &Nat, has_mvar: u8, has_param: u8) -> u64 {
    let depth = depth.to_u64().unwrap_or(u64::MAX);
    fits(term_data::level(hash, depth, has_mvar != 0, has_param != 0))
}

/// `Expr.mkData`.
pub fn expr_mk_data(
    hash: u64,
    bvar_range: &Nat,
    approx_depth: u32,
    has_fvar: u8,
    has_expr_mvar: u8,
    has_level_mvar: u8,
    has_level_param: u8,
) -> u64 {
    fits(term_data::expr(
        hash,
        bvar_range.to_u64().unwrap_or(u64::MAX),
        approx_depth,
        has_fvar != 0,
        has_expr_mvar != 0,
        has_level_mvar != 0,
        has_level_param != 0,
    ))
}

/// `Expr.mkAppData`.
pub fn expr_mk_app_data(f: u64, a: u64) -> u64 {
    term_data::expr_app(f, a)
}
