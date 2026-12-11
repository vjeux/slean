//! C exports of the functions of Lean v4.36.0's `src/kernel/expr.cpp` ported in [`slean_leanobj::expr`],
//! cross-checked against the C++ originals under `SLEAN_CROSSCHECK`.

use slean_leanobj::abi::internal_panic;
use slean_leanobj::crosscheck;
use slean_leanobj::expr::{mk_app_data, mk_data};
use slean_rt::lean::*;

/// `Expr.mkData` (`lean_expr_mk_data`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_mk_data(
    hash: u64,
    bvar_range: *mut lean_object,
    approx_depth: u32,
    has_fvar: u8,
    has_expr_mvar: u8,
    has_level_mvar: u8,
    has_level_param: u8,
) -> u64 {
    let r = mk_data(
        hash,
        bvar_range,
        approx_depth,
        has_fvar,
        has_expr_mvar,
        has_level_mvar,
        has_level_param,
    )
    .unwrap_or_else(|msg| internal_panic(msg));
    if crosscheck::enabled() {
        type F = unsafe extern "C" fn(u64, *mut lean_object, u32, u8, u8, u8, u8) -> u64;
        // SAFETY: `F` is the C++ signature.
        if let Some(f) = unsafe { crosscheck::original::<F>("lean_expr_mk_data") } {
            // SAFETY: the same arguments; `bvar_range` is borrowed by both calls.
            let c = unsafe {
                f(
                    hash,
                    bvar_range,
                    approx_depth,
                    has_fvar,
                    has_expr_mvar,
                    has_level_mvar,
                    has_level_param,
                )
            };
            crosscheck::check(
                "lean_expr_mk_data",
                format_args!(
                    "{hash:#x}, {bvar_range:p}, {approx_depth}, {has_fvar}, {has_expr_mvar}, {has_level_mvar}, {has_level_param}"
                ),
                r,
                c,
            );
        }
    }
    r
}

/// `Expr.mkAppData` (`lean_expr_mk_app_data`).
#[unsafe(no_mangle)]
pub extern "C" fn lean_expr_mk_app_data(f_data: u64, a_data: u64) -> u64 {
    let r = mk_app_data(f_data, a_data);
    if crosscheck::enabled() {
        type F = unsafe extern "C" fn(u64, u64) -> u64;
        // SAFETY: `F` is the C++ signature.
        if let Some(f) = unsafe { crosscheck::original::<F>("lean_expr_mk_app_data") } {
            // SAFETY: plain integers.
            let c = unsafe { f(f_data, a_data) };
            crosscheck::check(
                "lean_expr_mk_app_data",
                format_args!("{f_data:#x}, {a_data:#x}"),
                r,
                c,
            );
        }
    }
    r
}
