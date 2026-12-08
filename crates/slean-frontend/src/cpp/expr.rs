//! Port of the cached-data functions of Lean v4.36.0's `src/kernel/expr.cpp` (Copyright
//! Microsoft Corporation, Apache 2.0): `Expr.mkData` and `Expr.mkAppData`, which pack an
//! expression's hash, loose bound variable range, approximate depth and has-fvar/mvar/param
//! flags into the `Expr.Data` word stored in every `Expr` object.

use super::crosscheck;
use crate::abi::{internal_panic, lean_is_scalar, lean_object, lean_unbox};
use std::ffi::CStr;

/// `lean::hash(uint64, uint64)` from `src/runtime/hash.h` (MurmurHash2-style mix).
#[inline]
pub fn hash(mut h: u64, mut k: u64) -> u64 {
    let m: u64 = 0xc6a4a7935bd1e995;
    let r = 47;
    k = k.wrapping_mul(m);
    k ^= k >> r;
    k ^= m;
    h ^= k;
    h = h.wrapping_mul(m);
    h
}

#[inline]
fn approx_depth(data: u64) -> u16 {
    ((data >> 32) & 255) as u16
}

#[inline]
fn bvar_range(data: u64) -> u32 {
    (data >> 44) as u32
}

/// `lean_expr_mk_data` without its panics: `Err` carries the panic message.
pub fn mk_data(
    hash: u64,
    bvar_range: *mut lean_object,
    approx_depth: u32,
    has_fvar: u8,
    has_expr_mvar: u8,
    has_level_mvar: u8,
    has_level_param: u8,
) -> Result<u64, &'static CStr> {
    let approx_depth = approx_depth.min(255);
    if !lean_is_scalar(bvar_range) {
        return Err(c"too many bound variables");
    }
    let range = lean_unbox(bvar_range);
    if range > 1048575 {
        return Err(c"too many bound variables");
    }
    let r = range as u32;
    let h = hash as u32;
    // `+` as in the C++; the fields do not overlap.
    Ok((h as u64)
        .wrapping_add((approx_depth as u64) << 32)
        .wrapping_add((has_fvar as u64) << 40)
        .wrapping_add((has_expr_mvar as u64) << 41)
        .wrapping_add((has_level_mvar as u64) << 42)
        .wrapping_add((has_level_param as u64) << 43)
        .wrapping_add((r as u64) << 44))
}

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

/// `lean_expr_mk_app_data`.
pub fn mk_app_data(f_data: u64, a_data: u64) -> u64 {
    let depth = (approx_depth(f_data).max(approx_depth(a_data)) + 1).min(255);
    let range = bvar_range(f_data).max(bvar_range(a_data));
    let h = hash(f_data, a_data) as u32;
    ((f_data | a_data) & (15u64 << 40))
        | (h as u64)
        | ((depth as u64) << 32)
        | ((range as u64) << 44)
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

#[cfg(test)]
mod tests {
    use super::*;

    fn boxed(n: usize) -> *mut lean_object {
        ((n << 1) | 1) as *mut lean_object
    }

    #[test]
    fn mk_data_packs_fields() {
        let d = mk_data(0x1234_5678_9abc_def0, boxed(3), 300, 1, 0, 1, 0).unwrap();
        assert_eq!(d as u32, 0x9abc_def0);
        assert_eq!(approx_depth(d), 255);
        assert_eq!(bvar_range(d), 3);
        assert_eq!((d >> 40) & 15, 0b0101);
        assert!(mk_data(0, boxed(1048576), 0, 0, 0, 0, 0).is_err());
    }

    #[test]
    fn mk_app_data_combines() {
        let f = mk_data(1, boxed(2), 4, 1, 0, 0, 0).unwrap();
        let a = mk_data(2, boxed(5), 9, 0, 1, 0, 0).unwrap();
        let d = mk_app_data(f, a);
        assert_eq!(approx_depth(d), 10);
        assert_eq!(bvar_range(d), 5);
        assert_eq!((d >> 40) & 15, 0b0011);
        assert_eq!(d as u32, hash(f, a) as u32);
    }
}
