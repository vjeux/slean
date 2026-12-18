//! Port of the cached-data functions of Lean v4.37.0's `src/kernel/expr.cpp` (Copyright
//! Microsoft Corporation, Apache 2.0): `Expr.mkData` and `Expr.mkAppData`, which pack an expression's hash, loose bound variable range,
//! approximate depth and has-fvar/mvar/param flags into the `Expr.Data` word stored in every
//! `Expr` object.

use crate::obj::ObjRef;
use std::ffi::CStr;

/// `lean_expr_mk_data`'s hash argument, a `uint32_t`.
pub type DataHash = u32;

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
    hash: DataHash,
    bvar_range: &ObjRef,
    approx_depth: u32,
    has_fvar: u8,
    has_expr_mvar: u8,
    has_level_mvar: u8,
    has_level_param: u8,
) -> Result<u64, &'static CStr> {
    let approx_depth = approx_depth.min(255);
    let range = match bvar_range.unbox() {
        Some(r) if r <= 1048575 => r,
        _ => return Err(c"too many bound variables"),
    };
    let r = range as u32;
    // `+` as in the C++; the fields do not overlap.
    Ok((hash as u64)
        .wrapping_add((approx_depth as u64) << 32)
        .wrapping_add((has_fvar as u64) << 40)
        .wrapping_add((has_expr_mvar as u64) << 41)
        .wrapping_add((has_level_mvar as u64) << 42)
        .wrapping_add((has_level_param as u64) << 43)
        .wrapping_add((r as u64) << 44))
}

/// `lean_expr_mk_app_data`: the two hashes combined by `lean_uint32_mix_hash`.
pub fn mk_app_data(f_data: u64, a_data: u64) -> u64 {
    let depth = (approx_depth(f_data).max(approx_depth(a_data)) + 1).min(255);
    let range = bvar_range(f_data).max(bvar_range(a_data));
    let h = slean_term::hash::lean_uint32_mix_hash(f_data as u32, a_data as u32);
    ((f_data | a_data) & (15u64 << 40))
        | (h as u64)
        | ((depth as u64) << 32)
        | ((range as u64) << 44)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn boxed(n: usize) -> ObjRef {
        ObjRef::boxed(n)
    }

    #[test]
    fn mk_data_packs_fields() {
        let d = mk_data(0x9abc_def0, &boxed(3), 300, 1, 0, 1, 0).unwrap();
        assert_eq!(d as u32, 0x9abc_def0);
        assert_eq!(approx_depth(d), 255);
        assert_eq!(bvar_range(d), 3);
        assert_eq!((d >> 40) & 15, 0b0101);
        assert!(mk_data(0, &boxed(1048576), 0, 0, 0, 0, 0).is_err());
    }

    #[test]
    fn mk_app_data_combines() {
        let f = mk_data(1, &boxed(2), 4, 1, 0, 0, 0).unwrap();
        let a = mk_data(2, &boxed(5), 9, 0, 1, 0, 0).unwrap();
        let d = mk_app_data(f, a);
        assert_eq!(approx_depth(d), 10);
        assert_eq!(bvar_range(d), 5);
        assert_eq!((d >> 40) & 15, 0b0011);
        assert_eq!(
            d as u32,
            slean_term::hash::lean_uint32_mix_hash(f as u32, a as u32)
        );
    }
}
