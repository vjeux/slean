//! Port of the cached-data functions of Lean v4.36.0's `src/kernel/expr.cpp` (Copyright
//! Microsoft Corporation, Apache 2.0), and of v4.37.0-rc2's where they differ (spec 036 FR3):
//! `Expr.mkData` and `Expr.mkAppData`, which pack an expression's hash, loose bound variable range,
//! approximate depth and has-fvar/mvar/param flags into the `Expr.Data` word stored in every
//! `Expr` object.

use crate::obj::ObjRef;
use std::ffi::CStr;

/// `lean_expr_mk_data`'s hash argument: a `uint64_t` (its low 32 bits kept) until v4.36, a `uint32_t` from
/// v4.37 (spec 036 FR3).
pub type DataHash = slean_version::if_else_ge_4_37!({ u32 } else { u64 });

/// `lean_uint32_mix_hash` (lean.h, Lean v4.37): `mixHash32`, the block step of MurmurHash3_x86_32 with
/// `k ^= k >> 15` in place of its rotation; v4.37's `Expr.Data` hashes combine with it.
#[inline]
pub fn uint32_mix_hash(mut h: u32, mut k: u32) -> u32 {
    k = k.wrapping_mul(0xcc9e2d51);
    k ^= k >> 15;
    k = k.wrapping_mul(0x1b873593);
    h ^= k;
    h = h.rotate_left(13);
    h.wrapping_mul(5).wrapping_add(0xe6546b64)
}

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

/// `lean_expr_mk_app_data`.
pub fn mk_app_data(f_data: u64, a_data: u64) -> u64 {
    let depth = (approx_depth(f_data).max(approx_depth(a_data)) + 1).min(255);
    let range = bvar_range(f_data).max(bvar_range(a_data));
    // v4.37 (expr.cpp): `lean_uint32_mix_hash` of the two hashes; before, `hash` of the two words
    let h = if slean_version::HAS_EXPR_APP_MIX_HASH {
        uint32_mix_hash(f_data as u32, a_data as u32)
    } else {
        hash(f_data, a_data) as u32
    };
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
        // a `uint64_t` hash keeps its low 32 bits (<= v4.36); a v4.37 hash is 32 bits
        let h = if slean_version::HAS_EXPR_MK_DATA_U32 {
            0x9abc_def0
        } else {
            0x1234_5678_9abc_def0_u64 as DataHash
        };
        let d = mk_data(h, &boxed(3), 300, 1, 0, 1, 0).unwrap();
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
        let h = if slean_version::HAS_EXPR_APP_MIX_HASH {
            uint32_mix_hash(f as u32, a as u32)
        } else {
            hash(f, a) as u32
        };
        assert_eq!(d as u32, h);
    }

    /// spec 036 FR3: v4.37's `mixHash32` is slean-term's, which re-encodes v4.37.0-rc2's oleans byte for
    /// byte.
    #[test]
    fn uint32_mix_hash_is_v4_37_s() {
        let mut x: u32 = 7;
        for i in 0..1000u32 {
            x = x.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            assert_eq!(
                uint32_mix_hash(x, i),
                slean_term::hash::lean_uint32_mix_hash(x, i)
            );
        }
    }
}
