//! `Init.Data.UInt.BasicAux` (src/Init/Data/UInt/BasicAux.lean, Lean v4.36.0): the conversions of
//! the fixed-width unsigned integers from and to natural numbers that are not `@[extern]`
//! (`toFin`, the clamping `ofNatClamp` and its deprecated `ofNatTruncate`, `Nat.toUIntN`, the
//! `OfNat` instances), for every width. `USize` is 64 bits wide, as on every platform slean runs.

use crate::arith::num::nat;
use lean_obj::Nat;
use lean_types::init::prelude::Fin;
use lean_types::prelude::*;

/// `n` if it is below `2 ^ bits`, else `2 ^ bits - 1` (`BitVec.ofNatClamp bits n`'s value).
fn clamp(n: &Nat, bits: u32) -> u64 {
    let max = if bits == 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    };
    match n.to_u64() {
        Some(v) if v <= max => v,
        _ => max,
    }
}

/// `n % 2 ^ bits` (`UIntN.ofNat n`'s value, the runtime's `lean_uintN_of_nat`).
fn wrap(n: &Nat, bits: u32) -> u64 {
    let low = match n.to_u64() {
        Some(v) => v,
        // The low 64 bits of a big number.
        None => n.limbs().expect("a number above u64::MAX is big")[0],
    };
    if bits == 64 {
        low
    } else {
        low & ((1u64 << bits) - 1)
    }
}

/// `⟨x.toNat, _⟩ : Fin (2 ^ bits)`.
fn to_fin(x: u64) -> Fin {
    Fin::mk(nat(x))
}

macro_rules! width {
    ($t:ty, $bits:expr, $(#[$to_fin_lean:meta])* $to_fin:ident, $(#[$clamp_lean:meta])* $clamp:ident, $(#[$truncate_lean:meta])* $truncate:ident, $(#[$nat_to_lean:meta])* $nat_to:ident, $(#[$of_nat_lean:meta])* $of_nat:ident, $name:literal) => {
        #[doc = concat!("`", $name, ".toFin x`: `x.toBitVec.toFin`.")]
        $(#[$to_fin_lean])* pub fn $to_fin(x: $t) -> Fin {
            to_fin(x as u64)
        }

        #[doc = concat!("`", $name, ".ofNatClamp n`: `n`, or the largest `", $name, "` when `n` is too large.")]
        $(#[$clamp_lean])* pub fn $clamp(n: &Nat) -> $t {
            clamp(n, $bits) as $t
        }

        #[doc = concat!("`", $name, ".ofNatTruncate n` (deprecated): `", $name, ".ofNatClamp n`.")]
        $(#[$truncate_lean])* pub fn $truncate(n: &Nat) -> $t {
            clamp(n, $bits) as $t
        }

        #[doc = concat!("`Nat.to", $name, " n`: `", $name, ".ofNat n`, `n` modulo the width.")]
        $(#[$nat_to_lean])* pub fn $nat_to(n: &Nat) -> $t {
            wrap(n, $bits) as $t
        }

        #[doc = concat!("`", $name, ".instOfNat`'s `ofNat`: `", $name, ".ofNat n`.")]
        $(#[$of_nat_lean])* pub fn $of_nat(n: &Nat) -> $t {
            wrap(n, $bits) as $t
        }
    };
}

width!(
    u8,
    8,
    #[lean_obj::lean_export("UInt8.toFin", boxed)]
    u_int8_to_fin,
    #[lean_obj::lean_export("UInt8.ofNatClamp", boxed)]
    u_int8_of_nat_clamp,
    #[lean_obj::lean_export("UInt8.ofNatTruncate", boxed)]
    u_int8_of_nat_truncate,
    #[lean_obj::lean_export("Nat.toUInt8", boxed)]
    nat_to_u_int8,
    #[lean_obj::lean_export("UInt8.instOfNat", boxed)]
    u_int8_inst_of_nat,
    "UInt8"
);
width!(
    u16,
    16,
    #[lean_obj::lean_export("UInt16.toFin", boxed)]
    u_int16_to_fin,
    #[lean_obj::lean_export("UInt16.ofNatClamp", boxed)]
    u_int16_of_nat_clamp,
    #[lean_obj::lean_export("UInt16.ofNatTruncate", boxed)]
    u_int16_of_nat_truncate,
    #[lean_obj::lean_export("Nat.toUInt16", boxed)]
    nat_to_u_int16,
    #[lean_obj::lean_export("UInt16.instOfNat", boxed)]
    u_int16_inst_of_nat,
    "UInt16"
);
width!(
    u32,
    32,
    #[lean_obj::lean_export("UInt32.toFin", boxed)]
    u_int32_to_fin,
    #[lean_obj::lean_export("UInt32.ofNatClamp", boxed)]
    u_int32_of_nat_clamp,
    #[lean_obj::lean_export("UInt32.ofNatTruncate", boxed)]
    u_int32_of_nat_truncate,
    #[lean_obj::lean_export("Nat.toUInt32", boxed)]
    nat_to_u_int32,
    #[lean_obj::lean_export("UInt32.instOfNat", boxed)]
    u_int32_inst_of_nat,
    "UInt32"
);
width!(
    u64,
    64,
    #[lean_obj::lean_export("UInt64.toFin", boxed)]
    u_int64_to_fin,
    #[lean_obj::lean_export("UInt64.ofNatClamp", boxed)]
    u_int64_of_nat_clamp,
    #[lean_obj::lean_export("UInt64.ofNatTruncate", boxed)]
    u_int64_of_nat_truncate,
    #[lean_obj::lean_export("Nat.toUInt64", boxed)]
    nat_to_u_int64,
    #[lean_obj::lean_export("UInt64.instOfNat", boxed)]
    u_int64_inst_of_nat,
    "UInt64"
);
width!(
    usize,
    64,
    #[lean_obj::lean_export("USize.toFin", boxed)]
    u_size_to_fin,
    #[lean_obj::lean_export("USize.ofNatClamp", boxed)]
    u_size_of_nat_clamp,
    #[lean_obj::lean_export("USize.ofNatTruncate", boxed)]
    u_size_of_nat_truncate,
    #[lean_obj::lean_export("Nat.toUSize", boxed)]
    nat_to_u_size,
    #[lean_obj::lean_export("USize.instOfNat", boxed)]
    u_size_inst_of_nat,
    "USize"
);

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: the conversions clamp or wrap at each width, for small and big numbers.
    #[test]
    fn natural_numbers_clamp_and_wrap_at_each_width() {
        let big = nat(1).shiftl(&nat(70)).add(&nat(0x1234_5678_9abc_def0));
        for v in [
            0u64,
            1,
            200,
            255,
            256,
            300,
            65_535,
            65_536,
            1 << 32,
            u64::MAX,
        ] {
            let n = nat(v);
            assert_eq!(u_int8_of_nat_clamp(&n), v.min(255) as u8);
            assert_eq!(u_int8_of_nat_truncate(&n), v.min(255) as u8);
            assert_eq!(nat_to_u_int8(&n), v as u8);
            assert_eq!(u_int8_inst_of_nat(&n), v as u8);
            assert_eq!(u_int16_of_nat_clamp(&n), v.min(65_535) as u16);
            assert_eq!(nat_to_u_int16(&n), v as u16);
            assert_eq!(u_int32_of_nat_clamp(&n), v.min(u32::MAX as u64) as u32);
            assert_eq!(nat_to_u_int32(&n), v as u32);
            assert_eq!(u_int64_of_nat_clamp(&n), v);
            assert_eq!(nat_to_u_int64(&n), v);
            assert_eq!(u_size_of_nat_clamp(&n), v as usize);
            assert_eq!(nat_to_u_size(&n), v as usize);
        }
        assert_eq!(u_int64_of_nat_clamp(&big), u64::MAX);
        assert_eq!(u_int8_of_nat_clamp(&big), 255);
        assert_eq!(nat_to_u_int64(&big), 0x1234_5678_9abc_def0);
        assert_eq!(nat_to_u_int8(&big), 0xf0);
        assert_eq!(u_int8_to_fin(200).val().to_u64(), Some(200));
        assert_eq!(u_int64_to_fin(u64::MAX).val().to_u64(), Some(u64::MAX));
        assert_eq!(u_size_to_fin(7).val().to_u64(), Some(7));
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_uint32_add_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_add___boxed" / 2;
        pap fn p_l_uint32_sub_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_sub___boxed" / 2;
        pap fn p_l_usize_add_boxed_0() -> lean_obj::closure::Closure = "l_USize_add___boxed" / 2;
        pap fn p_l_usize_sub_boxed_0() -> lean_obj::closure::Closure = "l_USize_sub___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAddUInt32", module = "Init.Data.UInt.BasicAux")] pub c_l_instadduint32 "instAddUInt32" = { obj(p_l_uint32_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAddUSize", module = "Init.Data.UInt.BasicAux")] pub c_l_instaddusize "instAddUSize" = { obj(p_l_usize_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLEUSize", module = "Init.Data.UInt.BasicAux")] pub c_l_instleusize "instLEUSize" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLTUSize", module = "Init.Data.UInt.BasicAux")] pub c_l_instltusize "instLTUSize" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instSubUInt32", module = "Init.Data.UInt.BasicAux")] pub c_l_instsubuint32 "instSubUInt32" = { obj(p_l_uint32_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instSubUSize", module = "Init.Data.UInt.BasicAux")] pub c_l_instsubusize "instSubUSize" = { obj(p_l_usize_sub_boxed_0()) } }
}
