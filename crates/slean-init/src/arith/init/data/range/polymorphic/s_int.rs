//! `Init.Data.Range.Polymorphic.SInt` (src/Init/Data/Range/Polymorphic/SInt.lean, Lean v4.36.0):
//! the lambdas the fixed-width signed integers' range instances close over, on the two's complement
//! bits compiled code passes.
//!
//! For each `IntN`:
//! - `UpwardEnumerable`: `succ? i = if i + 1 = minValue then none else some (i + 1)` (`_lam_0`)
//!   and `succMany? n i = if i.toInt + n ≤ maxValue.toInt then some (.ofInt (i.toInt + n)) else
//!   none` (`_lam_1`, `n` owned).
//! - `instRxcHasSize`: `(hi.toInt + 1 - lo.toInt).toNat`.
//! - `instRxoHasSize := .ofClosed`: the closed size minus 1, truncated.
//! - `instRxiHasSize`: `(2^(N-1) - lo.toInt).toNat`.

use lean_obj::ffi::IntoBoxed;
use lean_obj::{Nat, Obj, Value};

/// `Option.some x` of a boxed scalar.
fn some(x: Obj) -> Obj {
    Obj::new_ctor(1, [x], 0).finish()
}

/// `d.toNat` for a difference of 64-bit values (up to `2^64`).
fn to_nat(d: i128) -> Nat {
    if d <= 0 {
        return Nat::from_u64(0);
    }
    let d = d as u128;
    Nat::from_u64((d >> 64) as u64)
        .shiftl(&Nat::from_u64(64))
        .add(&Nat::from_u64(d as u64))
}

macro_rules! signed_range_lambdas {
    ($($bits:ty, $signed:ty: $succ:ident, $succ_many:ident, $rxc:ident, $rxo:ident, $rxi:ident;)*) => {$(
        #[doc = concat!("`UpwardEnumerable ", stringify!($signed), "`'s `succ?` (`_lam_0`): none past the maximum.")]
        pub fn $succ(i: $bits) -> Obj {
            match (i as $signed).checked_add(1) {
                Some(j) => some((j as $bits).into_boxed()),
                None => Obj::boxed(0),
            }
        }

        #[doc = concat!("`UpwardEnumerable ", stringify!($signed), "`'s `succMany?` (`_lam_1`).")]
        pub fn $succ_many(n: Obj, i: $bits) -> Obj {
            let jump = Nat::from_obj(n).to_u64().map(i128::from);
            let target = jump.map(|n| ((i as $signed) as i128) + n);
            match target.and_then(|t| <$signed>::try_from(t).ok()) {
                Some(j) => some((j as $bits).into_boxed()),
                None => Obj::boxed(0),
            }
        }

        #[doc = concat!("`Rxc.HasSize ", stringify!($signed), "`'s `size` (`instRxcHasSize._lam_0`).")]
        pub fn $rxc(lo: $bits, hi: $bits) -> Obj {
            to_nat(((hi as $signed) as i128) + 1 - ((lo as $signed) as i128)).into_obj()
        }

        #[doc = concat!("`Rxo.HasSize ", stringify!($signed), "`'s `size` (`instRxoHasSize._lam_0`).")]
        pub fn $rxo(lo: $bits, hi: $bits) -> Obj {
            to_nat(((hi as $signed) as i128) + 1 - ((lo as $signed) as i128))
                .sub(&Nat::from_u64(1))
                .into_obj()
        }

        #[doc = concat!("`Rxi.HasSize ", stringify!($signed), "`'s `size` (`instRxiHasSize._lam_0`): `(2^(N-1) - lo.toInt).toNat`.")]
        pub fn $rxi(lo: $bits) -> Obj {
            to_nat((<$signed>::MAX as i128) + 1 - ((lo as $signed) as i128)).into_obj()
        }
    )*};
}

signed_range_lambdas! {
    u8, i8: int8_succ, int8_succ_many, int8_rxc_size, int8_rxo_size, int8_rxi_size;
    u16, i16: int16_succ, int16_succ_many, int16_rxc_size, int16_rxo_size, int16_rxi_size;
    u32, i32: int32_succ, int32_succ_many, int32_rxc_size, int32_rxo_size, int32_rxi_size;
    u64, i64: int64_succ, int64_succ_many, int64_rxc_size, int64_rxo_size, int64_rxi_size;
    usize, isize: isize_succ, isize_succ_many, isize_rxc_size, isize_rxo_size, isize_rxi_size;
}

#[cfg(test)]
mod tests {
    use super::*;

    fn option_i8(o: Obj) -> Option<i8> {
        o.ctor()
            .map(|c| c.field(0).unbox().expect("a boxed Int8") as u8 as i8)
    }

    fn size(o: Obj) -> String {
        Nat::from_obj(o).to_string()
    }

    /// spec 002 FR29: the signed range lambdas step, jump and count in the signed order, as
    /// SInt.lean's instances do: no successor past the maximum, a jump past it is `none`, sizes
    /// are `toNat` of the signed difference (2^64 for Int64's whole range).
    #[test]
    fn signed_ranges_step_and_count_as_lean_s() {
        let n = |k: u64| Nat::from_u64(k).into_obj();
        assert_eq!(option_i8(int8_succ((-1i8) as u8)), Some(0));
        assert_eq!(option_i8(int8_succ(127)), None);
        assert_eq!(option_i8(int8_succ_many(n(255), (-128i8) as u8)), Some(127));
        assert_eq!(option_i8(int8_succ_many(n(256), (-128i8) as u8)), None);
        assert_eq!(size(int8_rxc_size((-3i8) as u8, 4)), "8");
        assert_eq!(size(int8_rxc_size(4, (-3i8) as u8)), "0");
        assert_eq!(size(int8_rxo_size((-3i8) as u8, 4)), "7");
        assert_eq!(size(int8_rxi_size((-128i8) as u8)), "256");
        assert_eq!(size(int8_rxi_size(127)), "1");
        assert_eq!(
            size(int64_rxi_size(i64::MIN as u64)),
            "18446744073709551616"
        );
        assert_eq!(
            size(int64_rxc_size(i64::MIN as u64, i64::MAX as u64)),
            "18446744073709551616"
        );
    }
}
