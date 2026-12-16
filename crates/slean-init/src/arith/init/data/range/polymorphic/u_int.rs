//! `Init.Data.Range.Polymorphic.UInt` (src/Init/Data/Range/Polymorphic/UInt.lean, Lean v4.36.0):
//! the lambdas the fixed-width unsigned integers' range instances close over, on the bits compiled
//! code passes.
//!
//! For each `UIntN` (`size = 2^N`):
//! - `UpwardEnumerable`: `succ? i = if i + 1 = 0 then none else some (i + 1)` (`_lam_0`) and
//!   `succMany? n i = if i.toNat + n < size then some (i + n) else none` (`_lam_1`, `n` borrowed).
//! - `Rxc.HasSize` (`instHasSize`): `hi.toNat + 1 - lo.toNat`.
//! - `Rxo.HasSize := .ofClosed` (`instHasSize_1`): the closed size minus 1.
//! - `Rxi.HasSize` (`instHasSize_2`): `2^N - lo.toNat`.
//!
//! Sizes are `Nat`s, subtraction truncated at 0.

use lean_obj::ffi::IntoBoxed;
use lean_obj::{Nat, Obj, Value};

/// `Option.some x` of a boxed scalar.
fn some(x: Obj) -> Obj {
    Obj::new_ctor(1, [x], 0).finish()
}

/// `hi + 1 - lo` (truncated), as a `Nat`.
fn closed_size(lo: u64, hi: u64) -> Nat {
    Nat::from_u64(hi)
        .add(&Nat::from_u64(1))
        .sub(&Nat::from_u64(lo))
}

macro_rules! unsigned_range_lambdas {
    ($($t:ty: $succ:ident, $succ_many:ident, $rxc:ident, $rxo:ident, $rxi:ident;)*) => {$(
        #[doc = concat!("`UpwardEnumerable ", stringify!($t), "`'s `succ?` (`_lam_0`).")]
        pub fn $succ(i: $t) -> Obj {
            match i.checked_add(1) {
                Some(j) => some(j.into_boxed()),
                None => Obj::boxed(0),
            }
        }

        #[doc = concat!("`UpwardEnumerable ", stringify!($t), "`'s `succMany?` (`_lam_1`).")]
        pub fn $succ_many(n: &Obj, i: $t) -> Obj {
            let sum = Nat::cast_ref(n).add(&Nat::from_u64(i as u64));
            match sum.to_u64().and_then(|s| <$t>::try_from(s).ok()) {
                Some(j) => some(j.into_boxed()),
                None => Obj::boxed(0),
            }
        }

        #[doc = concat!("`Rxc.HasSize ", stringify!($t), "`'s `size` (`instHasSize._lam_0`).")]
        pub fn $rxc(lo: $t, hi: $t) -> Obj {
            closed_size(lo as u64, hi as u64).into_obj()
        }

        #[doc = concat!("`Rxo.HasSize ", stringify!($t), "`'s `size` (`instHasSize_1._lam_0`).")]
        pub fn $rxo(lo: $t, hi: $t) -> Obj {
            closed_size(lo as u64, hi as u64)
                .sub(&Nat::from_u64(1))
                .into_obj()
        }

        #[doc = concat!("`Rxi.HasSize ", stringify!($t), "`'s `size` (`instHasSize_2._lam_0`).")]
        pub fn $rxi(lo: $t) -> Obj {
            Nat::from_u64(1)
                .shiftl(&Nat::from_u64(u64::from(<$t>::BITS)))
                .sub(&Nat::from_u64(lo as u64))
                .into_obj()
        }
    )*};
}

unsigned_range_lambdas! {
    u8: uint8_succ, uint8_succ_many, uint8_rxc_size, uint8_rxo_size, uint8_rxi_size;
    u16: uint16_succ, uint16_succ_many, uint16_rxc_size, uint16_rxo_size, uint16_rxi_size;
    u32: uint32_succ, uint32_succ_many, uint32_rxc_size, uint32_rxo_size, uint32_rxi_size;
    u64: uint64_succ, uint64_succ_many, uint64_rxc_size, uint64_rxo_size, uint64_rxi_size;
    usize: usize_succ, usize_succ_many, usize_rxc_size, usize_rxo_size, usize_rxi_size;
}

#[cfg(test)]
mod tests {
    use super::*;

    fn option_u8(o: Obj) -> Option<u8> {
        o.ctor()
            .map(|c| c.field(0).unbox().expect("a boxed UInt8") as u8)
    }

    fn size(o: Obj) -> String {
        Nat::from_obj(o).to_string()
    }

    /// spec 002 FR29: the unsigned range lambdas step, jump and count as UInt.lean's instances
    /// do: no successor past the maximum, a jump that leaves the type is `none`, and sizes are
    /// truncated `Nat` differences (2^64 for UInt64's whole range).
    #[test]
    fn unsigned_ranges_step_and_count_as_lean_s() {
        assert_eq!(option_u8(uint8_succ(41)), Some(42));
        assert_eq!(option_u8(uint8_succ(255)), None);
        let n = |k: u64| Nat::from_u64(k).into_obj();
        assert_eq!(option_u8(uint8_succ_many(&n(14), 241)), Some(255));
        assert_eq!(option_u8(uint8_succ_many(&n(15), 241)), None);
        assert_eq!(size(uint8_rxc_size(3, 7)), "5");
        assert_eq!(size(uint8_rxc_size(7, 3)), "0");
        assert_eq!(size(uint8_rxo_size(3, 7)), "4");
        assert_eq!(size(uint8_rxo_size(7, 3)), "0");
        assert_eq!(size(uint8_rxi_size(250)), "6");
        assert_eq!(size(uint64_rxc_size(0, u64::MAX)), "18446744073709551616");
        assert_eq!(size(uint64_rxi_size(0)), "18446744073709551616");
    }
}
