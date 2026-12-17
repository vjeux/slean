//! `Init.Data.Float.Model.Format.Basic` (src/Init/Data/Float/Model/Format/Basic.lean, Lean
//! v4.36.0): floating-point formats, by the widths of their mantissa and exponent.

use crate::arith::init::data::nat::log2::log2;
use crate::arith::num::{int, nat, of_nat, two_pow};
use lean_obj::{Int, Nat, Obj, Value};
use lean_types::init::data::float::model::format::basic::Format;
use lean_types::prelude::*;

/// A `Format`'s two widths (its proofs erased).
pub(crate) struct Spec {
    /// `mantissaBitsWithoutImplicit`: the mantissa's stored bits.
    pub(crate) mb: Nat,
    /// `exponentBits`.
    pub(crate) eb: Nat,
}

impl Spec {
    pub(crate) fn of(f: &Format) -> Spec {
        Spec {
            mb: f.mantissa_bits_without_implicit().clone(),
            eb: f.exponent_bits().clone(),
        }
    }

    /// `Format.binary32`.
    pub(crate) fn binary32() -> Spec {
        Spec {
            mb: nat(23),
            eb: nat(8),
        }
    }

    /// `Format.binary64`.
    pub(crate) fn binary64() -> Spec {
        Spec {
            mb: nat(52),
            eb: nat(11),
        }
    }

    /// `Format.mantissaBits`: `1 + mantissaBitsWithoutImplicit`.
    pub(crate) fn mantissa_bits(&self) -> Nat {
        nat(1).add(&self.mb)
    }

    /// `2 ^ (exponentBits - 1)`.
    fn half_exponent_range(&self) -> Nat {
        two_pow(&self.eb.sub(&nat(1)))
    }

    /// `Format.exponentBias`: `2 ^ (exponentBits - 1) - 1`.
    pub(crate) fn exponent_bias(&self) -> Nat {
        self.half_exponent_range().sub(&nat(1))
    }

    /// `Format.minExponent`: `3 - 2 ^ (exponentBits - 1) - mantissaBits`.
    fn min_exponent(&self) -> Int {
        int(3)
            .sub(&of_nat(&self.half_exponent_range()))
            .sub(&of_nat(&self.mantissa_bits()))
    }

    /// `Format.targetExponent totalExponent`: `max (totalExponent - mantissaBits) minExponent`.
    pub(crate) fn target_exponent(&self, total_exponent: &Int) -> Int {
        let e = total_exponent.sub(&of_nat(&self.mantissa_bits()));
        let min = self.min_exponent();
        if e < min { min } else { e }
    }
}

/// `totalExponent mantissa exponent`: `mantissa.log2 + 1 + exponent`, the position of the most
/// significant digit.
pub(crate) fn total_exponent(mantissa: &Nat, exponent: &Int) -> Int {
    of_nat(&log2(mantissa)).add(&int(1)).add(exponent)
}

/// `Nat.cast` specialized in `totalExponent` (`Nat.cast._at_.Float.Model.totalExponent.spec_0`):
/// `Int.ofNat a`.
#[lean_obj::lean_export("Nat.cast._at_.Float.Model.totalExponent.spec_0")]
pub fn nat_cast_at_total_exponent(a: Obj) -> Obj {
    of_nat(&Nat::from_obj(a)).into_obj()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: the binary formats' bias, minimum and target exponents are IEEE 754's.
    #[test]
    fn binary_formats_have_ieee_exponents() {
        let d = Spec::binary64();
        assert_eq!(d.exponent_bias().to_u64(), Some(1023));
        assert_eq!(d.min_exponent().to_i64(), Some(-1074));
        assert_eq!(d.mantissa_bits().to_u64(), Some(53));
        let s = Spec::binary32();
        assert_eq!(s.exponent_bias().to_u64(), Some(127));
        assert_eq!(s.min_exponent().to_i64(), Some(-149));
        // 1.0b: total exponent 1, so a 53-bit mantissa takes exponent -52.
        assert_eq!(total_exponent(&nat(1), &int(0)).to_i64(), Some(1));
        assert_eq!(d.target_exponent(&int(1)).to_i64(), Some(-52));
        assert_eq!(d.target_exponent(&int(-5000)).to_i64(), Some(-1074));
        assert_eq!(total_exponent(&nat(0), &int(7)).to_i64(), Some(8));
    }
}
