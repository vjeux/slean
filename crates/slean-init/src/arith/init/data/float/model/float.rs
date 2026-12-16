//! `Init.Data.Float.Model.Float` (src/Init/Data/Float/Model/Float.lean, Lean v4.36.0): the
//! model of `Float`, `binary64` bit patterns.

use crate::arith::init::data::float::model::format::basic::Spec;
use crate::arith::init::data::float::model::unpacked::basic::Unpacked;
use crate::arith::init::data::float::model::unpacked::operations::of_nat::of_nat_spec;
use crate::arith::init::data::float::model::unpacked::pack::basic::pack_spec;
use lean_obj::Nat;
use lean_types::init::data::float::model::unpacked::basic::UnpackedFloat;

fn bits(f: &Unpacked) -> u64 {
    pack_spec(&Spec::binary64(), f)
        .to_u64()
        .expect("a binary64 pattern fits 64 bits")
}

/// `Float.Model.pack f`: `⟨UInt64.ofBitVec (UnpackedFloat.pack Format.binary64 f), _⟩`, a
/// one-field structure, so its bits.
pub fn pack(f: &UnpackedFloat) -> u64 {
    bits(&Unpacked::of(f))
}

/// `Float.Model.ofNat n`: `pack (UnpackedFloat.ofNat Format.binary64 n)`.
pub fn of_nat(n: Nat) -> u64 {
    bits(&of_nat_spec(&Spec::binary64(), &n))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::init::data::float::model::unpacked::round::normalize_spec;
    use crate::arith::num::{int, nat};
    use lean_types::init::data::float::model::unpacked::sign::Sign;

    fn normal(m: i64, e: i64) -> u64 {
        bits(&normalize_spec(
            &Spec::binary64(),
            &int(m),
            &int(e),
            Sign::Positive,
        ))
    }

    /// spec 002 FR29: `Float.Model.ofNat n` is the IEEE `binary64` rounding of `n` (to nearest,
    /// ties to even), infinity past the largest finite float.
    #[test]
    fn naturals_round_to_their_nearest_binary64() {
        let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
        for n in (0u64..2000).chain([
            (1 << 53) - 1,
            1 << 53,
            (1 << 53) + 1,
            (1 << 53) + 3,
            u64::MAX,
        ]) {
            assert_eq!(of_nat(nat(n)), (n as f64).to_bits(), "{n}");
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let r = x >> (x % 64);
            assert_eq!(of_nat(nat(r)), (r as f64).to_bits(), "{r}");
        }
        for k in [60u64, 100, 400, 1023] {
            let n = nat(3).shiftl(&nat(k)).add(&nat(1));
            let expect: f64 = n.to_string().parse().expect("a decimal");
            assert_eq!(of_nat(n), expect.to_bits(), "3 * 2^{k} + 1");
        }
        assert_eq!(of_nat(nat(1).shiftl(&nat(1024))), f64::INFINITY.to_bits());
    }

    /// spec 002 FR29: `normalize` rounds subnormals to nearest even, keeps the sign of zero and of
    /// negative mantissas, and overflows to infinity.
    #[test]
    fn normalize_rounds_subnormals_signs_and_overflow() {
        assert_eq!(normal(1, -1074), 1);
        assert_eq!(normal(1, -1075), 0);
        assert_eq!(normal(3, -1075), 2);
        assert_eq!(normal(5, -1076), 1);
        assert_eq!(normal(-1, 0), (-1.0f64).to_bits());
        assert_eq!(normal(1, 1023), 2f64.powi(1023).to_bits());
        assert_eq!(normal(1, 1024), f64::INFINITY.to_bits());
        assert_eq!(normal(-3, 1023), f64::NEG_INFINITY.to_bits());
        assert_eq!(normal(7, -2), 1.75f64.to_bits());
        let neg_zero = normalize_spec(&Spec::binary64(), &int(0), &int(5), Sign::Negative);
        assert_eq!(bits(&neg_zero), (-0.0f64).to_bits());
        assert_eq!(bits(&Unpacked::NotANumber), 0x7FF8_0000_0000_0000);
        assert_eq!(
            bits(&Unpacked::Infinity(Sign::Negative)),
            f64::NEG_INFINITY.to_bits()
        );
    }
}
