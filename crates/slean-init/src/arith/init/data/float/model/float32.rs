//! `Init.Data.Float.Model.Float32` (src/Init/Data/Float/Model/Float32.lean, Lean v4.36.0): the
//! model of `Float32`, `binary32` bit patterns.

use crate::arith::init::data::float::model::format::basic::Spec;
use crate::arith::init::data::float::model::unpacked::basic::Unpacked;
use crate::arith::init::data::float::model::unpacked::operations::of_nat::of_nat_spec;
use crate::arith::init::data::float::model::unpacked::pack::basic::pack_spec;
use lean_obj::Nat;
use lean_types::init::data::float::model::unpacked::basic::UnpackedFloat;

fn bits(f: &Unpacked) -> u32 {
    let b = pack_spec(&Spec::binary32(), f)
        .to_u64()
        .expect("a binary32 pattern fits 32 bits");
    u32::try_from(b).expect("a binary32 pattern fits 32 bits")
}

/// `Float32.Model.pack f`: `⟨UInt32.ofBitVec (UnpackedFloat.pack Format.binary32 f), _⟩`, a
/// one-field structure, so its bits.
pub fn pack(f: &UnpackedFloat) -> u32 {
    bits(&Unpacked::of(f))
}

/// `Float32.Model.ofNat n`: `pack (UnpackedFloat.ofNat Format.binary32 n)`.
pub fn of_nat(n: Nat) -> u32 {
    bits(&of_nat_spec(&Spec::binary32(), &n))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::nat;
    use lean_types::init::data::float::model::unpacked::sign::Sign;

    /// spec 002 FR29: `Float32.Model.ofNat n` is the IEEE `binary32` rounding of `n`, infinity
    /// past the largest finite `Float32`.
    #[test]
    fn naturals_round_to_their_nearest_binary32() {
        let mut x: u64 = 0x2545_F491_4F6C_DD1D;
        for n in (0u64..3000).chain([
            (1 << 24) - 1,
            1 << 24,
            (1 << 24) + 1,
            (1 << 24) + 3,
            u64::MAX,
        ]) {
            assert_eq!(of_nat(nat(n)), (n as f32).to_bits(), "{n}");
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let r = x >> (x % 64);
            assert_eq!(of_nat(nat(r)), (r as f32).to_bits(), "{r}");
        }
        assert_eq!(of_nat(nat(1).shiftl(&nat(128))), f32::INFINITY.to_bits());
        assert_eq!(bits(&Unpacked::NotANumber), 0x7FC0_0000);
        assert_eq!(bits(&Unpacked::Zero(Sign::Negative)), (-0.0f32).to_bits());
    }
}
