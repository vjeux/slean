//! `Init.Data.Float.Model.Float32` (src/Init/Data/Float/Model/Float32.lean, Lean v4.36.0): the
//! model of `Float32`, `binary32` bit patterns.

use crate::arith::init::data::float::model::format::basic::Spec;
use crate::arith::init::data::float::model::unpacked::basic::Unpacked;
use crate::arith::init::data::float::model::unpacked::operations::of_nat::of_nat_spec;
use crate::arith::init::data::float::model::unpacked::operations::of_scientific::of_scientific_spec;
use crate::arith::init::data::float::model::unpacked::pack::basic::pack_spec;
use lean_obj::{Int, Nat};
use lean_types::init::data::float::model::unpacked::basic::UnpackedFloat;

fn bits(f: &Unpacked) -> u32 {
    let b = pack_spec(&Spec::binary32(), f)
        .to_u64()
        .expect("a binary32 pattern fits 32 bits");
    u32::try_from(b).expect("a binary32 pattern fits 32 bits")
}

/// `Float32.Model.pack f`: `⟨UInt32.ofBitVec (UnpackedFloat.pack Format.binary32 f), _⟩`, a
/// one-field structure, so its bits.
#[lean_obj::lean_export("Float32.Model.pack", boxed)]
pub fn pack(f: &UnpackedFloat) -> u32 {
    bits(&Unpacked::of(f))
}

/// `Float32.Model.ofNat n`: `pack (UnpackedFloat.ofNat Format.binary32 n)`.
#[lean_obj::lean_export("Float32.Model.ofNat", boxed)]
pub fn of_nat(n: Nat) -> u32 {
    bits(&of_nat_spec(&Spec::binary32(), &n))
}

/// `Float32.Model.ofScientific m e`: `pack (UnpackedFloat.ofScientific Format.binary32 m e)`.
pub(crate) fn of_scientific(m: &Nat, e: &Int) -> u32 {
    bits(&of_scientific_spec(&Spec::binary32(), m, e))
}

// The arithmetic of the model (`Float32.Model.add` ... `Float32.Model.minimum`): each unpacks its
// operands, computes on `UnpackedFloat` and packs the result rounded to nearest, ties to even
// (src/Init/Data/Float/Model/Unpacked/Operations/*.lean). That is IEEE 754's `binary32`
// arithmetic, which the model specifies and the hardware computes; the model holds one `NaN`, the
// canonical one (`UnpackedFloat.packedNaN`: positive, the quiet bit alone), so a `NaN` result is
// that one. Stock Lean v4.36.0's compiled model gives these results on 4,784 operand pairs and 28
// negations per format (special values, subnormals, signed zeros, ties, random patterns).

/// The canonical `NaN` of `binary32`, the only `NaN` a `Float.Model` holds.
const NAN: u32 = 0x7fc0_0000;

/// `x`'s bits, a `NaN` as the canonical one.
fn canonical(x: f32) -> u32 {
    if x.is_nan() { NAN } else { x.to_bits() }
}

fn value(a: u32) -> f32 {
    f32::from_bits(a)
}

/// `Float32.Model.add a b`: `pack (UnpackedFloat.add Format.binary32 a.unpack b.unpack)`.
#[lean_obj::lean_export("Float32.Model.add", boxed)]
pub fn add(a: u32, b: u32) -> u32 {
    canonical(value(a) + value(b))
}

/// `Float32.Model.sub a b`: `pack (UnpackedFloat.sub Format.binary32 a.unpack b.unpack)`.
#[lean_obj::lean_export("Float32.Model.sub", boxed)]
pub fn sub(a: u32, b: u32) -> u32 {
    canonical(value(a) - value(b))
}

/// `Float32.Model.mul a b`: `pack (UnpackedFloat.mul Format.binary32 a.unpack b.unpack)`.
#[lean_obj::lean_export("Float32.Model.mul", boxed)]
pub fn mul(a: u32, b: u32) -> u32 {
    canonical(value(a) * value(b))
}

/// `Float32.Model.div a b`: `pack (UnpackedFloat.div Format.binary32 a.unpack b.unpack)`.
#[lean_obj::lean_export("Float32.Model.div", boxed)]
pub fn div(a: u32, b: u32) -> u32 {
    canonical(value(a) / value(b))
}

/// `Float32.Model.neg a`: `pack a.unpack.neg`, the sign flipped (`NaN` stays the canonical one).
#[lean_obj::lean_export("Float32.Model.neg", boxed)]
pub fn neg(a: u32) -> u32 {
    canonical(-value(a))
}

/// `Float32.Model.beq a b`: `a.unpack.beq b.unpack`, IEEE equality: `NaN` equals nothing and the
/// zeros are equal.
#[lean_obj::lean_export("Float32.Model.beq", boxed)]
pub fn beq(a: u32, b: u32) -> bool {
    value(a) == value(b)
}

/// `Float32.Model.maximum a b`: `pack (a.unpack.maximum b.unpack)`, IEEE 754-2019's `maximum`:
/// `NaN` if either is, `-0` below `+0`.
#[lean_obj::lean_export("Float32.Model.maximum", boxed)]
pub fn maximum(a: u32, b: u32) -> u32 {
    let (x, y) = (value(a), value(b));
    if x.is_nan() || y.is_nan() {
        NAN
    } else if x == y {
        if x.is_sign_negative() { b } else { a }
    } else if x > y {
        a
    } else {
        b
    }
}

/// `Float32.Model.minimum a b`: `pack (a.unpack.minimum b.unpack)`, IEEE 754-2019's `minimum`:
/// `NaN` if either is, `-0` below `+0`.
#[lean_obj::lean_export("Float32.Model.minimum", boxed)]
pub fn minimum(a: u32, b: u32) -> u32 {
    let (x, y) = (value(a), value(b));
    if x.is_nan() || y.is_nan() {
        NAN
    } else if x == y {
        if x.is_sign_negative() { a } else { b }
    } else if x < y {
        a
    } else {
        b
    }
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

    /// spec 002 FR29: the model's arithmetic is IEEE `binary32`'s with its one `NaN`, as stock Lean
    /// v4.36.0's compiled model computes it: `(a, b, a + b, a - b, a * b, a / b, maximum,
    /// minimum, a == b)` for zeros of both signs, subnormals, a tie to even and the value past it,
    /// an overflow, infinities of opposite signs, an inexact quotient and a `NaN`.
    #[test]
    fn the_model_computes_as_lean_s_model() {
        const ROWS: [[u32; 9]; 9] = [
            [0, 0, 0, 0, 0, 2143289344, 0, 0, 1],
            [
                0, 2147483648, 0, 0, 2147483648, 2143289344, 0, 2147483648, 1,
            ],
            [
                1, 2147483649, 0, 2, 2147483648, 3212836864, 1, 2147483649, 0,
            ],
            [
                1065353216, 864026624, 1065353216, 1065353215, 864026624, 1266679808, 1065353216,
                864026624, 0,
            ],
            [
                1065353216, 864026625, 1065353217, 1065353215, 864026625, 1266679806, 1065353216,
                864026625, 0,
            ],
            [
                2139095039, 2139095039, 2139095040, 0, 2139095040, 1065353216, 2139095039,
                2139095039, 1,
            ],
            [
                2139095040, 4286578688, 2143289344, 2139095040, 4286578688, 2143289344, 2139095040,
                4286578688, 0,
            ],
            [
                1065353216, 1077936128, 1082130432, 3221225472, 1077936128, 1051372203, 1077936128,
                1065353216, 0,
            ],
            [
                2143289344, 1065353216, 2143289344, 2143289344, 2143289344, 2143289344, 2143289344,
                2143289344, 0,
            ],
        ];
        for r in ROWS {
            let (a, b) = (r[0], r[1]);
            let got = [
                add(a, b),
                sub(a, b),
                mul(a, b),
                div(a, b),
                maximum(a, b),
                minimum(a, b),
                beq(a, b) as u32,
            ];
            assert_eq!(&got[..], &r[2..], "{a:#x} {b:#x}");
        }
        assert_eq!(neg(0), 2147483648);
        assert_eq!(neg(NAN), NAN);
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        fn f_l_float32_model_ofnat(a0: lean_obj::Obj) -> u32 = "l_Float32_Model_ofNat";
        fn f_l_float32_model_pack(a0: &lean_obj::Obj) -> u32 = "l_Float32_Model_pack";
        pap fn p_l_float32_model_add_boxed_0() -> lean_obj::closure::Closure = "l_Float32_Model_add___boxed" / 2;
        pap fn p_l_float32_model_beq_boxed_0() -> lean_obj::closure::Closure = "l_Float32_Model_beq___boxed" / 2;
        pap fn p_l_float32_model_div_boxed_0() -> lean_obj::closure::Closure = "l_Float32_Model_div___boxed" / 2;
        pap fn p_l_float32_model_maximum_boxed_0() -> lean_obj::closure::Closure = "l_Float32_Model_maximum___boxed" / 2;
        pap fn p_l_float32_model_minimum_boxed_0() -> lean_obj::closure::Closure = "l_Float32_Model_minimum___boxed" / 2;
        pap fn p_l_float32_model_mul_boxed_0() -> lean_obj::closure::Closure = "l_Float32_Model_mul___boxed" / 2;
        pap fn p_l_float32_model_neg_boxed_0() -> lean_obj::closure::Closure = "l_Float32_Model_neg___boxed" / 1;
        pap fn p_l_float32_model_sub_boxed_0() -> lean_obj::closure::Closure = "l_Float32_Model_sub___boxed" / 2;
    }
    /// `Float32.Model.inf`
    #[lean_obj::lean_export("Float32.Model.inf", module = "Init.Data.Float.Model.Float32")]
    pub fn c_l_float32_model_inf() -> u32 {
        let v211_x_1 = 1u8;
        let v212_x_1 = lean_obj::Obj::new_ctor(0, [], 1).u8(0, v211_x_1).finish();
        f_l_float32_model_pack(&v212_x_1)
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.Model.instAdd", module = "Init.Data.Float.Model.Float32")] pub c_l_float32_model_instadd "Float32.Model.instAdd" = { obj(p_l_float32_model_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.Model.instBEq", module = "Init.Data.Float.Model.Float32")] pub c_l_float32_model_instbeq "Float32.Model.instBEq" = { obj(p_l_float32_model_beq_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.Model.instDiv", module = "Init.Data.Float.Model.Float32")] pub c_l_float32_model_instdiv "Float32.Model.instDiv" = { obj(p_l_float32_model_div_boxed_0()) } }
    /// `Float32.Model.instInhabited`
    #[lean_obj::lean_export(
        "Float32.Model.instInhabited",
        module = "Init.Data.Float.Model.Float32"
    )]
    pub fn c_l_float32_model_instinhabited() -> u32 {
        let v216_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(0));
        f_l_float32_model_ofnat(v216_x_1.clone())
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.Model.instLE", module = "Init.Data.Float.Model.Float32")] pub c_l_float32_model_instle "Float32.Model.instLE" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.Model.instLT", module = "Init.Data.Float.Model.Float32")] pub c_l_float32_model_instlt "Float32.Model.instLT" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.Model.instMax", module = "Init.Data.Float.Model.Float32")] pub c_l_float32_model_instmax "Float32.Model.instMax" = { obj(p_l_float32_model_maximum_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.Model.instMin", module = "Init.Data.Float.Model.Float32")] pub c_l_float32_model_instmin "Float32.Model.instMin" = { obj(p_l_float32_model_minimum_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.Model.instMul", module = "Init.Data.Float.Model.Float32")] pub c_l_float32_model_instmul "Float32.Model.instMul" = { obj(p_l_float32_model_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.Model.instNeg", module = "Init.Data.Float.Model.Float32")] pub c_l_float32_model_instneg "Float32.Model.instNeg" = { obj(p_l_float32_model_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.Model.instSub", module = "Init.Data.Float.Model.Float32")] pub c_l_float32_model_instsub "Float32.Model.instSub" = { obj(p_l_float32_model_sub_boxed_0()) } }
    /// `Float32.Model.nan`
    #[lean_obj::lean_export("Float32.Model.nan", module = "Init.Data.Float.Model.Float32")]
    pub fn c_l_float32_model_nan() -> u32 {
        let v222_x_1 = lean_obj::Obj::boxed(1);
        f_l_float32_model_pack(&v222_x_1)
    }
}
