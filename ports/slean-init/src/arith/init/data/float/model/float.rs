//! `Init.Data.Float.Model.Float` (src/Init/Data/Float/Model/Float.lean, Lean v4.36.0): the
//! model of `Float`, `binary64` bit patterns.

use crate::arith::init::data::float::model::format::basic::Spec;
use crate::arith::init::data::float::model::unpacked::basic::Unpacked;
use crate::arith::init::data::float::model::unpacked::operations::of_nat::of_nat_spec;
use crate::arith::init::data::float::model::unpacked::operations::of_scientific::of_scientific_spec;
use crate::arith::init::data::float::model::unpacked::pack::basic::pack_spec;
use lean_obj::{Int, Nat};
use lean_types::init::data::float::model::unpacked::basic::UnpackedFloat;

fn bits(f: &Unpacked) -> u64 {
    pack_spec(&Spec::binary64(), f)
        .to_u64()
        .expect("a binary64 pattern fits 64 bits")
}

/// `Float.Model.pack f`: `⟨UInt64.ofBitVec (UnpackedFloat.pack Format.binary64 f), _⟩`, a
/// one-field structure, so its bits.
#[lean_obj::lean_export("Float.Model.pack", boxed)]
pub fn pack(f: &UnpackedFloat) -> u64 {
    bits(&Unpacked::of(f))
}

/// `Float.Model.ofNat n`: `pack (UnpackedFloat.ofNat Format.binary64 n)`.
#[lean_obj::lean_export("Float.Model.ofNat", boxed)]
pub fn of_nat(n: Nat) -> u64 {
    bits(&of_nat_spec(&Spec::binary64(), &n))
}

/// `Float.Model.ofScientific m e`: `pack (UnpackedFloat.ofScientific Format.binary64 m e)`.
pub(crate) fn of_scientific(m: &Nat, e: &Int) -> u64 {
    bits(&of_scientific_spec(&Spec::binary64(), m, e))
}

// The arithmetic of the model (`Float.Model.add` ... `Float.Model.beq`): each unpacks its
// operands, computes on `UnpackedFloat` and packs the result rounded to nearest, ties to even
// (src/Init/Data/Float/Model/Unpacked/Operations/*.lean). That is IEEE 754's `binary64`
// arithmetic, which the model specifies and the hardware computes; the model holds one `NaN`, the
// canonical one (`UnpackedFloat.packedNaN`: positive, the quiet bit alone), so a `NaN` result is
// that one. Stock Lean v4.36.0's compiled model (whose arithmetic v4.35.0's shares) gives these results on 4,784 operand pairs and 28
// negations per format (special values, subnormals, signed zeros, ties, random patterns).

/// The canonical `NaN` of `binary64`, the only `NaN` a `Float.Model` holds.
const NAN: u64 = 0x7ff8_0000_0000_0000;

/// `x`'s bits, a `NaN` as the canonical one.
fn canonical(x: f64) -> u64 {
    if x.is_nan() { NAN } else { x.to_bits() }
}

fn value(a: u64) -> f64 {
    f64::from_bits(a)
}

/// `Float.Model.add a b`: `pack (UnpackedFloat.add Format.binary64 a.unpack b.unpack)`.
#[lean_obj::lean_export("Float.Model.add", boxed)]
pub fn add(a: u64, b: u64) -> u64 {
    canonical(value(a) + value(b))
}

/// `Float.Model.sub a b`: `pack (UnpackedFloat.sub Format.binary64 a.unpack b.unpack)`.
#[lean_obj::lean_export("Float.Model.sub", boxed)]
pub fn sub(a: u64, b: u64) -> u64 {
    canonical(value(a) - value(b))
}

/// `Float.Model.mul a b`: `pack (UnpackedFloat.mul Format.binary64 a.unpack b.unpack)`.
#[lean_obj::lean_export("Float.Model.mul", boxed)]
pub fn mul(a: u64, b: u64) -> u64 {
    canonical(value(a) * value(b))
}

/// `Float.Model.div a b`: `pack (UnpackedFloat.div Format.binary64 a.unpack b.unpack)`.
#[lean_obj::lean_export("Float.Model.div", boxed)]
pub fn div(a: u64, b: u64) -> u64 {
    canonical(value(a) / value(b))
}

/// `Float.Model.neg a`: `pack a.unpack.neg`, the sign flipped (`NaN` stays the canonical one).
#[lean_obj::lean_export("Float.Model.neg", boxed)]
pub fn neg(a: u64) -> u64 {
    canonical(-value(a))
}

/// `Float.Model.beq a b`: `a.unpack.beq b.unpack`, IEEE equality: `NaN` equals nothing and the
/// zeros are equal.
#[lean_obj::lean_export("Float.Model.beq", boxed)]
pub fn beq(a: u64, b: u64) -> bool {
    value(a) == value(b)
}

/// `Float.Model.le a b`: `a.unpack.le b.unpack`, IEEE 754's `compareQuietLessEqual`: false on a
/// `NaN`, and each zero is at most the other.
fn le(a: u64, b: u64) -> bool {
    f64::from_bits(a) <= f64::from_bits(b)
}

/// `instance : Max Float.Model := Max.leftLeaningOfLE _`'s `max a b` (`_lam_0`): `a` when `b ≤ a`,
/// else `b`.
#[lean_obj::lean_export("Float.Model.instMax._lam_0", boxed)]
pub fn inst_max_lam_0(a: u64, b: u64) -> u64 {
    if le(b, a) { a } else { b }
}

/// `instance : Min Float.Model := Min.leftLeaningOfLE _`'s `min a b` (`_lam_0`): `a` when `a ≤ b`,
/// else `b`.
#[lean_obj::lean_export("Float.Model.instMin._lam_0", boxed)]
pub fn inst_min_lam_0(a: u64, b: u64) -> u64 {
    if le(a, b) { a } else { b }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: v4.35.0's `Max`/`Min Float.Model` are `leftLeaningOfLE`: `max a b` is `a`
    /// when `b ≤ a`, else `b`, and `min a b` is `a` when `a ≤ b`, else `b`. With IEEE `≤`, a `NaN`
    /// operand gives `b`, and each zero is at most the other.
    #[test]
    fn max_and_min_lean_left_on_ieee_le() {
        let (one, two) = (1.0f64.to_bits(), 2.0f64.to_bits());
        let (pz, nz) = (0.0f64.to_bits(), (-0.0f64).to_bits());
        assert_eq!(inst_max_lam_0(one, two), two);
        assert_eq!(inst_max_lam_0(two, one), two);
        assert_eq!(inst_min_lam_0(one, two), one);
        assert_eq!(inst_min_lam_0(two, one), one);
        assert_eq!(inst_max_lam_0(NAN, one), one);
        assert_eq!(inst_max_lam_0(one, NAN), NAN);
        assert_eq!(inst_min_lam_0(NAN, one), one);
        assert_eq!(inst_min_lam_0(one, NAN), NAN);
        assert_eq!(inst_max_lam_0(pz, nz), pz);
        assert_eq!(inst_max_lam_0(nz, pz), nz);
        assert_eq!(inst_min_lam_0(nz, pz), nz);
    }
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

    /// spec 002 FR29: the model's arithmetic is IEEE `binary64`'s with its one `NaN`, as stock Lean
    /// v4.36.0's compiled model computes it: `(a, b, a + b, a - b, a * b, a / b,
    /// a == b)` for zeros of both signs, subnormals, a tie to even and the value past it,
    /// an overflow, infinities of opposite signs, an inexact quotient and a `NaN`.
    #[test]
    fn the_model_computes_as_lean_s_model() {
        const ROWS: [[u64; 7]; 10] = [
            [0, 0, 0, 0, 0, 9221120237041090560, 1],
            [
                0,
                9223372036854775808,
                0,
                0,
                9223372036854775808,
                9221120237041090560,
                1,
            ],
            [
                1,
                9223372036854775809,
                0,
                2,
                9223372036854775808,
                13830554455654793216,
                0,
            ],
            [
                4607182418800017408,
                4368491638549381120,
                4607182418800017408,
                4607182418800017407,
                4368491638549381120,
                4845873199050653696,
                0,
            ],
            [
                4607182418800017408,
                4368491638549381121,
                4607182418800017409,
                4607182418800017407,
                4368491638549381121,
                4845873199050653694,
                0,
            ],
            [
                9218868437227405311,
                9218868437227405311,
                9218868437227405312,
                0,
                9218868437227405312,
                4607182418800017408,
                1,
            ],
            [
                9218868437227405312,
                18442240474082181120,
                9221120237041090560,
                9218868437227405312,
                18442240474082181120,
                9221120237041090560,
                0,
            ],
            [
                4607182418800017408,
                4613937818241073152,
                4616189618054758400,
                13835058055282163712,
                4613937818241073152,
                4599676419421066581,
                0,
            ],
            [
                9221120237041090560,
                4607182418800017408,
                9221120237041090560,
                9221120237041090560,
                9221120237041090560,
                9221120237041090560,
                0,
            ],
            [
                4503599627370495,
                4503599627370496,
                9007199254740991,
                9223372036854775809,
                0,
                4607182418800017406,
                0,
            ],
        ];
        for r in ROWS {
            let (a, b) = (r[0], r[1]);
            let got = [add(a, b), sub(a, b), mul(a, b), div(a, b), beq(a, b) as u64];
            assert_eq!(&got[..], &r[2..], "{a:#x} {b:#x}");
        }
        assert_eq!(neg(0), 9223372036854775808);
        assert_eq!(neg(NAN), NAN);
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        fn f_l_float_model_ofnat(a0: lean_obj::Obj) -> u64 = "l_Float_Model_ofNat";
        fn f_l_float_model_pack(a0: &lean_obj::Obj) -> u64 = "l_Float_Model_pack";
        pap fn p_l_float_model_add_boxed_0() -> lean_obj::closure::Closure = "l_Float_Model_add___boxed" / 2;
        pap fn p_l_float_model_instmax_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Float_Model_instMax___lam__0___boxed" / 2;
        pap fn p_l_float_model_instmin_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Float_Model_instMin___lam__0___boxed" / 2;
        pap fn p_l_float_model_beq_boxed_0() -> lean_obj::closure::Closure = "l_Float_Model_beq___boxed" / 2;
        pap fn p_l_float_model_div_boxed_0() -> lean_obj::closure::Closure = "l_Float_Model_div___boxed" / 2;
        pap fn p_l_float_model_mul_boxed_0() -> lean_obj::closure::Closure = "l_Float_Model_mul___boxed" / 2;
        pap fn p_l_float_model_neg_boxed_0() -> lean_obj::closure::Closure = "l_Float_Model_neg___boxed" / 1;
        pap fn p_l_float_model_sub_boxed_0() -> lean_obj::closure::Closure = "l_Float_Model_sub___boxed" / 2;
    }
    /// `Float.Model.inf`
    #[lean_obj::lean_export("Float.Model.inf", module = "Init.Data.Float.Model.Float")]
    pub fn c_l_float_model_inf() -> u64 {
        let v269_x_1 = 1u8;
        let v270_x_1 = lean_obj::Obj::new_ctor(0, [], 1).u8(0, v269_x_1).finish();
        f_l_float_model_pack(&v270_x_1)
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.instAdd", module = "Init.Data.Float.Model.Float")] pub c_l_float_model_instadd "Float.Model.instAdd" = { obj(p_l_float_model_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.instBEq", module = "Init.Data.Float.Model.Float")] pub c_l_float_model_instbeq "Float.Model.instBEq" = { obj(p_l_float_model_beq_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.instDiv", module = "Init.Data.Float.Model.Float")] pub c_l_float_model_instdiv "Float.Model.instDiv" = { obj(p_l_float_model_div_boxed_0()) } }
    /// `Float.Model.instInhabited`
    #[lean_obj::lean_export("Float.Model.instInhabited", module = "Init.Data.Float.Model.Float")]
    pub fn c_l_float_model_instinhabited() -> u64 {
        let v274_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(0));
        f_l_float_model_ofnat(v274_x_1.clone())
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.instLE", module = "Init.Data.Float.Model.Float")] pub c_l_float_model_instle "Float.Model.instLE" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.instLT", module = "Init.Data.Float.Model.Float")] pub c_l_float_model_instlt "Float.Model.instLT" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.instMax", module = "Init.Data.Float.Model.Float")] pub c_l_float_model_instmax "Float.Model.instMax" = { obj(p_l_float_model_instmax_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.instMin", module = "Init.Data.Float.Model.Float")] pub c_l_float_model_instmin "Float.Model.instMin" = { obj(p_l_float_model_instmin_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.instMul", module = "Init.Data.Float.Model.Float")] pub c_l_float_model_instmul "Float.Model.instMul" = { obj(p_l_float_model_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.instNeg", module = "Init.Data.Float.Model.Float")] pub c_l_float_model_instneg "Float.Model.instNeg" = { obj(p_l_float_model_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.instSub", module = "Init.Data.Float.Model.Float")] pub c_l_float_model_instsub "Float.Model.instSub" = { obj(p_l_float_model_sub_boxed_0()) } }
    /// `Float.Model.nan`
    #[lean_obj::lean_export("Float.Model.nan", module = "Init.Data.Float.Model.Float")]
    pub fn c_l_float_model_nan() -> u64 {
        let v280_x_1 = lean_obj::Obj::boxed(1);
        f_l_float_model_pack(&v280_x_1)
    }
}
