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

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.Format.binary32", module = "Init.Data.Float.Model.Format.Basic")] pub c_l_float_model_format_binary32 "Float.Model.Format.binary32" = { let v247_x_1 = nat(8); let v247_x_2 = nat(23); ctor(0, [v247_x_2.clone(), v247_x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.Format.binary64", module = "Init.Data.Float.Model.Format.Basic")] pub c_l_float_model_format_binary64 "Float.Model.Format.binary64" = { let v248_x_1 = nat(11); let v248_x_2 = nat(52); ctor(0, [v248_x_2.clone(), v248_x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.Format.he._autoParam", module = "Init.Data.Float.Model.Format.Basic")] pub c_l_float_model_format_he_autoparam "Float.Model.Format.he._autoParam" = { c_l_float_model_format_hm_autoparam_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.Format.hm._autoParam", module = "Init.Data.Float.Model.Format.Basic")] pub c_l_float_model_format_hm_autoparam "Float.Model.Format.hm._autoParam" = { c_l_float_model_format_hm_autoparam_closed_26() } }
    lean_obj::lean_const! { pub(crate) c_l_float_model_format_hm_autoparam_closed_0 "Float.Model.Format.hm._autoParam._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_float_model_format_hm_autoparam_closed_1 "Float.Model.Format.hm._autoParam._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_float_model_format_hm_autoparam_closed_10 "Float.Model.Format.hm._autoParam._closed_10" = { s("decide") } }
    lean_obj::lean_const! { pub(crate) c_l_float_model_format_hm_autoparam_closed_2 "Float.Model.Format.hm._autoParam._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_float_model_format_hm_autoparam_closed_26 "Float.Model.Format.hm._autoParam._closed_26" = {
        let v254_x_1 = c_l_float_model_format_hm_autoparam_closed_5();
        let v254_x_2 = c_l_float_model_format_hm_autoparam_closed_9();
        let v254_x_3 = boxed(2);
        let v255_x_1 = ctor(1, [v254_x_3.clone(), v254_x_2.clone(), v254_x_1.clone()], 0).finish();
        let v255_x_2 = c_l_float_model_format_hm_autoparam_closed_5();
        let v256_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v255_x_2.clone()).push(v255_x_1.clone()));
        let v253_x_1 = s("optConfig");
        let v253_x_2 = c_l_float_model_format_hm_autoparam_closed_2();
        let v253_x_3 = c_l_float_model_format_hm_autoparam_closed_1();
        let v253_x_4 = c_l_float_model_format_hm_autoparam_closed_0();
        let v256_x_2 = f_l_lean_name_mkstr4(v253_x_4.clone(), v253_x_3.clone(), v253_x_2.clone(), v253_x_1.clone());
        let v256_x_3 = boxed(2);
        let v257_x_1 = ctor(1, [v256_x_3.clone(), v256_x_2.clone(), v256_x_1.clone()], 0).finish();
        let v250_x_1 = c_l_float_model_format_hm_autoparam_closed_10();
        let v251_x_1 = f_l_lean_mkatom(v250_x_1.clone());
        let v251_x_2 = c_l_float_model_format_hm_autoparam_closed_5();
        let v257_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v251_x_2.clone()).push(v251_x_1.clone()));
        let v258_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v257_x_2.clone()).push(v257_x_1.clone()));
        let v249_x_1 = c_l_float_model_format_hm_autoparam_closed_10();
        let v249_x_2 = c_l_float_model_format_hm_autoparam_closed_2();
        let v249_x_3 = c_l_float_model_format_hm_autoparam_closed_1();
        let v249_x_4 = c_l_float_model_format_hm_autoparam_closed_0();
        let v258_x_2 = f_l_lean_name_mkstr4(v249_x_4.clone(), v249_x_3.clone(), v249_x_2.clone(), v249_x_1.clone());
        let v258_x_3 = boxed(2);
        let v259_x_1 = ctor(1, [v258_x_3.clone(), v258_x_2.clone(), v258_x_1.clone()], 0).finish();
        let v259_x_2 = c_l_float_model_format_hm_autoparam_closed_5();
        let v260_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v259_x_2.clone()).push(v259_x_1.clone()));
        let v260_x_2 = c_l_float_model_format_hm_autoparam_closed_9();
        let v260_x_3 = boxed(2);
        let v261_x_1 = ctor(1, [v260_x_3.clone(), v260_x_2.clone(), v260_x_1.clone()], 0).finish();
        let v261_x_2 = c_l_float_model_format_hm_autoparam_closed_5();
        let v262_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v261_x_2.clone()).push(v261_x_1.clone()));
        let v267_x_1 = s("tacticSeq1Indented");
        let v267_x_2 = c_l_float_model_format_hm_autoparam_closed_2();
        let v267_x_3 = c_l_float_model_format_hm_autoparam_closed_1();
        let v267_x_4 = c_l_float_model_format_hm_autoparam_closed_0();
        let v262_x_2 = f_l_lean_name_mkstr4(v267_x_4.clone(), v267_x_3.clone(), v267_x_2.clone(), v267_x_1.clone());
        let v262_x_3 = boxed(2);
        let v263_x_1 = ctor(1, [v262_x_3.clone(), v262_x_2.clone(), v262_x_1.clone()], 0).finish();
        let v263_x_2 = c_l_float_model_format_hm_autoparam_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v263_x_2.clone()).push(v263_x_1.clone()));
        let v265_x_1 = s("tacticSeq");
        let v265_x_2 = c_l_float_model_format_hm_autoparam_closed_2();
        let v265_x_3 = c_l_float_model_format_hm_autoparam_closed_1();
        let v265_x_4 = c_l_float_model_format_hm_autoparam_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v265_x_4.clone(), v265_x_3.clone(), v265_x_2.clone(), v265_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_float_model_format_hm_autoparam_closed_5 "Float.Model.Format.hm._autoParam._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_float_model_format_hm_autoparam_closed_9 "Float.Model.Format.hm._autoParam._closed_9" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
}
