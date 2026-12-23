//! `Init.Data.Float.Model.Unpacked.Operations.OfScientific`
//! (src/Init/Data/Float/Model/Unpacked/Operations/OfScientific.lean, Lean v4.36.0): decimal numbers as unpacked floats.

use super::div::div_positive;
use crate::arith::init::data::float::model::format::basic::Spec;
use crate::arith::init::data::float::model::unpacked::basic::Unpacked;
use crate::arith::init::data::float::model::unpacked::round::{Accuracy, round_with_accuracy};
use crate::arith::init::data::nat::log2::log2;
use crate::arith::num::{int, is_neg, nat, of_nat, two_pow};
use lean_obj::{Int, Nat};
use lean_types::init::data::float::model::unpacked::sign::Sign;

/// `UnpackedFloat.ofScientific spec m e`: `m * 10 ^ e`, computed in whole numbers of any size and rounded once. Where the
/// two range checks already say what comes out, no power of ten is computed.
pub(crate) fn of_scientific_spec(spec: &Spec, m: &Nat, e: &Int) -> Unpacked {
    let range = of_nat(&two_pow(&spec.eb));
    if m.is_zero() {
        Unpacked::Zero(Sign::Positive)
    } else if *e > range {
        Unpacked::Infinity(Sign::Positive)
    } else if *e < range.add(&of_nat(&log2(m))).neg() {
        Unpacked::Zero(Sign::Positive)
    } else if is_neg(e) {
        let power = nat(10).pow(&e.neg().to_nat());
        div_positive(spec, m, &int(0), &power, &int(0))
    } else {
        // `mul` of two finite floats: the product of their mantissas and the sum of their exponents, rounded.
        let bits = spec.mantissa_bits();
        let product = m.shiftl(&bits).mul(&nat(10).pow(&e.to_nat()));
        round_with_accuracy(
            spec,
            Sign::Positive,
            product,
            &of_nat(&bits).neg(),
            Accuracy::Exact,
        )
    }
}
