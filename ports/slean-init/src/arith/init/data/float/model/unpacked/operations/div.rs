//! `Init.Data.Float.Model.Unpacked.Operations.Div`
//! (src/Init/Data/Float/Model/Unpacked/Operations/Div.lean, Lean v4.36.0): the quotient of two finite
//! floats.

use crate::arith::init::data::float::model::format::basic::{Spec, total_exponent};
use crate::arith::init::data::float::model::unpacked::basic::Unpacked;
use crate::arith::init::data::float::model::unpacked::round::{Accuracy, round_with_accuracy};
use crate::arith::num::nat;
use lean_obj::{Int, Nat};
use lean_types::init::data::float::model::unpacked::sign::Sign;

/// `accuracyOfFraction num den`: the accuracy of `y` for the point `num / den` of a unit above it, `num < den`.
fn accuracy_of_fraction(num: &Nat, den: &Nat) -> Accuracy {
    if num.is_zero() {
        Accuracy::Exact
    } else {
        Accuracy::Inexact(nat(2).mul(num).cmp(den))
    }
}

/// `div spec (.finite .positive m1 e1) (.finite .positive m2 e2)`: `divCore`'s whole quotient, with bits enough for the
/// format's mantissa, rounded once by what its remainder says.
pub(crate) fn div_positive(spec: &Spec, m1: &Nat, e1: &Int, m2: &Nat, e2: &Int) -> Unpacked {
    let exponent = e1.sub(e2);
    let wanted = spec.target_exponent(&total_exponent(m1, e1).sub(&total_exponent(m2, e2)));
    let target = if wanted < exponent {
        wanted
    } else {
        exponent.clone()
    };
    let m = m1.shiftl(&exponent.sub(&target).to_nat());
    let accuracy = accuracy_of_fraction(&m.modulo(m2), m2);
    round_with_accuracy(spec, Sign::Positive, m.div(m2), &target, accuracy)
}
