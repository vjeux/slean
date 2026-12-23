//! `Init.Data.Float.Model.Unpacked.Round` (src/Init/Data/Float/Model/Unpacked/Round.lean, Lean
//! v4.36.0): rounding a finite float to a format, to nearest with ties to even.

use super::basic::Unpacked;
use crate::arith::init::data::float::model::format::basic::{Spec, total_exponent};
use crate::arith::num::{mod_two_pow, nat, of_nat, sign, test_bit};
use lean_obj::{Int, Nat, Obj, Value};
use lean_types::init::data::float::model::format::basic::Format;
use lean_types::init::data::float::model::unpacked::basic::UnpackedFloat;
use lean_types::init::data::float::model::unpacked::sign::Sign;
use std::cmp::Ordering;

fn is_zero(n: &Nat) -> bool {
    n.to_small() == Some(0)
}

/// `Accuracy`: where the value is whose leading bits a mantissa holds.
pub(crate) enum Accuracy {
    /// `exact`: the mantissa is all of it.
    Exact,
    /// `inexact relativeToPlusOneHalfUlp`: above the mantissa by less than a unit, and so far from half a unit.
    Inexact(Ordering),
}

/// `ExtendedMantissa`: a mantissa with its round bit (the next, less significant bit) and its
/// sticky bit (the `or` of every bit after that).
struct ExtendedMantissa {
    mantissa: Nat,
    round_bit: bool,
    sticky_bit: bool,
}

impl ExtendedMantissa {
    /// `ExtendedMantissa.ofMantissaAndAccuracy mantissa accuracy`: the residual bits that say the accuracy.
    fn of_mantissa_and_accuracy(mantissa: Nat, accuracy: Accuracy) -> ExtendedMantissa {
        let (round_bit, sticky_bit) = match accuracy {
            Accuracy::Exact => (false, false),
            Accuracy::Inexact(Ordering::Less) => (false, true),
            Accuracy::Inexact(Ordering::Equal) => (true, false),
            Accuracy::Inexact(Ordering::Greater) => (true, true),
        };
        ExtendedMantissa {
            mantissa,
            round_bit,
            sticky_bit,
        }
    }

    /// `em >>> n`: `n.repeat shiftRightOne em`, where `shiftRightOne` halves the mantissa, its
    /// low bit becoming the round bit and the round bit joining the sticky bit; at once, for
    /// `n > 0`: the mantissa shifted by `n`, its bit `n - 1` the round bit, and its bits below
    /// that, the round bit and the sticky bit `or`ed into the sticky bit.
    fn shift_right(self, n: &Nat) -> ExtendedMantissa {
        if is_zero(n) {
            return self;
        }
        let below = n.sub(&nat(1));
        ExtendedMantissa {
            round_bit: test_bit(&self.mantissa, &below),
            sticky_bit: self.sticky_bit
                || self.round_bit
                || !is_zero(&mod_two_pow(&self.mantissa, &below)),
            mantissa: self.mantissa.shiftr(n),
        }
    }

    /// `ExtendedMantissa.roundedMantissa`: `em.accuracy.roundToNearestEven em.mantissa`, i.e. the
    /// mantissa, plus one when the residual is above half a unit, or exactly half and the
    /// mantissa odd.
    fn rounded_mantissa(&self) -> Nat {
        match (self.round_bit, self.sticky_bit) {
            (false, _) => self.mantissa.clone(),
            (true, false) if test_bit(&self.mantissa, &nat(0)) => self.mantissa.add(&nat(1)),
            (true, false) => self.mantissa.clone(),
            (true, true) => self.mantissa.add(&nat(1)),
        }
    }

    fn of_obj(o: &Obj) -> ExtendedMantissa {
        let c = o.ctor().expect("an ExtendedMantissa");
        ExtendedMantissa {
            mantissa: Nat::from_obj(c.field(0).clone()),
            round_bit: c.u8(0) != 0,
            sticky_bit: c.u8(1) != 0,
        }
    }

    fn into_obj(self) -> Obj {
        Obj::new_ctor(0, [self.mantissa.into_obj()], 2)
            .u8(0, u8::from(self.round_bit))
            .u8(1, u8::from(self.sticky_bit))
            .finish()
    }
}

/// `Nat.repeatTR.loop` specialized to `ExtendedMantissa.shiftRightOne` in `shiftToExponent`
/// (`em >>> n`).
#[lean_obj::lean_export(
    "_private.Init.Data.Nat.Basic.0.Nat.repeatTR.loop._at_.Float.Model.UnpackedFloat.shiftToExponent.spec_0"
)]
pub fn repeat_tr_loop_at_shift_to_exponent(n: Obj, em: Obj) -> Obj {
    ExtendedMantissa::of_obj(&em)
        .shift_right(&Nat::from_obj(n))
        .into_obj()
}

/// `shiftToExponent mantissa exponent accuracy targetExponent`: the mantissa shifted right to the
/// target exponent (never left), and its exponent.
fn shift_to_exponent(
    mantissa: Nat,
    exponent: &Int,
    accuracy: Accuracy,
    target: &Int,
) -> (ExtendedMantissa, Int) {
    let shift = target.sub(exponent).to_nat();
    let em = ExtendedMantissa::of_mantissa_and_accuracy(mantissa, accuracy).shift_right(&shift);
    (em, exponent.add(&of_nat(&shift)))
}

/// `shiftToTargetExponent spec mantissa exponent accuracy`.
fn shift_to_target_exponent(
    spec: &Spec,
    mantissa: Nat,
    exponent: &Int,
    accuracy: Accuracy,
) -> (ExtendedMantissa, Int) {
    let target = spec.target_exponent(&total_exponent(&mantissa, exponent));
    shift_to_exponent(mantissa, exponent, accuracy, &target)
}

/// `roundWithAccuracy spec sign mantissa exponent accuracy`: shift to the target exponent, round
/// the mantissa, and shift once more in case rounding carried into a new bit.
pub(crate) fn round_with_accuracy(
    spec: &Spec,
    sign: Sign,
    mantissa: Nat,
    exponent: &Int,
    accuracy: Accuracy,
) -> Unpacked {
    let (em1, e1) = shift_to_target_exponent(spec, mantissa, exponent, accuracy);
    let rounded = em1.rounded_mantissa();
    let (em2, e2) = shift_to_target_exponent(spec, rounded, &e1, Accuracy::Exact);
    if is_zero(&em2.mantissa) {
        Unpacked::Zero(sign)
    } else {
        Unpacked::Finite(sign, em2.mantissa, e2)
    }
}

/// `decreaseExponent mantissa exponent targetExponent`: the mantissa shifted left down to the
/// target exponent (never right).
fn decrease_exponent(mantissa: Nat, exponent: &Int, target: &Int) -> (Nat, Int) {
    let shift = exponent.sub(target).to_nat();
    (mantissa.shiftl(&shift), exponent.sub(&of_nat(&shift)))
}

/// `round spec sign mantissa exponent`.
fn round(spec: &Spec, sign: Sign, mantissa: Nat, exponent: &Int) -> Unpacked {
    let target = spec.target_exponent(&total_exponent(&mantissa, exponent));
    let (m, e) = decrease_exponent(mantissa, exponent, &target);
    round_with_accuracy(spec, sign, m, &e, Accuracy::Exact)
}

/// `normalize spec mantissa exponent zeroSign`: `mantissa * 2 ^ exponent` rounded to the format.
pub(crate) fn normalize_spec(
    spec: &Spec,
    mantissa: &Int,
    exponent: &Int,
    zero_sign: Sign,
) -> Unpacked {
    match sign(mantissa) {
        Ordering::Less => round(spec, Sign::Negative, mantissa.neg().to_nat(), exponent),
        Ordering::Equal => Unpacked::Zero(zero_sign),
        Ordering::Greater => round(spec, Sign::Positive, mantissa.to_nat(), exponent),
    }
}

/// `ExtendedMantissa.instHShiftRightNat`'s `hShiftRight em n` (`instHShiftRightNat._lam_0`): `em >>> n`, i.e.
/// `n.repeat shiftRightOne em`, at once.
#[lean_obj::lean_export("Float.Model.UnpackedFloat.ExtendedMantissa.instHShiftRightNat._lam_0")]
pub fn extended_mantissa_inst_hshift_right_nat_lam_0(em: Obj, n: Obj) -> Obj {
    ExtendedMantissa::of_obj(&em)
        .shift_right(&<Nat as lean_obj::Value>::from_obj(n))
        .into_obj()
}

/// `UnpackedFloat.normalize spec mantissa exponent zeroSign`.
#[lean_obj::lean_export("Float.Model.UnpackedFloat.normalize", boxed, repr(x3 = u8))]
pub fn normalize(spec: &Format, mantissa: &Int, exponent: &Int, zero_sign: Sign) -> UnpackedFloat {
    normalize_spec(&Spec::of(spec), mantissa, exponent, zero_sign).into_lean()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `shiftRightOne`, as Round.lean defines it.
    fn shift_right_one(em: ExtendedMantissa) -> ExtendedMantissa {
        ExtendedMantissa {
            round_bit: test_bit(&em.mantissa, &nat(0)),
            sticky_bit: em.round_bit || em.sticky_bit,
            mantissa: em.mantissa.shiftr(&nat(1)),
        }
    }

    /// spec 002 FR29: shifting an extended mantissa by `n` at once is `n` single shifts, round
    /// and sticky bits included, and survives the object encoding the compiled loop uses.
    #[test]
    fn extended_mantissas_shift_at_once() {
        for m in [0u64, 1, 2, 3, 0b1011_0110, 0b1000_0000, 0xFFFF, 0x8001] {
            for (r, s) in [(false, false), (true, false), (false, true), (true, true)] {
                for n in 0u64..20 {
                    let em = || ExtendedMantissa {
                        mantissa: nat(m),
                        round_bit: r,
                        sticky_bit: s,
                    };
                    let mut slow = em();
                    for _ in 0..n {
                        slow = shift_right_one(slow);
                    }
                    let fast = ExtendedMantissa::of_obj(&repeat_tr_loop_at_shift_to_exponent(
                        nat(n).into_obj(),
                        em().into_obj(),
                    ));
                    assert_eq!(
                        (fast.mantissa.to_u64(), fast.round_bit, fast.sticky_bit),
                        (slow.mantissa.to_u64(), slow.round_bit, slow.sticky_bit),
                        "{m} {r} {s} {n}"
                    );
                }
            }
        }
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_float_model_unpackedfloat_extendedmantissa_insthshiftrightnat_lam_0_0() -> lean_obj::closure::Closure = "l_Float_Model_UnpackedFloat_ExtendedMantissa_instHShiftRightNat___lam__0" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.Model.UnpackedFloat.ExtendedMantissa.instHShiftRightNat", module = "Init.Data.Float.Model.Unpacked.Round")] pub c_l_float_model_unpackedfloat_extendedmantissa_insthshiftrightnat "Float.Model.UnpackedFloat.ExtendedMantissa.instHShiftRightNat" = {
        obj(p_l_float_model_unpackedfloat_extendedmantissa_insthshiftrightnat_lam_0_0())
    } }
}
