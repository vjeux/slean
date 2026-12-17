//! `Init.Data.Float.Model.Unpacked.Pack.Basic` (src/Init/Data/Float/Model/Unpacked/Pack/Basic.lean,
//! Lean v4.36.0): packing an unpacked float into its format's bits.

use crate::arith::init::data::bit_vec::basic::{mk, val};
use crate::arith::init::data::float::model::format::basic::Spec;
use crate::arith::init::data::float::model::unpacked::basic::Unpacked;
use crate::arith::init::data::float::model::unpacked::sign::sign_bit;
use crate::arith::init::data::nat::log2::log2;
use crate::arith::num::{mod_two_pow, nat, of_nat, two_pow};
use lean_obj::Nat;
use lean_types::init::data::float::model::format::basic::Format;
use lean_types::init::data::float::model::unpacked::basic::UnpackedFloat;
use lean_types::init::data::float::model::unpacked::sign::Sign;
use lean_types::init::prelude::BitVec;

/// `packComponents spec sign exponent mantissa`'s value: `sign.toBitVec ++ exponent ++
/// mantissa`, the exponent `exponentBits` wide and the mantissa `mantissaBitsWithoutImplicit`.
fn components(spec: &Spec, sign: Sign, exponent: &Nat, mantissa: &Nat) -> Nat {
    sign_bit(sign)
        .shiftl(&spec.eb)
        .lor(exponent)
        .shiftl(&spec.mb)
        .lor(mantissa)
}

/// The all-ones exponent, `-1#exponentBits`.
fn ones_exponent(spec: &Spec) -> Nat {
    two_pow(&spec.eb).sub(&nat(1))
}

/// `packedNaN spec`: `packComponents spec .positive (-1#_) (1#_ <<< (mantissaBitsWithoutImplicit
/// - 1))`, the quiet NaN.
fn packed_nan(spec: &Spec) -> Nat {
    let one = mod_two_pow(&nat(1), &spec.mb);
    let quiet = mod_two_pow(&one.shiftl(&spec.mb.sub(&nat(1))), &spec.mb);
    components(spec, Sign::Positive, &ones_exponent(spec), &quiet)
}

/// `pack spec f`'s value: NaN, infinities and zeros by their patterns; a finite float whose
/// biased exponent overflows the format as infinity, a normal one (its mantissa
/// `mantissaBits` wide) with its biased exponent and its mantissa less the implicit bit, a
/// subnormal one with exponent 0.
pub(crate) fn pack_spec(spec: &Spec, f: &Unpacked) -> Nat {
    match f {
        Unpacked::NotANumber => packed_nan(spec),
        Unpacked::Infinity(s) => components(spec, *s, &ones_exponent(spec), &nat(0)),
        Unpacked::Zero(s) => components(spec, *s, &nat(0), &nat(0)),
        Unpacked::Finite(s, m, e) => {
            let biased = e
                .add(&of_nat(&spec.exponent_bias()))
                .add(&of_nat(&spec.mb))
                .to_nat();
            if two_pow(&spec.eb) <= biased.add(&nat(1)) {
                components(spec, *s, &ones_exponent(spec), &nat(0))
            } else if log2(m).add(&nat(1)) == spec.mantissa_bits() {
                let exponent = mod_two_pow(&biased, &spec.eb);
                components(spec, *s, &exponent, &mod_two_pow(m, &spec.mb))
            } else {
                components(spec, *s, &nat(0), &mod_two_pow(m, &spec.mb))
            }
        }
    }
}

/// `UnpackedFloat.packComponents spec sign exponent mantissa`.
#[lean_obj::lean_export("Float.Model.UnpackedFloat.packComponents", boxed, repr(x1 = u8))]
pub fn pack_components(spec: &Format, sign: Sign, exponent: &BitVec, mantissa: &BitVec) -> BitVec {
    mk(components(
        &Spec::of(spec),
        sign,
        val(exponent),
        val(mantissa),
    ))
}

/// `UnpackedFloat.packedNaN spec`.
#[lean_obj::lean_export("Float.Model.UnpackedFloat.packedNaN", boxed)]
pub fn packed_na_n(spec: &Format) -> BitVec {
    mk(packed_nan(&Spec::of(spec)))
}

/// `UnpackedFloat.pack spec f`.
#[lean_obj::lean_export("Float.Model.UnpackedFloat.pack", boxed)]
pub fn pack(spec: Format, f: &UnpackedFloat) -> BitVec {
    mk(pack_spec(&Spec::of(&spec), &Unpacked::of(f)))
}
