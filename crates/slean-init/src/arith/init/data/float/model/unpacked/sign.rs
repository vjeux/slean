//! `Init.Data.Float.Model.Unpacked.Sign` (src/Init/Data/Float/Model/Unpacked/Sign.lean, Lean
//! v4.36.0): the sign of an unpacked float.

use crate::arith::init::data::bit_vec::basic::mk;
use crate::arith::num::nat;
use lean_obj::Nat;
use lean_types::init::data::float::model::unpacked::sign::Sign;
use lean_types::init::prelude::BitVec;

/// The sign bit: 1 for `negative`, 0 for `positive`.
pub(crate) fn sign_bit(s: Sign) -> Nat {
    match s {
        Sign::Negative => nat(1),
        Sign::Positive => nat(0),
    }
}

/// `Sign.toBitVec`: `1#1` for `negative`, `0#1` for `positive`.
#[lean_obj::lean_export("Float.Model.UnpackedFloat.Sign.toBitVec", boxed, repr(x0 = u8))]
pub fn to_bit_vec(s: Sign) -> BitVec {
    mk(sign_bit(s))
}

// ---- `Sign`'s instances' compiled lambdas (Init/Data/Float/Model/Unpacked/Sign.lean; `negative`
// is 0, `positive` 1), ported from their source for a pure-Rust link (spec 002 FR28; frontend,
// at the coordinator's request). ----

/// `instance : Mul Sign` (`_lam_0`): positive when the signs agree.
#[lean_obj::lean_export("Float.Model.UnpackedFloat.Sign.instMul._lam_0", boxed)]
pub fn sign_inst_mul_lam(a: u8, b: u8) -> u8 {
    (a == b) as u8
}

/// `instance : Neg Sign` (`_lam_0`): the other sign.
#[lean_obj::lean_export("Float.Model.UnpackedFloat.Sign.instNeg._lam_0", boxed)]
pub fn sign_inst_neg_lam(a: u8) -> u8 {
    1 - a.min(1)
}

/// `instance : Ord Sign` (`_lam_0`): `negative < positive` (`Ordering`'s index).
#[lean_obj::lean_export("Float.Model.UnpackedFloat.Sign.instOrd._lam_0", boxed)]
pub fn sign_inst_ord_lam(a: u8, b: u8) -> u8 {
    match a.cmp(&b) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}
