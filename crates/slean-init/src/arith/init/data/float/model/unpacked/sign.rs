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
pub fn to_bit_vec(s: Sign) -> BitVec {
    mk(sign_bit(s))
}
