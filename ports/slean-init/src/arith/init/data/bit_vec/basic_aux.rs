//! `Init.Data.BitVec.BasicAux` (src/Init/Data/BitVec/BasicAux.lean): bit vector addition and
//! subtraction.

use crate::arith::init::data::bit_vec::basic::{mk, of_nat, val};
use crate::arith::num::two_pow;
use lean_obj::Nat;
use lean_types::init::prelude::BitVec;
use slean_rt::bits;

/// `BitVec.add x y`: `BitVec.ofNat n (x.toNat + y.toNat)`.
#[lean_obj::lean_export("BitVec.add", boxed)]
pub fn add(n: &Nat, x: &BitVec, y: &BitVec) -> BitVec {
    bits::add(n, val(x), val(y)).map_or_else(|| of_nat(n, &val(x).add(val(y))), mk)
}

/// `BitVec.sub x y`: `BitVec.ofNat n ((2 ^ n - y.toNat) + x.toNat)`.
#[lean_obj::lean_export("BitVec.sub", boxed)]
pub fn sub(n: &Nat, x: &BitVec, y: &BitVec) -> BitVec {
    bits::sub(n, val(x), val(y)).map_or_else(|| of_nat(n, &two_pow(n).sub(val(y)).add(val(x))), mk)
}
