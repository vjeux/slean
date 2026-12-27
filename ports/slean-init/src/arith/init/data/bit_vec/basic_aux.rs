//! `Init.Data.BitVec.BasicAux` (src/Init/Data/BitVec/BasicAux.lean, Lean v4.37.0): bit vector
//! addition, subtraction and the clamping conversion from natural numbers.

use crate::arith::init::data::bit_vec::basic::{mk, of_nat, val};
use crate::arith::num::{lt_two_pow, nat, two_pow};
use lean_obj::Nat;
use lean_types::init::prelude::BitVec;
use slean_rt::bits;

/// `BitVec.ofNatClamp w n`: `n` if `n < 2 ^ w`, else `2 ^ w - 1`.
#[lean_obj::lean_export("BitVec.ofNatClamp", boxed)]
pub fn of_nat_clamp(w: &Nat, n: &Nat) -> BitVec {
    if lt_two_pow(n, w) {
        mk(n.clone())
    } else {
        mk(two_pow(w).sub(&nat(1)))
    }
}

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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: `BitVec.ofNatClamp` keeps a number below `2 ^ w` and saturates above it.
    #[test]
    fn clamping_saturates_at_the_width() {
        let v = |x: BitVec| val(&x).to_u64().expect("small");
        assert_eq!(v(of_nat_clamp(&nat(8), &nat(200))), 200);
        assert_eq!(v(of_nat_clamp(&nat(8), &nat(256))), 255);
        assert_eq!(v(of_nat_clamp(&nat(8), &nat(1000))), 255);
        assert_eq!(v(of_nat_clamp(&nat(0), &nat(5))), 0);
        let big = nat(1).shiftl(&nat(100));
        assert_eq!(val(&of_nat_clamp(&nat(64), &big)), &nat(u64::MAX));
    }
}
