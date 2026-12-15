//! `Init.Data.Nat.Log2` (src/Init/Data/Nat/Log2.lean, Lean v4.36.0): the base-2 logarithm.
//! `Nat.log2` is `@[extern "lean_nat_log2"]`; this is its value for Rust callers, with no
//! foreign call.

use crate::arith::num::{bit_len, nat};
use lean_obj::Nat;

/// `Nat.log2 n`: the index of the highest set bit of `n`, `0` for `0`.
pub fn log2(n: &Nat) -> Nat {
    nat(bit_len(n).saturating_sub(1))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: `Nat.log2` is the floor of the base-2 logarithm, 0 at 0.
    #[test]
    fn log2_is_the_highest_set_bit() {
        assert_eq!(log2(&nat(0)).to_u64(), Some(0));
        for n in 1u64..=1000 {
            assert_eq!(
                log2(&nat(n)).to_u64(),
                Some(u64::from(63 - n.leading_zeros()))
            );
        }
        assert_eq!(log2(&nat(u64::MAX)).to_u64(), Some(63));
        assert_eq!(log2(&nat(1).shiftl(&nat(300))).to_u64(), Some(300));
    }
}
