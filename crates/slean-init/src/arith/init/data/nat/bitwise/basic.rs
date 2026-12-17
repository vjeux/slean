//! `Init.Data.Nat.Bitwise.Basic` (src/Init/Data/Nat/Bitwise/Basic.lean, Lean v4.36.0): bit tests on
//! natural numbers. (`Nat.shiftLeft` and the other `@[extern]` operations are the runtime's,
//! lean-obj's `Nat::shiftl` and siblings.)

use lean_obj::Nat;

/// `Nat.testBit m n`: `1 &&& (m >>> n) != 0`.
#[lean_obj::lean_export("Nat.testBit", boxed)]
pub fn test_bit(m: &Nat, n: &Nat) -> bool {
    crate::arith::num::test_bit(m, n)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::nat;

    /// spec 002 FR29: `Nat.testBit` reads the bits of small and big numbers, 0 past the top.
    #[test]
    fn bit_tests_read_every_bit() {
        for m in 0u64..=70 {
            for n in 0u64..=10 {
                assert_eq!(test_bit(&nat(m), &nat(n)), (m >> n) & 1 == 1);
            }
        }
        let big = nat(1).shiftl(&nat(200)).add(&nat(5));
        assert!(test_bit(&big, &nat(200)) && test_bit(&big, &nat(0)) && test_bit(&big, &nat(2)));
        assert!(
            !test_bit(&big, &nat(1)) && !test_bit(&big, &nat(199)) && !test_bit(&big, &nat(201))
        );
        assert!(!test_bit(&big, &nat(1).shiftl(&nat(80))));
    }
}
