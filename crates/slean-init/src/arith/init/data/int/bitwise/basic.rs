//! `Init.Data.Int.Bitwise.Basic` (src/Init/Data/Int/Bitwise/Basic.lean, Lean v4.36.0): the
//! bitwise operations on integers as infinite two's complement bit sequences.

use crate::arith::num::{int, is_neg, of_nat};
use lean_obj::{Int, Nat};

/// `Int.not a`: `ofNat n ↦ negSucc n`, `negSucc n ↦ ofNat n`, that is `-a - 1`.
#[lean_obj::lean_export("Int.not", boxed)]
pub fn not(a: &Int) -> Int {
    a.neg().sub(&int(1))
}

/// `Int.shiftRight a s`: `ofNat n ↦ ofNat (n >>> s)`, `negSucc n ↦ negSucc (n >>> s)`.
#[lean_obj::lean_export("Int.shiftRight", boxed)]
pub fn shift_right(a: &Int, s: &Nat) -> Int {
    if is_neg(a) {
        // `a = negSucc n` with `n = -a - 1`.
        let n = a.neg().sub(&int(1)).to_nat();
        of_nat(&n.shiftr(s)).neg().sub(&int(1))
    } else {
        of_nat(&a.to_nat().shiftr(s))
    }
}

/// `Int.shiftLeft a s`: `ofNat n ↦ ofNat (n <<< s)`, `negSucc n ↦ negSucc (((n + 1) <<< s) - 1)`,
/// that is `a * 2 ^ s`.
#[lean_obj::lean_export("Int.shiftLeft", boxed)]
pub fn shift_left(a: &Int, s: &Nat) -> Int {
    if is_neg(a) {
        of_nat(&a.nat_abs().shiftl(s)).neg()
    } else {
        of_nat(&a.to_nat().shiftl(s))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::nat;

    /// spec 002 FR29: the integer shifts and complement are two's complement arithmetic (the
    /// right shift rounds toward negative infinity).
    #[test]
    fn integer_bitwise_operations_are_twos_complement() {
        for a in -40i64..=40 {
            assert_eq!(not(&int(a)).to_i64(), Some(!a));
            for s in 0u64..=8 {
                assert_eq!(
                    shift_right(&int(a), &nat(s)).to_i64(),
                    Some(a >> s),
                    "{a} >>> {s}"
                );
                assert_eq!(
                    shift_left(&int(a), &nat(s)).to_i64(),
                    Some(a << s),
                    "{a} <<< {s}"
                );
            }
        }
        let big = shift_left(&int(-3), &nat(100));
        assert_eq!(shift_right(&big, &nat(100)).to_i64(), Some(-3));
        assert_eq!(shift_right(&int(-1), &nat(1000)).to_i64(), Some(-1));
    }
}
