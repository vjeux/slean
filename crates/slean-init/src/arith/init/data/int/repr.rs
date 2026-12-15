//! `Init.Data.Int.Repr` (src/Init/Data/Int/Repr.lean, Lean v4.36.0): integers in decimal.

use lean_obj::{Int, LString};

/// `Int.repr i`: `Nat.repr m` for `ofNat m`, `"-" ++ Nat.repr (m + 1)` for `negSucc m`.
pub fn repr(i: &Int) -> LString {
    LString::new(&i.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::{int, nat};

    /// spec 002 FR29: integers print in decimal, a negative one with a minus sign.
    #[test]
    fn integers_print_in_decimal() {
        assert_eq!(repr(&int(0)).as_str(), "0");
        assert_eq!(repr(&int(42)).as_str(), "42");
        assert_eq!(repr(&int(-1)).as_str(), "-1");
        assert_eq!(repr(&int(i64::MIN)).as_str(), "-9223372036854775808");
        let big = Int::of_nat(&nat(10).pow(&nat(30))).neg();
        assert_eq!(repr(&big).as_str(), "-1000000000000000000000000000000");
    }
}
