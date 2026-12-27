//! `Init.Data.Nat.Power2.Basic` (src/Init/Data/Nat/Power2/Basic.lean, Lean v4.36.0): the next
//! power of two.

use crate::arith::num::nat;
use lean_obj::Nat;

/// `Nat.nextPowerOfTwo.go n power` (private): the first `power * 2 ^ k` that is at least `n`
/// (`if power < n then go (power * 2) else power`).
#[lean_obj::lean_export("_private.Init.Data.Nat.Power2.Basic.0.Nat.nextPowerOfTwo.go", erased = [2], boxed, red_arg(x0 borrowed, x1), red_arg_boxed)]
pub fn next_power_of_two_go(n: &Nat, power: Nat) -> Nat {
    let mut power = power;
    while power < *n {
        power = power.mul(&nat(2));
    }
    power
}

/// `Nat.nextPowerOfTwo n`: `go 1`, the least power of two at least `n` (1 for 0).
#[lean_obj::lean_export("Nat.nextPowerOfTwo", boxed)]
pub fn next_power_of_two(n: &Nat) -> Nat {
    slean_rt::bits::next_power_of_two(n).unwrap_or_else(|| next_power_of_two_go(n, nat(1)))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: the next power of two of `n` is the least power of two at least `n`.
    #[test]
    fn next_powers_of_two_are_the_least_at_least() {
        for n in 0u64..=1100 {
            assert_eq!(
                next_power_of_two(&nat(n)).to_u64(),
                Some(n.max(1).next_power_of_two())
            );
        }
        assert_eq!(next_power_of_two_go(&nat(10), nat(3)).to_u64(), Some(12));
    }
}
