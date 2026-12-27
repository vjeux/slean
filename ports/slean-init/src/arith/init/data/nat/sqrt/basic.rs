//! `Init.Data.Nat.Sqrt.Basic` (src/Init/Data/Nat/Sqrt/Basic.lean, Lean v4.36.0): the square root,
//! by another algorithm than Lean's, which gives the same (`proofs/big-numbers`).

use lean_obj::Nat;

/// `Nat.sqrt n`: the largest number whose square is at most `n`.
#[lean_obj::lean_export("Nat.sqrt", boxed)]
pub fn sqrt(n: &Nat) -> Nat {
    slean_rt::nat::sqrt(n)
}
