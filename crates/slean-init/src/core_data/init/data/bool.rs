//! Init/Data/Bool.lean (Lean 4, Apache 2.0): `Bool.toNat` (spec 002 FR29).

use lean_obj::Nat;

/// `Bool.toNat b`: 1 for `true`, 0 for `false`.
pub fn bool_to_nat(b: bool) -> Nat {
    Nat::small(b as usize)
}
