//! Init/Data/Bool.lean (Lean 4, Apache 2.0): `Bool.toNat` (spec 002 FR29).

use lean_obj::Nat;

/// `Bool.toNat b`: 1 for `true`, 0 for `false`.
#[lean_obj::lean_export("Bool.toNat", boxed)]
pub fn bool_to_nat(b: bool) -> Nat {
    Nat::small(b as usize)
}

/// `Bool.instMax`'s `max` (`_lam_0`): `x || y`.
#[lean_obj::lean_export("Bool.instMax._lam_0", boxed)]
pub fn bool_inst_max_lam(x: u8, y: u8) -> u8 {
    if x == 0 { y } else { x }
}

/// `Bool.instMin`'s `min` (`_lam_0`): `x && y`.
#[lean_obj::lean_export("Bool.instMin._lam_0", boxed)]
pub fn bool_inst_min_lam(x: u8, y: u8) -> u8 {
    if x == 0 { x } else { y }
}
