//! Lean module `Init.Data.Int`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod bitwise;
pub mod compare;
pub mod cooper;
pub mod div_mod;
pub mod gcd;
pub mod lemmas;
pub mod lemmas_aux;
pub mod linear;
pub mod of_nat;
pub mod order;
pub mod package;
pub mod pow;
pub mod repr;
pub mod to_string;
