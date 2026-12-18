//! Lean module `Init.Data.Nat`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod bitwise;
pub mod compare;
pub mod control;
pub mod coprime;
pub mod div;
pub mod dvd;
pub mod extended_gcd;
pub mod fold;
pub mod gcd;
pub mod internal;
pub mod lcm;
pub mod lemmas;
pub mod log2;
pub mod min_max;
pub mod mod_;
pub mod order;
pub mod package;
pub mod pow_mod;
pub mod power2;
pub mod simproc;
pub mod sqrt;
pub mod to_string;
