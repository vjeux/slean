//! Lean module `Init.Data.Float.Model.Unpacked.Operations`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod add;
pub mod compare;
pub mod div;
pub mod fma;
pub mod min_max;
pub mod mul;
pub mod of_nat;
pub mod of_scientific;
pub mod sign;
pub mod sqrt;
pub mod status;
pub mod sub;
pub mod to_nat;
