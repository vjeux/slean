//! Lean module `Init.Grind.Ring`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod comm_semiring_adapter;
pub mod comm_solver;
pub mod envelope;
pub mod field;
pub mod field_solver;
pub mod int_solver;
pub mod of_scientific;
