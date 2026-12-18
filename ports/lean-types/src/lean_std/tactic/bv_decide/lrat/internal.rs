//! Lean module `Std.Tactic.BVDecide.LRAT.Internal`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod add;
pub mod assignment;
pub mod basic;
pub mod checker;
pub mod delete;
pub mod empty;
pub mod lrat_checker;
pub mod rat;
pub mod rup;
