//! Lean module `Lean.Meta.Tactic.Grind.AC`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod action;
pub mod denote_expr;
pub mod eq;
pub mod internalize;
pub mod inv;
pub mod pp;
pub mod proof;
pub mod seq;
pub mod to_expr;
pub mod types;
pub mod util;
pub mod var;
pub mod var_rename;
