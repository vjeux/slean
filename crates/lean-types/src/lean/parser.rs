//! Lean module `Lean.Parser`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod attr;
pub mod basic;
pub mod command;
pub mod r#do;
pub mod extension;
pub mod extra;
pub mod level;
pub mod module;
pub mod str_interpolation;
pub mod syntax;
pub mod tactic;
pub mod term;
pub mod types;
