//! Lean module `Lean.Widget`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod commands;
pub mod diff;
pub mod interactive_code;
pub mod interactive_diagnostic;
pub mod interactive_goal;
pub mod tagged_text;
pub mod types;
pub mod user_widget;
