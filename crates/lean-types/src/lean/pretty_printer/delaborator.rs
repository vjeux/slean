//! Lean module `Lean.PrettyPrinter.Delaborator`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod attributes;
pub mod basic;
pub mod builtins;
pub mod decl_with_sig;
pub mod field_notation;
pub mod metavariable;
pub mod options;
pub mod sub_expr;
pub mod top_down_analyze;
