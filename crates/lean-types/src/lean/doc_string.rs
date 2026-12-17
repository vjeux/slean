//! Lean module `Lean.DocString`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod add;
pub mod deferred_check;
pub mod extension;
pub mod formatter;
pub mod links;
pub mod markdown;
pub mod parser;
pub mod syntax;
pub mod types;
pub mod view;
