//! Lean module `Lake.CLI`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod actions;
pub mod build;
pub mod builtin_lint;
pub mod check;
pub mod error;
pub mod help;
pub mod init;
pub mod main;
pub mod samply;
pub mod serve;
pub mod shake;
pub mod translate;
