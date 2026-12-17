//! Lean module `Lake.DSL`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod attributes;
pub mod attributes_core;
pub mod config;
pub mod decl_util;
pub mod extensions;
pub mod key;
pub mod meta;
pub mod package;
pub mod require;
pub mod script;
pub mod syntax;
pub mod targets;
pub mod ver_lit;
