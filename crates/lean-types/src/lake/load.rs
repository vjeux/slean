//! Lean module `Lake.Load`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod config;
pub mod lean;
pub mod manifest;
pub mod materialize;
pub mod package;
pub mod resolve;
pub mod toml;
pub mod workspace;
