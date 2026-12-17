//! Lean module `Lake`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod all;
pub mod build;
pub mod check;
pub mod cli;
pub mod config;
pub mod dsl;
pub mod load;
pub mod reservoir;
pub mod toml;
pub mod util;
pub mod version;
