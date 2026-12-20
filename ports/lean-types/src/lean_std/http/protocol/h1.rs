//! Lean module `Std.Http.Protocol.H1`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod config;
pub mod error;
pub mod event;
pub mod input;
pub mod message;
pub mod parser;
pub mod reader;
pub mod redirect;
pub mod writer;
