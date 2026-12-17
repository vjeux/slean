//! Lean module `Lean.Data.Lsp`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod basic_aux;
pub mod cancel_params;
pub mod capabilities;
pub mod client;
pub mod code_actions;
pub mod communication;
pub mod diagnostics;
pub mod extra;
pub mod init_shutdown;
pub mod internal;
pub mod ipc;
pub mod language_features;
pub mod text_sync;
pub mod utf16;
pub mod window;
pub mod workspace;
