//! Lean module `Std`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod r#async;
pub mod data;
pub mod r#do;
pub mod http;
pub mod internal;
pub mod net;
pub mod sat;
pub mod sync;
pub mod tactic;
pub mod time;
pub mod wp;
