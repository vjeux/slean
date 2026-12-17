//! Lean module `Std.Async`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod context_async;
pub mod dns;
pub mod io;
pub mod process;
pub mod select;
pub mod signal;
pub mod system;
pub mod tcp;
pub mod timer;
pub mod udp;
