//! Lean module `Std.Sync`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod barrier;
pub mod basic;
pub mod broadcast;
pub mod cancellation_context;
pub mod cancellation_token;
pub mod channel;
pub mod mutex;
pub mod notify;
pub mod recursive_mutex;
pub mod semaphore;
pub mod shared_mutex;
pub mod stream_map;
