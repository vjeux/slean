//! Lean module `Init.Control`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod r#do;
pub mod e_state;
pub mod except;
pub mod except_cps;
pub mod id;
pub mod lawful;
pub mod monad_attach;
pub mod option;
pub mod reader;
pub mod state;
pub mod state_cps;
pub mod state_ref;
