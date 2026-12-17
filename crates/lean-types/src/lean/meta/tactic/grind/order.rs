//! Lean module `Lean.Meta.Tactic.Grind.Order`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod assert;
pub mod internalize;
pub mod order_m;
pub mod proof;
pub mod struct_id;
pub mod types;
pub mod util;
