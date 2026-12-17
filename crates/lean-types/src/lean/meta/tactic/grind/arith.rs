//! Lean module `Lean.Meta.Tactic.Grind.Arith`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod comm_ring;
pub mod cutsat;
pub mod field_norm_num;
pub mod is_relevant;
pub mod linear;
pub mod main;
pub mod model;
pub mod model_util;
pub mod propagate;
pub mod simproc;
pub mod types;
pub mod util;
