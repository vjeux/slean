//! Lean module `Init.Data.Iterators.Lemmas.Combinators`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod append;
pub mod attach;
pub mod filter_map;
pub mod flat_map;
pub mod monadic;
pub mod take;
pub mod u_lift;
