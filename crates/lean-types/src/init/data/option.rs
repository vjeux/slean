//! Lean module `Init.Data.Option`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod array;
pub mod attach;
pub mod basic;
pub mod basic_aux;
pub mod coe;
pub mod function;
pub mod instances;
pub mod lemmas;
pub mod list;
pub mod monadic;
