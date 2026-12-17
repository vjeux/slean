//! Lean module `Init.Data.Order`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod classes;
pub mod classes_extra;
pub mod factories;
pub mod factories_extra;
pub mod lemmas;
pub mod lemmas_extra;
pub mod min_max_on;
pub mod opposite;
pub mod ord;
pub mod package_factories;
