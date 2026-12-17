//! Lean module `Init.Data.String.Lemmas.Pattern`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod char;
pub mod find;
pub mod memcmp;
pub mod pred;
pub mod split;
pub mod string;
pub mod take_drop;
