//! Lean module `Std.Data.DHashMap`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod additional_operations;
pub mod basic;
pub mod decidable_equiv;
pub mod internal;
pub mod iterator;
pub mod iterator_lemmas;
pub mod lemmas;
pub mod raw;
pub mod raw_decidable_equiv;
pub mod raw_def;
pub mod raw_lemmas;
