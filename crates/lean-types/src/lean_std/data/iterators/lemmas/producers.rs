//! Lean module `Std.Data.Iterators.Lemmas.Producers`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod array;
pub mod empty;
pub mod monadic;
pub mod range;
pub mod repeat;
pub mod slice;
pub mod vector;
