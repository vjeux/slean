//! Lean module `Std.Data.Iterators.Lemmas.Combinators.Monadic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod drop;
pub mod drop_while;
pub mod filter_map;
pub mod take_while;
pub mod zip;
