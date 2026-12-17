//! Lean module `Init.Data.Vector`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod algebra;
pub mod attach;
pub mod basic;
pub mod count;
pub mod decidable_eq;
pub mod erase;
pub mod extract;
pub mod fin_range;
pub mod find;
pub mod insert_idx;
pub mod int;
pub mod lemmas;
pub mod lex;
pub mod map_idx;
pub mod monadic;
pub mod nat;
pub mod of_fn;
pub mod package;
pub mod perm;
pub mod range;
pub mod stream;
pub mod zip;
