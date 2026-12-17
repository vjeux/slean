//! Lean module `Init.Data.List.Nat`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod b_eq;
pub mod basic;
pub mod count;
pub mod erase;
pub mod find;
pub mod insert_idx;
pub mod modify;
pub mod pairwise;
pub mod perm;
pub mod prod;
pub mod range;
pub mod sublist;
pub mod sum;
pub mod take_drop;
