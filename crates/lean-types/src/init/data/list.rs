//! Lean module `Init.Data.List`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod attach;
pub mod basic;
pub mod basic_aux;
pub mod control;
pub mod control_impl;
pub mod count;
pub mod erase;
pub mod fin_range;
pub mod find;
pub mod r#impl;
pub mod int;
pub mod lemmas;
pub mod lex;
pub mod map_idx;
pub mod min_max;
pub mod min_max_idx;
pub mod min_max_on;
pub mod monadic;
pub mod nat;
pub mod notation;
pub mod of_fn;
pub mod package;
pub mod pairwise;
pub mod perm;
pub mod range;
pub mod scan;
pub mod sort;
pub mod split_on;
pub mod sublist;
pub mod take_drop;
pub mod to_array;
pub mod to_array_impl;
pub mod zip;
