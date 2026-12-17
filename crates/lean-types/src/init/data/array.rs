//! Lean module `Init.Data.Array`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod attach;
pub mod basic;
pub mod basic_aux;
pub mod bin_search;
pub mod bootstrap;
pub mod count;
pub mod decidable_eq;
pub mod erase;
pub mod extract;
pub mod fin_range;
pub mod find;
pub mod get_lit;
pub mod insert_idx;
pub mod insertion_sort;
pub mod int;
pub mod lemmas;
pub mod lex;
pub mod map_idx;
pub mod mem;
pub mod min_max;
pub mod monadic;
pub mod nat;
pub mod of_fn;
pub mod package;
pub mod perm;
pub mod q_sort;
pub mod range;
pub mod set;
pub mod sort;
pub mod subarray;
pub mod take_drop;
pub mod zip;
