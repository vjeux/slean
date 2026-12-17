//! Lean module `Init.Data.Range.Polymorphic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod bit_vec;
pub mod char;
pub mod fin;
pub mod get_elem_tactic;
pub mod instances;
pub mod int;
pub mod int_lemmas;
pub mod internal;
pub mod iterators;
pub mod lemmas;
pub mod map;
pub mod nat;
pub mod nat_lemmas;
pub mod p_range;
pub mod range_iterator;
pub mod s_int;
pub mod stream;
pub mod u_int;
pub mod upward_enumerable;
