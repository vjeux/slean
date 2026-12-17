//! Lean module `Init.Data`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod ac;
pub mod array;
pub mod b_eq;
pub mod bit_vec;
pub mod bool;
pub mod byte_array;
pub mod cast;
pub mod char;
pub mod dyadic;
pub mod erased;
pub mod fin;
pub mod float;
pub mod float_array;
pub mod format;
pub mod function;
pub mod hashable;
pub mod int;
pub mod iterators;
pub mod lawful_hashable;
pub mod list;
pub mod nat;
pub mod ne_zero;
pub mod of_scientific;
pub mod option;
pub mod ord;
pub mod order;
pub mod p_lift;
pub mod prod;
pub mod queue;
pub mod r_array;
pub mod random;
pub mod range;
pub mod rat;
pub mod repr;
pub mod s_int;
pub mod slice;
pub mod stream;
pub mod string;
pub mod subtype;
pub mod sum;
pub mod to_string;
pub mod u_int;
pub mod u_lift;
pub mod vector;
pub mod zero;
