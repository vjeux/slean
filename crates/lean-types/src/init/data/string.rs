//! Lean module `Init.Data.String`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod bootstrap;
pub mod compare;
pub mod csimp;
pub mod decode;
pub mod defs;
pub mod extra;
pub mod find_pos;
pub mod hashable;
pub mod iter;
pub mod iterate;
pub mod iterator;
pub mod legacy;
pub mod lemmas;
pub mod length;
pub mod lossy;
pub mod modify;
pub mod order_instances;
pub mod pattern;
pub mod pos_raw;
pub mod search;
pub mod slice;
pub mod stream;
pub mod subslice;
pub mod substring;
pub mod take_drop;
pub mod termination;
pub mod to_slice;
