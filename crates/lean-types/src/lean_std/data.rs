//! Lean module `Std.Data`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod byte_slice;
pub mod d_hash_map;
pub mod d_tree_map;
pub mod ext_d_hash_map;
pub mod ext_d_tree_map;
pub mod ext_hash_map;
pub mod ext_hash_set;
pub mod ext_tree_map;
pub mod ext_tree_set;
pub mod hash_map;
pub mod hash_set;
pub mod internal;
pub mod iterators;
pub mod string;
pub mod tree_map;
pub mod tree_set;
