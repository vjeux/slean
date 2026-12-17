//! Lean module `Init.Data.String.Lemmas`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod decode;
pub mod find_pos;
pub mod hashable;
pub mod intercalate;
pub mod is_empty;
pub mod iter;
pub mod iterate;
pub mod length;
pub mod lossy;
pub mod modify;
pub mod order;
pub mod pattern;
pub mod search;
pub mod slice;
pub mod splits;
pub mod string_order;
pub mod take_drop;
