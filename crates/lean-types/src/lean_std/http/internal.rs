//! Lean module `Std.Http.Internal`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod char;
pub mod chunked_buffer;
pub mod encode;
pub mod index_multi_map;
pub mod lower_case;
pub mod string;
