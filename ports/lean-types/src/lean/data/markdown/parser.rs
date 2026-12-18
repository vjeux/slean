//! Lean module `Lean.Data.Markdown.Parser`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod block;
pub mod block_zipper;
pub mod children;
pub mod cursor;
pub mod emphasis;
pub mod html;
pub mod inline;
