//! Lean module `Lean.Server.Completion`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod completion_collectors;
pub mod completion_info_selection;
pub mod completion_item_compression;
pub mod completion_resolution;
pub mod completion_utils;
pub mod eligible_header_decls;
pub mod import_completion;
pub mod synthetic_completion;
