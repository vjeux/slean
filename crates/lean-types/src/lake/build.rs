//! Lean module `Lake.Build`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod actions;
pub mod common;
pub mod context;
pub mod data;
pub mod executable;
pub mod extern_lib;
pub mod facets;
pub mod fetch;
pub mod index;
pub mod info;
pub mod infos;
pub mod init_facets;
pub mod input_file;
pub mod job;
pub mod key;
pub mod library;
pub mod module;
pub mod module_artifacts;
pub mod package;
pub mod run;
pub mod store;
pub mod target;
pub mod targets;
pub mod topological;
pub mod trace;
