//! Lean module `Lean.Compiler`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod borrowed_annotation;
pub mod c_simp_attr;
pub mod closed_term_cache;
pub mod export_attr;
pub mod extern_attr;
pub mod ffi;
pub mod implemented_by_attr;
pub mod init_attr;
pub mod inline_attrs;
pub mod ir;
pub mod lcnf;
pub mod main;
pub mod meta_attr;
pub mod mod_pkg_ext;
pub mod name_demangling;
pub mod name_mangling;
pub mod never_extract_attr;
pub mod noncomputable_attr;
pub mod old;
pub mod options;
pub mod specialize;
