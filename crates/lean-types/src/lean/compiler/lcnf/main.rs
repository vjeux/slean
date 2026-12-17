//! Lean module `Lean.Compiler.LCNF.Main`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.PostponedCompileDecls")]
pub struct PostponedCompileDecls {
    decl_names: lean_obj::LArray<crate::init::prelude::Name>,
    options: crate::lean::data::options::Options,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PostponedCompileDecls;
}
