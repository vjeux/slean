//! Lean module `Lean.Compiler.LCNF.EmitUtil`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "_private.Lean.Compiler.LCNF.EmitUtil.0.Lean.Compiler.LCNF.CollectUsedDeclsState"
)]
pub struct CollectUsedDeclsState {
    visited: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
    local_decls: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Decl>,
    ext_sigs: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Signature>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CollectUsedDeclsState;
}
