//! Lean module `Lean.Server.CodeActions.UnknownIdentifier`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.FileWorker.Insertion")]
pub struct Insertion {
    full_name: crate::init::prelude::Name,
    edit: crate::lean::data::lsp::basic::TextEdit,
}

#[lean_obj::lean_struct("Lean.Server.FileWorker.Query")]
pub struct Query {
    to_lean_module_query: crate::lean::data::lsp::internal::LeanModuleQuery,
    ctx: crate::lean::elab::info_tree::types::ContextInfo,
    determine_insertion: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Insertion;
    pub struct Query;
}
