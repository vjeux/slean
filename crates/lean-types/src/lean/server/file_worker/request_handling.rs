//! Lean module `Lean.Server.FileWorker.RequestHandling`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.FileWorker.NamespaceEntry")]
pub struct NamespaceEntry {
    name: crate::List<crate::init::prelude::Name>,
    stx: crate::init::prelude::Syntax,
    selection: crate::init::prelude::Syntax,
    prev_siblings: lean_obj::LArray<crate::lean::data::lsp::language_features::DocumentSymbol>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct NamespaceEntry;
}
