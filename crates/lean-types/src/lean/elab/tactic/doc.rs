//! Lean module `Lean.Elab.Tactic.Doc`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Doc.TacticDoc")]
pub struct TacticDoc {
    internal_name: crate::init::prelude::Name,
    user_name: lean_obj::LString,
    tags: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
    doc_string: crate::Option<lean_obj::LString>,
    extension_docs: lean_obj::LArray<lean_obj::LString>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TacticDoc;
}
