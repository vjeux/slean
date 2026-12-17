//! Lean module `Lean.Elab.DocString.Builtin.Postponed`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Doc.PostponedKind", trivial)]
pub struct PostponedKind {
    name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Doc.PostponedName", trivial)]
pub struct PostponedName {
    name: crate::init::prelude::Name,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PostponedKind;
    pub struct PostponedName;
}
