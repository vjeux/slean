//! Lean module `Lean.Meta.Sorry`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.SorryLabelView", trivial)]
pub struct SorryLabelView {
    #[lean("module?")]
    module_q: crate::Option<crate::lean::data::declaration_range::DeclarationLocation>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SorryLabelView;
}
