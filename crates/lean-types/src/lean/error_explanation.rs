//! Lean module `Lean.ErrorExplanation`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.ErrorExplanation")]
pub struct ErrorExplanation {
    doc: lean_obj::LString,
    metadata: Metadata,
    #[lean("declLoc?")]
    decl_loc_q: crate::Option<crate::lean::data::declaration_range::DeclarationLocation>,
}

#[lean_obj::lean_struct("Lean.ErrorExplanation.Metadata")]
#[derive(LeanToJson, LeanFromJson)]
pub struct Metadata {
    summary: lean_obj::LString,
    since_version: lean_obj::LString,
    #[lean(scalar = u8)]
    severity: crate::lean::message::MessageSeverity,
    #[lean("removedVersion?")]
    removed_version_q: crate::Option<lean_obj::LString>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ErrorExplanation;
    pub struct Metadata;
}
