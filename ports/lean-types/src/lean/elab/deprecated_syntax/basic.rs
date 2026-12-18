//! Lean module `Lean.Elab.DeprecatedSyntax.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.SyntaxDeprecationEntry")]
pub struct SyntaxDeprecationEntry {
    kind: crate::init::prelude::Name,
    #[lean("text?")]
    text_q: crate::Option<lean_obj::LString>,
    #[lean("since?")]
    since_q: crate::Option<lean_obj::LString>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SyntaxDeprecationEntry;
}
