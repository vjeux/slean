//! Lean module `Lean.Meta.Hint`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.Hint.DiffGranularity")]
pub enum DiffGranularity {
    Auto,
    Char,
    Word,
    All,
    None,
}

#[lean_obj::lean_struct("Lean.Meta.Hint.Suggestion")]
pub struct Suggestion {
    to_try_this_suggestion: crate::lean::meta::try_this::Suggestion,
    #[lean("span?")]
    span_q: crate::Option<crate::init::prelude::Syntax>,
    #[lean("previewSpan?")]
    preview_span_q: crate::Option<crate::init::prelude::Syntax>,
    #[lean(scalar = u8)]
    diff_granularity: DiffGranularity,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Suggestion;
}
