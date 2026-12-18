//! Lean module `Lean.Data.Markdown.InlineSource`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "Lean.Markdown.InlineSource",
    ctor = "_private.Lean.Data.Markdown.InlineSource.0.Lean.Markdown.InlineSource.mk",
    trivial
)]
pub struct InlineSource {
    lines: lean_obj::LArray<crate::init::data::string::subslice::Subslice>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct InlineSource;
}
