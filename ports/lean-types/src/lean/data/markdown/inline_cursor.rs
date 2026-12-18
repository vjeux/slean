//! Lean module `Lean.Data.Markdown.InlineCursor`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Markdown.InlineCursor")]
pub struct InlineCursor {
    source: crate::lean::data::markdown::inline_source::InlineSource,
    line: lean_obj::Nat,
    start_pos: crate::init::data::string::defs::SlicePos,
    stop_pos: crate::init::data::string::defs::SlicePos,
}

#[lean_obj::lean_struct("Lean.Markdown.InlineContext")]
pub struct InlineContext {
    refs: lean_obj::Obj,
    src: crate::lean::data::markdown::inline_source::InlineSource,
    extensions: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct InlineContext;
    pub struct InlineCursor;
}
