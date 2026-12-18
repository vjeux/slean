//! Lean module `Lean.Data.Markdown.Parser.Cursor`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Markdown.Cursor")]
pub struct Cursor {
    pos: crate::init::data::string::defs::SlicePos,
    stop: crate::init::data::string::defs::SlicePos,
    col: crate::lean::data::markdown::block::Columns,
    partial_tab: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Cursor;
}
