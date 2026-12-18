//! Lean module `Lean.Data.Markdown.Parser.Inline`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.BracketOpener")]
pub struct BracketOpener {
    tok_idx: lean_obj::Nat,
    #[lean("bang?")]
    bang_q: crate::Option<crate::init::data::string::subslice::Subslice>,
    open_bracket: crate::init::data::string::subslice::Subslice,
    active: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BracketOpener;
}
