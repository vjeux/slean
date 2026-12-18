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

#[lean_obj::lean_struct(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.InlineTokenizerState"
)]
pub struct InlineTokenizerState {
    out: lean_obj::LArray<crate::lean::data::markdown::parser::emphasis::InlineTok>,
    rest: crate::lean::data::markdown::inline_cursor::InlineCursor,
    text_start: crate::init::data::string::defs::SlicePos,
    prev_char: u32,
    brackets: lean_obj::LArray<BracketOpener>,
    last_backtick_sequence: crate::lean_std::data::hash_map::basic::HashMap<
        lean_obj::Nat,
        crate::init::data::string::defs::SlicePos,
    >,
    backticks_scanned: bool,
    html_scans: crate::lean::data::markdown::parser::html::HtmlScanMemo,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BracketOpener;
    pub struct InlineTokenizerState;
}
