//! Lean module `Lean.Data.Markdown.Parser.Block`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.AtxHeadingMatch")]
pub struct AtxHeadingMatch {
    level: lean_obj::Nat,
    hashes: crate::init::data::string::subslice::Subslice,
    content: crate::init::data::string::subslice::Subslice,
    close_hashes: crate::Option<crate::init::data::string::subslice::Subslice>,
}

#[lean_obj::lean_struct("_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.ContState")]
pub struct ContState {
    to_line_state: LineState,
    matched: lean_obj::Nat,
}

#[lean_obj::lean_struct("_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.IndentedLine")]
pub struct IndentedLine {
    after: crate::lean::data::markdown::parser::cursor::Cursor,
    indent: crate::lean::data::markdown::block::Columns,
}

#[lean_obj::lean_struct("_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.LineState")]
pub struct LineState {
    zipper: crate::lean::data::markdown::parser::block_zipper::BlockZipper,
    cursor: crate::lean::data::markdown::parser::cursor::Cursor,
}

#[lean_obj::lean_struct("_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.ListMarkerMatch")]
pub struct ListMarkerMatch {
    marker: crate::init::data::string::subslice::Subslice,
    after: crate::lean::data::markdown::parser::cursor::Cursor,
    kind: crate::lean::data::markdown::block::ListKind,
    content_column: crate::lean::data::markdown::block::Columns,
}

#[lean_obj::lean_enum(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.ThematicBreakCheck"
)]
#[lean(extra(Elim = [&::lean_obj::Obj]))]
pub enum ThematicBreakCheck {
    IsBreak,
    FailsAt {
        pos: crate::init::data::string::defs::SlicePos,
    },
    NotCandidate,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AtxHeadingMatch;
    pub struct ContState;
    pub struct IndentedLine;
    pub struct LineState;
    pub struct ListMarkerMatch;
    pub struct ThematicBreakCheck;
}
