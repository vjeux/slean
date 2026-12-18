//! Lean module `Lean.Data.Markdown.Parser.Html`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Markdown.HtmlBlockKind")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(skip(BEq), skip(Repr), skip(Inhabited), skip(Elim))]
#[lean(default = crate::lean::data::markdown::parser::html::HtmlBlockKind::RawText)]
pub enum HtmlBlockKind {
    RawText,
    Comment,
    ProcessingInstruction,
    Declaration,
    Cdata,
    BlockTag,
    CompleteTag,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
