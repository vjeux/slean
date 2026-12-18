//! Lean module `Lean.DocString.Parser`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Doc.Parser.BlockCtxt")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <crate::lean::doc_string::parser::BlockCtxt as crate::lean::doc_string::parser::BlockCtxtApi>::mk(lean_obj::Nat::from_u64(0), <crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none(), <crate::List<crate::lean::doc_string::parser::InList> as crate::ListApi<_>>::nil(), <crate::lean::data::position::Position as crate::lean::data::position::PositionApi>::mk(lean_obj::Nat::from_u64(1), lean_obj::Nat::from_u64(0)), lean_obj::Nat::from_u64(0)))]
pub struct BlockCtxt {
    min_indent: lean_obj::Nat,
    max_directive: crate::Option<lean_obj::Nat>,
    in_lists: crate::List<crate::lean::doc_string::parser::InList>,
    doc_start_position: crate::lean::data::position::Position,
    base_column: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Doc.Parser.InlineCtxt")]
pub struct InlineCtxt {
    allow_newlines: bool,
    min_indent: lean_obj::Nat,
    bold_depth: crate::Option<lean_obj::Nat>,
    emph_depth: crate::Option<lean_obj::Nat>,
    in_link: bool,
}

#[lean_obj::lean_enum("Lean.Doc.Parser.ListStyle")]
#[lean(borrowed(Elim))]
pub enum ListStyle {
    Ordered {
        #[lean(scalar = u8)]
        r#type: OrderedListType,
    },
    Unordered {
        #[lean(scalar = u8)]
        r#type: UnorderedListType,
    },
}

#[lean_obj::lean_enum("Lean.Doc.Parser.OrderedListType")]
#[derive(LeanBEq, LeanRepr)]
pub enum OrderedListType {
    NumDot,
    ParenAfter,
}

#[lean_obj::lean_enum("Lean.Doc.Parser.UnorderedListType")]
#[derive(LeanBEq, LeanRepr)]
pub enum UnorderedListType {
    Asterisk,
    Dash,
    Plus,
}

#[lean_obj::lean_struct("Lean.Doc.Parser.InList")]
#[derive(LeanRepr)]
pub struct InList {
    indentation: lean_obj::Nat,
    r#type: crate::init::core::Sum<
        crate::Boxed<crate::lean::doc_string::parser::OrderedListType>,
        crate::Boxed<crate::lean::doc_string::parser::UnorderedListType>,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct InList;
    pub struct BlockCtxt;
    pub struct InlineCtxt;
    pub struct ListStyle;
}
