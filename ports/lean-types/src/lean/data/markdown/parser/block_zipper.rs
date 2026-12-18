//! Lean module `Lean.Data.Markdown.Parser.BlockZipper`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Markdown.BlockZipper")]
#[derive(LeanInhabited)]
#[lean(extra(Inhabited = [&::lean_obj::Obj]))]
#[lean(default = <BlockZipper as BlockZipperApi>::mk(<crate::lean::data::markdown::parser::children::Children as crate::lean::data::markdown::parser::children::ChildrenApi>::mk(lean_obj::LArray::from_vec(vec![]), <crate::Option<crate::lean::data::markdown::parser::children::OpenList> as crate::OptionApi<_>>::none()), lean_obj::LArray::from_vec(vec![]), <crate::Option<OpenLeaf> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none()))]
pub struct BlockZipper {
    document: crate::lean::data::markdown::parser::children::Children,
    spine: lean_obj::LArray<ZipperFrame>,
    #[lean("openLeaf?")]
    open_leaf_q: crate::Option<OpenLeaf>,
    #[lean("blankLineFloor?")]
    blank_line_floor_q: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_enum("Lean.Markdown.OpenContainer")]
#[derive(LeanInhabited)]
#[lean(extra(Inhabited = [&::lean_obj::Obj]), extra(Elim = [&::lean_obj::Obj]))]
#[lean(default = <OpenContainer as OpenContainerApi>::blockquote(<lean_obj::LArray<crate::init::data::string::subslice::Subslice>>::new()))]
pub enum OpenContainer {
    Blockquote {
        markers: lean_obj::LArray<crate::init::data::string::subslice::Subslice>,
    },
    ListItem {
        list: crate::lean::data::markdown::parser::children::OpenList,
        marker: crate::init::data::string::subslice::Subslice,
        content_column: crate::lean::data::markdown::block::Columns,
    },
}

#[lean_obj::lean_enum("Lean.Markdown.OpenLeaf")]
#[lean(extra(Elim = [&::lean_obj::Obj]))]
pub enum OpenLeaf {
    Paragraph {
        lines: crate::lean::data::markdown::lines::Lines,
    },
    FencedCode {
        info: crate::lean::data::markdown::block::FenceInfo,
        open_fence: crate::init::data::string::subslice::Subslice,
        lines: lean_obj::LArray<crate::lean::data::markdown::block::VerbatimLine>,
    },
    IndentedCode {
        lines: lean_obj::LArray<crate::lean::data::markdown::block::VerbatimLine>,
        pending_blanks: lean_obj::LArray<crate::lean::data::markdown::block::VerbatimLine>,
    },
    Html {
        #[lean(scalar = u8)]
        kind: crate::lean::data::markdown::parser::html::HtmlBlockKind,
        lines: lean_obj::LArray<crate::lean::data::markdown::block::VerbatimLine>,
    },
}

#[lean_obj::lean_struct("Lean.Markdown.ZipperFrame")]
#[derive(LeanInhabited)]
#[lean(extra(Inhabited = [&::lean_obj::Obj]))]
#[lean(default = <ZipperFrame as ZipperFrameApi>::mk(<OpenContainer as OpenContainerApi>::blockquote(<lean_obj::LArray<crate::init::data::string::subslice::Subslice>>::new()), <crate::lean::data::markdown::parser::children::Children as crate::lean::data::markdown::parser::children::ChildrenApi>::mk(lean_obj::LArray::from_vec(vec![]), <crate::Option<crate::lean::data::markdown::parser::children::OpenList> as crate::OptionApi<_>>::none())))]
pub struct ZipperFrame {
    container: OpenContainer,
    children: crate::lean::data::markdown::parser::children::Children,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BlockZipper;
    pub struct OpenContainer;
    pub struct OpenLeaf;
    pub struct ZipperFrame;
}
