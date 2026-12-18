//! Lean module `Lean.Data.Markdown.Block`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Markdown.Block")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default = <Block as BlockApi>::paragraph(<lean_obj::LArray<crate::lean::data::markdown::inline::Inline>>::new()))]
pub enum Block {
    Paragraph {
        content: lean_obj::LArray<crate::lean::data::markdown::inline::Inline>,
    },
    AtxHeading {
        level: lean_obj::Nat,
        hashes: crate::init::data::string::subslice::Subslice,
        content: lean_obj::LArray<crate::lean::data::markdown::inline::Inline>,
        #[lean("closeHashes?")]
        close_hashes_q: crate::Option<crate::init::data::string::subslice::Subslice>,
    },
    SetextHeading {
        level: lean_obj::Nat,
        content: lean_obj::LArray<crate::lean::data::markdown::inline::Inline>,
        underline: crate::init::data::string::subslice::Subslice,
    },
    FencedCode {
        info: FenceInfo,
        open_fence: crate::init::data::string::subslice::Subslice,
        #[lean("closeFence?")]
        close_fence_q: crate::Option<crate::init::data::string::subslice::Subslice>,
        lines: lean_obj::LArray<VerbatimLine>,
    },
    IndentedCode {
        lines: lean_obj::LArray<VerbatimLine>,
    },
    Html {
        lines: lean_obj::LArray<VerbatimLine>,
    },
    Blockquote {
        markers: lean_obj::LArray<crate::init::data::string::subslice::Subslice>,
        children: lean_obj::LArray<Block>,
    },
    List {
        kind: ListKind,
        tight: bool,
        items: lean_obj::LArray<Block>,
    },
    ListItem {
        marker: crate::init::data::string::subslice::Subslice,
        children: lean_obj::LArray<Block>,
    },
    LinkRefDef {
        m: crate::lean::data::markdown::inline::RefDef,
    },
    ThematicBreak {
        line: crate::init::data::string::subslice::Subslice,
    },
}

#[lean_obj::lean_enum("Lean.Markdown.Block.Raw")]
#[lean(skip(Elim))]
pub enum Raw {
    Paragraph {
        content: crate::lean::data::markdown::inline_source::InlineSource,
    },
    AtxHeading {
        level: lean_obj::Nat,
        hashes: crate::init::data::string::subslice::Subslice,
        content: crate::lean::data::markdown::inline_source::InlineSource,
        #[lean("closeHashes?")]
        close_hashes_q: crate::Option<crate::init::data::string::subslice::Subslice>,
    },
    SetextHeading {
        level: lean_obj::Nat,
        content: crate::lean::data::markdown::inline_source::InlineSource,
        underline: crate::init::data::string::subslice::Subslice,
    },
    FencedCode {
        info: FenceInfo,
        open_fence: crate::init::data::string::subslice::Subslice,
        #[lean("closeFence?")]
        close_fence_q: crate::Option<crate::init::data::string::subslice::Subslice>,
        lines: lean_obj::LArray<VerbatimLine>,
    },
    IndentedCode {
        lines: lean_obj::LArray<VerbatimLine>,
    },
    Html {
        lines: lean_obj::LArray<VerbatimLine>,
    },
    Blockquote {
        markers: lean_obj::LArray<crate::init::data::string::subslice::Subslice>,
        children: lean_obj::LArray<Raw>,
    },
    List {
        kind: ListKind,
        tight: bool,
        items: lean_obj::LArray<Raw>,
    },
    ListItem {
        marker: crate::init::data::string::subslice::Subslice,
        children: lean_obj::LArray<Raw>,
    },
    LinkRefDef {
        m: crate::lean::data::markdown::inline::RefDef,
    },
    ThematicBreak {
        line: crate::init::data::string::subslice::Subslice,
    },
}

#[lean_obj::lean_enum("Lean.Markdown.BulletKind")]
#[derive(LeanBEq, LeanHashable, LeanRepr)]
#[lean(skip(BEq), skip(Hashable), skip(Repr), skip(Elim))]
pub enum BulletKind {
    Star,
    Hyphen,
    Plus,
}

#[lean_obj::lean_struct("Lean.Markdown.Columns", trivial)]
#[derive(LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(default = <Columns as ColumnsApi>::mk(lean_obj::Nat::from_u64(0)))]
pub struct Columns {
    count: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.Markdown.FenceChar")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(skip(BEq), skip(Hashable), skip(Repr), skip(Inhabited), skip(Elim))]
#[lean(default = crate::lean::data::markdown::block::FenceChar::Backtick)]
pub enum FenceChar {
    Backtick,
    Tilde,
}

#[lean_obj::lean_struct("Lean.Markdown.FenceInfo")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <FenceInfo as FenceInfoApi>::mk(<FenceChar as crate::derive::Inhabited>::default_value(), lean_obj::Nat::from_u64(0), <Columns as crate::derive::Inhabited>::default_value(), <crate::Option<crate::init::data::string::subslice::Subslice> as crate::OptionApi<_>>::none()))]
pub struct FenceInfo {
    #[lean(scalar = u8)]
    fence_char: FenceChar,
    fence_len: lean_obj::Nat,
    open_indent: Columns,
    #[lean("infoString?")]
    info_string_q: crate::Option<crate::init::data::string::subslice::Subslice>,
}

#[lean_obj::lean_enum("Lean.Markdown.ListKind")]
#[derive(LeanBEq, LeanHashable, LeanRepr)]
#[lean(skip(BEq), skip(Hashable), skip(Repr), skip(Elim))]
pub enum ListKind {
    Bullet {
        #[lean(scalar = u8)]
        kind: BulletKind,
    },
    Ordered {
        start: lean_obj::Nat,
        #[lean(scalar = u8)]
        delim: OrderedDelim,
    },
}

#[lean_obj::lean_enum("Lean.Markdown.OrderedDelim")]
#[derive(LeanBEq, LeanHashable, LeanRepr)]
#[lean(skip(BEq), skip(Hashable), skip(Repr), skip(Elim))]
pub enum OrderedDelim {
    Dot,
    Rparen,
}

#[lean_obj::lean_struct("Lean.Markdown.VerbatimLine")]
pub struct VerbatimLine {
    source: crate::init::data::string::subslice::Subslice,
    leading_spaces: lean_obj::Nat,
}

/// `Hash`/`Eq` of [`ListKind`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::ListKind {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<ListKind as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <ListKind as lean_obj::Value>::cast_ref(a),
            <ListKind as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Block;
    pub struct Raw;
    pub struct Columns;
    pub struct FenceInfo;
    pub struct ListKind;
    pub struct VerbatimLine;
}
