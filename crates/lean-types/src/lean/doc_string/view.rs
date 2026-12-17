//! Lean module `Lean.DocString.View`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Doc.ArgValView")]
pub enum ArgValView {
    Str {
        lit: crate::init::prelude::TSyntax,
        value: lean_obj::LString,
    },
    Name {
        x: crate::init::prelude::TSyntax,
    },
    Num {
        lit: crate::init::prelude::TSyntax,
        value: lean_obj::Nat,
    },
}

#[lean_obj::lean_enum("Lean.Doc.ArgView")]
pub enum ArgView {
    Anon {
        stx: crate::init::prelude::TSyntax,
        val: crate::init::prelude::TSyntax,
    },
    Named {
        stx: crate::init::prelude::TSyntax,
        parens:
            crate::Option<crate::Prod<crate::init::prelude::Syntax, crate::init::prelude::Syntax>>,
        name: crate::init::prelude::TSyntax,
        assign: crate::init::prelude::Syntax,
        val: crate::init::prelude::TSyntax,
    },
    Flag {
        stx: crate::init::prelude::TSyntax,
        sign: crate::init::prelude::Syntax,
        name: crate::init::prelude::TSyntax,
        is_on: bool,
    },
}

#[lean_obj::lean_enum("Lean.Doc.BlockView")]
#[derive(LeanInhabited)]
#[lean(default = <BlockView as BlockViewApi>::para(<ParaView as crate::derive::Inhabited>::default_value()))]
pub enum BlockView {
    Para { view_: ParaView },
    Ul { view_: UnorderedListView },
    Ol { view_: OrderedListView },
    Dl { view_: DescListView },
    Blockquote { view_: BlockquoteView },
    Codeblock { view_: CodeBlockView },
    Directive { view_: DirectiveView },
    Command { view_: CommandView },
    Header { view_: HeaderView },
    LinkRef { view_: LinkRefView },
    FootnoteRef { view_: FootnoteRefView },
    Metadata { view_: MetadataView },
}

#[lean_obj::lean_struct("Lean.Doc.BlockquoteView")]
pub struct BlockquoteView {
    stx: crate::init::prelude::TSyntax,
    marker: crate::init::prelude::Syntax,
    content: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Doc.BoldView")]
pub struct BoldView {
    stx: crate::init::prelude::TSyntax,
    opener: crate::init::prelude::TSyntax,
    content: lean_obj::Obj,
    closer: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("Lean.Doc.CodeBlockView")]
pub struct CodeBlockView {
    stx: crate::init::prelude::TSyntax,
    open_fence: crate::init::prelude::TSyntax,
    #[lean("name?")]
    name_q: crate::Option<crate::init::prelude::TSyntax>,
    args: lean_obj::Obj,
    content: crate::init::prelude::TSyntax,
    close_fence: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("Lean.Doc.CodeView")]
pub struct CodeView {
    stx: crate::init::prelude::TSyntax,
    opener: crate::init::prelude::TSyntax,
    content: crate::init::prelude::TSyntax,
    closer: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("Lean.Doc.CommandView")]
pub struct CommandView {
    stx: crate::init::prelude::TSyntax,
    brace_open: crate::init::prelude::Syntax,
    name: crate::init::prelude::TSyntax,
    args: lean_obj::Obj,
    brace_close: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Doc.DescItemView")]
pub struct DescItemView {
    stx: crate::init::prelude::TSyntax,
    marker: crate::init::prelude::Syntax,
    term: lean_obj::Obj,
    desc: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Doc.DescListView")]
pub struct DescListView {
    stx: crate::init::prelude::TSyntax,
    items: lean_obj::LArray<DescItemView>,
}

#[lean_obj::lean_struct("Lean.Doc.DirectiveView")]
pub struct DirectiveView {
    stx: crate::init::prelude::TSyntax,
    opener: crate::init::prelude::TSyntax,
    name: crate::init::prelude::TSyntax,
    args: lean_obj::Obj,
    content: lean_obj::Obj,
    closer: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("Lean.Doc.EmphView")]
pub struct EmphView {
    stx: crate::init::prelude::TSyntax,
    opener: crate::init::prelude::TSyntax,
    content: lean_obj::Obj,
    closer: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("Lean.Doc.FootnoteRefView")]
pub struct FootnoteRefView {
    stx: crate::init::prelude::TSyntax,
    opener: crate::init::prelude::Syntax,
    name: crate::init::prelude::TSyntax,
    closer: crate::init::prelude::Syntax,
    content: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Doc.FootnoteView")]
pub struct FootnoteView {
    stx: crate::init::prelude::TSyntax,
    opener: crate::init::prelude::Syntax,
    name: crate::init::prelude::TSyntax,
    closer: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Doc.HeaderView")]
pub struct HeaderView {
    stx: crate::init::prelude::TSyntax,
    marker: crate::init::prelude::TSyntax,
    level: lean_obj::Nat,
    content: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Doc.ImageView")]
pub struct ImageView {
    stx: crate::init::prelude::TSyntax,
    opener: crate::init::prelude::Syntax,
    alt: crate::init::prelude::TSyntax,
    closer: crate::init::prelude::Syntax,
    target: LinkTargetView,
}

#[lean_obj::lean_enum("Lean.Doc.InlineView")]
#[derive(LeanInhabited)]
#[lean(default = <InlineView as InlineViewApi>::text(<TextView as crate::derive::Inhabited>::default_value()))]
pub enum InlineView {
    Text { view_: TextView },
    Emph { view_: EmphView },
    Bold { view_: BoldView },
    Code { view_: CodeView },
    Math { view_: MathView },
    Link { view_: LinkView },
    Image { view_: ImageView },
    Footnote { view_: FootnoteView },
    Linebreak { view_: LinebreakView },
    Role { view_: RoleView },
}

#[lean_obj::lean_struct("Lean.Doc.LinebreakView")]
pub struct LinebreakView {
    stx: crate::init::prelude::TSyntax,
    newline: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Doc.LinkRefView")]
pub struct LinkRefView {
    stx: crate::init::prelude::TSyntax,
    opener: crate::init::prelude::Syntax,
    name: crate::init::prelude::TSyntax,
    closer: crate::init::prelude::Syntax,
    url: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_enum("Lean.Doc.LinkTargetView")]
pub enum LinkTargetView {
    Url {
        stx: crate::init::prelude::TSyntax,
        opener: crate::init::prelude::Syntax,
        url: crate::init::prelude::TSyntax,
        closer: crate::init::prelude::Syntax,
    },
    Ref {
        stx: crate::init::prelude::TSyntax,
        opener: crate::init::prelude::Syntax,
        name: crate::init::prelude::TSyntax,
        closer: crate::init::prelude::Syntax,
    },
}

#[lean_obj::lean_struct("Lean.Doc.LinkView")]
pub struct LinkView {
    stx: crate::init::prelude::TSyntax,
    opener: crate::init::prelude::Syntax,
    content: lean_obj::Obj,
    closer: crate::init::prelude::Syntax,
    target: LinkTargetView,
}

#[lean_obj::lean_struct("Lean.Doc.MathView")]
pub struct MathView {
    stx: crate::init::prelude::TSyntax,
    #[lean(scalar = u8)]
    mode: crate::lean::doc_string::types::MathMode,
    marker: crate::init::prelude::TSyntax,
    code: CodeView,
}

#[lean_obj::lean_struct("Lean.Doc.MetadataView")]
pub struct MetadataView {
    stx: crate::init::prelude::TSyntax,
    opener: crate::init::prelude::Syntax,
    contents: crate::init::prelude::TSyntax,
    closer: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Doc.OrderedListItemView")]
pub struct OrderedListItemView {
    stx: crate::init::prelude::TSyntax,
    marker: crate::init::prelude::TSyntax,
    contents: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Doc.OrderedListView")]
pub struct OrderedListView {
    stx: crate::init::prelude::TSyntax,
    start: lean_obj::Nat,
    items: lean_obj::LArray<OrderedListItemView>,
}

#[lean_obj::lean_struct("Lean.Doc.ParaView")]
#[derive(LeanInhabited)]
#[lean(default = <ParaView as ParaViewApi>::mk(<crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()), lean_obj::Value::into_obj(<lean_obj::LArray<lean_obj::Obj>>::new())))]
pub struct ParaView {
    stx: crate::init::prelude::TSyntax,
    content: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Doc.RoleView")]
pub struct RoleView {
    stx: crate::init::prelude::TSyntax,
    brace_open: crate::init::prelude::Syntax,
    name: crate::init::prelude::TSyntax,
    args: lean_obj::Obj,
    brace_close: crate::init::prelude::Syntax,
    brackets:
        crate::Option<crate::Prod<crate::init::prelude::Syntax, crate::init::prelude::Syntax>>,
    content: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Doc.TextView")]
#[derive(LeanInhabited)]
#[lean(default = <TextView as TextViewApi>::mk(<crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()), <crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing())))]
pub struct TextView {
    stx: crate::init::prelude::TSyntax,
    content: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("Lean.Doc.UnorderedListItemView")]
pub struct UnorderedListItemView {
    stx: crate::init::prelude::TSyntax,
    marker: crate::init::prelude::TSyntax,
    contents: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Doc.UnorderedListView")]
pub struct UnorderedListView {
    stx: crate::init::prelude::TSyntax,
    items: lean_obj::LArray<UnorderedListItemView>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ArgValView;
    pub struct ArgView;
    pub struct BlockView;
    pub struct BlockquoteView;
    pub struct BoldView;
    pub struct CodeBlockView;
    pub struct CodeView;
    pub struct CommandView;
    pub struct DescItemView;
    pub struct DescListView;
    pub struct DirectiveView;
    pub struct EmphView;
    pub struct FootnoteRefView;
    pub struct FootnoteView;
    pub struct HeaderView;
    pub struct ImageView;
    pub struct InlineView;
    pub struct LinebreakView;
    pub struct LinkRefView;
    pub struct LinkTargetView;
    pub struct LinkView;
    pub struct MathView;
    pub struct MetadataView;
    pub struct OrderedListItemView;
    pub struct OrderedListView;
    pub struct ParaView;
    pub struct RoleView;
    pub struct TextView;
    pub struct UnorderedListItemView;
    pub struct UnorderedListView;
}
