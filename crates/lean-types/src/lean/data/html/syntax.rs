//! Lean module `Lean.Data.Html.Syntax`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Html.Syntax.AttrValView")]
#[derive(LeanInhabited)]
#[lean(default = <AttrValView as AttrValViewApi>::str(<crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing())))]
pub enum AttrValView {
    Str { stx: crate::init::prelude::TSyntax },
    Interp { stx: lean_obj::Obj },
}

#[lean_obj::lean_enum("Lean.Html.Syntax.AttrView")]
#[derive(LeanInhabited)]
#[lean(default = <AttrView as AttrViewApi>::val(<ValAttrView as crate::derive::Inhabited>::default_value()))]
pub enum AttrView {
    Val { stx: ValAttrView },
    Bool { stx: crate::init::prelude::TSyntax },
    Interp { is_many: bool, stx: lean_obj::Obj },
}

#[lean_obj::lean_enum("Lean.Html.Syntax.ContentItemView")]
#[derive(LeanInhabited)]
#[lean(default = <ContentItemView as ContentItemViewApi>::element(<crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing())))]
pub enum ContentItemView {
    Element { stx: crate::init::prelude::TSyntax },
    TextComments { stx: TextCommentsView },
    Interp { is_many: bool, stx: lean_obj::Obj },
}

#[lean_obj::lean_struct("Lean.Html.Syntax.ElementView")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <ElementView as ElementViewApi>::mk(<TagView as crate::derive::Inhabited>::default_value(), <crate::Option<crate::init::prelude::TSyntax> as crate::OptionApi<_>>::none(), <crate::Option<TagView> as crate::OptionApi<_>>::none()))]
pub struct ElementView {
    start_tag: TagView,
    #[lean("children?")]
    children_q: crate::Option<crate::init::prelude::TSyntax>,
    #[lean("endTag?")]
    end_tag_q: crate::Option<TagView>,
}

#[lean_obj::lean_struct("Lean.Html.Syntax.InterpView")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(
    no_inst(BEq),
    extra(BEq = [bool]),
    no_inst(Repr),
    extra(Repr = [bool]),
    no_inst(Inhabited),
    extra(Inhabited = [bool])
)]
#[lean(default = <InterpView as InterpViewApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()))]
pub struct InterpView {
    open_brace: crate::init::prelude::Syntax,
    term: crate::init::prelude::TSyntax,
    close_brace: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Html.Syntax.TagView")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <TagView as TagViewApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()), <lean_obj::LArray<crate::init::prelude::TSyntax>>::new(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()))]
pub struct TagView {
    lt: crate::init::prelude::Syntax,
    name: crate::init::prelude::TSyntax,
    attrs: lean_obj::LArray<crate::init::prelude::TSyntax>,
    gt: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Html.Syntax.TextCommentsView", trivial)]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <TextCommentsView as TextCommentsViewApi>::mk(<lean_obj::LArray<crate::init::core::Sum<crate::init::prelude::TSyntax, crate::init::prelude::TSyntax>>>::new()))]
pub struct TextCommentsView {
    stxs: lean_obj::LArray<
        crate::init::core::Sum<crate::init::prelude::TSyntax, crate::init::prelude::TSyntax>,
    >,
}

#[lean_obj::lean_struct("Lean.Html.Syntax.ValAttrView")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <ValAttrView as ValAttrViewApi>::mk(<crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing())))]
#[lean(no_red(Repr))]
pub struct ValAttrView {
    name: crate::init::prelude::TSyntax,
    eq: crate::init::prelude::Syntax,
    val: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.TextAcc")]
pub struct TextAcc {
    out: lean_obj::LString,
    pending_ws: bool,
    pending_newline: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AttrValView;
    pub struct AttrView;
    pub struct ContentItemView;
    pub struct ElementView;
    pub struct InterpView;
    pub struct TagView;
    pub struct TextCommentsView;
    pub struct ValAttrView;
    pub struct TextAcc;
}
