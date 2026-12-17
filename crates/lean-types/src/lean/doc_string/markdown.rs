//! Lean module `Lean.DocString.Markdown`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Doc.MarkdownBlock", trivial)]
pub struct MarkdownBlock<T0, T1> {
    to_markdown: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Doc.MarkdownInline", trivial)]
pub struct MarkdownInline<T0> {
    to_markdown: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Doc.MarkdownM.InlineCtx")]
#[derive(LeanInhabited)]
#[lean(default = <InlineCtx as InlineCtxApi>::mk(false, false, false))]
pub struct InlineCtx {
    in_emph: bool,
    in_bold: bool,
    in_link: bool,
}

#[lean_obj::lean_struct(
    "Lean.Doc.MarkdownM.State",
    ctor = "_private.Lean.DocString.Markdown.0.Lean.Doc.MarkdownM.State.mk",
    trivial
)]
pub struct State {
    footnotes: lean_obj::LArray<crate::Prod<lean_obj::LString, lean_obj::LString>>,
}

#[lean_obj::lean_struct("Lean.Doc.MdRendererState")]
#[derive(LeanInhabited)]
#[lean(default = <MdRendererState as MdRendererStateApi>::mk(lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf())))]
pub struct MdRendererState {
    imported: lean_obj::Obj,
    current: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Doc.ToMarkdown", trivial)]
pub struct ToMarkdown<T0> {
    to_markdown: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MarkdownBlock<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct MarkdownInline<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct InlineCtx;
    pub struct State;
    pub struct MdRendererState;
    pub struct ToMarkdown<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
