//! Lean module `Lean.Data.Markdown.Parser.Children`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "Lean.Markdown.Children",
    ctor = "_private.Lean.Data.Markdown.Parser.Children.0.Lean.Markdown.Children.mk"
)]
pub struct Children {
    blocks: lean_obj::LArray<crate::lean::data::markdown::block::Raw>,
    #[lean("pendingList?")]
    pending_list_q: crate::Option<OpenList>,
}

#[lean_obj::lean_struct("Lean.Markdown.ClosedItem")]
pub struct ClosedItem {
    marker: crate::init::data::string::subslice::Subslice,
    children: lean_obj::LArray<crate::lean::data::markdown::block::Raw>,
}

#[lean_obj::lean_struct("Lean.Markdown.OpenList")]
pub struct OpenList {
    kind: crate::lean::data::markdown::block::ListKind,
    loose: bool,
    items: lean_obj::LArray<ClosedItem>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Children;
    pub struct ClosedItem;
    pub struct OpenList;
}
