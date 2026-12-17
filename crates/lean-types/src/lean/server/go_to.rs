//! Lean module `Lean.Server.GoTo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.GoToContext")]
pub struct GoToContext {
    doc: crate::lean::server::utils::DocumentMeta,
    #[lean(scalar = u8)]
    kind: GoToKind,
    #[lean("infoTree?")]
    info_tree_q: crate::Option<crate::lean::elab::info_tree::types::InfoTree>,
    #[lean("originInfo?")]
    origin_info_q: crate::Option<crate::lean::elab::info_tree::types::Info>,
    children: crate::lean::data::persistent_array::PersistentArray<
        crate::lean::elab::info_tree::types::InfoTree,
    >,
}

#[lean_obj::lean_enum("Lean.Server.GoToKind")]
#[derive(LeanToJson, LeanFromJson, LeanBEq)]
pub enum GoToKind {
    Declaration,
    Definition,
    Type,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct GoToContext;
}
