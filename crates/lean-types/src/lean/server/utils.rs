//! Lean module `Lean.Server.Utils`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.DocumentMeta")]
#[derive(LeanInhabited)]
#[lean(default = <DocumentMeta as DocumentMetaApi>::mk(lean_obj::LString::new(""), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0), <crate::lean::data::position::FileMap as crate::derive::Inhabited>::default_value(), <crate::lean::data::lsp::extra::DependencyBuildMode as crate::derive::Inhabited>::default_value()))]
pub struct DocumentMeta {
    uri: lean_obj::LString,
    r#mod: crate::init::prelude::Name,
    version: lean_obj::Nat,
    text: crate::lean::data::position::FileMap,
    #[lean(scalar = u8)]
    dependency_build_mode: crate::lean::data::lsp::extra::DependencyBuildMode,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DocumentMeta;
}
