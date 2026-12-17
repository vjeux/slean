//! Lean module `Lean.Server.CodeActions.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.CodeActionResolveData")]
#[derive(LeanToJson, LeanFromJson)]
pub struct CodeActionResolveData {
    params: crate::lean::data::lsp::code_actions::CodeActionParams,
    provider_name: crate::init::prelude::Name,
    provider_result_index: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Server.LazyCodeAction")]
pub struct LazyCodeAction {
    eager: crate::lean::data::lsp::code_actions::CodeAction,
    #[lean("lazy?")]
    lazy_q: crate::Option<lean_obj::Obj>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CodeActionResolveData;
    pub struct LazyCodeAction;
}
