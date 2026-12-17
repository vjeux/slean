//! Lean module `Lean.Data.Lsp.CancelParams`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Lsp.CancelParams", trivial)]
#[derive(LeanToJson, LeanFromJson, LeanBEq, LeanInhabited)]
#[lean(default = <CancelParams as CancelParamsApi>::mk(<crate::lean::data::json_rpc::RequestID as crate::derive::Inhabited>::default_value()))]
pub struct CancelParams {
    id: crate::lean::data::json_rpc::RequestID,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CancelParams;
}
