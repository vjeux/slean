//! Lean module `Lean.Widget.InteractiveCode`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Widget.DiffTag")]
#[derive(LeanToJson, LeanFromJson)]
pub enum DiffTag {
    WasChanged,
    WillChange,
    WasDeleted,
    WillDelete,
    WasInserted,
    WillInsert,
}

#[lean_obj::lean_struct("Lean.Widget.SubexprInfo")]
#[derive(LeanRpcEncodable)]
#[lean(inst(
    RpcEncodable = "Lean.Widget.instRpcEncodableSubexprInfo._@.Lean.Widget.InteractiveCode.3233133395._hygCtx._hyg.1"
))]
#[lean(field = "info", get = info, ty = crate::lean::server::rpc::basic::WithRpcRef<crate::lean::elab::info_tree::util::InfoWithCtx>)]
#[lean(field = "subexprPos", get = subexpr_pos, ty = lean_obj::Nat, cast = crate::derive_rpc::SubExprPos)]
#[lean(field = "diffStatus?", get = diff_status_q, ty = crate::Option<crate::Boxed<DiffTag>>, cast = crate::Option<crate::derive_rpc::DiffTagBoxed>)]
pub struct SubexprInfo {
    info: crate::lean::server::rpc::basic::WithRpcRef<
        crate::lean::elab::info_tree::util::InfoWithCtx,
    >,
    subexpr_pos: lean_obj::Nat,
    #[lean("diffStatus?")]
    diff_status_q: crate::Option<crate::Boxed<DiffTag>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SubexprInfo;
}
