//! Lean module `Lean.Widget.Types`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Widget.Module")]
pub struct Module {
    javascript: lean_obj::LString,
    javascript_hash: u64,
}

#[lean_obj::lean_struct("Lean.Widget.WidgetInstance")]
#[derive(LeanRpcEncodable)]
#[lean(inst(
    RpcEncodable = "Lean.Widget.instRpcEncodableWidgetInstance._@.Lean.Widget.Types.2243429567._hygCtx._hyg.1"
))]
#[lean(field = "id", get = id, ty = crate::init::prelude::Name)]
#[lean(field = "javascriptHash", get = javascript_hash, ty = u64)]
#[lean(field = "props", get = props, ty = lean_obj::Obj, cast = crate::derive_rpc::StateMJson)]
pub struct WidgetInstance {
    id: crate::init::prelude::Name,
    javascript_hash: u64,
    props: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Module;
    pub struct WidgetInstance;
}
