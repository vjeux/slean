//! Lean module `Lean.Widget.UserWidget`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Widget.GetWidgetSourceParams")]
#[derive(LeanToJson, LeanFromJson)]
pub struct GetWidgetSourceParams {
    hash: u64,
    pos: crate::lean::data::lsp::basic_aux::Position,
}

#[lean_obj::lean_struct("Lean.Widget.GetWidgetsResponse", trivial)]
#[derive(LeanRpcEncodable)]
#[lean(inst(
    RpcEncodable = "Lean.Widget.instRpcEncodableGetWidgetsResponse._@.Lean.Widget.UserWidget.577854155._hygCtx._hyg.1"
))]
pub struct GetWidgetsResponse {
    widgets: lean_obj::LArray<PanelWidgetInstance>,
}

#[lean_obj::lean_struct("Lean.Widget.PanelWidgetInstance")]
#[derive(LeanRpcEncodable)]
#[lean(inst(
    RpcEncodable = "Lean.Widget.instRpcEncodablePanelWidgetInstance._@.Lean.Widget.UserWidget.3433604829._hygCtx._hyg.1"
))]
#[lean(field = "id", get = to_widget_instance.id, ty = crate::init::prelude::Name)]
#[lean(field = "javascriptHash", get = to_widget_instance.javascript_hash, ty = u64)]
#[lean(field = "props", get = to_widget_instance.props, ty = lean_obj::Obj, cast = crate::derive_rpc::StateMJson)]
#[lean(field = "range?", get = range_q, ty = crate::Option<crate::lean::data::lsp::basic_aux::Range>)]
#[lean(field = "name?", get = name_q, ty = crate::Option<lean_obj::LString>)]
#[lean(mk = <PanelWidgetInstance as PanelWidgetInstanceApi>::mk(<crate::lean::widget::types::WidgetInstance as crate::lean::widget::types::WidgetInstanceApi>::mk(id, javascript_hash, props), range_q, name_q))]
pub struct PanelWidgetInstance {
    to_widget_instance: crate::lean::widget::types::WidgetInstance,
    #[lean("range?")]
    range_q: crate::Option<crate::lean::data::lsp::basic_aux::Range>,
    #[lean("name?")]
    name_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_enum("Lean.Widget.PanelWidgetsExtEntry")]
pub enum PanelWidgetsExtEntry {
    Global {
        n: crate::init::prelude::Name,
    },
    Local {
        wi: crate::lean::widget::types::WidgetInstance,
    },
}

#[lean_obj::lean_struct("Lean.Widget.UserWidgetDefinition")]
#[derive(LeanToJson, LeanFromJson, LeanInhabited)]
#[lean(default = <UserWidgetDefinition as UserWidgetDefinitionApi>::mk(lean_obj::LString::new(""), lean_obj::LString::new("")))]
pub struct UserWidgetDefinition {
    name: lean_obj::LString,
    javascript: lean_obj::LString,
}

#[lean_obj::lean_struct("Lean.Widget.WidgetSource", trivial)]
#[derive(LeanToJson, LeanFromJson, LeanInhabited)]
#[lean(default = <WidgetSource as WidgetSourceApi>::mk(lean_obj::LString::new("")))]
pub struct WidgetSource {
    sourcetext: lean_obj::LString,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct GetWidgetSourceParams;
    pub struct GetWidgetsResponse;
    pub struct PanelWidgetInstance;
    pub struct PanelWidgetsExtEntry;
    pub struct UserWidgetDefinition;
    pub struct WidgetSource;
}
