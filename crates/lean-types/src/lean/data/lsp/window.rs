//! Lean module `Lean.Data.Lsp.Window`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Lsp.MessageActionItem", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct MessageActionItem {
    title: lean_obj::LString,
}

#[lean_obj::lean_enum("Lean.Lsp.MessageType")]
pub enum MessageType {
    Error,
    Warning,
    Info,
    Log,
}

#[lean_obj::lean_struct("Lean.Lsp.ShowMessageParams")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct ShowMessageParams {
    #[lean(scalar = u8)]
    r#type: MessageType,
    message: lean_obj::LString,
}

#[lean_obj::lean_struct("Lean.Lsp.ShowMessageRequestParams")]
#[derive(LeanToJson, LeanFromJson)]
pub struct ShowMessageRequestParams {
    #[lean(scalar = u8)]
    r#type: MessageType,
    message: lean_obj::LString,
    #[lean("actions?")]
    actions_q: crate::Option<lean_obj::LArray<MessageActionItem>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MessageActionItem;
    pub struct ShowMessageParams;
    pub struct ShowMessageRequestParams;
}
