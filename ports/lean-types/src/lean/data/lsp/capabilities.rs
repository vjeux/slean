//! Lean module `Lean.Data.Lsp.Capabilities`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Lsp.ChangeAnnotationSupport", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct ChangeAnnotationSupport {
    #[lean("groupsOnLabel?")]
    groups_on_label_q: crate::Option<crate::Boxed<bool>>,
}

#[lean_obj::lean_struct("Lean.Lsp.ClientCapabilities")]
#[derive(LeanToJson, LeanFromJson)]
pub struct ClientCapabilities {
    #[lean("textDocument?")]
    text_document_q: crate::Option<TextDocumentClientCapabilities>,
    #[lean("window?")]
    window_q: crate::Option<WindowClientCapabilities>,
    #[lean("workspace?")]
    workspace_q: crate::Option<WorkspaceClientCapabilities>,
    #[lean("lean?")]
    lean_q: crate::Option<LeanClientCapabilities>,
}

#[lean_obj::lean_struct("Lean.Lsp.CompletionClientCapabilities", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "completionItem?", get = completion_item_q, ty = crate::Option<CompletionItemCapabilities>)]
#[lean(borrowed(ToJson))]
pub struct CompletionClientCapabilities {
    #[lean("completionItem?")]
    completion_item_q: crate::Option<CompletionItemCapabilities>,
}

#[lean_obj::lean_struct("Lean.Lsp.CompletionItemCapabilities", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct CompletionItemCapabilities {
    #[lean("insertReplaceSupport?")]
    insert_replace_support_q: crate::Option<crate::Boxed<bool>>,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanClientCapabilities")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct LeanClientCapabilities {
    #[lean("incrementalDiagnosticSupport?")]
    incremental_diagnostic_support_q: crate::Option<crate::Boxed<bool>>,
    #[lean("silentDiagnosticSupport?")]
    silent_diagnostic_support_q: crate::Option<crate::Boxed<bool>>,
    #[lean("rpcWireFormat?")]
    rpc_wire_format_q: crate::Option<crate::Boxed<crate::lean::server::rpc::basic::RpcWireFormat>>,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanServerCapabilities")]
#[derive(LeanToJson, LeanFromJson)]
pub struct LeanServerCapabilities {
    #[lean("moduleHierarchyProvider?")]
    module_hierarchy_provider_q:
        crate::Option<crate::lean::data::lsp::extra::ModuleHierarchyOptions>,
    #[lean("rpcProvider?")]
    rpc_provider_q: crate::Option<crate::lean::data::lsp::extra::RpcOptions>,
}

#[lean_obj::lean_struct("Lean.Lsp.ServerCapabilities")]
#[derive(LeanToJson, LeanFromJson)]
pub struct ServerCapabilities {
    #[lean("textDocumentSync?")]
    text_document_sync_q: crate::Option<crate::lean::data::lsp::text_sync::TextDocumentSyncOptions>,
    #[lean("completionProvider?")]
    completion_provider_q:
        crate::Option<crate::lean::data::lsp::language_features::CompletionOptions>,
    hover_provider: bool,
    document_highlight_provider: bool,
    document_symbol_provider: bool,
    definition_provider: bool,
    declaration_provider: bool,
    type_definition_provider: bool,
    references_provider: bool,
    call_hierarchy_provider: bool,
    #[lean("renameProvider?")]
    rename_provider_q: crate::Option<crate::Boxed<bool>>,
    workspace_symbol_provider: bool,
    folding_range_provider: bool,
    #[lean("semanticTokensProvider?")]
    semantic_tokens_provider_q:
        crate::Option<crate::lean::data::lsp::language_features::SemanticTokensOptions>,
    #[lean("codeActionProvider?")]
    code_action_provider_q: crate::Option<crate::lean::data::lsp::code_actions::CodeActionOptions>,
    #[lean("inlayHintProvider?")]
    inlay_hint_provider_q:
        crate::Option<crate::lean::data::lsp::language_features::InlayHintOptions>,
    #[lean("signatureHelpProvider?")]
    signature_help_provider_q:
        crate::Option<crate::lean::data::lsp::language_features::SignatureHelpOptions>,
    #[lean("colorProvider?")]
    color_provider_q: crate::Option<crate::Boxed<bool>>,
    #[lean("documentFormattingProvider?")]
    document_formatting_provider_q:
        crate::Option<crate::lean::data::lsp::language_features::DocumentFormattingOptions>,
    #[lean("experimental?")]
    experimental_q: crate::Option<LeanServerCapabilities>,
}

/// `Lean.Lsp.ShowDocumentClientCapabilities`, represented by its field `support`.
pub type ShowDocumentClientCapabilities = bool;

#[lean_obj::lean_struct("Lean.Lsp.TextDocumentClientCapabilities")]
#[derive(LeanToJson, LeanFromJson)]
pub struct TextDocumentClientCapabilities {
    #[lean("completion?")]
    completion_q: crate::Option<CompletionClientCapabilities>,
    #[lean("codeAction?")]
    code_action_q:
        crate::Option<crate::lean::data::lsp::code_actions::CodeActionClientCapabilities>,
    #[lean("inlayHint?")]
    inlay_hint_q:
        crate::Option<crate::lean::data::lsp::language_features::InlayHintClientCapabilities>,
}

#[lean_obj::lean_struct("Lean.Lsp.WindowClientCapabilities", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "showDocument?", get = show_document_q, ty = crate::Option<crate::Boxed<bool>>, via_opt = ShowDocumentClientCapabilitiesJson)]
#[lean(borrowed(ToJson))]
pub struct WindowClientCapabilities {
    #[lean("showDocument?")]
    show_document_q: crate::Option<crate::Boxed<bool>>,
}

#[lean_obj::lean_struct("Lean.Lsp.WorkspaceClientCapabilities")]
#[derive(LeanToJson, LeanFromJson)]
pub struct WorkspaceClientCapabilities {
    #[lean("applyEdit?")]
    apply_edit_q: crate::Option<crate::Boxed<bool>>,
    #[lean("workspaceEdit?")]
    workspace_edit_q: crate::Option<WorkspaceEditClientCapabilities>,
}

#[lean_obj::lean_struct("Lean.Lsp.WorkspaceEditClientCapabilities")]
#[derive(LeanToJson, LeanFromJson)]
pub struct WorkspaceEditClientCapabilities {
    #[lean("documentChanges?")]
    document_changes_q: crate::Option<crate::Boxed<bool>>,
    #[lean("changeAnnotationSupport?")]
    change_annotation_support_q: crate::Option<ChangeAnnotationSupport>,
    #[lean("resourceOperations?")]
    resource_operations_q: crate::Option<lean_obj::LArray<lean_obj::LString>>,
}

/// `Lean.Lsp.ShowDocumentClientCapabilities`'s derived JSON, the object with its one field. `Lean.Lsp.ShowDocumentClientCapabilities` is its `bool` in Rust,
/// so other types' fields reach it through this wrapper (lean-derive's `via`, spec 002 FR17).
pub struct ShowDocumentClientCapabilitiesJson(pub bool);

impl From<bool> for ShowDocumentClientCapabilitiesJson {
    fn from(v: bool) -> Self {
        Self(v)
    }
}

impl From<ShowDocumentClientCapabilitiesJson> for bool {
    fn from(w: ShowDocumentClientCapabilitiesJson) -> Self {
        w.0
    }
}

impl crate::derive::ToJson for ShowDocumentClientCapabilitiesJson {
    fn to_json<R: crate::derive::JsonRt>(&self) -> crate::lean::data::json::basic::Json {
        R::mk_obj(vec![(
            lean_obj::LString::new("support"),
            crate::derive::ToJson::to_json::<R>(&self.0),
        )])
    }
}

impl crate::derive::FromJson for ShowDocumentClientCapabilitiesJson {
    fn from_json<R: crate::derive::JsonRt>(
        j: &crate::lean::data::json::basic::Json,
    ) -> Result<Self, lean_obj::LString> {
        crate::derive::field_error(
            crate::derive::get_obj_val_as::<R, bool>(j, "support"),
            "Lean.Lsp.ShowDocumentClientCapabilities",
            "support",
        )
        .map(Self)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ChangeAnnotationSupport;
    pub struct ClientCapabilities;
    pub struct CompletionClientCapabilities;
    pub struct CompletionItemCapabilities;
    pub struct LeanClientCapabilities;
    pub struct LeanServerCapabilities;
    pub struct ServerCapabilities;
    pub struct TextDocumentClientCapabilities;
    pub struct WindowClientCapabilities;
    pub struct WorkspaceClientCapabilities;
    pub struct WorkspaceEditClientCapabilities;
}
