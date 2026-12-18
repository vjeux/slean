//! Lean module `Lean.Data.Lsp.Extra`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Lsp.DependencyBuildMode")]
#[derive(LeanToJson, LeanFromJson, LeanInhabited)]
#[lean(default = crate::lean::data::lsp::extra::DependencyBuildMode::Always)]
pub enum DependencyBuildMode {
    Always,
    Once,
    Never,
}

#[lean_obj::lean_enum("Lean.Lsp.HighlightMatchesOptions", structure)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(FromJson))]
#[lean(no_red(ToJson, FromJson))]
pub enum HighlightMatchesOptions {
    #[lean(fn = mk_)]
    Mk,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanDidOpenTextDocumentParams")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_did_open_text_document_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentItem)]
#[lean(field = "dependencyBuildMode?", get = dependency_build_mode_q, ty = crate::Option<crate::Boxed<DependencyBuildMode>>)]
#[lean(mk = <LeanDidOpenTextDocumentParams as LeanDidOpenTextDocumentParamsApi>::mk(<crate::lean::data::lsp::text_sync::DidOpenTextDocumentParams as crate::lean::data::lsp::text_sync::DidOpenTextDocumentParamsApi>::mk(text_document), dependency_build_mode_q))]
pub struct LeanDidOpenTextDocumentParams {
    to_did_open_text_document_params: crate::lean::data::lsp::text_sync::DidOpenTextDocumentParams,
    #[lean("dependencyBuildMode?")]
    dependency_build_mode_q: crate::Option<crate::Boxed<DependencyBuildMode>>,
}

#[lean_obj::lean_enum("Lean.Lsp.LeanFileProgressKind")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = crate::lean::data::lsp::extra::LeanFileProgressKind::Processing)]
pub enum LeanFileProgressKind {
    Processing,
    FatalError,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanFileProgressParams")]
#[derive(LeanToJson, LeanFromJson)]
pub struct LeanFileProgressParams {
    text_document: crate::lean::data::lsp::basic::VersionedTextDocumentIdentifier,
    processing: lean_obj::LArray<LeanFileProgressProcessingInfo>,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanFileProgressProcessingInfo")]
#[derive(LeanToJson, LeanFromJson)]
pub struct LeanFileProgressProcessingInfo {
    range: crate::lean::data::lsp::basic_aux::Range,
    #[lean(scalar = u8)]
    kind: LeanFileProgressKind,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanImport")]
#[derive(LeanToJson, LeanFromJson)]
pub struct LeanImport {
    module: LeanModule,
    kind: LeanImportKind,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanImportKind")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct LeanImportKind {
    is_private: bool,
    is_all: bool,
    #[lean(scalar = u8)]
    meta_kind: LeanImportMetaKind,
}

#[lean_obj::lean_enum("Lean.Lsp.LeanImportMetaKind")]
#[derive(LeanToJson, LeanFromJson, LeanInhabited)]
#[lean(default = crate::lean::data::lsp::extra::LeanImportMetaKind::NonMeta)]
pub enum LeanImportMetaKind {
    NonMeta,
    Meta,
    Full,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanModule")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct LeanModule {
    name: lean_obj::LString,
    uri: lean_obj::LString,
    #[lean("data?")]
    data_q: crate::Option<crate::lean::data::json::basic::Json>,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanModuleHierarchyImportedByParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct LeanModuleHierarchyImportedByParams {
    module: LeanModule,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanModuleHierarchyImportsParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct LeanModuleHierarchyImportsParams {
    module: LeanModule,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanPrepareModuleHierarchyParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct LeanPrepareModuleHierarchyParams {
    text_document: crate::lean::data::lsp::basic::TextDocumentIdentifier,
}

#[lean_obj::lean_struct("Lean.Lsp.LineRange")]
#[derive(LeanToJson, LeanFromJson, LeanRepr, LeanInhabited)]
#[lean(default = <LineRange as LineRangeApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct LineRange {
    start: lean_obj::Nat,
    end: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.Lsp.ModuleHierarchyOptions", structure)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(FromJson))]
#[lean(no_red(ToJson, FromJson))]
pub enum ModuleHierarchyOptions {
    #[lean(fn = mk_)]
    Mk,
}

#[lean_obj::lean_struct("Lean.Lsp.PlainGoal")]
#[derive(LeanToJson, LeanFromJson)]
pub struct PlainGoal {
    rendered: lean_obj::LString,
    goals: lean_obj::LArray<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.PlainGoalParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(mk = <PlainGoalParams as PlainGoalParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position)))]
pub struct PlainGoalParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
}

#[lean_obj::lean_struct("Lean.Lsp.PlainTermGoal")]
#[derive(LeanToJson, LeanFromJson)]
pub struct PlainTermGoal {
    goal: lean_obj::LString,
    range: crate::lean::data::lsp::basic_aux::Range,
}

#[lean_obj::lean_struct("Lean.Lsp.PlainTermGoalParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(mk = <PlainTermGoalParams as PlainTermGoalParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position)))]
pub struct PlainTermGoalParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
}

#[lean_obj::lean_struct("Lean.Lsp.RpcCallParams")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(field = "sessionId", get = session_id, ty = u64)]
#[lean(field = "method", get = method, ty = crate::init::prelude::Name)]
#[lean(field = "params", get = params, ty = crate::lean::data::json::basic::Json)]
#[lean(mk = <RpcCallParams as RpcCallParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position), session_id, method, params))]
pub struct RpcCallParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
    session_id: u64,
    method: crate::init::prelude::Name,
    params: crate::lean::data::json::basic::Json,
}

#[lean_obj::lean_struct("Lean.Lsp.RpcConnectParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct RpcConnectParams {
    uri: lean_obj::LString,
}

/// `Lean.Lsp.RpcConnected`, represented by its field `sessionId`.
pub type RpcConnected = u64;

#[lean_obj::lean_struct("Lean.Lsp.RpcKeepAliveParams")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct RpcKeepAliveParams {
    uri: lean_obj::LString,
    session_id: u64,
}

#[lean_obj::lean_struct("Lean.Lsp.RpcOptions")]
#[derive(LeanToJson, LeanFromJson)]
pub struct RpcOptions {
    #[lean("highlightMatchesProvider?")]
    highlight_matches_provider_q: crate::Option<HighlightMatchesOptions>,
    #[lean("rpcWireFormat?")]
    rpc_wire_format_q: crate::Option<crate::Boxed<crate::lean::server::rpc::basic::RpcWireFormat>>,
}

#[lean_obj::lean_struct("Lean.Lsp.RpcReleaseParams")]
#[derive(LeanToJson, LeanFromJson)]
pub struct RpcReleaseParams {
    uri: lean_obj::LString,
    session_id: u64,
    refs: lean_obj::LArray<crate::lean::data::json::basic::Json>,
}

#[lean_obj::lean_struct("Lean.Lsp.WaitForDiagnosticsParams")]
#[derive(LeanToJson, LeanFromJson)]
pub struct WaitForDiagnosticsParams {
    uri: lean_obj::LString,
    version: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.Lsp.WaitForILeans", structure)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(FromJson))]
#[lean(no_red(ToJson, FromJson))]
pub enum WaitForILeans {
    #[lean(fn = mk_)]
    Mk,
}

#[lean_obj::lean_struct("Lean.Lsp.WaitForILeansParams")]
#[derive(LeanToJson, LeanFromJson)]
pub struct WaitForILeansParams {
    #[lean("uri?")]
    uri_q: crate::Option<lean_obj::LString>,
    #[lean("version?")]
    version_q: crate::Option<lean_obj::Nat>,
}

/// `Lean.Lsp.RpcConnected`'s derived JSON, the object with its one field. `Lean.Lsp.RpcConnected` is its `u64` in Rust,
/// so other types' fields reach it through this wrapper (lean-derive's `via`, spec 002 FR17).
pub struct RpcConnectedJson(pub u64);

impl From<u64> for RpcConnectedJson {
    fn from(v: u64) -> Self {
        Self(v)
    }
}

impl From<RpcConnectedJson> for u64 {
    fn from(w: RpcConnectedJson) -> Self {
        w.0
    }
}

impl crate::derive::ToJson for RpcConnectedJson {
    fn to_json<R: crate::derive::JsonRt>(&self) -> crate::lean::data::json::basic::Json {
        R::mk_obj(vec![(
            lean_obj::LString::new("sessionId"),
            crate::derive::ToJson::to_json::<R>(&self.0),
        )])
    }
}

impl crate::derive::FromJson for RpcConnectedJson {
    fn from_json<R: crate::derive::JsonRt>(
        j: &crate::lean::data::json::basic::Json,
    ) -> Result<Self, lean_obj::LString> {
        crate::derive::field_error(
            crate::derive::get_obj_val_as::<R, u64>(j, "sessionId"),
            "Lean.Lsp.RpcConnected",
            "sessionId",
        )
        .map(Self)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct HighlightMatchesOptions;
    pub struct LeanDidOpenTextDocumentParams;
    pub struct LeanFileProgressParams;
    pub struct LeanFileProgressProcessingInfo;
    pub struct LeanImport;
    pub struct LeanImportKind;
    pub struct LeanModule;
    pub struct LeanModuleHierarchyImportedByParams;
    pub struct LeanModuleHierarchyImportsParams;
    pub struct LeanPrepareModuleHierarchyParams;
    pub struct LineRange;
    pub struct ModuleHierarchyOptions;
    pub struct PlainGoal;
    pub struct PlainGoalParams;
    pub struct PlainTermGoal;
    pub struct PlainTermGoalParams;
    pub struct RpcCallParams;
    pub struct RpcConnectParams;
    pub struct RpcKeepAliveParams;
    pub struct RpcOptions;
    pub struct RpcReleaseParams;
    pub struct WaitForDiagnosticsParams;
    pub struct WaitForILeans;
    pub struct WaitForILeansParams;
}
