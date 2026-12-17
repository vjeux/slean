//! Lean module `Lean.Data.Lsp.InitShutdown`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Lsp.ClientInfo")]
#[derive(LeanToJson, LeanFromJson)]
pub struct ClientInfo {
    name: lean_obj::LString,
    #[lean("version?")]
    version_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.InitializationOptions")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "hasWidgets?", get = has_widgets_q, ty = crate::Option<crate::Boxed<bool>>)]
#[lean(field = "logCfg?", get = log_cfg_q, ty = crate::Option<crate::lean::data::lsp::init_shutdown::LogConfig>)]
#[lean(mk = <crate::lean::data::lsp::init_shutdown::InitializationOptions as crate::lean::data::lsp::init_shutdown::InitializationOptionsApi>::mk(has_widgets_q, log_cfg_q))]
pub struct InitializationOptions {
    #[lean("hasWidgets?")]
    has_widgets_q: crate::Option<crate::Boxed<bool>>,
    #[lean("logCfg?")]
    log_cfg_q: crate::Option<LogConfig>,
}

#[lean_obj::lean_struct("Lean.Lsp.InitializeParams")]
#[derive(LeanToJson)]
#[lean(field = "processId?", get = process_id_q, ty = crate::Option<lean_obj::Int>)]
#[lean(field = "clientInfo?", get = client_info_q, ty = crate::Option<crate::lean::data::lsp::init_shutdown::ClientInfo>)]
#[lean(field = "rootUri?", get = root_uri_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "initializationOptions?", get = initialization_options_q, ty = crate::Option<crate::lean::data::lsp::init_shutdown::InitializationOptions>)]
#[lean(field = "capabilities", get = capabilities, ty = crate::lean::data::lsp::capabilities::ClientCapabilities)]
#[lean(field = "trace", get = trace, ty = crate::lean::data::lsp::init_shutdown::Trace)]
#[lean(field = "workspaceFolders?", get = workspace_folders_q, ty = crate::Option<lean_obj::LArray<crate::lean::data::lsp::workspace::WorkspaceFolder>>)]
pub struct InitializeParams {
    #[lean("processId?")]
    process_id_q: crate::Option<lean_obj::Int>,
    #[lean("clientInfo?")]
    client_info_q: crate::Option<ClientInfo>,
    #[lean("rootUri?")]
    root_uri_q: crate::Option<lean_obj::LString>,
    #[lean("initializationOptions?")]
    initialization_options_q: crate::Option<InitializationOptions>,
    capabilities: crate::lean::data::lsp::capabilities::ClientCapabilities,
    #[lean(scalar = u8)]
    trace: Trace,
    #[lean("workspaceFolders?")]
    workspace_folders_q:
        crate::Option<lean_obj::LArray<crate::lean::data::lsp::workspace::WorkspaceFolder>>,
}

#[lean_obj::lean_struct("Lean.Lsp.InitializeResult")]
#[derive(LeanToJson, LeanFromJson)]
pub struct InitializeResult {
    capabilities: crate::lean::data::lsp::capabilities::ServerCapabilities,
    #[lean("serverInfo?")]
    server_info_q: crate::Option<ServerInfo>,
}

#[lean_obj::lean_enum("Lean.Lsp.InitializedParams", inductive)]
pub enum InitializedParams {
    #[lean(fn = mk_)]
    Mk,
}

#[lean_obj::lean_struct("Lean.Lsp.LogConfig")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "logDir?", get = log_dir_q, ty = crate::Option<crate::init::system::file_path::FilePath>)]
#[lean(field = "allowedMethods?", get = allowed_methods_q, ty = crate::Option<crate::lean_std::data::hash_set::basic::HashSet<lean_obj::LString>>)]
#[lean(field = "disallowedMethods?", get = disallowed_methods_q, ty = crate::Option<crate::lean_std::data::hash_set::basic::HashSet<lean_obj::LString>>)]
#[lean(mk = <crate::lean::data::lsp::init_shutdown::LogConfig as crate::lean::data::lsp::init_shutdown::LogConfigApi>::mk(log_dir_q, allowed_methods_q, disallowed_methods_q))]
pub struct LogConfig {
    #[lean("logDir?")]
    log_dir_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("allowedMethods?")]
    allowed_methods_q:
        crate::Option<crate::lean_std::data::hash_set::basic::HashSet<lean_obj::LString>>,
    #[lean("disallowedMethods?")]
    disallowed_methods_q:
        crate::Option<crate::lean_std::data::hash_set::basic::HashSet<lean_obj::LString>>,
}

#[lean_obj::lean_struct("Lean.Lsp.ServerInfo")]
#[derive(LeanToJson, LeanFromJson)]
pub struct ServerInfo {
    name: lean_obj::LString,
    #[lean("version?")]
    version_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_enum("Lean.Lsp.Trace")]
pub enum Trace {
    Off,
    Messages,
    Verbose,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ClientInfo;
    pub struct InitializationOptions;
    pub struct InitializeParams;
    pub struct InitializeResult;
    pub struct InitializedParams;
    pub struct LogConfig;
    pub struct ServerInfo;
}
