//! Lean module `Lean.Server.FileWorker`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.FileWorker.AvailableImportsCache")]
pub struct AvailableImportsCache {
    available_imports: lean_obj::LArray<crate::init::prelude::Name>,
    last_request_timestamp_ms: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Server.FileWorker.MemorizedInteractiveDiagnostics", trivial)]
pub struct MemorizedInteractiveDiagnostics {
    diags: lean_obj::LArray<
        crate::lean::data::lsp::diagnostics::DiagnosticWith<
            crate::lean::widget::tagged_text::TaggedText<
                crate::lean::widget::interactive_diagnostic::MsgEmbed,
            >,
        >,
    >,
}

#[lean_obj::lean_struct("Lean.Server.FileWorker.OutputMessage")]
#[derive(LeanInhabited)]
#[lean(default = <OutputMessage as OutputMessageApi>::mk(<crate::Option<crate::lean::data::json_rpc::Message> as crate::OptionApi<_>>::none(), lean_obj::LString::new("")))]
pub struct OutputMessage {
    #[lean("msg?")]
    msg_q: crate::Option<crate::lean::data::json_rpc::Message>,
    serialized: lean_obj::LString,
}

#[lean_obj::lean_struct("Lean.Server.FileWorker.PartialHandlerInfo")]
#[derive(LeanInhabited)]
#[lean(default = <PartialHandlerInfo as PartialHandlerInfoApi>::mk(lean_obj::LString::new(""), lean_obj::Nat::from_u64(0), <crate::Option<RefreshInfo> as crate::OptionApi<_>>::none()))]
pub struct PartialHandlerInfo {
    refresh_method: lean_obj::LString,
    requests_in_flight: lean_obj::Nat,
    #[lean("pendingRefreshInfo?")]
    pending_refresh_info_q: crate::Option<RefreshInfo>,
}

#[lean_obj::lean_struct("Lean.Server.FileWorker.PendingRequest")]
pub struct PendingRequest {
    request_task: crate::lean::server::server_task::ServerTask<
        crate::init::prelude::Except<crate::init::system::io_error::Error, lean_obj::Obj>,
    >,
    cancel_tk: crate::lean::server::request_cancellation::RequestCancellationToken,
}

#[lean_obj::lean_struct("Lean.Server.FileWorker.RefreshInfo")]
pub struct RefreshInfo {
    last_refresh_timestamp: lean_obj::Nat,
    successive_refresh_attempts: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Server.FileWorker.WorkerContext")]
pub struct WorkerContext {
    chan_out: crate::lean_std::sync::channel::Channel<OutputMessage>,
    max_doc_version_ref: lean_obj::Obj,
    fresh_request_id_ref: lean_obj::Obj,
    partial_handlers_ref: lean_obj::Obj,
    pending_server_requests_ref: lean_obj::Obj,
    h_log: crate::init::system::io::Stream,
    init_params: crate::lean::data::lsp::init_shutdown::InitializeParams,
    processor: lean_obj::Obj,
    client_has_widgets: bool,
    cmdline_opts: crate::lean::data::options::Options,
}

#[lean_obj::lean_struct("Lean.Server.FileWorker.WorkerState")]
pub struct WorkerState {
    doc: crate::lean::server::file_worker::utils::EditableDocument,
    reporter_cancel_tk: crate::init::system::cancel_token::CancelToken,
    #[lean("importCachingTask?")]
    import_caching_task_q: crate::Option<
        crate::lean::server::server_task::ServerTask<
            crate::init::prelude::Except<
                crate::init::system::io_error::Error,
                AvailableImportsCache,
            >,
        >,
    >,
    pending_requests: crate::lean_std::data::tree_map::basic::TreeMap<
        crate::lean::data::json_rpc::RequestID,
        PendingRequest,
    >,
    rpc_sessions: crate::lean_std::data::tree_map::basic::TreeMap<crate::Boxed<u64>, lean_obj::Obj>,
}

#[lean_obj::lean_struct(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.ReportSnapshotsState"
)]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Server.FileWorker.instInhabitedReportSnapshotsState"))]
#[lean(default = <ReportSnapshotsState as ReportSnapshotsStateApi>::mk(false, lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), false))]
pub struct ReportSnapshotsState {
    has_blocked: bool,
    all_info_trees: lean_obj::LArray<crate::lean::elab::info_tree::types::InfoTree>,
    new_info_trees: lean_obj::LArray<crate::lean::elab::info_tree::types::InfoTree>,
    has_fatal: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AvailableImportsCache;
    pub struct MemorizedInteractiveDiagnostics;
    pub struct OutputMessage;
    pub struct PartialHandlerInfo;
    pub struct PendingRequest;
    pub struct RefreshInfo;
    pub struct WorkerContext;
    pub struct WorkerState;
    pub struct ReportSnapshotsState;
}

pub mod example_hover;
pub mod inlay_hints;
pub mod request_handling;
pub mod semantic_highlighting;
pub mod setup_file;
pub mod signature_help;
pub mod utils;
pub mod widget_requests;
