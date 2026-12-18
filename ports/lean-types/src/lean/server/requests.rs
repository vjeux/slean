//! Lean module `Lean.Server.Requests`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Server.LspResponse")]
pub struct LspResponse<T0> {
    response: T0,
    is_complete: bool,
}

#[lean_obj::lean_struct("Lean.Server.RequestContext")]
pub struct RequestContext {
    rpc_sessions: crate::lean_std::data::tree_map::basic::TreeMap<crate::Boxed<u64>, lean_obj::Obj>,
    doc: crate::lean::server::file_worker::utils::EditableDocument,
    h_log: crate::init::system::io::Stream,
    init_params: crate::lean::data::lsp::init_shutdown::InitializeParams,
    cancel_tk: crate::lean::server::request_cancellation::RequestCancellationToken,
    server_request_emitter: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Server.RequestError")]
#[derive(LeanInhabited)]
#[lean(default = <RequestError as RequestErrorApi>::mk(<crate::lean::data::json_rpc::ErrorCode as crate::derive::Inhabited>::default_value(), lean_obj::LString::new("")))]
pub struct RequestError {
    #[lean(scalar = u8)]
    code: crate::lean::data::json_rpc::ErrorCode,
    message: lean_obj::LString,
}

#[lean_obj::lean_struct("Lean.Server.RequestHandler")]
pub struct RequestHandler {
    file_source: lean_obj::Obj,
    handle: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Server.RequestHandlerCompleteness")]
pub enum RequestHandlerCompleteness {
    Complete,
    Partial {
        refresh_method: lean_obj::LString,
        refresh_interval_ms: lean_obj::Nat,
    },
}

#[lean_obj::lean_struct("Lean.Server.SerializedLspResponse")]
pub struct SerializedLspResponse {
    #[lean("response?")]
    response_q: crate::Option<crate::lean::data::json::basic::Json>,
    serialized: lean_obj::LString,
    is_complete: bool,
}

#[lean_obj::lean_enum("Lean.Server.ServerRequestResponse")]
pub enum ServerRequestResponse<T0> {
    Success {
        response: T0,
    },
    Failure {
        #[lean(scalar = u8)]
        code: crate::lean::data::json_rpc::ErrorCode,
        message: lean_obj::LString,
    },
}

#[lean_obj::lean_struct("Lean.Server.StatefulRequestHandler")]
pub struct StatefulRequestHandler {
    file_source: lean_obj::Obj,
    pure_handle: lean_obj::Obj,
    handle: lean_obj::Obj,
    pure_on_did_change: lean_obj::Obj,
    on_did_change: lean_obj::Obj,
    last_task_mutex: crate::lean_std::sync::mutex::Mutex<
        crate::lean::server::server_task::ServerTask<lean_obj::Obj>,
    >,
    init_state: lean_obj::Obj,
    state_ref: lean_obj::Obj,
    completeness: RequestHandlerCompleteness,
}

#[lean_obj::lean_enum("Lean.Language.SnapshotTree.foldSnaps.Control")]
#[lean(borrowed(Elim))]
pub enum Control {
    Done,
    Proceed { fold_children: bool },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Control;
    pub struct LspResponse<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct RequestContext;
    pub struct RequestError;
    pub struct RequestHandler;
    pub struct RequestHandlerCompleteness;
    pub struct SerializedLspResponse;
    pub struct ServerRequestResponse<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct StatefulRequestHandler;
}
