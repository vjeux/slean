//! Port of `Lean.Server.FileWorker` (`src/Lean/Server/FileWorker.lean`) and its submodules.

pub mod semantic_highlighting;
pub mod setup_file;
pub mod utils;

use crate::server::watchdog::{cmp_id, cmp_str};
use lean_containers::tree_map::TreeMapExt;
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LString, Nat, Obj, Shared, Value};
use lean_types::init::prelude::{Except, ExceptView};
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::data::json::from_to_json::basic::FromJson;
use lean_types::lean::data::json_rpc::{ErrorCode, Message, MessageApi, RequestID};
use lean_types::lean::server::file_worker::{OutputMessage, PartialHandlerInfo, WorkerContext};
use lean_types::lean::server::requests::{
    SerializedLspResponse, ServerRequestResponse, ServerRequestResponseView,
};
use lean_types::lean::server::server_task::ServerTask;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};

/// `Lean.Server.FileWorker.OutputMessage.ofLspResponse id r`.
pub fn output_message_of_lsp_response(id: RequestID, r: SerializedLspResponse) -> OutputMessage {
    let msg = r
        .response_q()
        .get()
        .map(|j| Message::response(id.clone(), j.clone()));
    let serialized = crate::server::requests::serialized_lsp_response_to_serialized_message(id, &r);
    OutputMessage::mk(LOption::from_option(msg), serialized)
}

/// `Lean.Server.FileWorker.OutputMessage.ofMsg msg`.
pub fn output_message_of_msg(msg: Message) -> OutputMessage {
    let to_json = lean_calls::lean::data::json_rpc::INST_TO_JSON_MESSAGE
        .get()
        .clone();
    let j = Json::from_obj(Closure::from_obj(to_json.into_obj()).apply1(msg.clone().into_obj()));
    OutputMessage::mk(
        LOption::some(msg),
        lean_calls::lean::data::json::printer::compress(j),
    )
}

type PartialHandlers = TreeMap<LString, PartialHandlerInfo>;

fn partial_handlers_ref(ctx: &WorkerContext) -> LeanRef<PartialHandlers> {
    LeanRef::new(ctx.partial_handlers_ref().clone()).expect("partialHandlersRef is an IO.Ref")
}

/// `Lean.Server.FileWorker.WorkerContext.modifyGetPartialHandler ctx method f` (BaseIO): `f` on
/// the method's handler info (`get!`), its first result returned.
pub fn worker_context_modify_get_partial_handler(
    ctx: &WorkerContext,
    method: LString,
    f: Obj,
) -> Obj {
    let mut out = None;
    partial_handlers_ref(ctx).modify(|hs| {
        let h = match hs.get(cmp_str, &method) {
            Some(h) => h.clone(),
            None => {
                let msg = lean_calls::init::util::mk_panic_message_with_decl(
                    &LString::new("Std.Data.DTreeMap.Internal.Queries"),
                    &LString::new("Std.DTreeMap.Internal.Impl.Const.get!"),
                    Nat::small(227),
                    Nat::small(14),
                    &LString::new("Key is not present in map"),
                );
                lean_calls::init::prelude::panic_core::<PartialHandlerInfo>(
                    &lean_types::init::prelude::Inhabited::from_obj(
                        lean_calls::lean::server::file_worker::INST_INHABITED_PARTIAL_HANDLER_INFO
                            .get()
                            .clone()
                            .into_obj(),
                    ),
                    msg,
                )
            }
        };
        let pr =
            Prod::<Obj, PartialHandlerInfo>::from_obj(Closure::from_obj(f).apply1(h.into_obj()));
        let (r, h) = pr.view();
        out = Some(r.clone());
        hs.insert(cmp_str, method, h.clone())
    });
    out.expect("set by modify")
}

/// `Lean.Server.FileWorker.WorkerContext.modifyPartialHandler ctx method f` (BaseIO).
pub fn worker_context_modify_partial_handler(ctx: &WorkerContext, method: LString, f: Obj) {
    partial_handlers_ref(ctx).modify(|hs| match hs.get(cmp_str, &method).cloned() {
        None => hs,
        Some(h) => {
            let h = PartialHandlerInfo::from_obj(Closure::from_obj(f).apply1(h.into_obj()));
            hs.insert(cmp_str, method, h)
        }
    })
}

/// `Lean.Server.FileWorker.WorkerContext.updateRequestsInFlight ctx method f` (BaseIO).
pub fn worker_context_update_requests_in_flight(ctx: &WorkerContext, method: LString, f: Obj) {
    partial_handlers_ref(ctx).modify(|hs| match hs.get(cmp_str, &method).cloned() {
        None => hs,
        Some(h) => {
            let n = Nat::from_obj(
                Closure::from_obj(f).apply1(h.requests_in_flight().clone().into_obj()),
            );
            hs.insert(cmp_str, method, h.with_requests_in_flight(n))
        }
    })
}

type PendingServerRequests =
    TreeMap<RequestID, lean_types::init::system::promise::Promise<ServerRequestResponse<Json>>>;

fn pending_server_requests_ref(ctx: &WorkerContext) -> LeanRef<PendingServerRequests> {
    LeanRef::new(ctx.pending_server_requests_ref().clone())
        .expect("pendingServerRequestsRef is an IO.Ref")
}

/// `Lean.Server.FileWorker.WorkerContext.initPendingServerRequest responseType ctx id` (BaseIO):
/// a task of the client's response to the request `id`, parsed.
pub fn worker_context_init_pending_server_request(
    from_json: FromJson<Obj>,
    _inhabited: &lean_types::init::prelude::Inhabited<Obj>,
    ctx: &WorkerContext,
    id: RequestID,
) -> ServerTask<ServerRequestResponse<Obj>> {
    let promise = lean_calls::init::system::promise::new::<ServerRequestResponse<Json>>();
    pending_server_requests_ref(ctx).modify(|m| m.insert(cmp_id, id, promise.clone()));
    let task = lean_calls::init::system::promise::result_bang(&promise);
    let from_json = Shared::new(from_json.into_obj());
    let f = Closure::from_fn(1, move |a| {
        let r = ServerRequestResponse::<Json>::from_obj(crate::support::arg1(a));
        match r.view() {
            ServerRequestResponseView::Success { response } => {
                match Except::<LString, Obj>::from_obj(
                    Closure::from_obj(from_json.get().clone()).apply1(response.clone().into_obj()),
                )
                .view()
                {
                    ExceptView::Ok { a0 } => {
                        ServerRequestResponse::<Obj>::success(a0.clone()).into_obj()
                    }
                    ExceptView::Error { a0: message } => ServerRequestResponse::<Obj>::failure(
                        ErrorCode::InvalidParams,
                        message.clone(),
                    )
                    .into_obj(),
                    _ => unreachable!(),
                }
            }
            ServerRequestResponseView::Failure { code, message } => {
                ServerRequestResponse::<Obj>::failure(code, message.clone()).into_obj()
            }
            _ => unreachable!(),
        }
    });
    ServerTask::from_obj(
        crate::server::server_task::map_cheap(f.into_obj(), ServerTask::from_obj(task.into_obj()))
            .into_obj(),
    )
}

/// `Lean.Server.FileWorker.WorkerContext.resolveServerRequestResponse ctx id response` (BaseIO).
pub fn worker_context_resolve_server_request_response(
    ctx: &WorkerContext,
    id: RequestID,
    response: ServerRequestResponse<Json>,
) {
    let mut promise = None;
    pending_server_requests_ref(ctx).modify(|m| {
        promise = m.get(cmp_id, &id).cloned();
        m.erase(cmp_id, &id)
    });
    if let Some(p) = promise {
        let _ = lean_calls::init::system::promise::resolve(response, &p);
    }
}

// ---------------------------------------------------------------------------------------------
// `WorkerM` (`ReaderT WorkerContext (StateRefT WorkerState IO)`): the context and the state
// reference come last, borrowed.

use lean_types::init::system::io_error::Error as IoError;
use lean_types::init::system::st::Ref as StRef;
use lean_types::lean::server::file_worker::{PendingRequest, WorkerState};

fn state_ref(st: &StRef<Obj, WorkerState>) -> LeanRef<WorkerState> {
    LeanRef::new(st.clone().into_obj()).expect("the worker state is an IO.Ref")
}

fn session_cmp(a: &lean_types::Boxed<u64>, b: &lean_types::Boxed<u64>) -> std::cmp::Ordering {
    a.get().cmp(&b.get())
}

/// `Lean.Server.FileWorker.updatePendingRequests map` (WorkerM).
pub fn update_pending_requests(
    map: Obj,
    _ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    state_ref(st).modify(|s| {
        let p = s.pending_requests().clone();
        let p = Value::from_obj(Closure::from_obj(map).apply1(p.into_obj()));
        s.with_pending_requests(p)
    });
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.handleCancelRequest p` (WorkerM): the request's token cancelled and
/// the request forgotten.
pub fn handle_cancel_request(
    p: lean_types::lean::data::lsp::cancel_params::CancelParams,
    _ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    let r = state_ref(st);
    let s = r.get();
    let Some(req) = s.pending_requests().get(cmp_id, p.id()).cloned() else {
        return Ok(Obj::boxed(0));
    };
    crate::server::request_cancellation::request_cancellation_token_cancel_by_cancel_request(
        req.cancel_tk(),
    );
    let pending = s.pending_requests().clone().erase(cmp_id, p.id());
    r.set(s.with_pending_requests(pending));
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.handleRpcKeepAlive p` (WorkerM).
pub fn handle_rpc_keep_alive(
    p: &lean_types::lean::data::lsp::extra::RpcKeepAliveParams,
    _ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    let s = state_ref(st).get();
    let Some(sesh) = s
        .rpc_sessions()
        .get(session_cmp, &lean_types::Boxed::new(p.session_id()))
        .cloned()
    else {
        return Ok(Obj::boxed(0));
    };
    let now = lean_calls::init::system::io::mono_ms_now();
    LeanRef::<lean_types::lean::server::file_worker::utils::RpcSession>::new(sesh.into_obj())
        .expect("an IO.Ref")
        .modify(|s| crate::server::file_worker::utils::rpc_session_kept_alive(&now, s));
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.handleRpcConnect _` (WorkerM): a new RPC session.
pub fn handle_rpc_connect(
    _p: &lean_types::lean::data::lsp::extra::RpcConnectParams,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<u64, IoError> {
    let wire_format = lean_types::lean::server::rpc::basic::RpcWireFormat::from_repr(
        lean_calls::lean::data::lsp::capabilities::rpc_wire_format(
            ctx.init_params().capabilities(),
        ),
    );
    let pr = crate::server::file_worker::utils::rpc_session_new(wire_format)?;
    let (new_id, new_sesh) = pr.view();
    let sesh_ref = LeanRef::alloc(new_sesh.clone());
    let new_id = new_id.clone();
    state_ref(st).modify(|s| {
        let sessions =
            s.rpc_sessions()
                .clone()
                .insert(session_cmp, new_id.clone(), sesh_ref.as_obj().clone());
        s.with_rpc_sessions(sessions)
    });
    Ok(new_id.get())
}

/// `Lean.Server.FileWorker.parseParams paramType params` (WorkerM).
pub fn parse_params(
    inst: FromJson<Obj>,
    params: Json,
    _ctx: &WorkerContext,
    _st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    crate::server::watchdog::parse_params(inst, params)
}

/// `Lean.Server.FileWorker.queueRequest id r` (WorkerM).
pub fn queue_request(
    id: RequestID,
    r: PendingRequest,
    _ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    state_ref(st).modify(|s| {
        let p = s.pending_requests().clone().insert(cmp_id, id, r);
        s.with_pending_requests(p)
    });
    Ok(Obj::boxed(0))
}
