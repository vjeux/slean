//! Port of `Lean.Server.FileWorker` (`src/Lean/Server/FileWorker.lean`) and its submodules.

pub mod example_hover;
pub mod inlay_hints;
pub mod request_handling;
pub mod semantic_highlighting;
pub mod setup_file;
pub mod signature_help;
pub mod utils;
pub mod widget_requests;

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
                    Nat::small(13),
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

/// `Lean.Server.FileWorker.handleRpcRelease p` (WorkerM): the session's references released
/// (a malformed one logged).
pub fn handle_rpc_release(
    p: &lean_types::lean::data::lsp::extra::RpcReleaseParams,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    use lean_types::lean::server::file_worker::utils::RpcSession;
    let s = state_ref(st).get();
    let Some(sesh) = s
        .rpc_sessions()
        .get(session_cmp, &lean_types::Boxed::new(p.session_id()))
        .cloned()
    else {
        return Ok(Obj::boxed(0));
    };
    let sesh = LeanRef::<RpcSession>::new(sesh.into_obj()).expect("an IO.Ref");
    let now = lean_calls::init::system::io::mono_ms_now();
    let mut wire_format = None;
    sesh.modify(|st| {
        wire_format = Some(st.objects().wire_format());
        crate::server::file_worker::utils::rpc_session_kept_alive(&now, st)
    });
    let wire_format = wire_format.expect("set by modify");
    let field = crate::server::rpc::basic::rpc_wire_format_ref_field_name(wire_format);
    for r in p.refs().iter() {
        // `ref.getObjVal? wireFormat.refFieldName >>= fromJson?` (a `USize`).
        let parsed =
            match lean_calls::lean::data::json::basic::get_obj_val_q(r.clone(), &field).view() {
                ExceptView::Ok { a0 } => {
                    match lean_calls::lean::data::json::from_to_json::basic::u_size_from_json_q(
                        a0.clone(),
                    )
                    .view()
                    {
                        ExceptView::Ok { a0 } => Some(a0.get()),
                        _ => None,
                    }
                }
                _ => None,
            };
        let Some(id) = parsed else {
            let to_json = lean_calls::lean::server::rpc::basic::INST_TO_JSON_RPC_WIRE_FORMAT
                .get()
                .clone();
            let wf = Json::from_obj(
                Closure::from_obj(to_json.into_obj())
                    .apply1(lean_types::Boxed::new(wire_format).into_obj()),
            );
            let msg = format!(
                "malformed RPC ref (wire format {}): {}",
                lean_calls::lean::data::json::printer::compress(wf).as_str(),
                lean_calls::lean::data::json::printer::compress(r.clone()).as_str()
            );
            lean_calls::init::system::io::stream_put_str_ln(
                ctx.h_log().clone(),
                LString::new(&msg),
            )?;
            continue;
        };
        sesh.modify(|st| {
            let r = Prod::<Obj, lean_types::lean::server::rpc::basic::RpcObjectStore>::from_obj(
                crate::server::rpc::basic::rpc_release_ref(id, st.objects().clone()),
            );
            let objects = r.view().1.clone();
            st.with_objects(objects)
        });
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.updateDocument meta` (WorkerM): the new version elaborated and
/// reported, the old report aborted.
pub fn update_document(
    meta: lean_types::lean::server::utils::DocumentMeta,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    let r = state_ref(st);
    let _ = lean_calls::init::system::cancel_token::set(r.get().reporter_cancel_tk());
    let input = crate::server::utils::document_meta_mk_input_context(meta.clone());
    let init_snap = lean_types::lean::language::lean::types::HeaderParsedSnapshot::from_obj(
        crate::support::run_base_io(ctx.processor(), vec![input.into_obj()]),
    );
    let doc = crate::server::file_worker::utils::editable_document_core_update(
        r.get().doc().to_editable_document_core().clone(),
        meta,
        init_snap,
    );
    let reporter_cancel_tk = lean_calls::init::system::cancel_token::new();
    let reporter = lean_calls::lean::server::file_worker::report_snapshots(
        ctx.clone(),
        doc.clone(),
        reporter_cancel_tk.clone(),
    );
    let version = doc.meta().version().clone();
    r.modify(|s| {
        s.with_doc(
            lean_types::lean::server::file_worker::utils::EditableDocument::mk(doc, reporter),
        )
        .with_reporter_cancel_tk(reporter_cancel_tk)
    });
    LeanRef::<lean_obj::Int>::new(ctx.max_doc_version_ref().clone())
        .expect("maxDocVersionRef is an IO.Ref")
        .set(lean_obj::Int::of_nat(&version));
    Ok(Obj::boxed(0))
}

/// `sendUntypedServerRequest ctx`: the context's server request emitter.
fn server_request_emitter(ctx: &WorkerContext) -> Obj {
    let ctx = Shared::new(ctx.clone());
    Closure::from_fn(3, move |args| {
        let mut a = args.into_iter();
        let (method, param) = (
            LString::from_obj(a.next().unwrap()),
            Json::from_obj(a.next().unwrap()),
        );
        lean_calls::lean::server::file_worker::send_untyped_server_request(
            ctx.get().clone(),
            method,
            param,
        )
        .into_obj()
    })
    .into_obj()
}

/// `Lean.Server.FileWorker.handleDidChange p` (WorkerM): the stateful handlers told, then the
/// document updated and its pending requests cancelled.
pub fn handle_did_change(
    p: lean_types::lean::data::lsp::text_sync::DidChangeTextDocumentParams,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    let doc_id = p.text_document().clone();
    let changes = p.content_changes().clone();
    let s = state_ref(st).get();
    let old_doc = s.doc().clone();
    let cancel_tk = crate::server::request_cancellation::request_cancellation_token_new();
    let new_version = doc_id
        .version_q()
        .get()
        .cloned()
        .unwrap_or_else(|| Nat::small(0));
    let rc = lean_types::lean::server::requests::RequestContext::mk(
        s.rpc_sessions().clone(),
        old_doc.clone(),
        ctx.h_log().clone(),
        ctx.init_params().clone(),
        cancel_tk,
        server_request_emitter(ctx),
    );
    // `RequestM.runInIO (handleOnDidChange p) rc`.
    crate::server::requests::handle_on_did_change(p, &rc)
        .map_err(|e| IoError::user_error(e.message().clone()))?;
    if !changes.is_empty() {
        let old_meta = old_doc.to_editable_document_core().meta().clone();
        let new_text =
            crate::server::utils::fold_document_changes(&changes, old_meta.text().clone());
        update_document(
            old_meta.with_version(new_version).with_text(new_text),
            ctx,
            st,
        )?;
        for req in s.pending_requests().foldl(Vec::new(), |mut v, _, r| {
            v.push(r.clone());
            v
        }) {
            crate::server::request_cancellation::request_cancellation_token_cancel_by_edit(
                req.cancel_tk(),
            );
        }
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.handleStaleDependency _` (WorkerM): a sticky diagnostic asking for the
/// file to be restarted.
pub fn handle_stale_dependency(
    _p: &lean_types::lean::data::lsp::internal::LeanStaleDependencyParams,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    use lean_types::lean::data::lsp::basic_aux::{Position, Range};
    use lean_types::lean::data::lsp::diagnostics::{DiagnosticSeverity, DiagnosticWith};
    use lean_types::lean::widget::tagged_text::TaggedText;
    let s = state_ref(st).get();
    let text = s.doc().to_editable_document_core().meta().text().clone();
    let message = TaggedText::text(LString::new(
        "Imports are out of date and should be rebuilt; use the \"Restart File\" command in your editor.",
    ));
    let end = lean_types::init::prelude::PosRaw::mk(Nat::small(text.source().as_bytes().len()));
    let pos = |l: usize, c: usize| Position::mk(Nat::small(l), Nat::small(c));
    let diagnostic = DiagnosticWith::mk(
        Range::mk(pos(0, 0), pos(1, 0)),
        LOption::some(Range::mk(
            pos(0, 0),
            lean_calls::lean::data::lsp::utf16::utf8_pos_to_lsp_pos(text.clone(), &end),
        )),
        LOption::some(lean_types::Boxed::new(DiagnosticSeverity::Information)),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        message,
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
    );
    crate::server::file_worker::utils::editable_document_core_append_sticky_diagnostic(
        s.doc().to_editable_document_core().clone(),
        diagnostic,
    );
    let _ = lean_calls::lean::server::file_worker::publish_diagnostics(
        ctx.clone(),
        s.doc().to_editable_document_core().clone(),
    );
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.handleNotification method params` (WorkerM).
pub fn handle_notification(
    method: &LString,
    params: Json,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    use lean_calls::lean::data::lsp as lsp_calls;
    let parse =
        |inst: Obj| crate::server::watchdog::parse_params(FromJson::from_obj(inst), params.clone());
    match method.as_str() {
        "textDocument/didChange" => {
            let p = parse(
                lsp_calls::text_sync::INST_FROM_JSON_DID_CHANGE_TEXT_DOCUMENT_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_did_change(Value::from_obj(p), ctx, st)
        }
        "$/cancelRequest" => {
            let p = parse(
                lsp_calls::cancel_params::INST_FROM_JSON_CANCEL_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_cancel_request(Value::from_obj(p), ctx, st)
        }
        "$/lean/staleDependency" => {
            let p = parse(
                lsp_calls::internal::INST_FROM_JSON_LEAN_STALE_DEPENDENCY_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_stale_dependency(&Value::from_obj(p), ctx, st)
        }
        "$/lean/rpc/release" => {
            let p = parse(
                lsp_calls::extra::INST_FROM_JSON_RPC_RELEASE_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_rpc_release(&Value::from_obj(p), ctx, st)
        }
        "$/lean/rpc/keepAlive" => {
            let p = parse(
                lsp_calls::extra::INST_FROM_JSON_RPC_KEEP_ALIVE_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_rpc_keep_alive(&Value::from_obj(p), ctx, st)
        }
        _ => Err(IoError::user_error(LString::new(&format!(
            "Got unsupported notification method: {}",
            method.as_str()
        )))),
    }
}

/// `Lean.Server.FileWorker.handleResponse id response` (WorkerM).
pub fn handle_response(
    id: RequestID,
    response: Json,
    ctx: &WorkerContext,
    _st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    worker_context_resolve_server_request_response(
        ctx,
        id,
        ServerRequestResponse::success(response),
    );
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.handleResponseError id code message` (WorkerM).
pub fn handle_response_error(
    id: RequestID,
    code: ErrorCode,
    message: LString,
    ctx: &WorkerContext,
    _st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    worker_context_resolve_server_request_response(
        ctx,
        id,
        ServerRequestResponse::failure(code, message),
    );
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.mainLoop hIn` (WorkerM): handles the watchdog's messages until
/// `exit`, forgetting finished requests (a failed one is an error) and expired RPC sessions.
pub fn main_loop(
    h_in: lean_types::init::system::io::Stream,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    use lean_types::lean::data::json_rpc::MessageView;
    let r = state_ref(st);
    loop {
        let mut s = r.get();
        let msg = lean_calls::lean::data::lsp::communication::read_lsp_message(h_in.clone())?;
        let mut pending = s.pending_requests().clone();
        for (id, req) in s.pending_requests().foldl(Vec::new(), |mut v, k, p| {
            v.push((k.clone(), p.clone()));
            v
        }) {
            let task = lean_types::Task::<Obj>::from_obj(req.request_task().clone().into_obj());
            if lean_calls::init::system::io::has_finished(&task) {
                let res = lean_types::init::prelude::Except::<IoError, Obj>::from_obj(
                    crate::server::server_task::wait(ServerTask::from_obj(task.into_obj())),
                );
                if let ExceptView::Error { a0: e } = res.view() {
                    let id_s = request_id_to_string(&id);
                    let e_s = lean_calls::init::system::io_error::to_string(e.clone());
                    return Err(IoError::user_error(LString::new(&format!(
                        "Failed responding to request {}: {}",
                        id_s.as_str(),
                        e_s.as_str()
                    ))));
                }
                pending = pending.erase(cmp_id, &id);
            }
        }
        s = s.with_pending_requests(pending);
        for (id, sesh) in s.rpc_sessions().foldl(Vec::new(), |mut v, k, p| {
            v.push((k.clone(), p.clone()));
            v
        }) {
            let sesh = LeanRef::<lean_types::lean::server::file_worker::utils::RpcSession>::new(
                sesh.into_obj(),
            )
            .expect("an IO.Ref")
            .get();
            if crate::server::file_worker::utils::rpc_session_has_expired(&sesh)? {
                let sessions = s.rpc_sessions().clone().erase(session_cmp, &id);
                s = s.with_rpc_sessions(sessions);
            }
        }
        r.set(s);
        let to_json = |p: &lean_types::lean::data::json::basic::Structured| {
            Json::from_obj(
                Closure::from_obj(
                    lean_calls::lean::data::json::from_to_json::basic::INST_TO_JSON_STRUCTURED
                        .get()
                        .clone()
                        .into_obj(),
                )
                .apply1(p.clone().into_obj()),
            )
        };
        match msg.view() {
            MessageView::Request {
                id,
                method,
                params_q,
            } if params_q.get().is_some() => {
                let j = to_json(params_q.get().unwrap());
                lean_calls::lean::server::file_worker::handle_request(
                    id.clone(),
                    method.clone(),
                    j,
                    ctx,
                    st,
                )?;
            }
            MessageView::Notification { method, params_q }
                if method.as_str() == "exit" && params_q.get().is_none() =>
            {
                return Ok(Obj::boxed(0));
            }
            MessageView::Notification { method, params_q } if params_q.get().is_some() => {
                let j = to_json(params_q.get().unwrap());
                handle_notification(method, j, ctx, st)?;
            }
            MessageView::Response { id, result } => {
                handle_response(id.clone(), result.clone(), ctx, st)?;
            }
            MessageView::ResponseError {
                id, code, message, ..
            } => {
                handle_response_error(id.clone(), code, message.clone(), ctx, st)?;
            }
            _ => {
                return Err(IoError::user_error(LString::new(
                    "Got invalid JSON-RPC message",
                )));
            }
        }
    }
}

/// `toString id` of a request id (`instToStringRequestID`).
fn request_id_to_string(id: &RequestID) -> LString {
    use lean_types::lean::data::json_rpc::RequestIDView;
    match id.view() {
        RequestIDView::Str { s } => LString::new(&format!("\"{}\"", s.as_str())),
        RequestIDView::Num { n } => lean_calls::lean::data::json::basic::to_string(n.clone()),
        _ => LString::new("null"),
    }
}

// ---------------------------------------------------------------------------------------------
// Elaboration reports.

use lean_types::lean::data::json_rpc::{Notification, NotificationApi};
use lean_types::lean::data::lsp::internal::{
    ImportInfo, LeanILeanHeaderSetupInfoParams, LeanIleanInfoParams, LeanImportClosureParams,
};
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::server::utils::DocumentMeta;

/// `Lean.Server.FileWorker.mkIleanInfoNotification method m trees` (BaseIO): the references
/// and declarations of the info trees.
pub fn mk_ilean_info_notification(
    method: LString,
    m: DocumentMeta,
    trees: &lean_obj::LArray<InfoTree>,
) -> Notification<LeanIleanInfoParams> {
    let refs = lean_calls::lean::server::references::find_module_refs(
        m.text().clone(),
        trees,
        true,
        false,
    );
    let r = lean_calls::lean::server::references::to_lsp_module_refs(refs);
    let (references, decls) = r.view();
    let param = LeanIleanInfoParams::mk(m.version().clone(), references.clone(), decls.clone());
    Notification::mk(method, param)
}

/// `Lean.Server.FileWorker.mkIleanHeaderSetupInfoNotification m directImports isSetupFailure`.
pub fn mk_ilean_header_setup_info_notification(
    m: &DocumentMeta,
    direct_imports: lean_obj::LArray<ImportInfo>,
    is_setup_failure: bool,
) -> Notification<LeanILeanHeaderSetupInfoParams> {
    Notification::mk(
        LString::new("$/lean/ileanHeaderSetupInfo"),
        LeanILeanHeaderSetupInfoParams::mk(m.version().clone(), is_setup_failure, direct_imports),
    )
}

/// `Lean.Server.FileWorker.mkIleanInfoUpdateNotification` (BaseIO).
pub fn mk_ilean_info_update_notification(
    m: DocumentMeta,
    trees: &lean_obj::LArray<InfoTree>,
) -> Notification<LeanIleanInfoParams> {
    mk_ilean_info_notification(LString::new("$/lean/ileanInfoUpdate"), m, trees)
}

/// `Lean.Server.FileWorker.mkIleanInfoFinalNotification` (BaseIO).
pub fn mk_ilean_info_final_notification(
    m: DocumentMeta,
    trees: &lean_obj::LArray<InfoTree>,
) -> Notification<LeanIleanInfoParams> {
    mk_ilean_info_notification(LString::new("$/lean/ileanInfoFinal"), m, trees)
}

/// `Lean.Server.FileWorker.mkImportClosureNotification importClosure`.
pub fn mk_import_closure_notification(
    import_closure: lean_obj::LArray<LString>,
) -> Notification<LeanImportClosureParams> {
    Notification::mk(
        LString::new("$/lean/importClosure"),
        LeanImportClosureParams::mk(import_closure),
    )
}
