//! Port of `Lean.Server.FileWorker` (`src/Lean/Server/FileWorker.lean`) and its submodules.

pub mod example_hover;
pub mod fast_report;
pub mod inlay_hints;
pub mod request_handling;

pub mod semantic_highlighting;

pub mod setup_file;
pub mod signature_help;
pub mod utils;
pub mod widget_requests;

use crate::server::server::watchdog::{cmp_id, cmp_str};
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
use slean_rt::containers::tree_map::TreeMapExt;

/// `Lean.Server.FileWorker.OutputMessage.ofLspResponse id r`.
#[lean_obj::lean_export("Lean.Server.FileWorker.OutputMessage.ofLspResponse")]
pub fn output_message_of_lsp_response(id: RequestID, r: SerializedLspResponse) -> OutputMessage {
    let msg = r
        .response_q()
        .get()
        .map(|j| Message::response(id.clone(), j.clone()));
    let serialized =
        crate::server::server::requests::serialized_lsp_response_to_serialized_message(id, &r);
    OutputMessage::mk(LOption::from_option(msg), serialized)
}

/// `Lean.Server.FileWorker.OutputMessage.ofMsg msg`.
#[lean_obj::lean_export("Lean.Server.FileWorker.OutputMessage.ofMsg")]
pub fn output_message_of_msg(msg: Message) -> OutputMessage {
    let to_json = crate::lean_globals::lean::data::json_rpc::INST_TO_JSON_MESSAGE
        .get()
        .clone();
    let j = Json::from_obj(Closure::from_obj(to_json.into_obj()).apply1(msg.clone().into_obj()));
    OutputMessage::mk(LOption::some(msg), crate::data::data::json::compress(j))
}

type PartialHandlers = TreeMap<LString, PartialHandlerInfo>;

fn partial_handlers_ref(ctx: &WorkerContext) -> LeanRef<PartialHandlers> {
    LeanRef::new(ctx.partial_handlers_ref().clone()).expect("partialHandlersRef is an IO.Ref")
}

/// `Lean.Server.FileWorker.WorkerContext.modifyGetPartialHandler ctx method f` (BaseIO): `f` on
/// the method's handler info (`get!`), its first result returned.
#[lean_obj::lean_export("Lean.Server.FileWorker.WorkerContext.modifyGetPartialHandler", erased = [0], world, boxed, red_arg(x1 borrowed, x2, x3, void), red_arg_boxed)]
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
                let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                    &LString::new("Std.Data.DTreeMap.Internal.Queries"),
                    &LString::new("Std.DTreeMap.Internal.Impl.Const.get!"),
                    Nat::small(227),
                    Nat::small(13),
                    &LString::new("Key is not present in map"),
                );
                lean_types::externs::init::prelude::panic_core::<PartialHandlerInfo>(
                    &lean_types::init::prelude::Inhabited::from_obj(
                        crate::lean_globals::lean::server::file_worker::INST_INHABITED_PARTIAL_HANDLER_INFO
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
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.WorkerContext.modifyPartialHandler",
    world,
    boxed
)]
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
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.WorkerContext.updateRequestsInFlight",
    world,
    boxed
)]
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
#[lean_obj::lean_export("Lean.Server.FileWorker.WorkerContext.initPendingServerRequest", erased = [0], world, boxed, red_arg(x1, x3 borrowed, x4, void), red_arg_boxed)]
pub fn worker_context_init_pending_server_request(
    from_json: FromJson<Obj>,
    _inhabited: &lean_types::init::prelude::Inhabited<Obj>,
    ctx: &WorkerContext,
    id: RequestID,
) -> ServerTask<ServerRequestResponse<Obj>> {
    let promise = lean_types::externs::init::system::promise::new::<ServerRequestResponse<Json>>();
    pending_server_requests_ref(ctx).modify(|m| m.insert(cmp_id, id, promise.clone()));
    let task =
        slean_init::system::init::system::promise::result_bang(::lean_obj::retype_ref(&promise));
    let from_json = Shared::new(from_json.into_obj());
    let f = crate::server::support::closure_fn(1, move |a| {
        let r = ServerRequestResponse::<Json>::from_obj(crate::server::support::arg1(a));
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
        crate::server::server::server_task::map_cheap(
            f.into_obj(),
            ServerTask::from_obj(task.into_obj()),
        )
        .into_obj(),
    )
}

/// `Lean.Server.FileWorker.WorkerContext.resolveServerRequestResponse ctx id response` (BaseIO).
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.WorkerContext.resolveServerRequestResponse",
    world,
    boxed
)]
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
        let _ = lean_types::externs::init::system::promise::resolve(response, &p);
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
#[lean_obj::lean_export("Lean.Server.FileWorker.updatePendingRequests", io, boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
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
#[lean_obj::lean_export("Lean.Server.FileWorker.handleCancelRequest", io, boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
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
    crate::server::server::request_cancellation::request_cancellation_token_cancel_by_cancel_request(
        req.cancel_tk(),
    );
    let pending = s.pending_requests().clone().erase(cmp_id, p.id());
    r.set(s.with_pending_requests(pending));
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.handleRpcKeepAlive p` (WorkerM).
#[lean_obj::lean_export("Lean.Server.FileWorker.handleRpcKeepAlive", io, boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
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
    let now = lean_types::externs::init::system::io::mono_ms_now();
    LeanRef::<lean_types::lean::server::file_worker::utils::RpcSession>::new(sesh.into_obj())
        .expect("an IO.Ref")
        .modify(|s| crate::server::server::file_worker::utils::rpc_session_kept_alive(&now, s));
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.handleRpcConnect _` (WorkerM): a new RPC session.
#[lean_obj::lean_export("Lean.Server.FileWorker.handleRpcConnect", io, boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn handle_rpc_connect(
    _p: &lean_types::lean::data::lsp::extra::RpcConnectParams,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<u64, IoError> {
    let wire_format = crate::data::data::lsp::rpc_wire_format(ctx.init_params().capabilities());
    let pr = crate::server::server::file_worker::utils::rpc_session_new(wire_format)?;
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
#[lean_obj::lean_export("Lean.Server.FileWorker.parseParams", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn parse_params(
    inst: FromJson<Obj>,
    params: Json,
    _ctx: &WorkerContext,
    _st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    crate::server::server::watchdog::parse_params(inst, params)
}

/// `Lean.Server.FileWorker.queueRequest id r` (WorkerM).
#[lean_obj::lean_export("Lean.Server.FileWorker.queueRequest", io, boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed, types(ret = "()"))]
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
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.handleRpcRelease",
    io,
    boxed,
    types(ret = "()")
)]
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
    let now = lean_types::externs::init::system::io::mono_ms_now();
    let mut wire_format = None;
    sesh.modify(|st| {
        wire_format = Some(st.objects().wire_format());
        crate::server::server::file_worker::utils::rpc_session_kept_alive(&now, st)
    });
    let wire_format = wire_format.expect("set by modify");
    let field = crate::server::server::rpc::basic::rpc_wire_format_ref_field_name(wire_format);
    for r in p.refs().iter() {
        // `ref.getObjVal? wireFormat.refFieldName >>= fromJson?` (a `USize`).
        let parsed = match crate::data::data::json::get_obj_val_q(r.clone(), &field).view() {
            ExceptView::Ok { a0 } => {
                match crate::data::data::json_from_to::usize_from_json_q(a0.clone()).view() {
                    ExceptView::Ok { a0 } => Some(a0.get()),
                    _ => None,
                }
            }
            _ => None,
        };
        let Some(id) = parsed else {
            let to_json =
                crate::lean_globals::lean::server::rpc::basic::INST_TO_JSON_RPC_WIRE_FORMAT
                    .get()
                    .clone();
            let wf = Json::from_obj(
                Closure::from_obj(to_json.into_obj())
                    .apply1(lean_types::Boxed::new(wire_format).into_obj()),
            );
            let msg = format!(
                "malformed RPC ref (wire format {}): {}",
                crate::data::data::json::compress(wf).as_str(),
                crate::data::data::json::compress(r.clone()).as_str()
            );
            slean_init::system::init::system::io::stream_put_str_ln(
                ctx.h_log().clone(),
                LString::new(&msg),
            )?;
            continue;
        };
        sesh.modify(|st| {
            let r = Prod::<Obj, lean_types::lean::server::rpc::basic::RpcObjectStore>::from_obj(
                crate::server::server::rpc::basic::rpc_release_ref(id, st.objects().clone()),
            );
            let objects = r.view().1.clone();
            st.with_objects(objects)
        });
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.updateDocument meta` (WorkerM): the new version elaborated and
/// reported, the old report aborted.
#[lean_obj::lean_export("Lean.Server.FileWorker.updateDocument", io, boxed, types(ret = "()"))]
pub fn update_document(
    meta: lean_types::lean::server::utils::DocumentMeta,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    let r = state_ref(st);
    let _ = slean_init::system::init::system::cancel_token::set(r.get().reporter_cancel_tk());
    // spec 043 FR12: the later commands taken from the kept version when they read no change.
    fast_report::arm_splice(meta.text(), meta.version().to_u64().unwrap_or(0));
    let input = crate::server::server::utils::document_meta_mk_input_context(meta.clone());
    let init_snap = lean_types::lean::language::lean::types::HeaderParsedSnapshot::from_obj(
        crate::server::support::run_base_io(ctx.processor(), vec![input.into_obj()]),
    );
    // spec 031 FR99: whether the later commands may keep the last reported version's diagnostics.
    let fast = fast_report::start(
        meta.text().source().as_str(),
        &init_snap,
        ctx.cmdline_opts(),
    );
    let doc = crate::server::server::file_worker::utils::editable_document_core_update(
        r.get().doc().to_editable_document_core().clone(),
        meta,
        init_snap,
    );
    let reporter_cancel_tk = slean_init::system::init::system::cancel_token::new();
    let reporter =
        report_snapshots_fast(ctx.clone(), doc.clone(), reporter_cancel_tk.clone(), fast);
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
    crate::server::support::closure_fn(3, move |args| {
        let mut a = args.into_iter();
        let (method, param) = (
            LString::from_obj(a.next().unwrap()),
            Json::from_obj(a.next().unwrap()),
        );
        send_untyped_server_request(ctx.get().clone(), method, param).into_obj()
    })
    .into_obj()
}

/// `Lean.Server.FileWorker.handleDidChange p` (WorkerM): the stateful handlers told, then the
/// document updated and its pending requests cancelled.
#[lean_obj::lean_export("Lean.Server.FileWorker.handleDidChange", io, boxed, types(ret = "()"))]
pub fn handle_did_change(
    p: lean_types::lean::data::lsp::text_sync::DidChangeTextDocumentParams,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    let doc_id = p.text_document().clone();
    let changes = p.content_changes().clone();
    let s = state_ref(st).get();
    let old_doc = s.doc().clone();
    let cancel_tk = crate::server::server::request_cancellation::request_cancellation_token_new();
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
    crate::server::server::requests::handle_on_did_change(p, &rc)
        .map_err(|e| IoError::user_error(e.message().clone()))?;
    if !changes.is_empty() {
        let old_meta = old_doc.to_editable_document_core().meta().clone();
        let new_text =
            crate::server::server::utils::fold_document_changes(&changes, old_meta.text().clone());
        update_document(
            old_meta.with_version(new_version).with_text(new_text),
            ctx,
            st,
        )?;
        for req in s.pending_requests().foldl(Vec::new(), |mut v, _, r| {
            v.push(r.clone());
            v
        }) {
            crate::server::server::request_cancellation::request_cancellation_token_cancel_by_edit(
                req.cancel_tk(),
            );
        }
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.handleStaleDependency _` (WorkerM): a sticky diagnostic asking for the
/// file to be restarted.
#[lean_obj::lean_export("Lean.Server.FileWorker.handleStaleDependency", io, boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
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
            crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text.clone(), &end),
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
    crate::server::server::file_worker::utils::editable_document_core_append_sticky_diagnostic(
        s.doc().to_editable_document_core().clone(),
        diagnostic,
    );
    let _ = publish_diagnostics(ctx.clone(), s.doc().to_editable_document_core().clone());
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.handleNotification method params` (WorkerM).
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.handleNotification",
    io,
    boxed,
    types(ret = "()")
)]
pub fn handle_notification(
    method: &LString,
    params: Json,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    let parse = |inst: Obj| {
        crate::server::server::watchdog::parse_params(FromJson::from_obj(inst), params.clone())
    };
    match method.as_str() {
        "textDocument/didChange" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::text_sync::INST_FROM_JSON_DID_CHANGE_TEXT_DOCUMENT_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_did_change(Value::from_obj(p), ctx, st)
        }
        "$/cancelRequest" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::cancel_params::INST_FROM_JSON_CANCEL_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_cancel_request(Value::from_obj(p), ctx, st)
        }
        "$/lean/staleDependency" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::internal::INST_FROM_JSON_LEAN_STALE_DEPENDENCY_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_stale_dependency(&Value::from_obj(p), ctx, st)
        }
        "$/lean/rpc/release" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_RPC_RELEASE_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_rpc_release(&Value::from_obj(p), ctx, st)
        }
        "$/lean/rpc/keepAlive" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_RPC_KEEP_ALIVE_PARAMS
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
#[lean_obj::lean_export("Lean.Server.FileWorker.handleResponse", io, boxed, red_arg(x0, x1, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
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
#[lean_obj::lean_export("Lean.Server.FileWorker.handleResponseError", io, boxed, red_arg(x0, x1, x2, x3 borrowed, void), red_arg_boxed, repr(x1 = u8), types(ret = "()"))]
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
#[lean_obj::lean_export("Lean.Server.FileWorker.mainLoop", io, boxed, types(ret = "()"))]
pub fn main_loop(
    h_in: lean_types::init::system::io::Stream,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    use lean_types::lean::data::json_rpc::MessageView;
    let r = state_ref(st);
    loop {
        let mut s = r.get();
        let msg = crate::data::data::stream_io::read_lsp_message(h_in.clone())?;
        let mut pending = s.pending_requests().clone();
        for (id, req) in s.pending_requests().foldl(Vec::new(), |mut v, k, p| {
            v.push((k.clone(), p.clone()));
            v
        }) {
            let task = lean_types::Task::<Obj>::from_obj(req.request_task().clone().into_obj());
            if slean_init::system::init::system::io::has_finished(&task) {
                let res = lean_types::init::prelude::Except::<IoError, Obj>::from_obj(
                    crate::server::server::server_task::wait(ServerTask::from_obj(task.into_obj())),
                );
                if let ExceptView::Error { a0: e } = res.view() {
                    let id_s = request_id_to_string(&id);
                    let e_s = slean_init::system::init::system::io_error::to_string(e.clone());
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
            if crate::server::server::file_worker::utils::rpc_session_has_expired(&sesh)? {
                let sessions = s.rpc_sessions().clone().erase(session_cmp, &id);
                s = s.with_rpc_sessions(sessions);
            }
        }
        r.set(s);
        let to_json = |p: &lean_types::lean::data::json::basic::Structured| {
            Json::from_obj(
                Closure::from_obj(
                    crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_STRUCTURED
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
                handle_request(id.clone(), method.clone(), j, ctx, st)?;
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
        RequestIDView::Num { n } => crate::data::data::json::to_string(n.clone()),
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
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.mkIleanInfoNotification",
    world,
    boxed
)]
pub fn mk_ilean_info_notification(
    method: LString,
    m: DocumentMeta,
    trees: &lean_obj::LArray<InfoTree>,
) -> Notification<LeanIleanInfoParams> {
    let refs =
        crate::server::server::references::find_module_refs(m.text().clone(), trees, true, false);
    let r = crate::server::server::references::module_refs_to_lsp_module_refs(refs);
    let (references, decls) = r.view();
    let param = LeanIleanInfoParams::mk(m.version().clone(), references.clone(), decls.clone());
    Notification::mk(method, param)
}

/// `Lean.Server.FileWorker.mkIleanHeaderSetupInfoNotification m directImports isSetupFailure`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.mkIleanHeaderSetupInfoNotification",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.mkIleanInfoUpdateNotification",
    world,
    boxed
)]
pub fn mk_ilean_info_update_notification(
    m: DocumentMeta,
    trees: &lean_obj::LArray<InfoTree>,
) -> Notification<LeanIleanInfoParams> {
    mk_ilean_info_notification(LString::new("$/lean/ileanInfoUpdate"), m, trees)
}

/// `Lean.Server.FileWorker.mkIleanInfoFinalNotification` (BaseIO).
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.mkIleanInfoFinalNotification",
    world,
    boxed
)]
pub fn mk_ilean_info_final_notification(
    m: DocumentMeta,
    trees: &lean_obj::LArray<InfoTree>,
) -> Notification<LeanIleanInfoParams> {
    mk_ilean_info_notification(LString::new("$/lean/ileanInfoFinal"), m, trees)
}

/// `Lean.Server.FileWorker.mkImportClosureNotification importClosure`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.mkImportClosureNotification"
)]
pub fn mk_import_closure_notification(
    import_closure: lean_obj::LArray<LString>,
) -> Notification<LeanImportClosureParams> {
    Notification::mk(
        LString::new("$/lean/importClosure"),
        LeanImportClosureParams::mk(import_closure),
    )
}

// ---------------------------------------------------------------------------------------------
// The output channel.

lean_obj::import! {
    /// `Std.Channel.sync`
    pub fn channel_sync<T0: lean_obj::Value>(ch1: &lean_types::lean_std::sync::channel::Channel<T0>) -> lean_obj::Obj = "l_Std_Channel_sync"(_, ch1);
    /// `Std.Channel.Sync.send`
    pub fn channel_sync_send<T0: lean_obj::Value>(ch1: lean_obj::Obj, v2: T0) -> lean_obj::Obj = "l_Std_Channel_Sync_send"(_, ch1, v2);
    /// `Std.Channel.send`
    pub fn channel_send<T0: lean_obj::Value>(ch1: lean_types::lean_std::sync::channel::Channel<T0>, v2: T0) -> lean_types::Task<lean_obj::Obj> = "l_Std_Channel_send"(_, ch1, v2);
}

/// `ctx.chanOut.sync.send m`.
fn send_out(ctx: &WorkerContext, m: OutputMessage) {
    let _ = channel_sync_send(channel_sync(ctx.chan_out()), m);
}

/// A `Notification α` as a message, its parameters encoded by `to_json`.
fn notification_msg<T: Value>(n: &Notification<T>, to_json: Obj) -> Message {
    let j = Json::from_obj(Closure::from_obj(to_json).apply1(n.param().clone().into_obj()));
    Message::notification(n.method().clone(), structured_q(j))
}

/// `(toStructured? j).toOption`.
fn structured_q(j: Json) -> LOption<lean_types::lean::data::json::basic::Structured> {
    let inst =
        crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_STRUCTURED
            .get()
            .clone();
    match Except::<LString, Obj>::from_obj(Closure::from_obj(inst.into_obj()).apply1(j.into_obj()))
        .view()
    {
        ExceptView::Ok { a0 } => {
            LOption::some(lean_types::lean::data::json::basic::Structured::cast_ref(a0).clone())
        }
        _ => LOption::none(),
    }
}

/// `Lean.Server.FileWorker.publishDiagnostics ctx doc` (BaseIO): the document's diagnostics
/// sent to the client.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.publishDiagnostics",
    world,
    boxed
)]
pub fn publish_diagnostics(
    ctx: WorkerContext,
    doc: lean_types::lean::server::file_worker::utils::EditableDocumentCore,
) -> Obj {
    let supports_incremental =
        crate::data::data::lsp::incremental_diagnostic_support(ctx.init_params().capabilities());
    let ctx_s = Shared::new(ctx);
    let write = crate::server::support::closure_fn(2, move |args| {
        let notif = Notification::<
            lean_types::lean::data::lsp::diagnostics::PublishDiagnosticsParams,
        >::from_obj(args.into_iter().next().unwrap());
        let msg = notification_msg(
            &notif,
            crate::lean_globals::lean::data::lsp::diagnostics::INST_TO_JSON_PUBLISH_DIAGNOSTICS_PARAMS
                .get()
                .clone()
                .into_obj(),
        );
        send_out(ctx_s.get(), output_message_of_msg(msg));
        Obj::boxed(0)
    });
    crate::server::server::file_worker::utils::editable_document_core_publish_diagnostics(
        doc,
        supports_incremental,
        write.into_obj(),
    );
    Obj::boxed(0)
}

/// `Lean.Server.FileWorker.sendServerRequest paramType responseType ctx method param` (BaseIO):
/// a request to the client under a fresh id, and the task of its response.
#[lean_obj::lean_export("Lean.Server.FileWorker.sendServerRequest", erased = [0, 2], world, boxed, red_arg(x1, x3, x5, x6, x7, void), red_arg_boxed)]
pub fn send_server_request(
    to_json: lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
    from_json: FromJson<Obj>,
    inhabited: &lean_types::init::prelude::Inhabited<Obj>,
    ctx: WorkerContext,
    method: LString,
    param: Obj,
) -> ServerTask<ServerRequestResponse<Obj>> {
    let mut fresh = None;
    LeanRef::<lean_obj::Int>::new(ctx.fresh_request_id_ref().clone())
        .expect("freshRequestIdRef is an IO.Ref")
        .modify(|i| {
            fresh = Some(i.clone());
            i.add(&lean_obj::Int::from_i64(1))
        });
    let id = RequestID::num(crate::data::data::json::from_int(
        fresh.expect("set by modify"),
    ));
    let response_task =
        worker_context_init_pending_server_request(from_json, inhabited, &ctx, id.clone());
    let j = Json::from_obj(Closure::from_obj(to_json.into_obj()).apply1(param));
    send_out(
        &ctx,
        output_message_of_msg(Message::request(id, method, structured_q(j))),
    );
    response_task
}

/// `Lean.Server.FileWorker.sendUntypedServerRequest ctx method param` (BaseIO).
#[lean_obj::lean_export("Lean.Server.FileWorker.sendUntypedServerRequest", world, boxed)]
pub fn send_untyped_server_request(
    ctx: WorkerContext,
    method: LString,
    param: Json,
) -> ServerTask<ServerRequestResponse<Json>> {
    let to_json = crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_JSON
        .get()
        .clone();
    let from_json = crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON
        .get()
        .clone();
    let inhabited = lean_types::init::prelude::Inhabited::from_obj(Json::null().into_obj());
    let t = send_server_request(
        Value::from_obj(to_json.into_obj()),
        Value::from_obj(from_json.into_obj()),
        &inhabited,
        ctx,
        method,
        param.into_obj(),
    );
    ServerTask::from_obj(t.into_obj())
}

/// `emitRequestResponse.emitResponse method ctx m isComplete` (IO): the response sent, the
/// method's request counted out and its refresh state updated.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.emitRequestResponse.emitResponse",
    io,
    boxed,
    types(ret = "()")
)]
pub fn emit_request_response_emit_response(
    method: LString,
    ctx: WorkerContext,
    m: OutputMessage,
    is_complete: bool,
) -> Result<Obj, IoError> {
    send_out(&ctx, m);
    let timestamp = lean_types::externs::init::system::io::mono_ms_now();
    partial_handlers_ref(&ctx).modify(|hs| match hs.get(cmp_str, &method).cloned() {
        None => hs,
        Some(h) => {
            let in_flight = h.requests_in_flight().clone().sub(&Nat::small(1));
            let refresh = if is_complete {
                LOption::none()
            } else {
                LOption::some(lean_types::lean::server::file_worker::RefreshInfo::mk(
                    timestamp.clone(),
                    Nat::small(0),
                ))
            };
            hs.insert(
                cmp_str,
                method.clone(),
                h.with_requests_in_flight(in_flight)
                    .with_pending_refresh_info_q(refresh),
            )
        }
    });
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.emitRequestResponse requestTask? cancelTk id method` (WorkerM): the
/// request's response (or error) written when its task finishes.
#[lean_obj::lean_export("Lean.Server.FileWorker.emitRequestResponse", io, boxed, red_arg(x0, x1, x2, x3, x4 borrowed, void), red_arg_boxed)]
pub fn emit_request_response(
    request_task_q: Except<lean_types::lean::server::requests::RequestError, Obj>,
    cancel_tk: lean_types::lean::server::request_cancellation::RequestCancellationToken,
    id: RequestID,
    method: LString,
    ctx: &WorkerContext,
    _st: &StRef<Obj, WorkerState>,
) -> Result<ServerTask<Except<IoError, Obj>>, IoError> {
    let error_msg = |e: &lean_types::lean::server::requests::RequestError, id: RequestID| {
        let re = crate::server::server::requests::request_error_to_lsp_response_error(id, e);
        output_message_of_msg(Message::response_error(
            re.id().clone(),
            re.code(),
            re.message().clone(),
            LOption::none(),
        ))
    };
    match request_task_q.view() {
        ExceptView::Error { a0: e } => {
            emit_request_response_emit_response(method, ctx.clone(), error_msg(e, id), false)?;
            Ok(ServerTask::from_obj(
                crate::server::server::server_task::pure(
                    Except::<IoError, Obj>::ok(Obj::boxed(0)).into_obj(),
                )
                .into_obj(),
            ))
        }
        ExceptView::Ok { a0: request_task } => {
            let (ctx_s, cancel_tk, id, method) = (
                Shared::new(ctx.clone()),
                Shared::new(cancel_tk.clone()),
                Shared::new(id),
                Shared::new(method),
            );
            let f = crate::server::support::closure_fn(2, move |args| {
                let r = Except::<
                    lean_types::lean::server::requests::RequestError,
                    SerializedLspResponse,
                >::from_obj(args.into_iter().next().unwrap());
                let (ctx, id, method) = (ctx_s.get(), id.get(), method.get());
                let out = match r.view() {
                    ExceptView::Ok { a0: resp } => {
                        if crate::server::server::request_cancellation::request_cancellation_token_was_cancelled_by_cancel_request(
                            cancel_tk.get(),
                        ) {
                            let e = crate::lean_globals::lean::server::requests::REQUEST_CANCELLED.get().clone();
                            emit_request_response_emit_response(method.clone(), ctx.clone(), error_msg(&e, id.clone()), false)
                        } else {
                            emit_request_response_emit_response(
                                method.clone(),
                                ctx.clone(),
                                output_message_of_lsp_response(id.clone(), resp.clone()),
                                resp.is_complete(),
                            )
                        }
                    }
                    ExceptView::Error { a0: e } => {
                        emit_request_response_emit_response(method.clone(), ctx.clone(), error_msg(e, id.clone()), false)
                    }
                    _ => unreachable!(),
                };
                lean_obj::closure::est_out(out.map_err(Value::into_obj))
            });
            Ok(ServerTask::from_obj(
                crate::server::server::server_task::io_map_task_cheap(
                    f.into_obj(),
                    ServerTask::from_obj(request_task.clone()),
                )
                .into_obj(),
            ))
        }
        _ => unreachable!(),
    }
}

// ---------------------------------------------------------------------------------------------
// Reporting snapshots.

use lean_types::lean::language::basic::{
    ReportingRange, ReportingRangeView, SnapshotTask, SnapshotTree,
};
use lean_types::lean::server::file_worker::ReportSnapshotsState;
use lean_types::lean::server::file_worker::utils::EditableDocumentCore;

/// `ReportSnapshotsState` as Rust state.
struct Rs {
    has_blocked: bool,
    all_info_trees: Vec<InfoTree>,
    new_info_trees: Vec<InfoTree>,
    /// Whether the fast report sent the version's references (spec 031 FR99): the reporter then
    /// sends none until its final ones.
    refs_sent: bool,
    /// Where each task the reporter has seen sits in the text, for the fast report's wait (spec
    /// 031 FR99): its range's start, else its parent's (a task reported without a range, such as a
    /// command's linters, is part of its command), by the task's address.
    order: std::collections::HashMap<usize, Option<usize>>,
    has_fatal: bool,
    /// The version's fast report (spec 031 FR99), when its decision was started.
    fast: Option<fast_report::Reporting>,
}

impl Rs {
    fn of(s: &ReportSnapshotsState) -> Self {
        Rs {
            has_blocked: s.has_blocked(),
            all_info_trees: s.all_info_trees().iter().cloned().collect(),
            new_info_trees: s.new_info_trees().iter().cloned().collect(),
            refs_sent: false,
            order: std::collections::HashMap::new(),
            has_fatal: s.has_fatal(),
            fast: None,
        }
    }
    /// Whether the fast report went out (the reporter then stays quiet until the full run ends).
    fn quiet(&self) -> bool {
        self.fast
            .as_ref()
            .is_some_and(fast_report::Reporting::quiet)
    }

    fn to_lean(self) -> ReportSnapshotsState {
        ReportSnapshotsState::mk(
            self.has_blocked,
            lean_obj::LArray::from_vec(self.all_info_trees),
            lean_obj::LArray::from_vec(self.new_info_trees),
            self.has_fatal,
        )
    }
}

type Tasks = Vec<SnapshotTask<SnapshotTree>>;

fn task_obj(t: &SnapshotTask<SnapshotTree>) -> lean_types::Task<Obj> {
    lean_types::Task::from_obj(t.task().clone().into_obj())
}

fn report_handle_tasks(
    ctx: &WorkerContext,
    doc: &EditableDocumentCore,
    cancel_tk: &lean_types::init::system::cancel_token::CancelToken,
    ts: Tasks,
    st: &mut Rs,
) {
    let mut ts = ts;
    loop {
        if slean_init::system::init::system::cancel_token::is_set(cancel_tk)
            || slean_rt::session::interrupted()
        {
            return;
        }
        let mut next = Vec::new();
        for t in &ts {
            next.extend(report_handle_finished(ctx, doc, t, st));
        }
        ts = next;
        if let Some(f) = st.fast.as_mut() {
            let starts: Vec<Option<usize>> = ts
                .iter()
                .map(|t| {
                    range_start(t).or_else(|| st.order.get(&t.as_obj().addr()).copied().flatten())
                })
                .collect();
            if f.poll(ctx, doc, cancel_tk, &starts, &st.all_info_trees) {
                st.refs_sent = true;
                st.new_info_trees.clear();
            }
        }
        // All of `ts` are (likely) in progress: report them. When none of them has a range, the
        // client takes the file for processed: the references of the commands reported so far go
        // out first, so that a go-to request then is not bent to the last version's references
        // by the watchdog (the reporter sends them only after it waited once, and a run whose
        // commands were spliced, spec 043 FR12, may wait only for tasks without a range).
        if !st.quiet() {
            if !st.refs_sent
                && ts
                    .iter()
                    .all(|t| !matches!(t.reporting_range().view(), ReportingRangeView::Some { .. }))
            {
                report_flush_info_trees(ctx, doc, st);
            }
            report_send_file_progress(ctx, doc, &ts);
        }
        // Check again before committing to waiting.
        if ts
            .iter()
            .any(|t| slean_init::system::init::system::io::has_finished(&task_obj(t)))
        {
            continue;
        }
        if ts.is_empty() {
            return;
        }
        if !st.has_blocked {
            // "Debouncing 2."
            if !st.quiet() {
                publish_diagnostics(ctx.clone(), doc.clone());
            }
            st.has_blocked = true;
        }
        // Wait for at least one task (progress may be briefly out of date if one finished
        // in between).
        let mut tasks: Vec<lean_types::Task<Obj>> = ts.iter().map(task_obj).collect();
        if let Some(t) = st.fast.as_ref().and_then(fast_report::Reporting::deciding) {
            tasks.push(t);
        }
        let _ = lean_types::externs::init::system::io::wait_any(&lean_types::List::from_vec(tasks));
    }
}

/// Where a task's reporting range starts, if it has one.
fn range_start(t: &SnapshotTask<SnapshotTree>) -> Option<usize> {
    match t.reporting_range().view() {
        ReportingRangeView::Some { range } => range.start().byte_idx().to_small(),
        _ => None,
    }
}

fn merge_reporting_range(parent: &ReportingRange, child: &ReportingRange) -> ReportingRange {
    match (parent.view(), child.view()) {
        (ReportingRangeView::Some { range: r }, ReportingRangeView::Some { range: r2 }) => {
            let start = std::cmp::max(r.start().byte_idx().clone(), r2.start().byte_idx().clone());
            let stop = std::cmp::min(r.stop().byte_idx().clone(), r2.stop().byte_idx().clone());
            // `stop ≥ start`, lest disjoint ranges give negative ones.
            let stop = std::cmp::max(start.clone(), stop);
            ReportingRange::some(lean_types::lean::syntax::Range::mk(
                lean_types::init::prelude::PosRaw::mk(start),
                lean_types::init::prelude::PosRaw::mk(stop),
            ))
        }
        (_, ReportingRangeView::Some { range }) => ReportingRange::some(range.clone()),
        (_, ReportingRangeView::Inherit) => parent.clone(),
        _ => ReportingRange::skip(),
    }
}

fn report_handle_finished(
    ctx: &WorkerContext,
    doc: &EditableDocumentCore,
    t: &SnapshotTask<SnapshotTree>,
    st: &mut Rs,
) -> Tasks {
    if !slean_init::system::init::system::io::has_finished(&task_obj(t)) {
        return vec![t.clone()];
    }
    let node = SnapshotTree::from_obj(crate::server::server::server_task::wait(
        ServerTask::from_obj(t.task().clone().into_obj()),
    ));
    report_handle_node(ctx, doc, &node, st);
    // Children's reported ranges limited to the parent's; `inherit` children take the parent's.
    // `t` is reported: its place goes with it (a later task may take its address).
    let at = range_start(t).or_else(|| st.order.remove(&t.as_obj().addr()).flatten());
    let children: Vec<SnapshotTask<SnapshotTree>> = node
        .children()
        .iter()
        .map(|c| {
            let range = merge_reporting_range(t.reporting_range(), c.reporting_range());
            let c = c.clone().with_reporting_range(range);
            st.order.insert(c.as_obj().addr(), range_start(&c).or(at));
            c
        })
        .collect();
    let mut out = Vec::new();
    for c in &children {
        out.extend(report_handle_finished(ctx, doc, c, st));
    }
    out
}

fn report_handle_node(
    ctx: &WorkerContext,
    doc: &EditableDocumentCore,
    node: &SnapshotTree,
    st: &mut Rs,
) {
    let element = node.element();
    let diagnostics = element.diagnostics();
    if crate::data::vocab::message::has_unreported(diagnostics.msg_log()) {
        let type_name =
            crate::lean_globals::lean::server::file_worker::INST_TYPE_NAME_MEMORIZED_INTERACTIVE_DIAGNOSTICS
                .get()
                .clone();
        let memorized = diagnostics.interactive_diags_ref_q().get().and_then(|r| {
            let v = LeanRef::<LOption<Obj>>::new(r.clone())
                .expect("an IO.Ref")
                .get();
            v.get().and_then(|d| {
                slean_init::system::init::dynamic::get_q_impl(
                    d,
                    &lean_types::init::dynamic::TypeName::from_obj(type_name.clone().into_obj()),
                )
                .get()
                .cloned()
            })
        });
        let diags = match memorized {
            // `MemorizedInteractiveDiagnostics` is represented by its `diags` field.
            Some(m) => lean_obj::LArray::<
                lean_types::lean::data::lsp::diagnostics::DiagnosticWith<
                    lean_types::lean::widget::tagged_text::TaggedText<
                        lean_types::lean::widget::interactive_diagnostic::MsgEmbed,
                    >,
                >,
            >::from_obj(m),
            None => {
                let mut msgs: Vec<_> = crate::data::vocab::message::to_array(diagnostics.msg_log())
                    .iter()
                    .cloned()
                    .collect();
                if !crate::data::data::lsp::silent_diagnostic_support(
                    ctx.init_params().capabilities(),
                ) {
                    msgs.retain(|m| !m.is_silent());
                }
                let text = doc.meta().text().clone();
                let diags: Vec<_> = msgs
                    .into_iter()
                    .map(|m| {
                        crate::server::widget::interactive_diagnostic::msg_to_interactive_diagnostic(
                            text.clone(),
                            m,
                            ctx.client_has_widgets(),
                        )
                    })
                    .collect();
                let diags = lean_obj::LArray::from_vec(diags);
                if let Some(cache_ref) = diagnostics.interactive_diags_ref_q().get() {
                    let d = slean_init::system::init::dynamic::mk_impl(
                        lean_types::init::dynamic::TypeName::from_obj(type_name.into_obj()),
                        diags.clone().into_obj(),
                    );
                    LeanRef::<LOption<Obj>>::new(cache_ref.clone())
                        .expect("an IO.Ref")
                        .set(LOption::some(d));
                }
                diags
            }
        };
        crate::server::server::file_worker::utils::editable_document_core_append_diagnostics(
            doc.clone(),
            Value::from_obj(diags.into_obj()),
        );
        if st.has_blocked && !st.quiet() {
            publish_diagnostics(ctx.clone(), doc.clone());
        }
    }
    st.has_fatal = st.has_fatal || element.is_fatal();
    if let Some(itree) = element.info_tree_q().get() {
        let mut new_info_trees = st.new_info_trees.clone();
        new_info_trees.push(itree.clone());
        if st.has_blocked && !st.refs_sent {
            let n = mk_ilean_info_update_notification(
                doc.meta().clone(),
                &lean_obj::LArray::from_vec(new_info_trees.clone()),
            );
            let msg = notification_msg(
                &n,
                crate::lean_globals::lean::data::lsp::internal::INST_TO_JSON_LEAN_ILEAN_INFO_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            );
            send_out(ctx, output_message_of_msg(msg));
            new_info_trees = Vec::new();
        }
        st.new_info_trees = new_info_trees;
        st.all_info_trees.push(itree.clone());
    }
}

/// The references of the info trees reported since the last update, as an update to the
/// watchdog's (`$/lean/ileanInfoUpdate`).
fn report_flush_info_trees(ctx: &WorkerContext, doc: &EditableDocumentCore, st: &mut Rs) {
    if st.new_info_trees.is_empty() {
        return;
    }
    let n = mk_ilean_info_update_notification(
        doc.meta().clone(),
        &lean_obj::LArray::from_vec(std::mem::take(&mut st.new_info_trees)),
    );
    let msg = notification_msg(
        &n,
        crate::lean_globals::lean::data::lsp::internal::INST_TO_JSON_LEAN_ILEAN_INFO_PARAMS
            .get()
            .clone()
            .into_obj(),
    );
    send_out(ctx, output_message_of_msg(msg));
}

fn report_send_file_progress(
    ctx: &WorkerContext,
    doc: &EditableDocumentCore,
    tasks: &[SnapshotTask<SnapshotTree>],
) {
    let mut ranges: Vec<lean_types::lean::syntax::Range> = tasks
        .iter()
        .filter_map(|t| match t.reporting_range().view() {
            ReportingRangeView::Some { range } => Some(range.clone()),
            _ => None,
        })
        .collect();
    crate::server::support::qsort(
        &mut ranges,
        &mut |a: &lean_types::lean::syntax::Range, b: &lean_types::lean::syntax::Range| {
            a.start().byte_idx() < b.start().byte_idx()
        },
    );
    let mut rs: Vec<lean_types::lean::syntax::Range> = Vec::new();
    for r in ranges {
        match rs.last().cloned() {
            Some(last) => {
                if last.stop().byte_idx() < r.start().byte_idx() {
                    rs.push(r);
                } else {
                    let stop = if last.stop().byte_idx() >= r.stop().byte_idx() {
                        last.stop().clone()
                    } else {
                        r.stop().clone()
                    };
                    rs.pop();
                    rs.push(last.with_stop(stop));
                }
            }
            None => rs.push(r),
        }
    }
    let text = doc.meta().text().clone();
    let infos: Vec<lean_types::lean::data::lsp::extra::LeanFileProgressProcessingInfo> = rs
        .into_iter()
        .map(|r| {
            lean_types::lean::data::lsp::extra::LeanFileProgressProcessingInfo::mk(
                crate::server::server::utils::syntax_range_to_lsp_range(text.clone(), r),
                lean_types::lean::data::lsp::extra::LeanFileProgressKind::Processing,
            )
        })
        .collect();
    let n = crate::server::server::utils::mk_file_progress_notification(
        doc.meta(),
        lean_obj::LArray::from_vec(infos),
    );
    let msg = notification_msg(
        &n,
        crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_FILE_PROGRESS_PARAMS
            .get()
            .clone()
            .into_obj(),
    );
    send_out(ctx, output_message_of_msg(msg));
}

/// `Lean.Server.FileWorker.reportSnapshots ctx doc cancelTk` (BaseIO): a task reporting the
/// snapshot tree's progress, diagnostics and .ilean data as it is elaborated (debounced).
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.reportSnapshots",
    world,
    boxed
)]
pub fn report_snapshots(
    ctx: WorkerContext,
    doc: EditableDocumentCore,
    cancel_tk: lean_types::init::system::cancel_token::CancelToken,
) -> ServerTask<Obj> {
    report_snapshots_fast(ctx, doc, cancel_tk, None)
}

/// [`report_snapshots`], with the fast report of a version whose fast decision `fast` started
/// (spec 031 FR99). Every version it reports to the end is kept for the next one's decision.
pub(crate) fn report_snapshots_fast(
    ctx: WorkerContext,
    doc: EditableDocumentCore,
    cancel_tk: lean_types::init::system::cancel_token::CancelToken,
    fast: Option<fast_report::Pending>,
) -> ServerTask<Obj> {
    let (ctx, doc, cancel_tk) = (Shared::new(ctx), Shared::new(doc), Shared::new(cancel_tk));
    let fast = std::sync::Mutex::new(fast);
    let act = crate::server::support::closure_fn(1, move |_| {
        let (ctx, doc, cancel_tk) = (ctx.get(), doc.get(), cancel_tk.get());
        let fast = fast
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take()
            .map(fast_report::Reporting::new);
        // "Debouncing 1."
        let delay = crate::server::support::get_nat(
            ctx.cmdline_opts(),
            &crate::server::support::name(&["server", "reportDelayMs"]),
            &Nat::small(200),
        );
        let delay = (delay.to_small().unwrap_or(0) as u64 & 0xffff_ffff) as u32;
        let _ = slean_init::system::init::system::io::sleep(delay);
        // `toSnapshotTree doc.initSnap`: the instance gives a `ToSnapshotTreeM` action, run with the
        // identity transformation.
        let tree = crate::elab::language::basic::to_snapshot_tree(
            ::lean_obj::retype(crate::lean_globals::lean::language::lean::types::INST_TO_SNAPSHOT_TREE_HEADER_PARSED_SNAPSHOT
                .get()
                .clone()),
            ::lean_obj::retype(doc.init_snap().clone()),
        );
        let root: lean_types::lean::language::basic::SnapshotTask<SnapshotTree> =
            lean_obj::retype(crate::elab::language::basic::finished(
                LOption::none(),
                lean_obj::Value::into_obj(tree),
            ));
        let mut st = Rs {
            has_blocked: false,
            all_info_trees: Vec::new(),
            new_info_trees: Vec::new(),
            refs_sent: false,
            order: std::collections::HashMap::new(),
            has_fatal: false,
            fast,
        };
        report_handle_tasks(ctx, doc, cancel_tk, vec![root], &mut st);
        // spec 044 FR9: a session whose client went away was interrupted, its elaboration with
        // it: its report would publish nothing anyone reads, and would keep for the next version
        // (and check the fast report against) a run that stopped midway.
        if slean_init::system::init::system::cancel_token::is_set(cancel_tk)
            || slean_rt::session::interrupted()
        {
            return Obj::boxed(0);
        }
        let (n, inst) = if st.has_fatal {
            (
                crate::server::server::utils::mk_file_progress_at_pos_notification(
                    doc.meta().clone(),
                    &lean_types::init::prelude::PosRaw::mk(Nat::small(0)),
                    lean_types::lean::data::lsp::extra::LeanFileProgressKind::FatalError,
                ),
                crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_FILE_PROGRESS_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )
        } else {
            (
                crate::server::server::utils::mk_file_progress_done_notification(doc.meta()),
                crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_FILE_PROGRESS_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )
        };
        let _ = channel_send(
            ctx.chan_out().clone(),
            output_message_of_msg(notification_msg(&n, inst)),
        );
        if let Some(f) = &st.fast {
            // The full run's diagnostics replace the fast report's, if they differ.
            f.finish(doc);
        }
        if !st.has_blocked || st.quiet() {
            // "Debouncing 4."
            publish_diagnostics(ctx.clone(), doc.clone());
        }
        if !st.has_fatal {
            fast_report::keep(
                doc.meta().text(),
                doc.init_snap(),
                doc.meta().version().to_u64().unwrap_or(0),
            );
        }
        // Overwrites the .ilean data, in case the incremental updates went wrong.
        let n = mk_ilean_info_final_notification(
            doc.meta().clone(),
            &lean_obj::LArray::from_vec(st.all_info_trees),
        );
        if !st.has_fatal {
            fast_report::keep_refs(doc.init_snap(), n.param());
        }
        let msg = notification_msg(
            &n,
            crate::lean_globals::lean::data::lsp::internal::INST_TO_JSON_LEAN_ILEAN_INFO_PARAMS
                .get()
                .clone()
                .into_obj(),
        );
        send_out(ctx, output_message_of_msg(msg));
        // spec 031 FR102: the version is reported; what its elaboration freed goes back to the
        // system, the C library's heap included (spec 010 FR16, FR19).
        slean_rt::task::collect_all();
        Obj::boxed(0)
    });
    ServerTask::from_obj(
        crate::server::server::server_task::base_io_as_task(act.into_obj()).into_obj(),
    )
}

/// `reportSnapshots.handleTasks ts` (`StateT ReportSnapshotsState BaseIO`).
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.reportSnapshots.handleTasks",
    world,
    boxed
)]
pub fn report_snapshots_handle_tasks(
    ctx: WorkerContext,
    doc: EditableDocumentCore,
    cancel_tk: &lean_types::init::system::cancel_token::CancelToken,
    ts: lean_obj::LArray<SnapshotTask<SnapshotTree>>,
    s: ReportSnapshotsState,
) -> Prod<Obj, ReportSnapshotsState> {
    let mut st = Rs::of(&s);
    report_handle_tasks(&ctx, &doc, cancel_tk, ts.iter().cloned().collect(), &mut st);
    Prod::new(Obj::boxed(0), st.to_lean())
}

/// `reportSnapshots.handleFinished t` (`StateT ReportSnapshotsState BaseIO`).
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.reportSnapshots.handleFinished",
    world,
    boxed
)]
pub fn report_snapshots_handle_finished(
    ctx: WorkerContext,
    doc: EditableDocumentCore,
    t: SnapshotTask<SnapshotTree>,
    s: ReportSnapshotsState,
) -> Prod<lean_obj::LArray<SnapshotTask<SnapshotTree>>, ReportSnapshotsState> {
    let mut st = Rs::of(&s);
    let ts = report_handle_finished(&ctx, &doc, &t, &mut st);
    Prod::new(lean_obj::LArray::from_vec(ts), st.to_lean())
}

/// `reportSnapshots.handleNode node` (`StateT ReportSnapshotsState BaseIO`).
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.reportSnapshots.handleNode",
    world,
    boxed
)]
pub fn report_snapshots_handle_node(
    ctx: WorkerContext,
    doc: EditableDocumentCore,
    node: SnapshotTree,
    s: ReportSnapshotsState,
) -> Prod<Obj, ReportSnapshotsState> {
    let mut st = Rs::of(&s);
    report_handle_node(&ctx, &doc, &node, &mut st);
    Prod::new(Obj::boxed(0), st.to_lean())
}

/// `reportSnapshots.sendFileProgress tasks` (`StateT ReportSnapshotsState BaseIO`): the tasks'
/// ranges, merged, as a progress notification.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.reportSnapshots.sendFileProgress",
    world,
    boxed
)]
pub fn report_snapshots_send_file_progress(
    ctx: WorkerContext,
    doc: EditableDocumentCore,
    tasks: &lean_obj::LArray<SnapshotTask<SnapshotTree>>,
    s: ReportSnapshotsState,
) -> Prod<Obj, ReportSnapshotsState> {
    let ts: Vec<_> = tasks.iter().cloned().collect();
    report_send_file_progress(&ctx, &doc, &ts);
    Prod::new(Obj::boxed(0), s)
}

// ---------------------------------------------------------------------------------------------
// Request special cases.

use lean_types::lean::server::file_worker::AvailableImportsCache;

fn header_stx(st: &WorkerState) -> lean_types::init::prelude::TSyntax {
    lean_types::init::prelude::TSyntax::from_obj(
        st.doc()
            .to_editable_document_core()
            .init_snap()
            .stx()
            .clone()
            .into_obj(),
    )
}

fn send_response(ctx: &WorkerContext, id: RequestID, j: Json) {
    send_out(ctx, output_message_of_msg(Message::response(id, j)));
}

/// The import completions of the request, sent, with the imports they were computed from.
fn import_completions(
    ctx: &WorkerContext,
    st: &WorkerState,
    id: &RequestID,
    params: &lean_types::lean::data::lsp::language_features::CompletionParams,
    available_imports: &lean_obj::LArray<lean_types::init::prelude::Name>,
) {
    let meta = st.doc().to_editable_document_core().meta().clone();
    let completions = crate::server::server::completion::import_completion::find(
        meta.uri().clone(),
        params.to_text_document_position_params().position().clone(),
        meta.text(),
        header_stx(st),
        available_imports,
    );
    let to_json =
        crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_COMPLETION_LIST
            .get()
            .clone();
    let j = Json::from_obj(Closure::from_obj(to_json.into_obj()).apply1(completions.into_obj()));
    send_response(ctx, id.clone(), j);
}

/// `Lean.Server.FileWorker.handleImportCompletionRequest id params` (WorkerM): import
/// completions in their own task, the available imports cached for 10 s.
#[lean_obj::lean_export("Lean.Server.FileWorker.handleImportCompletionRequest", io, boxed)]
pub fn handle_import_completion_request(
    id: RequestID,
    params: lean_types::lean::data::lsp::language_features::CompletionParams,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<ServerTask<Except<IoError, AvailableImportsCache>>, IoError> {
    let s = state_ref(st).get();
    let task = s.import_caching_task_q().get().cloned();
    let (ctx, s, id, params) = (
        Shared::new(ctx.clone()),
        Shared::new(s),
        Shared::new(id),
        Shared::new(params),
    );
    match task {
        None => {
            let act = crate::server::support::closure_fn(1, move |_| {
                let r: Result<AvailableImportsCache, IoError> = (|| {
                    let available =
                        crate::server::server::completion::import_completion::collect_available_imports()?;
                    let last = lean_types::externs::init::system::io::mono_ms_now();
                    import_completions(ctx.get(), s.get(), id.get(), params.get(), &available);
                    Ok(AvailableImportsCache::mk(available, last))
                })();
                lean_obj::closure::est_out(r.map(Value::into_obj).map_err(Value::into_obj))
            });
            Ok(ServerTask::from_obj(
                crate::server::server::server_task::io_as_task(act.into_obj()).into_obj(),
            ))
        }
        Some(task) => {
            let f = crate::server::support::closure_fn(2, move |args| {
                let result = Except::<IoError, AvailableImportsCache>::from_obj(
                    args.into_iter().next().unwrap(),
                );
                let r: Result<AvailableImportsCache, IoError> = (|| {
                    let cache = match result.view() {
                        ExceptView::Ok { a0 } => a0.clone(),
                        ExceptView::Error { a0 } => return Err(a0.clone()),
                        _ => unreachable!(),
                    };
                    let mut available = cache.available_imports().clone();
                    let now = lean_types::externs::init::system::io::mono_ms_now();
                    if now.clone().sub(cache.last_request_timestamp_ms()) >= Nat::small(10000) {
                        available = crate::server::server::completion::import_completion::collect_available_imports()?;
                    }
                    import_completions(ctx.get(), s.get(), id.get(), params.get(), &available);
                    Ok(AvailableImportsCache::mk(available, now))
                })();
                lean_obj::closure::est_out(r.map(Value::into_obj).map_err(Value::into_obj))
            });
            Ok(ServerTask::from_obj(
                crate::server::server::server_task::io_map_task_costly(
                    f.into_obj(),
                    ServerTask::from_obj(task.into_obj()),
                )
                .into_obj(),
            ))
        }
    }
}

/// `Lean.Server.FileWorker.handleStatefulPreRequestSpecialCases id method params` (WorkerM):
/// RPC connections and import completions, answered here (`true` when handled).
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.handleStatefulPreRequestSpecialCases",
    io,
    boxed
)]
pub fn handle_stateful_pre_request_special_cases(
    id: RequestID,
    method: &LString,
    params: Json,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<bool, IoError> {
    let s = state_ref(st).get();
    let r: Result<bool, IoError> = (|| match method.as_str() {
        "$/lean/rpc/connect" => {
            let ps = crate::server::server::watchdog::parse_params(
                FromJson::from_obj(
                    crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_RPC_CONNECT_PARAMS
                        .get()
                        .clone()
                        .into_obj(),
                ),
                params.clone(),
            )?;
            let resp = handle_rpc_connect(&Value::from_obj(ps), ctx, st)?;
            let to_json = crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_RPC_CONNECTED
                .get()
                .clone();
            let j = Json::from_obj(
                Closure::from_obj(to_json.into_obj())
                    .apply1(lean_types::Boxed::new(resp).into_obj()),
            );
            send_response(ctx, id.clone(), j);
            Ok(true)
        }
        "textDocument/completion" => {
            let p = crate::server::server::watchdog::parse_params(
                FromJson::from_obj(
                    crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_COMPLETION_PARAMS.get().clone().into_obj(),
                ),
                params.clone(),
            )?;
            let p = lean_types::lean::data::lsp::language_features::CompletionParams::from_obj(p);
            let text = s.doc().to_editable_document_core().meta().text().clone();
            if !crate::server::server::completion::import_completion::is_import_completion_request(
                &text,
                &header_stx(&s),
                p.clone(),
            ) {
                return Ok(false);
            }
            let task = handle_import_completion_request(id.clone(), p, ctx, st)?;
            state_ref(st).set(s.clone().with_import_caching_task_q(LOption::some(task)));
            Ok(true)
        }
        _ => Ok(false),
    })();
    match r {
        Ok(b) => Ok(b),
        Err(e) => {
            let msg = slean_init::system::init::system::io_error::to_string(e);
            send_out(
                ctx,
                output_message_of_msg(Message::response_error(
                    id,
                    ErrorCode::InternalError,
                    msg,
                    LOption::none(),
                )),
            );
            Ok(true)
        }
    }
}

/// `Lean.Server.FileWorker.handleGetInteractiveDiagnosticsRequest doc params` (RequestM): the
/// current diagnostics on the requested lines.
#[lean_obj::lean_export("Lean.Server.FileWorker.handleGetInteractiveDiagnosticsRequest", io, boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn handle_get_interactive_diagnostics_request(
    doc: lean_types::lean::server::file_worker::utils::EditableDocument,
    params: &lean_types::lean::server::file_worker::widget_requests::GetInteractiveDiagnosticsParams,
    _rc: &lean_types::lean::server::requests::RequestContext,
) -> Result<
    lean_obj::LArray<
        lean_types::lean::data::lsp::diagnostics::DiagnosticWith<
            lean_types::lean::widget::tagged_text::TaggedText<
                lean_types::lean::widget::interactive_diagnostic::MsgEmbed,
            >,
        >,
    >,
    lean_types::lean::server::requests::RequestError,
> {
    use slean_rt::containers::persistent_array::PersistentArrayExt;
    let all = crate::server::server::file_worker::utils::editable_document_core_collect_current_diagnostics(
        doc.to_editable_document_core().clone(),
    );
    let out = all.foldl(Vec::new(), |mut v, diag| {
        let r = diag
            .full_range_q()
            .get()
            .cloned()
            .unwrap_or_else(|| diag.range().clone());
        let start_line = r.start().line().clone();
        let end_line = if *r.end().character() == Nat::small(0) {
            r.end().line().clone()
        } else {
            r.end().line().clone().add(&Nat::small(1))
        };
        let keep = match params.line_range_q().get() {
            None => true,
            Some(lr) => {
                (lr.start() <= &start_line && start_line < *lr.end())
                    || (start_line <= *lr.start() && lr.start() < &end_line)
            }
        };
        if keep {
            v.push(diag.clone());
        }
        v
    });
    Ok(lean_obj::LArray::from_vec(out))
}

use lean_types::lean::data::lsp::code_actions::{CodeAction, CodeActionParams};
use lean_types::lean::server::requests::{RequestContext, RequestError};

fn serialized(j: Json, is_complete: bool) -> SerializedLspResponse {
    let s = crate::data::data::json::compress(j.clone());
    SerializedLspResponse::mk(LOption::some(j), s, is_complete)
}

fn parse_rm(inst: Obj, params: Json, rc: &RequestContext) -> Result<Obj, RequestError> {
    crate::server::server::requests::request_m_parse_request_params(
        FromJson::from_obj(inst),
        params,
        rc,
    )
}

fn code_action_json(a: &CodeAction) -> Json {
    let to_json = crate::lean_globals::lean::data::lsp::code_actions::INST_TO_JSON_CODE_ACTION
        .get()
        .clone();
    Json::from_obj(Closure::from_obj(to_json.into_obj()).apply1(a.clone().into_obj()))
}

/// `Lean.Server.FileWorker.handlePreRequestSpecialCases? st id method params` (RequestM):
/// interactive diagnostics RPC calls and the unknown-identifier code action resolution,
/// answered here.
#[lean_obj::lean_export("Lean.Server.FileWorker.handlePreRequestSpecialCases?", io, boxed)]
pub fn handle_pre_request_special_cases_q(
    st: WorkerState,
    id: RequestID,
    method: &LString,
    params: Json,
    rc: &RequestContext,
) -> Result<LOption<Obj>, RequestError> {
    // slean's proof-state snapshot RPC (spec 032, not a Lean method): `crate::server::snapshot_rpc`.
    if crate::server::snapshot_rpc::is_snapshot_method(method.as_str()) {
        return crate::server::snapshot_rpc::handle_request(method.as_str(), params, rc)
            .map(LOption::some);
    }
    match method.as_str() {
        "$/lean/rpc/call" => {
            let p = lean_types::lean::data::lsp::extra::RpcCallParams::from_obj(parse_rm(
                crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_RPC_CALL_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
                params,
                rc,
            )?);
            if *p.method()
                != crate::server::support::name(&["Lean", "Widget", "getInteractiveDiagnostics"])
            {
                return Ok(LOption::none());
            }
            let Some(sesh) = st
                .rpc_sessions()
                .get(session_cmp, &lean_types::Boxed::new(p.session_id()))
                .cloned()
            else {
                return Err(
                    crate::lean_globals::lean::server::requests::RPC_NEEDS_RECONNECT
                        .get()
                        .clone(),
                );
            };
            let gp = parse_rm(
                crate::lean_globals::lean::server::file_worker::widget_requests::INST_FROM_JSON_GET_INTERACTIVE_DIAGNOSTICS_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
                p.params().clone(),
                rc,
            )?;
            let resp = handle_get_interactive_diagnostics_request(
                st.doc().clone(),
                &Value::from_obj(gp),
                rc,
            )?;
            let enc = crate::server::server::rpc::basic::inst_rpc_encodable_array(
                ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(crate::server::derive_rpc_generic::inst_diagnostic_with(
                    crate::server::widget::tagged_text::inst_rpc_encodable(
                        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(crate::lean_globals::lean::widget::interactive_diagnostic::INST_RPC_ENCODABLE_MSG_EMBED.get().clone())),
                    ),
                ))),
            );
            let mut out = None;
            LeanRef::<lean_types::lean::server::file_worker::utils::RpcSession>::new(
                sesh.into_obj(),
            )
            .expect("an IO.Ref")
            .modify(|s| {
                let r =
                    Prod::<Json, lean_types::lean::server::rpc::basic::RpcObjectStore>::from_obj(
                        Closure::from_obj(enc.rpc_encode().clone())
                            .apply2(resp.clone().into_obj(), s.objects().clone().into_obj()),
                    );
                let (j, objects) = r.view();
                out = Some(j.clone());
                s.with_objects(objects.clone())
            });
            let j = out.expect("set by modify");
            Ok(LOption::some(
                crate::server::server::requests::request_task_pure(serialized(j, true).into_obj()),
            ))
        }
        "codeAction/resolve" => {
            let json_params = params.clone();
            let action = CodeAction::from_obj(parse_rm(
                crate::lean_globals::lean::data::lsp::code_actions::INST_FROM_JSON_CODE_ACTION
                    .get()
                    .clone()
                    .into_obj(),
                params,
                rc,
            )?);
            let Some(data) = action.data_q().get().cloned() else {
                return Err(
                    crate::server::server::requests::request_error_invalid_params(LString::new(
                        "Expected a data field on CodeAction.",
                    )),
                );
            };
            let data = lean_types::lean::server::code_actions::basic::CodeActionResolveData::from_obj(parse_rm(
                crate::lean_globals::lean::server::code_actions::basic::INST_FROM_JSON_CODE_ACTION_RESOLVE_DATA.get().clone().into_obj(),
                data,
                rc,
            )?);
            if data.provider_name() == crate::lean_globals::lean::server::code_actions::unknown_identifier::IMPORT_UNKNOWN_IDENTIFIERS_PROVIDER.get() {
                return Ok(LOption::some(crate::server::server::requests::request_task_pure(
                    serialized(json_params, true).into_obj(),
                )));
            }
            if data.provider_name() == crate::lean_globals::lean::server::code_actions::unknown_identifier::IMPORT_ALL_UNKNOWN_IDENTIFIERS_PROVIDER.get() {
                let (doc, id, action) = (
                    Shared::new(st.doc().clone()),
                    Shared::new(id),
                    Shared::new(action),
                );
                let act = crate::server::support::closure_fn(2, move |args| {
                    let rc = RequestContext::from_obj(args.into_iter().next().unwrap());
                    let r: Result<SerializedLspResponse, RequestError> = (|| {
                        let ranges =
                            crate::server::server::code_actions::unknown_identifier::exports::wait_all_unknown_identifier_message_ranges(doc.get().clone());
                        if ranges.is_empty() {
                            return Ok(serialized(code_action_json(action.get()), true));
                        }
                        let resolved =
                            crate::server::server::code_actions::unknown_identifier::exports::handle_resolve_import_all_unknown_identifiers_code_action_q(
                                id.get().clone(),
                                action.get().clone(),
                                &ranges,
                                &rc,
                            )?;
                        let a = resolved
                            .get()
                            .cloned()
                            .unwrap_or_else(|| action.get().clone());
                        Ok(serialized(code_action_json(&a), true))
                    })();
                    lean_obj::closure::est_out(r.map(Value::into_obj).map_err(Value::into_obj))
                });
                return Ok(LOption::some(crate::server::server::requests::request_m_as_task(
                    act.into_obj(),
                    rc,
                )?));
            }
            Ok(LOption::none())
        }
        _ => Ok(LOption::none()),
    }
}

/// `Lean.Server.FileWorker.handlePostRequestSpecialCases id method params task` (RequestM):
/// code actions extended with the unknown-identifier imports.
#[lean_obj::lean_export("Lean.Server.FileWorker.handlePostRequestSpecialCases", io, boxed)]
pub fn handle_post_request_special_cases(
    id: RequestID,
    method: &LString,
    params: Json,
    task: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let doc = rc.doc().clone();
    if method.as_str() != "textDocument/codeAction" {
        return Ok(task);
    }
    let inst =
        crate::lean_globals::lean::data::lsp::code_actions::INST_FROM_JSON_CODE_ACTION_PARAMS
            .get()
            .clone();
    let params = match Except::<LString, Obj>::from_obj(
        Closure::from_obj(inst.into_obj()).apply1(params.into_obj()),
    )
    .view()
    {
        ExceptView::Ok { a0 } => CodeActionParams::from_obj(a0.clone()),
        _ => return Ok(task),
    };
    let (doc, id, params) = (Shared::new(doc), Shared::new(id), Shared::new(params));
    let f = crate::server::support::closure_fn(3, move |args| {
        let mut a = args.into_iter();
        let r = SerializedLspResponse::from_obj(a.next().unwrap());
        let rc = RequestContext::from_obj(a.next().unwrap());
        let out: Result<SerializedLspResponse, RequestError> = (|| {
            let Some(response) = r.response_q().get().cloned() else {
                return Ok(r.clone());
            };
            let (doc, id, params) = (doc.get(), id.get(), params.get());
            let code_actions_of = |j: Json| {
                crate::data::data::json_from_to::array_from_json_q_as::<CodeAction>(
                    crate::lean_globals::lean::data::lsp::code_actions::INST_FROM_JSON_CODE_ACTION
                        .get()
                        .clone(),
                    j,
                )
            };
            let to_json_actions = |v: Vec<CodeAction>| {
                Json::arr(lean_obj::LArray::from_vec(
                    v.iter().map(code_action_json).collect(),
                ))
            };
            let is_source_action = params.context().only_q().get().is_some_and(|only| {
                only.iter()
                    .any(|s| s.as_str() == "source" || s.as_str() == "source.organizeImports")
            });
            if is_source_action {
                let ranges = crate::server::server::code_actions::unknown_identifier::exports::wait_all_unknown_identifier_message_ranges(doc.clone());
                if ranges.is_empty() {
                    return Ok(r.clone());
                }
                let parsed = code_actions_of(response);
                let ExceptView::Ok { a0: code_actions } = parsed.view() else {
                    return Ok(r.clone());
                };
                let mut v: Vec<CodeAction> = code_actions.iter().cloned().collect();
                v.push(crate::server::server::code_actions::unknown_identifier::exports::import_all_unknown_identifiers_code_action(
                    params.clone(),
                    LString::new("source.organizeImports"),
                ));
                let response = to_json_actions(v);
                let s = crate::data::data::json::compress(response.clone());
                return Ok(r
                    .clone()
                    .with_response_q(LOption::some(response))
                    .with_serialized(s));
            }
            let text = doc.to_editable_document_core().meta().text().clone();
            let requested_range = crate::data::data::lsp_utf16::lsp_range_to_utf8_range(
                &text,
                params.range().clone(),
            );
            let pr = crate::server::server::code_actions::unknown_identifier::exports::wait_unknown_identifier_ranges(doc.clone(), requested_range.clone());
            let (ranges, any_unknown) = pr.view();
            if ranges.is_empty() {
                return Ok(r.clone());
            }
            let kind = if any_unknown.get() {
                "quickfix"
            } else {
                "refactor"
            };
            let parsed = code_actions_of(response);
            let ExceptView::Ok { a0: code_actions } = parsed.view() else {
                return Ok(r.clone());
            };
            crate::server::server::requests::request_m_check_cancelled(&rc)?;
            let _ = slean_init::system::init::system::io::sleep(1000);
            crate::server::server::requests::request_m_check_cancelled(&rc)?;
            let extra = crate::server::server::code_actions::unknown_identifier::exports::handle_unknown_identifier_code_action(
                id.clone(),
                params.clone(),
                requested_range,
                LString::new(kind),
                &rc,
            )?;
            let mut v: Vec<CodeAction> = code_actions.iter().cloned().collect();
            v.extend(extra.iter().cloned());
            let response = to_json_actions(v);
            let s = crate::data::data::json::compress(response.clone());
            Ok(r.clone()
                .with_response_q(LOption::some(response))
                .with_serialized(s))
        })();
        lean_obj::closure::est_out(out.map(Value::into_obj).map_err(Value::into_obj))
    });
    crate::server::server::requests::request_m_map_request_task_costly(task, f.into_obj(), rc)
}

/// `Lean.Server.FileWorker.handleRequest id method params` (WorkerM): the request handled (its
/// special cases first) in a task whose response is emitted when done.
#[lean_obj::lean_export("Lean.Server.FileWorker.handleRequest", io, boxed, types(ret = "()"))]
pub fn handle_request(
    id: RequestID,
    method: LString,
    params: Json,
    ctx: &WorkerContext,
    st: &StRef<Obj, WorkerState>,
) -> Result<Obj, IoError> {
    let s = state_ref(st).get();
    partial_handlers_ref(ctx).modify(|hs| match hs.get(cmp_str, &method).cloned() {
        None => hs,
        Some(h) => {
            let n = h.requests_in_flight().clone().add(&Nat::small(1));
            hs.insert(
                cmp_str,
                method.clone(),
                h.with_pending_refresh_info_q(LOption::none())
                    .with_requests_in_flight(n),
            )
        }
    });
    if handle_stateful_pre_request_special_cases(id.clone(), &method, params.clone(), ctx, st)? {
        return Ok(Obj::boxed(0));
    }
    let cancel_tk = crate::server::server::request_cancellation::request_cancellation_token_new();
    let rc = RequestContext::mk(
        s.rpc_sessions().clone(),
        s.doc().clone(),
        ctx.h_log().clone(),
        ctx.init_params().clone(),
        cancel_tk.clone(),
        server_request_emitter(ctx),
    );
    let request_task: Result<Obj, RequestError> = (|| {
        if let Some(response) =
            handle_pre_request_special_cases_q(s.clone(), id.clone(), &method, params.clone(), &rc)?
                .get()
        {
            return Ok(response.clone());
        }
        let task =
            crate::server::server::requests::handle_lsp_request(&method, params.clone(), &rc)?;
        handle_post_request_special_cases(id.clone(), &method, params.clone(), task, &rc)
    })();
    let request_task_q = match request_task {
        Ok(t) => Except::ok(t),
        Err(e) => Except::error(e),
    };
    let task = emit_request_response(
        request_task_q,
        cancel_tk.clone(),
        id.clone(),
        method,
        ctx,
        st,
    )?;
    queue_request(
        id,
        lean_types::lean::server::file_worker::PendingRequest::mk(
            ServerTask::from_obj(task.into_obj()),
            cancel_tk,
        ),
        ctx,
        st,
    )
}

// ---------------------------------------------------------------------------------------------
// Refresh tasks and the worker's entry points.

/// `runRefreshTasks.sleepWithCancellation ms` (BaseIO): naps of 200 ms; `true` when cancelled.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.runRefreshTasks.sleepWithCancellation",
    world,
    boxed
)]
pub fn run_refresh_tasks_sleep_with_cancellation(ms: u32) -> bool {
    if lean_types::externs::init::system::io::check_canceled() {
        return true;
    }
    let nap_ms = 200u32;
    let mut remaining = ms;
    while remaining > 0 {
        let nap = if remaining < nap_ms {
            remaining
        } else {
            nap_ms
        };
        let _ = slean_init::system::init::system::io::sleep(nap);
        remaining -= nap;
        if lean_types::externs::init::system::io::check_canceled() {
            return true;
        }
    }
    false
}

fn nat_to_u32(n: &Nat) -> u32 {
    // `Nat.toUInt32`: modulo 2^32.
    match n.to_small() {
        Some(v) => v as u32,
        None => {
            let m = n.clone().sub(
                &n.clone()
                    .div(&Nat::small(1usize << 32))
                    .mul(&Nat::small(1usize << 32)),
            );
            m.to_small().unwrap_or(0) as u32
        }
    }
}

/// `Lean.Server.FileWorker.runRefreshTasks` (WorkerM): per partial request handler, a task
/// asking the client to refresh while the handler's results are incomplete (at most 10 times
/// in a row).
#[lean_obj::lean_export("Lean.Server.FileWorker.runRefreshTasks", io, boxed)]
pub fn run_refresh_tasks(
    ctx: &WorkerContext,
    _st: &StRef<Obj, WorkerState>,
) -> Result<lean_obj::LArray<ServerTask<Obj>>, IoError> {
    let max_successive_refresh_attempts = Nat::small(10);
    let mut tasks = Vec::new();
    for entry in crate::server::server::requests::partial_lsp_request_handler_methods()?.iter() {
        let (method, rest) = entry.view();
        let (refresh_method, refresh_interval_ms) = rest.view();
        let (ctx, method, refresh_method, interval, max) = (
            Shared::new(ctx.clone()),
            Shared::new(method.clone()),
            Shared::new(refresh_method.clone()),
            Shared::new(refresh_interval_ms.clone()),
            Shared::new(max_successive_refresh_attempts.clone()),
        );
        let act = crate::server::support::closure_fn(1, move |_| {
            let (ctx, method, refresh_method, interval, max) = (
                ctx.get(),
                method.get(),
                refresh_method.get(),
                interval.get(),
                max.get(),
            );
            loop {
                let mut last = None;
                partial_handlers_ref(ctx).modify(|hs| {
                    let h = hs.get(cmp_str, method).cloned();
                    let Some(h) = h else {
                        return hs;
                    };
                    let Some(info) = h.pending_refresh_info_q().get().cloned() else {
                        return hs;
                    };
                    if info.successive_refresh_attempts() >= max {
                        return hs.insert(
                            cmp_str,
                            method.clone(),
                            h.with_pending_refresh_info_q(LOption::none()),
                        );
                    }
                    last = Some(info.last_refresh_timestamp().clone());
                    hs
                });
                let Some(last_refresh_timestamp) = last else {
                    if run_refresh_tasks_sleep_with_cancellation(nat_to_u32(interval)) {
                        return Obj::boxed(0);
                    }
                    continue;
                };
                let now = lean_types::externs::init::system::io::mono_ms_now();
                let passed = now.sub(&last_refresh_timestamp);
                let remaining = interval.clone().sub(&passed);
                if remaining > Nat::small(0)
                    && run_refresh_tasks_sleep_with_cancellation(nat_to_u32(&remaining))
                {
                    return Obj::boxed(0);
                }
                let now = lean_types::externs::init::system::io::mono_ms_now();
                let mut can_refresh = false;
                partial_handlers_ref(ctx).modify(|hs| {
                    let Some(h) = hs.get(cmp_str, method).cloned() else {
                        return hs;
                    };
                    let Some(info) = h.pending_refresh_info_q().get().cloned() else {
                        return hs;
                    };
                    if *h.requests_in_flight() > Nat::small(0) {
                        return hs;
                    }
                    can_refresh = true;
                    let info = lean_types::lean::server::file_worker::RefreshInfo::mk(
                        now.clone(),
                        info.successive_refresh_attempts()
                            .clone()
                            .add(&Nat::small(1)),
                    );
                    hs.insert(
                        cmp_str,
                        method.clone(),
                        h.with_pending_refresh_info_q(LOption::some(info)),
                    )
                });
                if !can_refresh {
                    if run_refresh_tasks_sleep_with_cancellation(nat_to_u32(interval)) {
                        return Obj::boxed(0);
                    }
                    continue;
                }
                let to_json = crate::data::data::json_from_to::inst_to_json_option(
                    ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                        crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_NAT
                            .get()
                            .clone(),
                    )),
                );
                let from_json = crate::data::data::json_from_to::inst_from_json_option(
                    ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                        crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_NAT
                            .get()
                            .clone(),
                    )),
                );
                let _ = send_server_request(
                    Value::from_obj(to_json.into_obj()),
                    Value::from_obj(from_json.into_obj()),
                    &lean_types::init::prelude::Inhabited::from_obj(
                        LOption::<Nat>::none().into_obj(),
                    ),
                    ctx.clone(),
                    refresh_method.clone(),
                    LOption::<Nat>::none().into_obj(),
                );
            }
        });
        tasks.push(crate::server::server::server_task::base_io_as_task(
            act.into_obj(),
        ));
    }
    Ok(lean_obj::LArray::from_vec(tasks))
}

/// `initAndRunWorker.writeErrorDiag o doc err` (IO): the error as the document's only diagnostic.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.initAndRunWorker.writeErrorDiag",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_and_run_worker_write_error_diag(
    o: lean_types::init::system::io::Stream,
    doc: DocumentMeta,
    err: IoError,
) -> Result<Obj, IoError> {
    use lean_types::lean::data::lsp::basic_aux::{Position, Range};
    use lean_types::lean::data::lsp::diagnostics::{DiagnosticSeverity, DiagnosticWith};
    let text = doc.text().clone();
    let end = lean_types::init::prelude::PosRaw::mk(Nat::small(text.source().as_bytes().len()));
    let pos = |l: usize, c: usize| Position::mk(Nat::small(l), Nat::small(c));
    let diag = DiagnosticWith::mk(
        Range::mk(pos(0, 0), pos(1, 0)),
        LOption::some(Range::mk(
            pos(0, 0),
            crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text, &end),
        )),
        LOption::some(lean_types::Boxed::new(DiagnosticSeverity::Error)),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        slean_init::system::init::system::io_error::to_string(err),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
    );
    let n = crate::server::server::utils::mk_publish_diagnostics_notification(
        doc,
        lean_obj::LArray::from_vec(vec![diag]),
        LOption::none(),
    );
    let msg = notification_msg(
        &n,
        crate::lean_globals::lean::data::lsp::diagnostics::INST_TO_JSON_PUBLISH_DIAGNOSTICS_PARAMS
            .get()
            .clone()
            .into_obj(),
    );
    crate::data::data::stream_io::write_lsp_message(o, msg)
}

/// `Lean.Server.FileWorker.initAndRunWorker i o e opts` (IO): the worker for the opened
/// document, its errors also reported as a diagnostic.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.initAndRunWorker",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_and_run_worker(
    i: lean_types::init::system::io::Stream,
    o: lean_types::init::system::io::Stream,
    e: lean_types::init::system::io::Stream,
    opts: lean_types::lean::data::options::Options,
) -> Result<Obj, IoError> {
    // spec 017 FR48: the worker reads the proof-term cache: a theorem whose entry the kernel accepts
    // is not elaborated until a request needs its info trees.
    crate::elab::proof_cache::set_read_only();
    let init_params = crate::data::data::stream_io::read_lsp_request_as_typed::<
        lean_types::lean::data::lsp::init_shutdown::InitializeParams,
    >(
        i.clone(),
        LString::new("initialize"),
        FromJson::from_obj(
            crate::lean_globals::lean::data::lsp::init_shutdown::INST_FROM_JSON_INITIALIZE_PARAMS
                .get()
                .clone()
                .into_obj(),
        ),
    )?;
    let n = crate::data::data::stream_io::read_lsp_notification_as_typed::<
        lean_types::lean::data::lsp::extra::LeanDidOpenTextDocumentParams,
    >(
        i.clone(),
        LString::new("textDocument/didOpen"),
        FromJson::from_obj(
            crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_LEAN_DID_OPEN_TEXT_DOCUMENT_PARAMS
                .get()
                .clone()
                .into_obj(),
        ),
    )?;
    let param = n.param().clone();
    let item = param
        .to_did_open_text_document_params()
        .text_document()
        .clone();
    let doc = DocumentMeta::mk(
        item.uri().clone(),
        crate::server::server::utils::module_from_document_uri(item.uri().clone())?,
        item.version().clone(),
        crate::data::data::position::string_to_file_map(
            slean_init::core_data::init::data::string::extra::string_crlf_to_lf(item.text()),
        ),
        param
            .dependency_build_mode_q()
            .get()
            .map(|m| m.get())
            .unwrap_or(lean_types::lean::data::lsp::extra::DependencyBuildMode::Always),
    );
    let e = crate::server::server::utils::with_prefix(
        e,
        LString::new(&format!("[{}] ", item.uri().as_str())),
    );
    let _ = lean_types::externs::init::system::io::set_stderr(e.clone());
    let pr = match initialize_worker(doc.clone(), o.clone(), e, init_params.param().clone(), opts) {
        Ok(pr) => pr,
        Err(err) => {
            init_and_run_worker_write_error_diag(o, doc, err.clone())?;
            return Err(err);
        }
    };
    // spec 031 FR100: `initializeWorker`'s pair is consumed, as Lean's `let (ctx, st) ← …` consumes
    // it. Kept in this frame, it held the first version's worker state (its document and whole
    // snapshot tree) for the worker's life after the first edit replaced that state in the
    // reference: a settled lsp-proof-edit worker kept a whole document version (~50 MiB of live
    // heap). The other setup values that hold the first text go with it.
    let (ctx, st) = {
        let (ctx, st) = pr.view();
        (ctx.clone(), st.clone())
    };
    drop(pr);
    drop((doc, item, param, n, init_params));
    let st_ref = LeanRef::alloc(st);
    let st = StRef::<Obj, WorkerState>::from_obj(st_ref.as_obj().clone());
    let r: Result<(), IoError> = (|| {
        let refresh_tasks = run_refresh_tasks(&ctx, &st)?;
        main_loop(i, &ctx, &st)?;
        for t in refresh_tasks.iter() {
            crate::server::server::server_task::cancel(t);
        }
        Ok(())
    })();
    if let Err(err) = r {
        let s = state_ref(&st).get();
        init_and_run_worker_write_error_diag(
            o,
            s.doc().to_editable_document_core().meta().clone(),
            err.clone(),
        )?;
        return Err(err);
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Server.FileWorker.workerMain opts` (IO): the worker on stdin/stdout, the process exiting
/// at the end (1 after an error, printed to stderr).
#[lean_obj::lean_export("Lean.Server.FileWorker.workerMain", io, boxed)]
pub fn worker_main(opts: lean_types::lean::data::options::Options) -> Result<u32, IoError> {
    let i = lean_types::externs::init::system::io::get_stdin();
    let o = lean_types::externs::init::system::io::get_stdout();
    let e = lean_types::externs::init::system::io::get_stderr();
    let r: Result<u32, IoError> = match init_and_run_worker(i, o, e.clone(), opts) {
        Ok(_) => lean_types::externs::init::system::io::force_exit::<lean_types::Boxed<u32>>(0)
            .map(|b| b.get()),
        Err(err) => {
            let s = slean_init::system::init::system::io_error::to_string(err);
            slean_init::system::init::system::io::stream_put_str_ln(e, s).and_then(|_| {
                lean_types::externs::init::system::io::force_exit::<lean_types::Boxed<u32>>(1)
                    .map(|b| b.get())
            })
        }
    };
    // `finally`
    let _ = r;
    lean_types::externs::init::system::io::force_exit::<lean_types::Boxed<u32>>(1).map(|b| b.get())
}

// ---------------------------------------------------------------------------------------------
// Initialization.

lean_obj::import! {
    /// `Std.Channel.new`
    pub fn channel_new_<T0: lean_obj::Value>(capacity1: lean_types::Option<lean_obj::Nat>) -> lean_types::lean_std::sync::channel::Channel<T0> = "l_Std_Channel_new"(_, capacity1);
    /// `Std.Channel.forAsync`
    pub fn channel_for_async<T0: lean_obj::Value>(inst1: lean_types::init::prelude::Inhabited<T0>, f2: lean_obj::Obj, ch3: lean_types::lean_std::sync::channel::Channel<T0>, prio4: lean_obj::Nat) -> lean_types::Task<lean_obj::Obj> = "l_Std_Channel_forAsync"(_, inst1, f2, ch3, prio4);
    fn setup_imports_c(doc: Obj, opts: Obj, chan_out: Obj, stx: Obj, ctx: &Obj) -> Obj = "l_Lean_Server_FileWorker_setupImports";
    fn lean_process_c(setup_imports: Obj, old_q: Obj, ctx: &Obj) -> Obj = "l_Lean_Language_Lean_process";
}

/// `setupImports doc opts chanOut`, the header processing `Lean.process` takes: a function of the
/// header syntax, the processing context and the world.
fn setup_imports_closure(doc: Obj, opts: Obj, chan_out: Obj) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_fn_with(vec![doc, opts, chan_out], 3, |c, a| {
        setup_imports_c(
            c[0].clone(),
            c[1].clone(),
            c[2].clone(),
            a[0].clone(),
            &a[1],
        )
    })
}

/// `Lean.process setupImports`: the processing function of a document (its previous snapshot,
/// the processing context and the world).
fn lean_process_closure(setup_imports: Obj) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_fn_with(vec![setup_imports], 3, |c, a| {
        lean_process_c(c[0].clone(), a[0].clone(), &a[1])
    })
}

/// The document version a notification is for, if it tells one.
fn notification_version(msg: &LOption<Message>) -> Option<lean_obj::Int> {
    use lean_types::lean::data::json_rpc::MessageView;
    let msg = msg.get()?;
    let MessageView::Notification { method, params_q } = msg.view() else {
        return None;
    };
    let params = params_q.get()?;
    let j = Json::from_obj(
        Closure::from_obj(
            crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_STRUCTURED
                .get()
                .clone()
                .into_obj(),
        )
        .apply1(params.clone().into_obj()),
    );
    let parse = |inst: Obj| match Except::<LString, Obj>::from_obj(
        Closure::from_obj(inst).apply1(j.clone().into_obj()),
    )
    .view()
    {
        ExceptView::Ok { a0 } => Some(a0.clone()),
        _ => None,
    };
    match method.as_str() {
        "textDocument/publishDiagnostics" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::diagnostics::INST_FROM_JSON_PUBLISH_DIAGNOSTICS_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            lean_types::lean::data::lsp::diagnostics::PublishDiagnosticsParams::from_obj(p)
                .version_q()
                .get()
                .cloned()
        }
        "$/lean/fileProgress" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_LEAN_FILE_PROGRESS_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            let p = lean_types::lean::data::lsp::extra::LeanFileProgressParams::from_obj(p);
            p.text_document()
                .version_q()
                .get()
                .map(lean_obj::Int::of_nat)
        }
        "$/lean/ileanInfoUpdate" | "$/lean/ileanInfoFinal" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::internal::INST_FROM_JSON_LEAN_ILEAN_INFO_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            Some(lean_obj::Int::of_nat(
                LeanIleanInfoParams::from_obj(p).version(),
            ))
        }
        _ => None,
    }
}

/// `initializeWorker.mkLspOutputChannel o maxDocVersion` (IO): the output channel, whose reader
/// writes its messages to `o`, dropping notifications for outdated versions.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.initializeWorker.mkLspOutputChannel",
    io,
    boxed
)]
pub fn initialize_worker_mk_lsp_output_channel(
    o: lean_types::init::system::io::Stream,
    max_doc_version: Obj,
) -> Result<lean_types::lean_std::sync::channel::Channel<OutputMessage>, IoError> {
    let chan_out = channel_new_::<OutputMessage>(LOption::none());
    let (o, max_doc_version) = (Shared::new(o), Shared::new(max_doc_version));
    let f = crate::server::support::closure_fn(2, move |args| {
        let m = OutputMessage::from_obj(args.into_iter().next().unwrap());
        if let Some(version) = notification_version(m.msg_q()) {
            let max = LeanRef::<lean_obj::Int>::new(max_doc_version.get().clone())
                .expect("an IO.Ref")
                .get();
            if version < max {
                return Obj::boxed(0);
            }
        }
        let _ = crate::data::data::stream_io::write_serialized_lsp_message(
            o.get().clone(),
            m.serialized(),
        );
        Obj::boxed(0)
    });
    let _ = channel_for_async(
        crate::lean_globals::lean::server::file_worker::INST_INHABITED_OUTPUT_MESSAGE
            .get()
            .clone(),
        f.into_obj(),
        chan_out.clone(),
        Nat::small(9),
    );
    Ok(chan_out)
}

/// `initializeWorker.getImportClosure? snap`: the modules the header imports, once processed.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.initializeWorker.getImportClosure?"
)]
pub fn initialize_worker_get_import_closure_q(
    snap: lean_types::lean::language::lean::types::HeaderParsedSnapshot,
) -> lean_obj::LArray<lean_types::init::prelude::Name> {
    let Some(parsed) = snap.result_q().get() else {
        return lean_obj::LArray::new();
    };
    let processed = lean_types::lean::language::lean::types::HeaderProcessedSnapshot::from_obj(
        crate::server::server::server_task::wait(ServerTask::from_obj(
            parsed.processed_snap().task().clone().into_obj(),
        )),
    );
    let Some(result) = processed.result_q().get() else {
        return lean_obj::LArray::new();
    };
    crate::env::environment::all_imported_module_names(result.cmd_state().env())
}

/// `Lean.Server.FileWorker.initializeWorker doc o e initParams opts` (IO): the worker's context
/// and state, its document processed and reported, its import closure sent.
#[lean_obj::lean_export("Lean.Server.FileWorker.initializeWorker", io, boxed)]
pub fn initialize_worker(
    doc: DocumentMeta,
    o: lean_types::init::system::io::Stream,
    e: lean_types::init::system::io::Stream,
    init_params: lean_types::lean::data::lsp::init_shutdown::InitializeParams,
    opts: lean_types::lean::data::options::Options,
) -> Result<Prod<WorkerContext, WorkerState>, IoError> {
    use lean_types::lean::server::file_worker::utils::{DiagnosticsState, EditableDocument};
    use slean_rt::containers::persistent_array::PersistentArrayExt;
    // spec 031 FR99: recording starts when the worker opens its file, before the processor
    // elaborates it, so that the version it opens with is kept for the first change.
    fast_report::begin();
    let client_has_widgets = init_params
        .initialization_options_q()
        .get()
        .and_then(|o| o.has_widgets_q().get().map(|b| b.get()))
        .unwrap_or(false);
    let max_doc_version_ref = LeanRef::alloc(lean_obj::Int::from_i64(0));
    let fresh_request_id_ref = LeanRef::alloc(lean_obj::Int::from_i64(0));
    let sticky_diags_ref =
        LeanRef::alloc(lean_types::lean::data::persistent_array::PersistentArray::<
            Obj,
        >::empty());
    let pending_server_requests_ref = LeanRef::alloc(PendingServerRequests::empty());
    let chan_out =
        initialize_worker_mk_lsp_output_channel(o, max_doc_version_ref.as_obj().clone())?;
    let timestamp = lean_types::externs::init::system::io::mono_ms_now();
    let mut handlers: PartialHandlers = TreeMap::empty();
    for entry in crate::server::server::requests::partial_lsp_request_handler_methods()?.iter() {
        let (method, rest) = entry.view();
        let refresh_method = rest.view().0.clone();
        let info = PartialHandlerInfo::mk(
            refresh_method,
            Nat::small(0),
            LOption::some(lean_types::lean::server::file_worker::RefreshInfo::mk(
                timestamp.clone(),
                Nat::small(0),
            )),
        );
        handlers = handlers.insert(cmp_str, method.clone(), info);
    }
    let partial_handlers_ref = LeanRef::alloc(handlers);
    let processor = lean_process_closure(
        setup_imports_closure(
            doc.clone().into_obj(),
            opts.clone().into_obj(),
            chan_out.clone().into_obj(),
        )
        .into_obj(),
    );
    let processor = crate::elab::language::basic::mk_incremental_processor(processor.into_obj());
    let init_snap = lean_types::lean::language::lean::types::HeaderParsedSnapshot::from_obj(
        crate::server::support::run_base_io(
            &processor,
            vec![
                crate::server::server::utils::document_meta_mk_input_context(doc.clone())
                    .into_obj(),
            ],
        ),
    );
    let (snap_s, chan_s) = (
        Shared::new(init_snap.clone()),
        Shared::new(chan_out.clone()),
    );
    let act = crate::server::support::closure_fn(1, move |_| {
        let r: Result<Obj, IoError> = (|| {
            let closure = initialize_worker_get_import_closure_q(snap_s.get().clone());
            let mut uris = Vec::new();
            for m in closure.iter() {
                if let Some(u) =
                    crate::server::server::utils::document_uri_from_module_q(m.clone())?.get()
                {
                    uris.push(u.clone());
                }
            }
            let n = mk_import_closure_notification(lean_obj::LArray::from_vec(uris));
            let msg = notification_msg(
                &n,
                crate::lean_globals::lean::data::lsp::internal::INST_TO_JSON_LEAN_IMPORT_CLOSURE_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            );
            let _ = channel_send(chan_s.get().clone(), output_message_of_msg(msg));
            Ok(Obj::boxed(0))
        })();
        lean_obj::closure::est_out(r.map_err(Value::into_obj))
    });
    let _ = crate::server::server::server_task::io_as_task(act.into_obj());
    let ctx = WorkerContext::mk(
        chan_out,
        max_doc_version_ref.as_obj().clone(),
        fresh_request_id_ref.as_obj().clone(),
        partial_handlers_ref.as_obj().clone(),
        pending_server_requests_ref.as_obj().clone(),
        e,
        init_params,
        processor,
        client_has_widgets,
        opts,
    );
    let diagnostics_mutex: lean_types::lean_std::sync::mutex::Mutex<DiagnosticsState> =
        lean_obj::retype(slean_init::system::lean_std::sync::mutex::mutex_new(
            DiagnosticsState::mk(
                sticky_diags_ref.as_obj().clone(),
                lean_types::lean::data::persistent_array::PersistentArray::empty(),
                false,
                Nat::small(0),
            )
            .into_obj(),
        ));
    let core = EditableDocumentCore::mk(
        doc,
        init_snap.clone(),
        crate::server::server::file_worker::utils::mk_cmd_snaps(init_snap),
        diagnostics_mutex,
    );
    let reporter_cancel_tk = slean_init::system::init::system::cancel_token::new();
    let reporter = report_snapshots(ctx.clone(), core.clone(), reporter_cancel_tk.clone());
    let st = WorkerState::mk(
        EditableDocument::mk(core, reporter),
        reporter_cancel_tk,
        LOption::none(),
        TreeMap::empty(),
        TreeMap::empty(),
    );
    Ok(Prod::new(ctx, st))
}

// The module's constants and instances, built here (spec 002 FR16).

// ---------------------------------------------------------------------------------------------
// `setupImports` (meta-match's share of FileWorker.lean).

pub mod setup {
    //! `setupImports`: the header processing of the file worker's incremental processor.

    use super::{channel_sync, channel_sync_send};
    use lean_obj::closure::est_out;
    use lean_obj::monad::LeanRef;
    use lean_obj::{LArray, LString, Nat, Obj, Value};
    use lean_types::init::prelude::{Except, TSyntax};
    use lean_types::init::system::io_error::Error as IoError;
    use lean_types::lean::data::json::basic::{Json, JsonView, Structured};
    use lean_types::lean::data::json_rpc::{Message, MessageApi, NotificationApi};
    use lean_types::lean::data::lsp::basic_aux::{Position, PositionApi, Range, RangeApi};
    use lean_types::lean::data::lsp::diagnostics::{
        DiagnosticSeverity, DiagnosticWith, DiagnosticWithApi,
    };
    use lean_types::lean::data::options::Options;
    use lean_types::lean::language::basic::{ProcessingContext, Snapshot, SnapshotApi};
    use lean_types::lean::language::lean::SetupImportsResult;
    use lean_types::lean::language::lean::types::{
        HeaderProcessedSnapshot, HeaderProcessedSnapshotApi,
    };
    use lean_types::lean::server::file_worker::OutputMessage;
    use lean_types::lean::server::file_worker::setup_file::{FileSetupResult, FileSetupResultView};
    use lean_types::lean::server::utils::{DocumentMeta, DocumentMetaApi};
    use lean_types::lean::setup::{ModuleHeaderApi, ModuleSetup, ModuleSetupApi};
    use lean_types::lean::util::trace::{TraceState, TraceStateApi};
    use lean_types::lean_std::sync::channel::Channel;
    use lean_types::prelude::*;
    use lean_types::{Boxed, Option as LOption};

    lean_obj::import! {
        /// `Lean.LeanOptions.toOptions`
        pub fn lean_options_to_options(lo0: lean_types::lean::util::lean_options::LeanOptions) -> lean_types::lean::data::options::Options = "l_Lean_LeanOptions_toOptions"(lo0);
    }

    /// The desc of the snapshots `setupImports` builds (`decl_name%.toString`).
    const DESC: &str = "Lean.Server.FileWorker.setupImports";

    /// `Lean.Language.Lean.HeaderProcessedSnapshot` with these diagnostics and no result.
    fn header_error(
        diagnostics: lean_types::lean::language::basic::Diagnostics,
    ) -> HeaderProcessedSnapshot {
        let traces = TraceState::mk(
            0,
            ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        );
        // `isFatal := result?.isNone`
        let snap = Snapshot::mk(
            LString::new(DESC),
            diagnostics,
            LOption::none(),
            traces,
            true,
        );
        let meta_snap_inst =
            crate::elab::language::basic::derived::lean_language_inst_inhabited_snapshot_task(
                crate::lean_globals::lean::language::basic::INST_INHABITED_SNAPSHOT_LEAF
                    .get()
                    .clone(),
            );
        HeaderProcessedSnapshot::mk(
            snap,
            Value::from_obj(meta_snap_inst.into_obj()),
            LOption::none(),
        )
    }

    /// `(n : Notification α) : Message` (`CoeOut`): the parameter as structured JSON, if it is.
    fn notification_message(method: LString, param: Json) -> Message {
        let s: LOption<Structured> = match param.view() {
            JsonView::Arr { elems } => LOption::some(Structured::arr(elems.clone())),
            JsonView::Obj { kv_pairs } => LOption::some(Structured::obj_(kv_pairs.clone())),
            _ => LOption::none(),
        };
        Message::notification(method, s)
    }

    fn send(chan_out: &Channel<OutputMessage>, m: Message) {
        let msg = crate::server::server::file_worker::output_message_of_msg(m);
        let _ = channel_sync_send(channel_sync(chan_out), msg);
    }

    /// `chanOut.sync.send <| .ofMsg <| mkPublishDiagnosticsNotification doc diags`.
    fn send_diagnostics(
        chan_out: &Channel<OutputMessage>,
        doc: &DocumentMeta,
        diags: Vec<DiagnosticWith<LString>>,
    ) {
        let n = crate::server::server::utils::mk_publish_diagnostics_notification(
            doc.clone(),
            LArray::from_vec(diags),
            LOption::none(),
        );
        let j = ::lean_types::lean::data::lsp::diagnostics::lean_lsp_inst_to_json_publish_diagnostics_params_to_json::<crate::data::derive_rt::Rt>(
            n.param().clone(),
        );
        send(chan_out, notification_message(n.method().clone(), j));
    }

    /// `setupImports doc cmdlineOpts chanOut stx`: loads the header's imports once per process
    /// (asking the watchdog for a restart otherwise), reporting the setup's progress and errors.
    #[lean_obj::lean_export("Lean.Server.FileWorker.setupImports", io, boxed)]
    pub fn setup_imports(
        doc: DocumentMeta,
        cmdline_opts: Options,
        chan_out: Channel<OutputMessage>,
        stx: TSyntax,
        ctx: &ProcessingContext,
    ) -> Result<Except<HeaderProcessedSnapshot, SetupImportsResult>, IoError> {
        use lean_types::init::prelude::ExceptApi;
        // `importsLoadedRef.modifyGet ((·, true))`
        let r: LeanRef<Boxed<bool>> = LeanRef::new(
            crate::lean_globals::lean::server::file_worker::IMPORTS_LOADED_REF
                .get()
                .clone(),
        )
        .expect("an IO.Ref");
        let mut already = false;
        r.modify(|old| {
            already = old.get();
            Boxed::new(true)
        });
        if already {
            // Imports are never unloaded: ask the watchdog to restart the worker instead.
            slean_init::system::init::system::io::sleep(200);
            if !lean_types::externs::init::system::io::check_canceled() {
                lean_types::externs::init::system::io::force_exit::<Obj>(2)?;
            }
            return Ok(Except::error(header_error(
                crate::lean_globals::lean::language::basic::EMPTY
                    .get()
                    .clone(),
            )));
        }
        let header = crate::elab::import::header_to_module_header(stx.clone());
        // The setup's stderr lines, as progress diagnostics visible anywhere in the file.
        let (doc2, chan2) = (
            lean_obj::Shared::new(doc.clone()),
            lean_obj::Shared::new(chan_out.clone()),
        );
        let handle_stderr = crate::server::support::closure_fn(2, move |args| {
            let line = LString::from_obj(args.into_iter().next().unwrap());
            let doc = doc2.get();
            let text = doc.text().clone();
            let end = lean_types::init::prelude::PosRaw::mk(Nat::small(
                text_source(&text).as_str().len(),
            ));
            let end_pos = crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text, &end);
            let zero = Position::mk(Nat::small(0), Nat::small(0));
            let d = DiagnosticWith::mk(
                Range::mk(zero.clone(), Position::mk(Nat::small(1), Nat::small(0))),
                LOption::some(Range::mk(zero, end_pos)),
                LOption::some(Boxed::new(DiagnosticSeverity::Information)),
                LOption::none(),
                LOption::none(),
                LOption::none(),
                line,
                LOption::none(),
                LOption::none(),
                LOption::none(),
                LOption::none(),
            );
            send_diagnostics(chan2.get(), doc, vec![d]);
            est_out(Ok(Obj::boxed(0)))
        });
        let file_setup_result: FileSetupResult =
            crate::server::server::file_worker::setup_file::setup_file(
                doc.clone(),
                header.clone(),
                handle_stderr.into_obj(),
            )?;
        let is_setup_error = matches!(
            file_setup_result.view(),
            FileSetupResultView::ImportsOutOfDate | FileSetupResultView::Error { .. }
        );
        let imports = crate::server::server::references::collect_imports(stx);
        let n = crate::server::server::file_worker::mk_ilean_header_setup_info_notification(
            &doc,
            imports,
            is_setup_error,
        );
        let j = ::lean_obj::retype(
            ::lean_types::lean::data::lsp::internal::lean_lsp_inst_to_json_lean_ilean_header_setup_info_params_to_json::<crate::data::derive_rt::Rt>(
                n.param().clone(),
            ),
        );
        send(&chan_out, notification_message(n.method().clone(), j));
        // Clear the progress diagnostics.
        send_diagnostics(&chan_out, &doc, Vec::new());
        let setup: ModuleSetup = match file_setup_result.view() {
            FileSetupResultView::ImportsOutOfDate => {
                let msg = LString::new(
                    "Imports are out of date and must be rebuilt; use the \"Restart File\" command in your editor.",
                );
                let d = crate::elab::language::basic::diagnostics_of_header_error(msg, ctx);
                return Ok(Except::error(header_error(d)));
            }
            FileSetupResultView::Error { msg } => {
                let d = crate::elab::language::basic::diagnostics_of_header_error(msg.clone(), ctx);
                return Ok(Except::error(header_error(d)));
            }
            FileSetupResultView::NoLakefile => ModuleSetup::mk(
                doc.r#mod().clone(),
                LOption::none(),
                header.is_module(),
                LOption::none(),
                Value::from_obj(slean_rt::containers::tree_map::raw::empty()),
                LArray::new(),
                LArray::new(),
                Value::from_obj(slean_rt::containers::tree_map::raw::empty()),
            ),
            FileSetupResultView::Success { setup } => setup.clone(),
            _ => unreachable!(),
        };
        // File options override the command line's.
        let keep_file =
            crate::server::support::closure_fn(3, |args| args.into_iter().nth(2).unwrap());
        let opts = crate::data::data::options::merge_by(
            keep_file.into_obj(),
            cmdline_opts,
            lean_options_to_options(setup.options().clone()),
        );
        // Asynchronous elaboration by default (`Elab.async`).
        let value_bool = crate::lean_globals::lean::data::kv_map::INST_VALUE_BOOL
            .get()
            .clone();
        let opts = crate::data::data::options::option_set_if_not_set(
            value_bool.clone(),
            opts,
            crate::lean_globals::lean::core_m::R_ASYNC.get().clone(),
            Boxed::new(true),
        );
        let opts = crate::data::data::options::option_set(
            value_bool,
            opts,
            crate::lean_globals::lean::core_m::IN_SERVER.get().clone(),
            Boxed::new(true),
        );
        let imports = match setup.imports_q().get() {
            Some(i) => i.clone(),
            None => header.imports().clone(),
        };
        Ok(Except::ok(
            lean_types::lean::language::lean::SetupImportsResultApi::mk(
                doc.r#mod().clone(),
                setup.package_q().clone(),
                // `strictOr setup.isModule header.isModule`
                setup.is_module() || header.is_module(),
                imports,
                opts,
                0,
                setup.import_arts().clone(),
                setup.plugins().clone(),
            ),
        ))
    }

    /// `text.source`.
    fn text_source(text: &lean_types::lean::data::position::FileMap) -> LString {
        use lean_types::lean::data::position::FileMapApi;
        text.source().clone()
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::import! {
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.FileWorker.instTypeNameMemorizedInteractiveDiagnostics", module = "Lean.Server.FileWorker")] pub c_l_lean_server_fileworker_insttypenamememorizedinteractivediagnostics "Lean.Server.FileWorker.instTypeNameMemorizedInteractiveDiagnostics" = {
        let v1665_x_1 = s("MemorizedInteractiveDiagnostics");
        let v1665_x_2 = s("FileWorker");
        let v1665_x_3 = s("Server");
        let v1665_x_4 = s("Lean");
        f_l_lean_name_mkstr4(v1665_x_4.clone(), v1665_x_3.clone(), v1665_x_2.clone(), v1665_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.3439114125._hygCtx._hyg.9", module = "Lean.Server.FileWorker")] pub c_lean_server_fileworker_instimpl_lean_server_fileworker_3439114125_hygctx_hyg_9 "Lean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.3439114125._hygCtx._hyg.9" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Server.FileWorker.MemorizedInteractiveDiagnostics")) } }
}
