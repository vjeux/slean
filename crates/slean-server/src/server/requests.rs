//! Port of `Lean.Server.Requests` (`src/Lean/Server/Requests.lean`): request errors, the
//! `RequestM` monad's combinators and the global tables of LSP request handlers. The derived
//! `Inhabited` instances, the constants (`RequestError.fileChanged` and its siblings, the handler
//! tables, the `MonadLift` instances) and the monad-generic `readDoc` stay compiled.
//!
//! `RequestM α` (`ReaderT RequestContext (EIO RequestError)`) functions take the context last,
//! borrowed, and return `Result<α, RequestError>`; `RequestM` actions handed in are closures
//! applied to the context and the world.

use crate::server::async_list::wait_find_q;
use crate::server::request_cancellation::request_cancellation_token_was_cancelled_by_cancel_request;
use crate::server::server_task;
use crate::server::snapshots::{
    snapshot_end_pos, snapshot_run_command_elab_m, snapshot_run_core_m, snapshot_run_term_elab_m,
};
use crate::support;
use lean_calls::init::prelude as prelude_calls;
use lean_calls::init::system::io as io_calls;
use lean_calls::lean::data::json::printer as printer_calls;

use lean_calls::lean::data::lsp::utf16;
use lean_calls::lean::data::persistent_hash_map as phm;
use lean_calls::lean::exception as exception_calls;
use lean_calls::lean::message as message_calls;
use lean_calls::lean::server::requests as req_calls;
use lean_obj::closure::{Closure, decode_est_out, est_out};
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Shared, Value};
use lean_types::init::prelude::{BEq, Except, ExceptApi, ExceptView, Hashable, PosRaw};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::data::json::from_to_json::basic::FromJson;
use lean_types::lean::data::json_rpc::{ErrorCode, RequestID, ResponseError};
use lean_types::lean::data::lsp::basic_aux::Position as LspPosition;
use lean_types::lean::data::lsp::text_sync::DidChangeTextDocumentParams;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::server::file_worker::utils::EditableDocument;
use lean_types::lean::server::requests::{
    RequestContext, RequestError, RequestHandler, RequestHandlerCompleteness,
    RequestHandlerCompletenessView, SerializedLspResponse, StatefulRequestHandler,
};
use lean_types::lean::server::server_task::ServerTask;
use lean_types::lean::server::snapshots::Snapshot;
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption, Prod};

// ---------------------------------------------------------------------------------------------
// Request errors.

/// `Lean.Server.RequestError.methodNotFound method`.
pub fn request_error_method_not_found(method: &LString) -> RequestError {
    RequestError::mk(
        ErrorCode::MethodNotFound,
        LString::new(&format!(
            "No request handler found for '{}'",
            method.as_str()
        )),
    )
}

/// `Lean.Server.RequestError.invalidParams message`.
pub fn request_error_invalid_params(message: LString) -> RequestError {
    RequestError::mk(ErrorCode::InvalidParams, message)
}

/// `Lean.Server.RequestError.internalError message`.
pub fn request_error_internal_error(message: LString) -> RequestError {
    RequestError::mk(ErrorCode::InternalError, message)
}

/// `Lean.Server.RequestError.ofException e` (IO): an internal error with the exception's message.
pub fn request_error_of_exception(e: Exception) -> Result<RequestError, IoError> {
    let msg = message_calls::message_data_to_string(exception_calls::to_message_data(e));
    Ok(request_error_internal_error(msg))
}

/// `Lean.Server.RequestError.ofIoError e`: an internal error with `toString e`.
pub fn request_error_of_io_error(e: IoError) -> RequestError {
    request_error_internal_error(lean_calls::init::system::io_error::to_string(e))
}

/// `Lean.Server.RequestError.toLspResponseError id e`.
pub fn request_error_to_lsp_response_error(id: RequestID, e: &RequestError) -> ResponseError<Obj> {
    ResponseError::mk(id, e.code(), e.message().clone(), LOption::none())
}

/// `Lean.Server.parseRequestParams paramType params`: `fromJson? params`, an `invalidParams`
/// error naming the parameters on failure.
pub fn parse_request_params(inst: FromJson<Obj>, params: Json) -> Except<RequestError, Obj> {
    let r = Except::<LString, Obj>::from_obj(
        Closure::from_obj(inst.into_obj()).apply1(params.clone().into_obj()),
    );
    match r.view() {
        ExceptView::Ok { a0 } => Except::ok(a0.clone()),
        ExceptView::Error { a0: inner } => {
            let compressed = printer_calls::compress(params);
            Except::error(RequestError::mk(
                ErrorCode::InvalidParams,
                LString::new(&format!(
                    "Cannot parse request params: {}\n{}",
                    compressed.as_str(),
                    inner.as_str()
                )),
            ))
        }
        _ => unreachable!(),
    }
}

// ---------------------------------------------------------------------------------------------
// `RequestM`.

/// Runs the `RequestM` action `act` (after its own arguments `args`) in `rc`.
pub(crate) fn run_request(
    act: &Obj,
    mut args: Vec<Obj>,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    args.push(rc.clone().into_obj());
    support::run_io(act, args).map_err(RequestError::from_obj)
}

/// `Lean.Server.RequestM.run act rc` (EIO RequestError): `act rc`.
pub fn request_m_run(act: Obj, rc: RequestContext) -> Result<Obj, RequestError> {
    run_request(&act, vec![], &rc)
}

/// `Lean.Server.RequestTask.pure a`: a finished task of `.ok a`.
pub fn request_task_pure(a: Obj) -> Obj {
    server_task::pure(Except::<RequestError, Obj>::ok(a).into_obj()).into_obj()
}

/// `Lean.Server.RequestM.runInIO x ctx` (IO): errors become `IO.userError`s of their message.
pub fn request_m_run_in_io(x: Obj, ctx: RequestContext) -> Result<Obj, IoError> {
    run_request(&x, vec![], &ctx).map_err(|e| IoError::user_error(e.message().clone()))
}

/// `t rc`: the `EIO RequestError` action of a `RequestM` action in `rc`.
fn eio_of(t: Obj, rc: &RequestContext) -> Obj {
    Closure::from_obj(t).apply1(rc.clone().into_obj())
}

/// `(f · rc)`: the `α → EIO RequestError β` of a continuation `α → RequestM β`.
fn cont_of(f: Obj, rc: &RequestContext) -> Obj {
    let (f, rc) = (Shared::new(f), Shared::new(rc.clone()));
    Closure::from_fn(2, move |args| {
        let (a, w) = support::arg2(args);
        Closure::from_obj(f.get().clone()).apply(vec![a, rc.get().clone().into_obj(), w])
    })
    .into_obj()
}

/// `Lean.Server.RequestM.asTask t`: `t` run in a dedicated task.
pub fn request_m_as_task(t: Obj, rc: &RequestContext) -> Result<Obj, RequestError> {
    Ok(server_task::eio_as_task(eio_of(t, rc)).into_obj())
}

/// `Lean.Server.RequestM.pureTask t`: `t` run now, its result as a finished task.
pub fn request_m_pure_task(t: Obj, rc: &RequestContext) -> Result<Obj, RequestError> {
    let r = run_request(&t, vec![], rc)?;
    Ok(request_task_pure(r))
}

/// `Lean.Server.RequestM.mapTaskCheap t f`.
pub fn request_m_map_task_cheap(
    t: ServerTask<Obj>,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    Ok(server_task::eio_map_task_cheap(cont_of(f, rc), t).into_obj())
}

/// `Lean.Server.RequestM.mapTaskCostly t f`.
pub fn request_m_map_task_costly(
    t: ServerTask<Obj>,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    Ok(server_task::eio_map_task_costly(cont_of(f, rc), t).into_obj())
}

/// `Lean.Server.RequestM.bindTaskCheap t f`.
pub fn request_m_bind_task_cheap(
    t: ServerTask<Obj>,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    Ok(server_task::eio_bind_task_cheap(t, cont_of(f, rc)).into_obj())
}

/// `Lean.Server.RequestM.bindTaskCostly t f`.
pub fn request_m_bind_task_costly(
    t: ServerTask<Obj>,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    Ok(server_task::eio_bind_task_costly(t, cont_of(f, rc)).into_obj())
}

/// `fun | .error e => throw e | .ok r => f r`: a continuation on a `RequestTask`'s result.
fn on_ok(f: Obj) -> Obj {
    let f = Shared::new(f);
    Closure::from_fn(3, move |args| {
        let mut a = args.into_iter();
        let (x, rc, w) = (a.next().unwrap(), a.next().unwrap(), a.next().unwrap());
        match Except::<Obj, Obj>::cast_ref(&x).view() {
            ExceptView::Error { a0 } => est_out(Err(a0.clone())),
            ExceptView::Ok { a0 } => {
                Closure::from_obj(f.get().clone()).apply(vec![a0.clone(), rc, w])
            }
            _ => unreachable!(),
        }
    })
    .into_obj()
}

/// `Lean.Server.RequestM.mapRequestTaskCheap t f`.
pub fn request_m_map_request_task_cheap(
    t: Obj,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    request_m_map_task_cheap(ServerTask::from_obj(t), on_ok(f), rc)
}

/// `Lean.Server.RequestM.mapRequestTaskCostly t f`.
pub fn request_m_map_request_task_costly(
    t: Obj,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    request_m_map_task_costly(ServerTask::from_obj(t), on_ok(f), rc)
}

/// `Lean.Server.RequestM.bindRequestTaskCheap t f`.
pub fn request_m_bind_request_task_cheap(
    t: Obj,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    request_m_bind_task_cheap(ServerTask::from_obj(t), on_ok(f), rc)
}

/// `Lean.Server.RequestM.bindRequestTaskCostly t f`.
pub fn request_m_bind_request_task_costly(
    t: Obj,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    request_m_bind_task_costly(ServerTask::from_obj(t), on_ok(f), rc)
}

/// `Lean.Server.RequestM.parseRequestParams paramType params`.
pub fn request_m_parse_request_params(
    inst: FromJson<Obj>,
    params: Json,
    _rc: &RequestContext,
) -> Result<Obj, RequestError> {
    match parse_request_params(inst, params).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!(),
    }
}

/// `Lean.Server.RequestM.checkCancelled`: `requestCancelled` once cancelled by a
/// `$/cancelRequest`.
pub fn request_m_check_cancelled(rc: &RequestContext) -> Result<Obj, RequestError> {
    if request_cancellation_token_was_cancelled_by_cancel_request(rc.cancel_tk()) {
        return Err(req_calls::REQUEST_CANCELLED.get().clone());
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Server.RequestM.waitFindSnapAux notFoundX x r`: `x snap` for a found snapshot,
/// `notFoundX` without one, the task's error as an internal error.
pub fn request_m_wait_find_snap_aux(
    not_found_x: Obj,
    x: Obj,
    r: Except<IoError, LOption<Snapshot>>,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    match r.view() {
        // The elaboration task we wait for may be aborted when the file changes.
        ExceptView::Error { a0: e } => Err(request_error_of_io_error(e.clone())),
        ExceptView::Ok { a0 } => match a0.get() {
            None => run_request(&not_found_x, vec![], rc),
            Some(snap) => run_request(&x, vec![snap.clone().into_obj()], rc),
        },
        _ => unreachable!(),
    }
}

/// `waitFindSnapAux notFoundX x` as a continuation `Except IO.Error (Option Snapshot) → RequestM β`.
fn wait_find_snap_aux_cont(not_found_x: Obj, x: Obj) -> Obj {
    let (nf, x) = (Shared::new(not_found_x), Shared::new(x));
    Closure::from_fn(3, move |args| {
        let mut a = args.into_iter();
        let (r, rc, _w) = (a.next().unwrap(), a.next().unwrap(), a.next().unwrap());
        let rc = RequestContext::from_obj(rc);
        est_out(
            request_m_wait_find_snap_aux(
                nf.get().clone(),
                x.get().clone(),
                Except::from_obj(r),
                &rc,
            )
            .map_err(Value::into_obj),
        )
    })
    .into_obj()
}

/// `Lean.Server.RequestM.withWaitFindSnap doc p notFoundX x`: a task waiting for the first
/// snapshot satisfying `p`, then running `x` on it (or `notFoundX`).
pub fn request_m_with_wait_find_snap(
    doc: EditableDocument,
    p: Obj,
    not_found_x: Obj,
    x: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let find_task = wait_find_q(
        p,
        doc.to_editable_document_core()
            .cmd_snaps()
            .clone()
            .cast_list(),
    );
    request_m_map_task_costly(find_task, wait_find_snap_aux_cont(not_found_x, x), rc)
}

/// `Lean.Server.RequestM.bindWaitFindSnap doc p notFoundX x`.
pub fn request_m_bind_wait_find_snap(
    doc: EditableDocument,
    p: Obj,
    not_found_x: Obj,
    x: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let find_task = wait_find_q(
        p,
        doc.to_editable_document_core()
            .cmd_snaps()
            .clone()
            .cast_list(),
    );
    request_m_bind_task_costly(find_task, wait_find_snap_aux_cont(not_found_x, x), rc)
}

/// The command snapshot list of a document, at erased types.
trait CastList {
    fn cast_list(self) -> lean_types::lean::server::async_list::AsyncList<Obj, Obj>;
}
impl<A: Value, B: Value> CastList for lean_types::lean::server::async_list::AsyncList<A, B> {
    fn cast_list(self) -> lean_types::lean::server::async_list::AsyncList<Obj, Obj> {
        lean_types::lean::server::async_list::AsyncList::from_obj(self.into_obj())
    }
}

/// `Lean.Server.RequestM.withWaitFindSnapAtPos lspPos f`: `f` on the snapshot containing
/// `lspPos`, an `invalidParams` error when there is none.
pub fn request_m_with_wait_find_snap_at_pos(
    lsp_pos: LspPosition,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let doc = rc.doc().clone();
    let text = doc.to_editable_document_core().meta().text().clone();
    let pos = utf16::lsp_pos_to_utf8_pos(&text, lsp_pos.clone());
    let pos = Shared::new(pos);
    let p = Closure::from_fn(1, move |a| {
        let s = Snapshot::from_obj(support::arg1(a));
        support::of_bool(snapshot_end_pos(&s).byte_idx() >= pos.get().byte_idx())
    });
    // `throw ⟨.invalidParams, s!"no snapshot found at {lspPos}"⟩` (`ToString Lsp.Position`).
    let err = RequestError::mk(
        ErrorCode::InvalidParams,
        LString::new(&format!(
            "no snapshot found at ({}, {})",
            lsp_pos.line(),
            lsp_pos.character()
        )),
    );
    let err = Shared::new(err);
    let not_found = Closure::from_fn(2, move |_| est_out(Err(err.get().clone().into_obj())));
    request_m_with_wait_find_snap(doc, p.into_obj(), not_found.into_obj(), f, rc)
}

/// `match ← x with | .ok v => return v | .error e => throw e` after lifting an
/// `EIO Exception (Except RequestError α)` into `RequestM` (`RequestError.ofException`).
fn lift_exception_result(r: Result<Obj, Exception>) -> Result<Obj, RequestError> {
    let r = match r {
        Ok(v) => v,
        Err(e) => {
            return Err(request_error_of_exception(e)
                .unwrap_or_else(|_| unreachable!("ofException does not throw")));
        }
    };
    match Except::<RequestError, Obj>::cast_ref(&r).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!(),
    }
}

/// `Lean.Server.RequestM.runCommandElabM snap c`: `c` (a `RequestT CommandElabM`) on the
/// snapshot's command state.
pub fn request_m_run_command_elab_m(
    snap: Snapshot,
    c: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let meta = rc.doc().to_editable_document_core().meta().clone();
    lift_exception_result(snapshot_run_command_elab_m(snap, &meta, eio_of(c, rc)))
}

/// `Lean.Server.RequestM.runCoreM snap c`.
pub fn request_m_run_core_m(
    snap: Snapshot,
    c: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let meta = rc.doc().to_editable_document_core().meta().clone();
    lift_exception_result(snapshot_run_core_m(snap, &meta, eio_of(c, rc)))
}

/// `Lean.Server.RequestM.runTermElabM snap c`.
pub fn request_m_run_term_elab_m(
    snap: Snapshot,
    c: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let meta = rc.doc().to_editable_document_core().meta().clone();
    lift_exception_result(snapshot_run_term_elab_m(snap, &meta, eio_of(c, rc)))
}

// ---------------------------------------------------------------------------------------------
// The handler tables.

/// `Lean.Server.SerializedLspResponse.toSerializedMessage id r`: the JSON-RPC response object,
/// its result the serialized response.
pub fn serialized_lsp_response_to_serialized_message(
    id: RequestID,
    r: &SerializedLspResponse,
) -> LString {
    // `toJson id`: `str s ↦ s`, `num n ↦ .num n`, `null ↦ .null`.
    let id_json = match id.view() {
        lean_types::lean::data::json_rpc::RequestIDView::Str { s } => Json::str(s.clone()),
        lean_types::lean::data::json_rpc::RequestIDView::Num { n } => Json::num(n.clone()),
        _ => Json::null(),
    };
    let id_json = printer_calls::compress(id_json);
    LString::new(&format!(
        "{{\"id\":{},\"jsonrpc\":\"2.0\",\"result\":{}}}",
        id_json.as_str(),
        r.serialized().as_str()
    ))
}

/// `BEq String` (`instBEqOfDecidableEq` at `String`) and `instHashableString`.
fn string_instances() -> (BEq<LString>, Hashable<LString>) {
    static BEQ: LeanLazy<Obj> = LeanLazy::new(|| {
        Closure::from_fn(2, |a| {
            support::of_bool(
                LString::cast_ref(&a[0]).as_bytes() == LString::cast_ref(&a[1]).as_bytes(),
            )
        })
        .into_obj()
    });
    (
        BEq::from_obj(BEQ.get().clone()),
        prelude_calls::INST_HASHABLE_STRING.get().clone(),
    )
}

pub(crate) fn string_map_find<V: Value>(
    m: &PersistentHashMap<LString, V>,
    k: &LString,
) -> Option<V> {
    let (beq, hash) = string_instances();
    phm::find_q(beq, hash, m, k.clone()).get().cloned()
}

pub(crate) fn string_map_insert<V: Value>(
    m: PersistentHashMap<LString, V>,
    k: LString,
    v: V,
) -> PersistentHashMap<LString, V> {
    let (beq, hash) = string_instances();
    phm::insert(beq, hash, m, k, v)
}

fn request_handlers_ref() -> LeanRef<PersistentHashMap<LString, RequestHandler>> {
    LeanRef::new(req_calls::REQUEST_HANDLERS.get().clone()).expect("requestHandlers is an IO.Ref")
}

fn stateful_request_handlers_ref() -> LeanRef<PersistentHashMap<LString, StatefulRequestHandler>> {
    LeanRef::new(req_calls::STATEFUL_REQUEST_HANDLERS.get().clone())
        .expect("statefulRequestHandlers is an IO.Ref")
}

/// `Lean.Server.lookupLspRequestHandler method` (IO).
pub fn lookup_lsp_request_handler(method: &LString) -> Result<LOption<RequestHandler>, IoError> {
    Ok(LOption::from_option(string_map_find(
        &request_handlers_ref().get(),
        method,
    )))
}

/// `Lean.Server.isStatefulLspRequestMethod method` (BaseIO).
pub fn is_stateful_lsp_request_method(method: &LString) -> bool {
    string_map_find(&stateful_request_handlers_ref().get(), method).is_some()
}

/// `Lean.Server.lookupStatefulLspRequestHandler method` (BaseIO).
pub fn lookup_stateful_lsp_request_handler(method: &LString) -> LOption<StatefulRequestHandler> {
    LOption::from_option(string_map_find(
        &stateful_request_handlers_ref().get(),
        method,
    ))
}

/// `Lean.Server.partialLspRequestHandlerMethods` (IO): `(method, refreshMethod,
/// refreshIntervalMs)` of each partial stateful handler, in the table's order.
pub fn partial_lsp_request_handler_methods()
-> Result<LArray<Prod<LString, Prod<LString, Nat>>>, IoError> {
    let m = stateful_request_handlers_ref().get();
    // `(← statefulRequestHandlers.get).toArray`: `PersistentHashMap.toArray` (a fold in the
    // map's order).
    let (beq, hash) = string_instances();
    let entries = phm::to_array(&beq, &hash, m);
    let mut out = Vec::new();
    for e in entries.iter() {
        let (method, h) = e.view();
        if let RequestHandlerCompletenessView::Partial {
            refresh_method,
            refresh_interval_ms,
        } = h.completeness().view()
        {
            out.push(Prod::new(
                method.clone(),
                Prod::new(refresh_method.clone(), refresh_interval_ms.clone()),
            ));
        }
    }
    Ok(LArray::from_vec(out))
}

/// `Lean.Server.handleOnDidChange p`: every stateful handler's `onDidChange`, in the table's
/// order.
pub fn handle_on_did_change(
    p: DidChangeTextDocumentParams,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let m = stateful_request_handlers_ref().get();
    let (beq, hash) = string_instances();
    let entries = phm::to_array(&beq, &hash, m);
    for e in entries.iter() {
        let (_, h) = e.view();
        run_request(h.on_did_change(), vec![p.clone().into_obj()], rc)?;
    }
    Ok(Obj::boxed(0))
}

fn unknown_in_worker(method: &LString) -> RequestError {
    request_error_internal_error(LString::new(&format!(
        "request '{}' routed through watchdog but unknown in worker; are both using the same plugins?",
        method.as_str()
    )))
}

/// `Lean.Server.handleLspRequest method params`: the request's task, by its (stateful or plain)
/// handler.
pub fn handle_lsp_request(
    method: &LString,
    params: Json,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    if is_stateful_lsp_request_method(method) {
        match lookup_stateful_lsp_request_handler(method).get() {
            None => Err(unknown_in_worker(method)),
            Some(rh) => run_request(rh.handle(), vec![params.into_obj()], rc),
        }
    } else {
        let h = lookup_lsp_request_handler(method).map_err(request_error_of_io_error)?;
        match h.get() {
            None => Err(unknown_in_worker(method)),
            Some(rh) => run_request(rh.handle(), vec![params.into_obj()], rc),
        }
    }
}

/// `Lean.Server.routeLspRequest method params` (IO): the document a request is about.
pub fn route_lsp_request(
    method: &LString,
    params: Json,
) -> Result<Except<RequestError, LString>, IoError> {
    let file_source = if is_stateful_lsp_request_method(method) {
        match lookup_stateful_lsp_request_handler(method).get() {
            None => return Ok(Except::error(request_error_method_not_found(method))),
            Some(rh) => rh.file_source().clone(),
        }
    } else {
        match lookup_lsp_request_handler(method)?.get() {
            None => return Ok(Except::error(request_error_method_not_found(method))),
            Some(rh) => rh.file_source().clone(),
        }
    };
    Ok(Except::from_obj(
        Closure::from_obj(file_source).apply1(params.into_obj()),
    ))
}

#[allow(dead_code)]
fn _unused(
    _: List<Obj>,
    _: Boxed<u8>,
    _: PosRaw,
    _: RequestHandlerCompleteness,
) -> Result<Obj, Obj> {
    let _ = io_calls::initializing;
    decode_est_out(Obj::boxed(0))
}
