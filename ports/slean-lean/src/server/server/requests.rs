//! Port of `Lean.Server.Requests` (`src/Lean/Server/Requests.lean`): request errors, the
//! `RequestM` monad's combinators and the global tables of LSP request handlers. Its constants
//! and instances (`RequestError.fileChanged` and its siblings, the `MonadLift` instances) are
//! built here (spec 002 FR16); the handler tables are startup code, the derived `Inhabited`s
//! lean-derive's.
//!
//! `RequestM α` (`ReaderT RequestContext (EIO RequestError)`) functions take the context last,
//! borrowed, and return `Result<α, RequestError>`; `RequestM` actions handed in are closures
//! applied to the context and the world.

use crate::server::server::async_list::wait_find_q;
use crate::server::server::request_cancellation::request_cancellation_token_was_cancelled_by_cancel_request;
use crate::server::server::server_task;
use crate::server::server::snapshots::{
    snapshot_end_pos, snapshot_run_command_elab_m, snapshot_run_core_m, snapshot_run_term_elab_m,
};
use crate::server::support;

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
#[lean_obj::lean_export("Lean.Server.RequestError.methodNotFound", boxed)]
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
#[lean_obj::lean_export("Lean.Server.RequestError.invalidParams")]
pub fn request_error_invalid_params(message: LString) -> RequestError {
    RequestError::mk(ErrorCode::InvalidParams, message)
}

/// `Lean.Server.RequestError.internalError message`.
#[lean_obj::lean_export("Lean.Server.RequestError.internalError")]
pub fn request_error_internal_error(message: LString) -> RequestError {
    RequestError::mk(ErrorCode::InternalError, message)
}

/// `Lean.Server.RequestError.ofException e` (IO): an internal error with the exception's message.
#[lean_obj::lean_export("Lean.Server.RequestError.ofException", io, boxed)]
pub fn request_error_of_exception(e: &Exception) -> Result<RequestError, IoError> {
    let e = e.clone();
    let msg = crate::data::vocab::message_format::message_to_string(
        crate::env::exception::to_message_data(e),
    );
    Ok(request_error_internal_error(msg))
}

/// `Lean.Server.RequestError.ofIoError e`: an internal error with `toString e`.
#[lean_obj::lean_export("Lean.Server.RequestError.ofIoError")]
pub fn request_error_of_io_error(e: IoError) -> RequestError {
    request_error_internal_error(slean_init::system::init::system::io_error::to_string(e))
}

/// `Lean.Server.RequestError.toLspResponseError id e`.
#[lean_obj::lean_export("Lean.Server.RequestError.toLspResponseError", boxed)]
pub fn request_error_to_lsp_response_error(id: RequestID, e: &RequestError) -> ResponseError<Obj> {
    ResponseError::mk(id, e.code(), e.message().clone(), LOption::none())
}

/// `Lean.Server.parseRequestParams paramType params`: `fromJson? params`, an `invalidParams`
/// error naming the parameters on failure.
#[lean_obj::lean_export("Lean.Server.parseRequestParams", erased = [0], red_arg(x1, x2))]
pub fn parse_request_params(inst: FromJson<Obj>, params: Json) -> Except<RequestError, Obj> {
    let r = Except::<LString, Obj>::from_obj(
        Closure::from_obj(inst.into_obj()).apply1(params.clone().into_obj()),
    );
    match r.view() {
        ExceptView::Ok { a0 } => Except::ok(a0.clone()),
        ExceptView::Error { a0: inner } => {
            let compressed = crate::data::data::json::compress(params);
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
#[lean_obj::lean_export("Lean.Server.RequestM.run", erased = [0], io, boxed)]
pub fn request_m_run(act: Obj, rc: RequestContext) -> Result<Obj, RequestError> {
    run_request(&act, vec![], &rc)
}

/// `Lean.Server.RequestTask.pure a`: a finished task of `.ok a`.
#[lean_obj::lean_export("Lean.Server.RequestTask.pure", erased = [0])]
pub fn request_task_pure(a: Obj) -> Obj {
    server_task::pure(Except::<RequestError, Obj>::ok(a).into_obj()).into_obj()
}

/// `Lean.Server.RequestM.runInIO x ctx` (IO): errors become `IO.userError`s of their message.
#[lean_obj::lean_export("Lean.Server.RequestM.runInIO", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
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
    crate::server::support::closure_fn(2, move |args| {
        let (a, w) = support::arg2(args);
        Closure::from_obj(f.get().clone()).apply(vec![a, rc.get().clone().into_obj(), w])
    })
    .into_obj()
}

/// `Lean.Server.RequestM.asTask t`: `t` run in a dedicated task.
#[lean_obj::lean_export("Lean.Server.RequestM.asTask", erased = [0], io, boxed, red_arg(x1, x2 borrowed, void), red_arg_boxed)]
pub fn request_m_as_task(t: Obj, rc: &RequestContext) -> Result<Obj, RequestError> {
    Ok(server_task::eio_as_task(eio_of(t, rc)).into_obj())
}

/// `Lean.Server.RequestM.pureTask t`: `t` run now, its result as a finished task.
#[lean_obj::lean_export("Lean.Server.RequestM.pureTask", erased = [0], io, boxed, red_arg(x1, x2 borrowed, void), red_arg_boxed)]
pub fn request_m_pure_task(t: Obj, rc: &RequestContext) -> Result<Obj, RequestError> {
    let r = run_request(&t, vec![], rc)?;
    Ok(request_task_pure(r))
}

/// `Lean.Server.RequestM.mapTaskCheap t f`.
#[lean_obj::lean_export("Lean.Server.RequestM.mapTaskCheap", erased = [0, 1], io, boxed, red_arg(x2, x3, x4 borrowed, void), red_arg_boxed)]
pub fn request_m_map_task_cheap(
    t: ServerTask<Obj>,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    Ok(server_task::eio_map_task_cheap(cont_of(f, rc), t).into_obj())
}

/// `Lean.Server.RequestM.mapTaskCostly t f`.
#[lean_obj::lean_export("Lean.Server.RequestM.mapTaskCostly", erased = [0, 1], io, boxed, red_arg(x2, x3, x4 borrowed, void), red_arg_boxed)]
pub fn request_m_map_task_costly(
    t: ServerTask<Obj>,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    Ok(server_task::eio_map_task_costly(cont_of(f, rc), t).into_obj())
}

/// `Lean.Server.RequestM.bindTaskCheap t f`.
#[lean_obj::lean_export("Lean.Server.RequestM.bindTaskCheap", erased = [0, 1], io, boxed, red_arg(x2, x3, x4 borrowed, void), red_arg_boxed)]
pub fn request_m_bind_task_cheap(
    t: ServerTask<Obj>,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    Ok(server_task::eio_bind_task_cheap(t, cont_of(f, rc)).into_obj())
}

/// `Lean.Server.RequestM.bindTaskCostly t f`.
#[lean_obj::lean_export("Lean.Server.RequestM.bindTaskCostly", erased = [0, 1], io, boxed, red_arg(x2, x3, x4 borrowed, void), red_arg_boxed)]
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
    crate::server::support::closure_fn(3, move |args| {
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
#[lean_obj::lean_export("Lean.Server.RequestM.mapRequestTaskCheap", erased = [0, 1], io, boxed, red_arg(x2, x3, x4 borrowed, void), red_arg_boxed)]
pub fn request_m_map_request_task_cheap(
    t: Obj,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    request_m_map_task_cheap(ServerTask::from_obj(t), on_ok(f), rc)
}

/// `Lean.Server.RequestM.mapRequestTaskCostly t f`.
#[lean_obj::lean_export("Lean.Server.RequestM.mapRequestTaskCostly", erased = [0, 1], io, boxed, red_arg(x2, x3, x4 borrowed, void), red_arg_boxed)]
pub fn request_m_map_request_task_costly(
    t: Obj,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    request_m_map_task_costly(ServerTask::from_obj(t), on_ok(f), rc)
}

/// `Lean.Server.RequestM.bindRequestTaskCheap t f`.
#[lean_obj::lean_export("Lean.Server.RequestM.bindRequestTaskCheap", erased = [0, 1], io, boxed, red_arg(x2, x3, x4 borrowed, void), red_arg_boxed)]
pub fn request_m_bind_request_task_cheap(
    t: Obj,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    request_m_bind_task_cheap(ServerTask::from_obj(t), on_ok(f), rc)
}

/// `Lean.Server.RequestM.bindRequestTaskCostly t f`.
#[lean_obj::lean_export("Lean.Server.RequestM.bindRequestTaskCostly", erased = [0, 1], io, boxed, red_arg(x2, x3, x4 borrowed, void), red_arg_boxed)]
pub fn request_m_bind_request_task_costly(
    t: Obj,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    request_m_bind_task_costly(ServerTask::from_obj(t), on_ok(f), rc)
}

/// `Lean.Server.RequestM.parseRequestParams paramType params`.
#[lean_obj::lean_export("Lean.Server.RequestM.parseRequestParams", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Server.RequestM.checkCancelled", io, boxed, types(ret = "()"))]
pub fn request_m_check_cancelled(rc: &RequestContext) -> Result<Obj, RequestError> {
    if request_cancellation_token_was_cancelled_by_cancel_request(rc.cancel_tk()) {
        return Err(
            crate::lean_globals::lean::server::requests::REQUEST_CANCELLED
                .get()
                .clone(),
        );
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Server.RequestM.waitFindSnapAux notFoundX x r`: `x snap` for a found snapshot,
/// `notFoundX` without one, the task's error as an internal error.
#[lean_obj::lean_export("Lean.Server.RequestM.waitFindSnapAux", erased = [0], io, boxed, red_arg(x1, x2, x3, x4 borrowed, void), red_arg_boxed)]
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
    crate::server::support::closure_fn(3, move |args| {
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
#[lean_obj::lean_export("Lean.Server.RequestM.withWaitFindSnap", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, x5 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Server.RequestM.bindWaitFindSnap", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, x5 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Server.RequestM.withWaitFindSnapAtPos", erased = [0], io, boxed, red_arg(x1, x2, x3 borrowed, void), red_arg_boxed)]
pub fn request_m_with_wait_find_snap_at_pos(
    lsp_pos: LspPosition,
    f: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let doc = rc.doc().clone();
    let text = doc.to_editable_document_core().meta().text().clone();
    let pos = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(&text, lsp_pos.clone());
    let pos = Shared::new(pos);
    let p = crate::server::support::closure_fn(1, move |a| {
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
    let not_found =
        crate::server::support::closure_fn(2, move |_| est_out(Err(err.get().clone().into_obj())));
    request_m_with_wait_find_snap(doc, p.into_obj(), not_found.into_obj(), f, rc)
}

/// `match ← x with | .ok v => return v | .error e => throw e` after lifting an
/// `EIO Exception (Except RequestError α)` into `RequestM` (`RequestError.ofException`).
fn lift_exception_result(r: Result<Obj, Exception>) -> Result<Obj, RequestError> {
    let r = match r {
        Ok(v) => v,
        Err(e) => {
            return Err(request_error_of_exception(&e)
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
#[lean_obj::lean_export("Lean.Server.RequestM.runCommandElabM", erased = [0], io, boxed, red_arg(x1, x2, x3 borrowed, void), red_arg_boxed)]
pub fn request_m_run_command_elab_m(
    snap: Snapshot,
    c: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let meta = rc.doc().to_editable_document_core().meta().clone();
    lift_exception_result(snapshot_run_command_elab_m(snap, &meta, eio_of(c, rc)))
}

/// `Lean.Server.RequestM.runCoreM snap c`.
#[lean_obj::lean_export("Lean.Server.RequestM.runCoreM", erased = [0], io, boxed, red_arg(x1, x2, x3 borrowed, void), red_arg_boxed)]
pub fn request_m_run_core_m(
    snap: Snapshot,
    c: Obj,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let meta = rc.doc().to_editable_document_core().meta().clone();
    lift_exception_result(snapshot_run_core_m(snap, &meta, eio_of(c, rc)))
}

/// `Lean.Server.RequestM.runTermElabM snap c`.
#[lean_obj::lean_export("Lean.Server.RequestM.runTermElabM", erased = [0], io, boxed, red_arg(x1, x2, x3 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Server.SerializedLspResponse.toSerializedMessage", boxed)]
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
    let id_json = crate::data::data::json::compress(id_json);
    LString::new(&format!(
        "{{\"id\":{},\"jsonrpc\":\"2.0\",\"result\":{}}}",
        id_json.as_str(),
        r.serialized().as_str()
    ))
}

/// `BEq String` (`instBEqOfDecidableEq` at `String`) and `instHashableString`.
fn string_instances() -> (BEq<LString>, Hashable<LString>) {
    static BEQ: LeanLazy<Obj> = LeanLazy::new(|| {
        crate::server::support::closure_fn(2, |a| {
            support::of_bool(
                LString::cast_ref(&a[0]).as_bytes() == LString::cast_ref(&a[1]).as_bytes(),
            )
        })
        .into_obj()
    });
    (
        BEq::from_obj(BEQ.get().clone()),
        slean_init::lean_globals::init::prelude::INST_HASHABLE_STRING
            .get()
            .clone(),
    )
}

pub(crate) fn string_map_find<V: Value>(
    m: &PersistentHashMap<LString, V>,
    k: &LString,
) -> Option<V> {
    let (beq, hash) = string_instances();
    crate::data::data::persistent_hash_map::find_q(beq, hash, m, k.clone())
        .get()
        .cloned()
}

pub(crate) fn string_map_insert<V: Value>(
    m: PersistentHashMap<LString, V>,
    k: LString,
    v: V,
) -> PersistentHashMap<LString, V> {
    let (beq, hash) = string_instances();
    crate::data::data::persistent_hash_map::insert(beq, hash, m, k, v)
}

fn request_handlers_ref() -> LeanRef<PersistentHashMap<LString, RequestHandler>> {
    LeanRef::new(
        crate::lean_globals::lean::server::requests::REQUEST_HANDLERS
            .get()
            .clone(),
    )
    .expect("requestHandlers is an IO.Ref")
}

fn stateful_request_handlers_ref() -> LeanRef<PersistentHashMap<LString, StatefulRequestHandler>> {
    LeanRef::new(
        crate::lean_globals::lean::server::requests::STATEFUL_REQUEST_HANDLERS
            .get()
            .clone(),
    )
    .expect("statefulRequestHandlers is an IO.Ref")
}

/// `Lean.Server.lookupLspRequestHandler method` (IO).
#[lean_obj::lean_export("Lean.Server.lookupLspRequestHandler", io, boxed)]
pub fn lookup_lsp_request_handler(method: &LString) -> Result<LOption<RequestHandler>, IoError> {
    Ok(LOption::from_option(string_map_find(
        &request_handlers_ref().get(),
        method,
    )))
}

/// `Lean.Server.isStatefulLspRequestMethod method` (BaseIO).
#[lean_obj::lean_export("Lean.Server.isStatefulLspRequestMethod", world, boxed)]
pub fn is_stateful_lsp_request_method(method: &LString) -> bool {
    string_map_find(&stateful_request_handlers_ref().get(), method).is_some()
}

/// `Lean.Server.lookupStatefulLspRequestHandler method` (BaseIO).
#[lean_obj::lean_export("Lean.Server.lookupStatefulLspRequestHandler", world, boxed)]
pub fn lookup_stateful_lsp_request_handler(method: &LString) -> LOption<StatefulRequestHandler> {
    LOption::from_option(string_map_find(
        &stateful_request_handlers_ref().get(),
        method,
    ))
}

/// `Lean.Server.partialLspRequestHandlerMethods` (IO): `(method, refreshMethod,
/// refreshIntervalMs)` of each partial stateful handler, in the table's order.
#[lean_obj::lean_export("Lean.Server.partialLspRequestHandlerMethods", io, boxed)]
pub fn partial_lsp_request_handler_methods()
-> Result<LArray<Prod<LString, Prod<LString, Nat>>>, IoError> {
    let m = stateful_request_handlers_ref().get();
    // `(← statefulRequestHandlers.get).toArray`: `PersistentHashMap.toArray` (a fold in the
    // map's order).
    let (beq, hash) = string_instances();
    let entries = crate::data::data::persistent_hash_map::to_array(&beq, &hash, m);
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
#[lean_obj::lean_export("Lean.Server.handleOnDidChange", io, boxed, types(ret = "()"))]
pub fn handle_on_did_change(
    p: DidChangeTextDocumentParams,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let m = stateful_request_handlers_ref().get();
    let (beq, hash) = string_instances();
    let entries = crate::data::data::persistent_hash_map::to_array(&beq, &hash, m);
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
#[lean_obj::lean_export("Lean.Server.handleLspRequest", io, boxed)]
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
#[lean_obj::lean_export("Lean.Server.routeLspRequest", io, boxed)]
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
    decode_est_out(Obj::boxed(0))
}

// ---------------------------------------------------------------------------------------------
// Registration (run by `initialize` blocks).

fn io_user_error(s: String) -> IoError {
    IoError::user_error(LString::new(&s))
}

/// `fromJson? j` with the instance `inst` (`Json → Except String α`).
fn from_json_with(inst: &Obj, j: Obj) -> Except<LString, Obj> {
    Except::from_obj(Closure::from_obj(inst.clone()).apply1(j))
}

/// `toJson a` with the instance `inst` (`α → Json`).
fn to_json_with(inst: &Obj, a: Obj) -> Json {
    Json::from_obj(Closure::from_obj(inst.clone()).apply1(a))
}

/// `fun j => parseRequestParams paramType j |>.map Lsp.fileSource`.
fn file_source_closure(from_json: Shared<Obj>, file_source: Shared<Obj>) -> Obj {
    crate::server::support::closure_fn(1, move |a| {
        let j = Json::from_obj(support::arg1(a));
        let r = parse_request_params(FromJson::from_obj(from_json.get().clone()), j);
        match r.view() {
            ExceptView::Ok { a0 } => Except::<RequestError, Obj>::ok(
                Closure::from_obj(file_source.get().clone()).apply1(a0.clone()),
            )
            .into_obj(),
            ExceptView::Error { a0 } => Except::<RequestError, Obj>::error(a0.clone()).into_obj(),
            _ => unreachable!(),
        }
    })
    .into_obj()
}

/// `{ response? := some j, serialized := j.compress, isComplete := true }` of `j := toJson r`.
fn serialize_json(to_json: &Obj, r: Obj) -> SerializedLspResponse {
    let j = to_json_with(to_json, r);
    SerializedLspResponse::mk(
        LOption::some(j.clone()),
        crate::data::data::json::compress(j),
        true,
    )
}

/// `t.mapCheap (Except.map f)` for a request task.
fn map_ok_cheap(t: Obj, f: impl Fn(Obj) -> Obj + Send + Sync + 'static) -> Obj {
    let g = crate::server::support::closure_fn(1, move |a| {
        let x = support::arg1(a);
        match Except::<Obj, Obj>::cast_ref(&x).view() {
            ExceptView::Ok { a0 } => Except::<Obj, Obj>::ok(f(a0.clone())).into_obj(),
            ExceptView::Error { a0 } => Except::<Obj, Obj>::error(a0.clone()).into_obj(),
            _ => unreachable!(),
        }
    });
    server_task::map_cheap(g.into_obj(), ServerTask::from_obj(t)).into_obj()
}

/// `Lean.Server.registerLspRequestHandler method paramType respType handler serialize?` (IO):
/// adds the handler to the table, at initialization only.
#[lean_obj::lean_export("Lean.Server.registerLspRequestHandler", erased = [1, 4], io, boxed, red_arg(x0, x2, x3, x5, x6, x7, void), red_arg_boxed, types(ret = "()"))]
pub fn register_lsp_request_handler(
    method: LString,
    from_json: FromJson<Obj>,
    file_source: lean_types::lean::server::file_source::FileSource<Obj>,
    to_json: lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
    handler: Obj,
    serialize_q: LOption<Obj>,
) -> Result<Obj, IoError> {
    if !lean_types::externs::init::system::io::initializing() {
        return Err(io_user_error(format!(
            "Failed to register LSP request handler for '{}': only possible during initialization",
            method.as_str()
        )));
    }
    if string_map_find(&request_handlers_ref().get(), &method).is_some() {
        return Err(io_user_error(format!(
            "Failed to register LSP request handler for '{}': already registered",
            method.as_str()
        )));
    }
    let from_json = Shared::new(from_json.into_obj());
    let fs = file_source_closure(from_json.clone(), Shared::new(file_source.into_obj()));
    let (to_json, handler) = (Shared::new(to_json.into_obj()), Shared::new(handler));
    let serialize = Shared::new(serialize_q.into_obj());
    let handle = crate::server::support::closure_fn(3, move |args| {
        let mut a = args.into_iter();
        let (j, rc) = (
            a.next().unwrap(),
            RequestContext::from_obj(a.next().unwrap()),
        );
        let r = (|| {
            let params = request_m_parse_request_params(
                FromJson::from_obj(from_json.get().clone()),
                Json::from_obj(j),
                &rc,
            )?;
            let t = run_request(handler.get(), vec![params], &rc)?;
            let (to_json, serialize) = (to_json.clone(), serialize.clone());
            Ok(map_ok_cheap(t, move |r| {
                match LOption::<Obj>::cast_ref(serialize.get()).get() {
                    Some(ser) => SerializedLspResponse::mk(
                        LOption::none(),
                        LString::from_obj(Closure::from_obj(ser.clone()).apply1(r)),
                        true,
                    )
                    .into_obj(),
                    None => serialize_json(to_json.get(), r).into_obj(),
                }
            }))
        })();
        est_out(r.map_err(|e: RequestError| e.into_obj()))
    });
    let h = RequestHandler::mk(fs, handle.into_obj());
    request_handlers_ref().modify(|rhs| string_map_insert(rhs, method, h));
    Ok(Obj::boxed(0))
}

/// `Lean.Server.chainLspRequestHandler method paramType respType handler` (IO): a handler run
/// after the method's current one, on its parsed response.
#[lean_obj::lean_export("Lean.Server.chainLspRequestHandler", erased = [1, 3], io, boxed, red_arg(x0, x2, x4, x5, x6, void), red_arg_boxed, types(ret = "()"))]
pub fn chain_lsp_request_handler(
    method: LString,
    from_json_param: FromJson<Obj>,
    from_json_resp: FromJson<Obj>,
    to_json_resp: lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
    handler: Obj,
) -> Result<Obj, IoError> {
    if !lean_types::externs::init::system::io::initializing() {
        return Err(io_user_error(format!(
            "Failed to chain LSP request handler for '{}': only possible during initialization",
            method.as_str()
        )));
    }
    let Some(old) = lookup_lsp_request_handler(&method)?.get().cloned() else {
        return Err(io_user_error(format!(
            "Failed to chain LSP request handler for '{}': no initial handler registered",
            method.as_str()
        )));
    };
    let old_handle = Shared::new(old.handle().clone());
    let (fjp, fjr, tjr, handler) = (
        Shared::new(from_json_param.into_obj()),
        Shared::new(from_json_resp.into_obj()),
        Shared::new(to_json_resp.into_obj()),
        Shared::new(handler),
    );
    let method_s = Shared::new(method.clone());
    let handle = crate::server::support::closure_fn(3, move |args| {
        let mut a = args.into_iter();
        let (j, rc) = (
            a.next().unwrap(),
            RequestContext::from_obj(a.next().unwrap()),
        );
        let r = (|| {
            let t = run_request(old_handle.get(), vec![j.clone()], &rc)?;
            let (fjr, method_s) = (fjr.clone(), method_s.clone());
            // `t.mapCheap fun x => x.bind fun j => ...`: the old response parsed.
            let t = {
                let g = crate::server::support::closure_fn(1, move |a| {
                    let x = support::arg1(a);
                    let ok = match Except::<Obj, Obj>::cast_ref(&x).view() {
                        ExceptView::Ok { a0 } => SerializedLspResponse::cast_ref(a0).clone(),
                        ExceptView::Error { .. } => return x,
                        _ => unreachable!(),
                    };
                    let m = method_s.get().as_str().to_string();
                    let response = match ok.response_q().get() {
                        Some(r) => r.clone(),
                        None => match crate::data::data::json_parse::parse(ok.serialized().clone())
                            .view()
                        {
                            ExceptView::Ok { a0 } => a0.clone(),
                            ExceptView::Error { a0: e } => {
                                return Except::<RequestError, Obj>::error(request_error_internal_error(
                                    LString::new(&format!(
                                        "Failed to parse original LSP response JSON for `{}` when chaining: {}",
                                        m,
                                        e.as_str()
                                    )),
                                ))
                                .into_obj();
                            }
                            _ => unreachable!(),
                        },
                    };
                    match from_json_with(fjr.get(), response.into_obj()).view() {
                        ExceptView::Ok { a0 } => {
                            Except::<RequestError, Obj>::ok(a0.clone()).into_obj()
                        }
                        ExceptView::Error { a0: e } => Except::<RequestError, Obj>::error(
                            request_error_internal_error(LString::new(&format!(
                                "Failed to parse original LSP response for `{}` when chaining: {}",
                                m,
                                e.as_str()
                            ))),
                        )
                        .into_obj(),
                        _ => unreachable!(),
                    }
                });
                server_task::map_cheap(g.into_obj(), ServerTask::from_obj(t)).into_obj()
            };
            let params = request_m_parse_request_params(
                FromJson::from_obj(fjp.get().clone()),
                Json::from_obj(j),
                &rc,
            )?;
            let t = run_request(handler.get(), vec![params, t], &rc)?;
            let tjr = tjr.clone();
            Ok(map_ok_cheap(t, move |r| {
                serialize_json(tjr.get(), r).into_obj()
            }))
        })();
        est_out(r.map_err(|e: RequestError| e.into_obj()))
    });
    let h = old.with_handle(handle.into_obj());
    request_handlers_ref().modify(|rhs| string_map_insert(rhs, method, h));
    Ok(Obj::boxed(0))
}

/// `Lean.Server.getState! method state stateType` (RequestM).
#[lean_obj::lean_export("_private.Lean.Server.Requests.0.Lean.Server.getState!", erased = [2], io, boxed, red_arg(x0 borrowed, x1 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn get_state_bang(
    method: &LString,
    state: &Obj,
    inst: &lean_types::init::dynamic::TypeName<Obj>,
    _rc: &RequestContext,
) -> Result<Obj, RequestError> {
    match slean_init::system::init::dynamic::get_q_impl(state, inst).get() {
        Some(s) => Ok(s.clone()),
        None => Err(request_error_internal_error(LString::new(&format!(
            "Got invalid state type in stateful LSP request handler for {}",
            method.as_str()
        )))),
    }
}

/// `Lean.Server.getIOState! method state stateType` (IO).
#[lean_obj::lean_export("_private.Lean.Server.Requests.0.Lean.Server.getIOState!", erased = [2], io, boxed, red_arg(x0 borrowed, x1 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn get_io_state_bang(
    method: &LString,
    state: &Obj,
    inst: &lean_types::init::dynamic::TypeName<Obj>,
) -> Result<Obj, IoError> {
    match slean_init::system::init::dynamic::get_q_impl(state, inst).get() {
        Some(s) => Ok(s.clone()),
        None => Err(io_user_error(format!(
            "Got invalid state type in stateful LSP request handler for {}",
            method.as_str()
        ))),
    }
}

/// `mutex.atomically k` at `RequestM`: `k` with the mutex's state reference, the mutex held and
/// released on every exit.
fn atomically_request<R>(
    mutex: &lean_types::lean_std::sync::mutex::Mutex<Obj>,
    k: impl FnOnce(&LeanRef<Obj>) -> R,
) -> R {
    crate::server::server::file_worker::utils::atomically(mutex, k)
}

/// `Lean.Server.overrideStatefulLspRequestHandler method completeness paramType respType
/// stateType initState handler onDidChange` (IO): replaces the method's stateful handler; its
/// requests and edits run one after the other on the handler's state.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Server.Requests.0.Lean.Server.overrideStatefulLspRequestHandler", erased = [2, 5, 7], io, boxed, red_arg(x0, x1, x3, x4, x6, x8, x9, x10, x11, void), red_arg_boxed, types(ret = "()"))]
pub fn override_stateful_lsp_request_handler(
    method: LString,
    completeness: RequestHandlerCompleteness,
    from_json: FromJson<Obj>,
    file_source: lean_types::lean::server::file_source::FileSource<Obj>,
    to_json: lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
    type_name: lean_types::init::dynamic::TypeName<Obj>,
    init_state: Obj,
    handler: Obj,
    on_did_change: Obj,
) -> Result<Obj, IoError> {
    if !lean_types::externs::init::system::io::initializing() {
        return Err(io_user_error(format!(
            "Failed to register stateful LSP request handler for '{}': only possible during initialization",
            method.as_str()
        )));
    }
    let from_json = Shared::new(from_json.into_obj());
    let fs = file_source_closure(from_json.clone(), Shared::new(file_source.into_obj()));
    let last_task_mutex: lean_types::lean_std::sync::mutex::Mutex<Obj> =
        lean_types::lean_std::sync::mutex::Mutex::from_obj(
            slean_init::system::lean_std::sync::mutex::mutex_new(::lean_obj::retype(
                server_task::pure(Obj::boxed(0)),
            ))
            .into_obj(),
        );
    let init_state = slean_init::system::init::dynamic::mk_impl(type_name.clone(), init_state);
    let state_ref = LeanRef::<Obj>::alloc(init_state.clone());
    let (to_json, type_name, handler, on_did_change, method_s) = (
        Shared::new(to_json.into_obj()),
        Shared::new(type_name.into_obj()),
        Shared::new(handler),
        Shared::new(on_did_change),
        Shared::new(method.clone()),
    );
    // `pureHandle param state`.
    let pure_handle = {
        let (from_json, to_json, type_name, handler, method_s) = (
            from_json.clone(),
            to_json.clone(),
            type_name.clone(),
            handler.clone(),
            method_s.clone(),
        );
        crate::server::support::closure_fn(4, move |args| {
            let mut a = args.into_iter();
            let (param, state, rc) = (
                a.next().unwrap(),
                a.next().unwrap(),
                RequestContext::from_obj(a.next().unwrap()),
            );
            let tn = lean_types::init::dynamic::TypeName::<Obj>::from_obj(type_name.get().clone());
            let r = (|| {
                let param = request_m_parse_request_params(
                    FromJson::from_obj(from_json.get().clone()),
                    Json::from_obj(param),
                    &rc,
                )?;
                let state = get_state_bang(method_s.get(), &state, &tn, &rc)?;
                let pr = Prod::<Obj, Obj>::from_obj(run_request(
                    handler.get(),
                    vec![param, state],
                    &rc,
                )?);
                let (resp, state2) = pr.view();
                let resp = lean_types::lean::server::requests::LspResponse::<Obj>::cast_ref(resp);
                let j = to_json_with(to_json.get(), resp.response().clone());
                let s = SerializedLspResponse::mk(
                    LOption::some(j.clone()),
                    crate::data::data::json::compress(j),
                    resp.is_complete(),
                );
                let dyn_ = slean_init::system::init::dynamic::mk_impl(tn.clone(), state2.clone());
                Ok(Prod::<Obj, Obj>::new(s.into_obj(), dyn_).into_obj())
            })();
            est_out(r.map_err(|e: RequestError| e.into_obj()))
        })
        .into_obj()
    };
    let pure_handle = Shared::new(pure_handle);
    let mutex = Shared::new(last_task_mutex.clone().into_obj());
    let state_obj = Shared::new(state_ref.as_obj().clone());
    // `handle param`: queued after the last task, on the shared state.
    let handle = {
        let (pure_handle, mutex, state_obj) =
            (pure_handle.clone(), mutex.clone(), state_obj.clone());
        crate::server::support::closure_fn(3, move |args| {
            let mut a = args.into_iter();
            let (param, rc) = (
                a.next().unwrap(),
                RequestContext::from_obj(a.next().unwrap()),
            );
            let m = lean_types::lean_std::sync::mutex::Mutex::<Obj>::from_obj(mutex.get().clone());
            let r = atomically_request(&m, |last| {
                let last_task = ServerTask::<Obj>::from_obj(last.get());
                let (pure_handle, state_obj, param) =
                    (pure_handle.clone(), state_obj.clone(), Shared::new(param));
                let f = crate::server::support::closure_fn(3, move |args| {
                    let mut a = args.into_iter();
                    let (_unit, rc) = (
                        a.next().unwrap(),
                        RequestContext::from_obj(a.next().unwrap()),
                    );
                    let st = LeanRef::<Obj>::new(state_obj.get().clone()).expect("an IO.Ref");
                    let r = (|| {
                        let state = st.get();
                        let pr = Prod::<Obj, Obj>::from_obj(run_request(
                            pure_handle.get(),
                            vec![param.get().clone(), state],
                            &rc,
                        )?);
                        let (resp, state2) = pr.view();
                        st.set(state2.clone());
                        Ok(resp.clone())
                    })();
                    est_out(r.map_err(|e: RequestError| e.into_obj()))
                });
                let request_task = request_m_map_task_costly(last_task, f.into_obj(), &rc)?;
                let unit = crate::server::support::closure_fn(1, |_| Obj::boxed(0));
                last.set(
                    server_task::map_cheap(
                        unit.into_obj(),
                        ServerTask::from_obj(request_task.clone()),
                    )
                    .into_obj(),
                );
                Ok(request_task)
            });
            est_out(r.map_err(|e: RequestError| e.into_obj()))
        })
        .into_obj()
    };
    // `pureOnDidChange param` (`StateT Dynamic RequestM Unit`).
    let pure_on_did_change = {
        let (type_name, on_did_change, method_s) =
            (type_name.clone(), on_did_change.clone(), method_s.clone());
        crate::server::support::closure_fn(4, move |args| {
            let mut a = args.into_iter();
            let (param, state, rc) = (
                a.next().unwrap(),
                a.next().unwrap(),
                RequestContext::from_obj(a.next().unwrap()),
            );
            let tn = lean_types::init::dynamic::TypeName::<Obj>::from_obj(type_name.get().clone());
            let r = (|| {
                let state = get_state_bang(method_s.get(), &state, &tn, &rc)?;
                let pr = Prod::<Obj, Obj>::from_obj(run_request(
                    on_did_change.get(),
                    vec![param, state],
                    &rc,
                )?);
                let (_, state2) = pr.view();
                let dyn_ = slean_init::system::init::dynamic::mk_impl(tn.clone(), state2.clone());
                Ok(Prod::<Obj, Obj>::new(Obj::boxed(0), dyn_).into_obj())
            })();
            est_out(r.map_err(|e: RequestError| e.into_obj()))
        })
        .into_obj()
    };
    let pure_on_did_change_s = Shared::new(pure_on_did_change.clone());
    // `onDidChange param`: queued after the last task.
    let on_did_change_c = {
        let (pod, mutex, state_obj) = (
            pure_on_did_change_s.clone(),
            mutex.clone(),
            state_obj.clone(),
        );
        crate::server::support::closure_fn(3, move |args| {
            let mut a = args.into_iter();
            let (param, rc) = (
                a.next().unwrap(),
                RequestContext::from_obj(a.next().unwrap()),
            );
            let m = lean_types::lean_std::sync::mutex::Mutex::<Obj>::from_obj(mutex.get().clone());
            let r = atomically_request(&m, |last| {
                let last_task = ServerTask::<Obj>::from_obj(last.get());
                let (pod, state_obj, param) = (pod.clone(), state_obj.clone(), Shared::new(param));
                let f = crate::server::support::closure_fn(3, move |args| {
                    let mut a = args.into_iter();
                    let (_unit, rc) = (
                        a.next().unwrap(),
                        RequestContext::from_obj(a.next().unwrap()),
                    );
                    let st = LeanRef::<Obj>::new(state_obj.get().clone()).expect("an IO.Ref");
                    let r = (|| {
                        let state = st.get();
                        let pr = Prod::<Obj, Obj>::from_obj(run_request(
                            pod.get(),
                            vec![param.get().clone(), state],
                            &rc,
                        )?);
                        let (_, state2) = pr.view();
                        st.set(state2.clone());
                        Ok(Obj::boxed(0))
                    })();
                    est_out(r.map_err(|e: RequestError| e.into_obj()))
                });
                let did_change_task = request_m_map_task_costly(last_task, f.into_obj(), &rc)?;
                let unit = crate::server::support::closure_fn(1, |_| Obj::boxed(0));
                last.set(
                    server_task::map_cheap(unit.into_obj(), ServerTask::from_obj(did_change_task))
                        .into_obj(),
                );
                Ok(Obj::boxed(0))
            });
            est_out(r.map_err(|e: RequestError| e.into_obj()))
        })
        .into_obj()
    };
    let h = StatefulRequestHandler::mk(
        fs,
        pure_handle.get().clone(),
        handle,
        pure_on_did_change,
        on_did_change_c,
        lean_types::lean_std::sync::mutex::Mutex::from_obj(last_task_mutex.into_obj()),
        init_state,
        state_ref.as_obj().clone(),
        completeness,
    );
    stateful_request_handlers_ref().modify(|rhs| string_map_insert(rhs, method, h));
    Ok(Obj::boxed(0))
}

/// `Lean.Server.registerStatefulLspRequestHandler method completeness …` (IO): as
/// `overrideStatefulLspRequestHandler`, refusing a method with a plain handler.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Server.Requests.0.Lean.Server.registerStatefulLspRequestHandler", erased = [2, 5, 7], io, boxed, red_arg(x0, x1, x3, x4, x6, x8, x9, x10, x11, void), red_arg_boxed, types(ret = "()"))]
pub fn register_stateful_lsp_request_handler(
    method: LString,
    completeness: RequestHandlerCompleteness,
    from_json: FromJson<Obj>,
    file_source: lean_types::lean::server::file_source::FileSource<Obj>,
    to_json: lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
    type_name: lean_types::init::dynamic::TypeName<Obj>,
    init_state: Obj,
    handler: Obj,
    on_did_change: Obj,
) -> Result<Obj, IoError> {
    if string_map_find(&request_handlers_ref().get(), &method).is_some() {
        return Err(io_user_error(format!(
            "Failed to register stateful LSP request handler for '{}': already registered",
            method.as_str()
        )));
    }
    override_stateful_lsp_request_handler(
        method,
        completeness,
        from_json,
        file_source,
        to_json,
        type_name,
        init_state,
        handler,
        on_did_change,
    )
}

/// `Lean.Server.registerCompleteStatefulLspRequestHandler method … handler onDidChange` (IO):
/// every response complete.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Server.registerCompleteStatefulLspRequestHandler", erased = [1, 4, 6], io, boxed, red_arg(x0, x2, x3, x5, x7, x8, x9, x10, void), red_arg_boxed, types(ret = "()"))]
pub fn register_complete_stateful_lsp_request_handler(
    method: LString,
    from_json: FromJson<Obj>,
    file_source: lean_types::lean::server::file_source::FileSource<Obj>,
    to_json: lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
    type_name: lean_types::init::dynamic::TypeName<Obj>,
    init_state: Obj,
    handler: Obj,
    on_did_change: Obj,
) -> Result<Obj, IoError> {
    let handler = Shared::new(handler);
    let wrapped = crate::server::support::closure_fn(4, move |args| {
        let mut a = args.into_iter();
        let (p, s, rc) = (
            a.next().unwrap(),
            a.next().unwrap(),
            RequestContext::from_obj(a.next().unwrap()),
        );
        let r = run_request(handler.get(), vec![p, s], &rc).map(|pr| {
            let pr = Prod::<Obj, Obj>::from_obj(pr);
            let (response, s) = pr.view();
            let resp =
                lean_types::lean::server::requests::LspResponse::<Obj>::mk(response.clone(), true);
            Prod::<Obj, Obj>::new(resp.into_obj(), s.clone()).into_obj()
        });
        est_out(r.map_err(|e: RequestError| e.into_obj()))
    });
    register_stateful_lsp_request_handler(
        method,
        RequestHandlerCompleteness::complete(),
        from_json,
        file_source,
        to_json,
        type_name,
        init_state,
        wrapped.into_obj(),
        on_did_change,
    )
}

/// `Lean.Server.registerPartialStatefulLspRequestHandler method refreshMethod refreshIntervalMs …`
/// (IO).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Server.registerPartialStatefulLspRequestHandler", erased = [3, 6, 8], io, boxed, red_arg(x0, x1, x2, x4, x5, x7, x9, x10, x11, x12, void), red_arg_boxed, types(ret = "()"))]
pub fn register_partial_stateful_lsp_request_handler(
    method: LString,
    refresh_method: LString,
    refresh_interval_ms: Nat,
    from_json: FromJson<Obj>,
    file_source: lean_types::lean::server::file_source::FileSource<Obj>,
    to_json: lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
    type_name: lean_types::init::dynamic::TypeName<Obj>,
    init_state: Obj,
    handler: Obj,
    on_did_change: Obj,
) -> Result<Obj, IoError> {
    register_stateful_lsp_request_handler(
        method,
        RequestHandlerCompleteness::partial(refresh_method, refresh_interval_ms),
        from_json,
        file_source,
        to_json,
        type_name,
        init_state,
        handler,
        on_did_change,
    )
}

/// `Lean.Server.RequestM.sendServerRequest paramType responseType method param`: a task of the
/// client's parsed response.
#[lean_obj::lean_export("Lean.Server.RequestM.sendServerRequest", erased = [0, 2], io, boxed, red_arg(x1, x3, x5, x6, x7 borrowed, void), red_arg_boxed)]
pub fn request_m_send_server_request(
    to_json: lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
    from_json: FromJson<Obj>,
    _inhabited: &lean_types::init::prelude::Inhabited<Obj>,
    method: LString,
    param: Obj,
    rc: &RequestContext,
) -> Result<ServerTask<Obj>, RequestError> {
    let j = to_json_with(&to_json.into_obj(), param);
    let task = support::run_base_io(
        rc.server_request_emitter(),
        vec![method.into_obj(), j.into_obj()],
    );
    let from_json = Shared::new(from_json.into_obj());
    let g = crate::server::support::closure_fn(1, move |a| {
        use lean_types::lean::server::requests::{
            ServerRequestResponse, ServerRequestResponseView,
        };
        let x = ServerRequestResponse::<Json>::from_obj(support::arg1(a));
        match x.view() {
            ServerRequestResponseView::Success { response } => {
                match from_json_with(from_json.get(), response.clone().into_obj()).view() {
                    ExceptView::Ok { a0 } => {
                        ServerRequestResponse::<Obj>::success(a0.clone()).into_obj()
                    }
                    ExceptView::Error { a0: err } => {
                        let c = crate::data::data::json::compress(response.clone());
                        ServerRequestResponse::<Obj>::failure(
                            ErrorCode::ParseError,
                            LString::new(&format!(
                                "Cannot parse server request response: {}\n{}",
                                c.as_str(),
                                err.as_str()
                            )),
                        )
                        .into_obj()
                    }
                    _ => unreachable!(),
                }
            }
            ServerRequestResponseView::Failure { code, message } => {
                ServerRequestResponse::<Obj>::failure(code, message.clone()).into_obj()
            }
            _ => unreachable!(),
        }
    });
    Ok(server_task::map_cheap(
        g.into_obj(),
        ServerTask::from_obj(task),
    ))
}

/// `Lean.Server.chainStatefulLspRequestHandler method paramType respType stateType handler
/// onDidChange` (IO): a stateful handler run on the method's current one's response and state.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Server.chainStatefulLspRequestHandler", erased = [1, 5, 8], io, boxed, red_arg(x0, x2, x3, x4, x6, x7, x9, x10, x11, void), red_arg_boxed, types(ret = "()"))]
pub fn chain_stateful_lsp_request_handler(
    method: LString,
    from_json_param: FromJson<Obj>,
    to_json_param: lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
    file_source: lean_types::lean::server::file_source::FileSource<Obj>,
    from_json_resp: FromJson<Obj>,
    to_json_resp: lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
    type_name: lean_types::init::dynamic::TypeName<Obj>,
    handler: Obj,
    on_did_change: Obj,
) -> Result<Obj, IoError> {
    if !lean_types::externs::init::system::io::initializing() {
        return Err(io_user_error(format!(
            "Failed to chain stateful LSP request handler for '{}': only possible during initialization",
            method.as_str()
        )));
    }
    let Some(old) = lookup_stateful_lsp_request_handler(&method).get().cloned() else {
        return Err(io_user_error(format!(
            "Failed to chain stateful LSP request handler for '{}': no initial handler registered",
            method.as_str()
        )));
    };
    let old_handle = Shared::new(old.pure_handle().clone());
    let old_on_did_change = Shared::new(old.pure_on_did_change().clone());
    let init_state = get_io_state_bang(&method, old.init_state(), &type_name)?;
    let (tjp, fjr, tn, handler, method_s) = (
        Shared::new(to_json_param.into_obj()),
        Shared::new(from_json_resp.into_obj()),
        Shared::new(type_name.clone().into_obj()),
        Shared::new(handler),
        Shared::new(method.clone()),
    );
    let handle = {
        let (old_handle, tn, method_s) = (old_handle.clone(), tn.clone(), method_s.clone());
        crate::server::support::closure_fn(4, move |args| {
            let mut a = args.into_iter();
            let (p, s, rc) = (
                a.next().unwrap(),
                a.next().unwrap(),
                RequestContext::from_obj(a.next().unwrap()),
            );
            let tn_ = lean_types::init::dynamic::TypeName::<Obj>::from_obj(tn.get().clone());
            let r = (|| {
                let pj = to_json_with(tjp.get(), p.clone());
                let dyn_s = slean_init::system::init::dynamic::mk_impl(tn_.clone(), s);
                let pr = Prod::<Obj, Obj>::from_obj(run_request(
                    old_handle.get(),
                    vec![pj.into_obj(), dyn_s],
                    &rc,
                )?);
                let (r, s) = pr.view();
                let r = SerializedLspResponse::cast_ref(r).clone();
                let response = match r.response_q().get() {
                    Some(response) => response.clone(),
                    None => match crate::data::data::json_parse::parse(r.serialized().clone()).view() {
                        ExceptView::Ok { a0 } => a0.clone(),
                        _ => {
                            return Err(request_error_internal_error(LString::new(
                                "Failed to parse response of previous request handler when chaining stateful LSP request handlers",
                            )));
                        }
                    },
                };
                let response = match from_json_with(fjr.get(), response.into_obj()).view() {
                    ExceptView::Ok { a0 } => a0.clone(),
                    _ => {
                        return Err(request_error_internal_error(LString::new(
                            "Failed to convert response of previous request handler when chaining stateful LSP request handlers",
                        )));
                    }
                };
                let r = lean_types::lean::server::requests::LspResponse::<Obj>::mk(response, r.is_complete());
                let s = get_state_bang(method_s.get(), s, &tn_, &rc)?;
                run_request(handler.get(), vec![p, r.into_obj(), s], &rc)
            })();
            est_out(r.map_err(|e: RequestError| e.into_obj()))
        })
        .into_obj()
    };
    let on_did_change_c = {
        let (tn, method_s, on_did_change) =
            (tn.clone(), method_s.clone(), Shared::new(on_did_change));
        crate::server::support::closure_fn(4, move |args| {
            let mut a = args.into_iter();
            let (p, s, rc) = (
                a.next().unwrap(),
                a.next().unwrap(),
                RequestContext::from_obj(a.next().unwrap()),
            );
            let tn_ = lean_types::init::dynamic::TypeName::<Obj>::from_obj(tn.get().clone());
            let r = (|| {
                let dyn_s = slean_init::system::init::dynamic::mk_impl(tn_.clone(), s);
                let pr = Prod::<Obj, Obj>::from_obj(run_request(
                    old_on_did_change.get(),
                    vec![p.clone(), dyn_s],
                    &rc,
                )?);
                let s = get_state_bang(method_s.get(), pr.view().1, &tn_, &rc)?;
                let pr =
                    Prod::<Obj, Obj>::from_obj(run_request(on_did_change.get(), vec![p, s], &rc)?);
                Ok(Prod::<Obj, Obj>::new(Obj::boxed(0), pr.view().1.clone()).into_obj())
            })();
            est_out(r.map_err(|e: RequestError| e.into_obj()))
        })
        .into_obj()
    };
    override_stateful_lsp_request_handler(
        method,
        old.completeness().clone(),
        from_json_param,
        file_source,
        to_json_resp,
        type_name,
        init_state,
        handle,
        on_did_change_c,
    )
}

// The module's constants and instances, built here (spec 002 FR16).

/// `Lean.Server.RequestError.fileChanged`.
#[lean_obj::lean_export(
    "Lean.Server.RequestError.fileChanged",
    module = "Lean.Server.Requests"
)]
pub fn request_error_file_changed() -> RequestError {
    RequestError::mk(ErrorCode::ContentModified, LString::new("File changed."))
}

/// `Lean.Server.RequestError.requestCancelled`.
#[lean_obj::lean_export(
    "Lean.Server.RequestError.requestCancelled",
    module = "Lean.Server.Requests"
)]
pub fn request_error_request_cancelled() -> RequestError {
    RequestError::mk(ErrorCode::RequestCancelled, LString::new(""))
}

/// `Lean.Server.RequestError.rpcNeedsReconnect`.
#[lean_obj::lean_export(
    "Lean.Server.RequestError.rpcNeedsReconnect",
    module = "Lean.Server.Requests"
)]
pub fn request_error_rpc_needs_reconnect() -> RequestError {
    RequestError::mk(
        ErrorCode::RpcNeedsReconnect,
        LString::new("Outdated RPC session"),
    )
}

/// A `MonadLift m RequestM` instance: its `monadLift` over the erased type, the action, the
/// request context and the world.
fn monad_lift_instance(
    lift: fn(Obj, &RequestContext) -> Result<Obj, RequestError>,
) -> lean_types::init::prelude::MonadLift<Obj> {
    let f = crate::server::support::closure_fn(4, move |args| {
        let mut a = args.into_iter();
        let (_ty, x, rc) = (a.next(), a.next().unwrap(), a.next().unwrap());
        let rc = RequestContext::from_obj(rc);
        est_out(lift(x, &rc).map_err(Value::into_obj))
    });
    lean_types::init::prelude::MonadLift::from_obj(f.into_obj())
}

/// `Lean.Server.instMonadLiftIORequestM`: an I/O error becomes `RequestError.ofIoError`.
#[lean_obj::lean_export("Lean.Server.instMonadLiftIORequestM", module = "Lean.Server.Requests")]
pub fn inst_monad_lift_io_request_m() -> lean_types::init::prelude::MonadLift<Obj> {
    monad_lift_instance(|x, _rc| {
        decode_est_out(Closure::from_obj(x).apply1(Obj::boxed(0)))
            .map_err(|e| request_error_of_io_error(IoError::from_obj(e)))
    })
}

/// `Lean.Server.instMonadLiftEIOExceptionRequestM`: an exception becomes
/// `RequestError.ofException`.
#[lean_obj::lean_export(
    "Lean.Server.instMonadLiftEIOExceptionRequestM",
    module = "Lean.Server.Requests"
)]
pub fn inst_monad_lift_eio_exception_request_m() -> lean_types::init::prelude::MonadLift<Obj> {
    monad_lift_instance(|x, _rc| {
        decode_est_out(Closure::from_obj(x).apply1(Obj::boxed(0))).map_err(|e| {
            match request_error_of_exception(&Exception::from_obj(e)) {
                Ok(re) => re,
                Err(io) => request_error_of_io_error(io),
            }
        })
    })
}

/// `Lean.Server.instMonadLiftCancellableMRequestM`: the action under the request's cancellation
/// token; a cancellation becomes `RequestError.requestCancelled`.
#[lean_obj::lean_export(
    "Lean.Server.instMonadLiftCancellableMRequestM",
    module = "Lean.Server.Requests"
)]
pub fn inst_monad_lift_cancellable_m_request_m() -> lean_types::init::prelude::MonadLift<Obj> {
    monad_lift_instance(|x, rc| {
        let r = Closure::from_obj(x).apply2(rc.cancel_tk().clone().into_obj(), Obj::boxed(0));
        // `CancellableM` is `CancellableT IO`: an I/O error becomes `RequestError.ofIoError`.
        let r = decode_est_out(r).map_err(|e| request_error_of_io_error(IoError::from_obj(e)))?;
        match Except::<Obj, Obj>::cast_ref(&r).view() {
            ExceptView::Error { .. } => Err(request_error_request_cancelled()),
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            _ => unreachable!(),
        }
    })
}

// The compiler's `_redArg` forms (the erased type argument dropped), which compiled callers
// reach: raw objects, as the compiled forms take and return them.

/// `Lean.Server.RequestM.run._redArg act rc`: its `EST.Out` cell.
#[lean_obj::lean_export("Lean.Server.RequestM.run._redArg", world, boxed)]
pub fn request_m_run_red_arg(act: Obj, rc: Obj) -> Obj {
    est_out(request_m_run(act, RequestContext::from_obj(rc)).map_err(Value::into_obj))
}

/// `Lean.Server.RequestTask.pure._redArg`.
#[lean_obj::lean_export("Lean.Server.RequestTask.pure._redArg")]
pub fn request_task_pure_red_arg(a: Obj) -> Obj {
    request_task_pure(a)
}

/// `Lean.Server.RequestM.readDoc` (monad-generic): `do let rc ← readThe RequestContext; return
/// rc.doc` over the caller's `Monad` dictionary.
#[lean_obj::lean_export("Lean.Server.RequestM.readDoc", erased = [0], red_arg(x1, x2))]
pub fn request_m_read_doc(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_reader: lean_types::init::prelude::MonadReaderOf<Obj>,
) -> Obj {
    let d = crate::data::monad::Dict::new(&inst_monad);
    // `MonadReaderOf` has one field: the instance is `read`. The monad instance is the
    // continuation's capture (spec 003 FR13).
    d.bind_with(inst_reader.into_obj(), vec![d.inst()], |c, rc| {
        crate::data::monad::Dict::of(&c[0])
            .pure(RequestContext::from_obj(rc).doc().clone().into_obj())
    })
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "requests/derived.rs"]
pub mod derived;
