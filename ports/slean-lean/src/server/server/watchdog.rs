//! Port of `Lean.Server.Watchdog` (`src/Lean/Server/Watchdog.lean`): the language server's main
//! process, which starts a file worker per document and routes messages between the client and
//! them. Its constants (`workerCfg`, `RequestQueueMap.empty`, `RequestData.empty`, the server
//! capabilities) are built here too (spec 002 FR16).
//!
//! `ServerM := ReaderT ServerContext IO` functions take the context last, borrowed.

use crate::server::server::file_worker::utils::atomically;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, ExceptView};
use lean_types::init::system::io::Stream;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::data::json::from_to_json::basic::FromJson;
use lean_types::lean::data::json_rpc::{Request, RequestID};
use lean_types::lean::server::watchdog::{FileWorker, RequestData, RequestQueueMap};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::sync::mutex::Mutex;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_rt::containers::tree_map::TreeMapExt;
use std::cmp::Ordering;

type Req = Request<Json>;

/// `compare` of request ids (`instOrdRequestID`).
pub(crate) fn cmp_id(a: &RequestID, b: &RequestID) -> Ordering {
    match crate::derived::lean_json_rpc_inst_ord_request_id_ord(a.clone(), b.clone()) {
        0 => Ordering::Less,
        1 => Ordering::Equal,
        _ => Ordering::Greater,
    }
}

/// `compare` of strings (`String.lt`: by characters, which is UTF-8 byte order).
pub(crate) fn cmp_str(a: &LString, b: &LString) -> Ordering {
    a.as_bytes().cmp(b.as_bytes())
}

fn cmp_nat(a: &Nat, b: &Nat) -> Ordering {
    a.cmp(b)
}

/// `Lean.Server.Watchdog.parseParams paramType params` (IO).
#[lean_obj::lean_export("Lean.Server.Watchdog.parseParams", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn parse_params(inst: FromJson<Obj>, params: Json) -> Result<Obj, IoError> {
    let r = Except::<LString, Obj>::from_obj(
        Closure::from_obj(inst.into_obj()).apply1(params.clone().into_obj()),
    );
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0: inner } => {
            let c = crate::data::data::json::compress(params);
            Err(IoError::user_error(LString::new(&format!(
                "Got param with wrong structure: {}\n{}",
                c.as_str(),
                inner.as_str()
            ))))
        }
        _ => unreachable!(),
    }
}

// ---------------------------------------------------------------------------------------------
// `RequestQueueMap`.

fn empty_queue_map() -> RequestQueueMap {
    RequestQueueMap::mk(Nat::small(0), TreeMap::empty(), TreeMap::empty())
}

/// `Lean.Server.Watchdog.RequestQueueMap.enqueue m req`.
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestQueueMap.enqueue")]
pub fn request_queue_map_enqueue(m: RequestQueueMap, req: Req) -> RequestQueueMap {
    let i = m.i().clone();
    let id = req.id().clone();
    let reqs = m
        .reqs()
        .clone()
        .insert(cmp_id, id.clone(), Prod::new(i.clone(), req.clone()));
    let queue = m
        .queue()
        .clone()
        .insert(cmp_nat, i.clone(), Prod::new(id, req));
    RequestQueueMap::mk(i.add(&Nat::small(1)), reqs, queue)
}

/// `Lean.Server.Watchdog.RequestQueueMap.erase m id`.
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestQueueMap.erase")]
pub fn request_queue_map_erase(m: RequestQueueMap, id: RequestID) -> RequestQueueMap {
    let Some(entry) = m.reqs().get(cmp_id, &id).cloned() else {
        return m;
    };
    let i = entry.view().0.clone();
    let reqs = m.reqs().clone().erase(cmp_id, &id);
    let queue = m.queue().clone().erase(cmp_nat, &i);
    m.with_reqs(reqs).with_queue(queue)
}

/// `Lean.Server.Watchdog.RequestQueueMap.get? m id`.
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestQueueMap.get?")]
pub fn request_queue_map_get_q(m: RequestQueueMap, id: RequestID) -> LOption<Req> {
    LOption::from_option(m.reqs().get(cmp_id, &id).map(|e| e.view().1.clone()))
}

/// `Lean.Server.Watchdog.RequestQueueMap.contains m id`.
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestQueueMap.contains", boxed)]
pub fn request_queue_map_contains(m: RequestQueueMap, id: RequestID) -> bool {
    m.reqs().contains(cmp_id, &id)
}

/// The queued requests of `m` in queue order (`ForIn RequestQueueMap`).
fn queue_entries(m: &RequestQueueMap) -> Vec<(RequestID, Req)> {
    m.queue().foldl(Vec::new(), |mut acc, _, v| {
        let (id, req) = v.view();
        acc.push((id.clone(), req.clone()));
        acc
    })
}

// ---------------------------------------------------------------------------------------------
// `RequestData`.

/// `Lean.Server.Watchdog.RequestData.clearWorkerRequestData d uri`: the document's queued
/// requests forgotten.
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestData.clearWorkerRequestData", boxed)]
pub fn request_data_clear_worker_request_data(d: RequestData, uri: &LString) -> RequestData {
    let Some(request_queue) = d.request_queues().get(cmp_str, uri).cloned() else {
        return d;
    };
    let mut uri_by_request = d.uri_by_request().clone();
    for (id, _) in queue_entries(&request_queue) {
        uri_by_request = uri_by_request.erase(cmp_id, &id);
    }
    let request_queues = d.request_queues().clone().erase(cmp_str, uri);
    RequestData::mk(request_queues, uri_by_request)
}

/// `Lean.Server.Watchdog.RequestData.enqueue d uri req`.
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestData.enqueue")]
pub fn request_data_enqueue(d: RequestData, uri: LString, req: Req) -> RequestData {
    // `requestQueues.insertIfNew uri ∅ |>.modify uri (·.enqueue req)`.
    let queues = d.request_queues().clone();
    let q = queues
        .get(cmp_str, &uri)
        .cloned()
        .unwrap_or_else(empty_queue_map);
    let id = req.id().clone();
    let queues = queues.insert(cmp_str, uri.clone(), request_queue_map_enqueue(q, req));
    let uri_by_request = d.uri_by_request().clone().insert(cmp_id, id, uri);
    RequestData::mk(queues, uri_by_request)
}

/// `Lean.Server.Watchdog.RequestData.erase d uri id`.
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestData.erase")]
pub fn request_data_erase(d: RequestData, uri: LString, id: RequestID) -> RequestData {
    let queues = d.request_queues().clone();
    let queues = match queues.get(cmp_str, &uri).cloned() {
        Some(q) => queues.insert(cmp_str, uri, request_queue_map_erase(q, id.clone())),
        None => queues,
    };
    let uri_by_request = d.uri_by_request().clone().erase(cmp_id, &id);
    RequestData::mk(queues, uri_by_request)
}

/// `Lean.Server.Watchdog.RequestData.contains d uri id`.
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestData.contains", boxed)]
pub fn request_data_contains(d: RequestData, uri: &LString, id: RequestID) -> bool {
    match d.uri_by_request().get(cmp_id, &id) {
        Some(uri2) => uri.as_bytes() == uri2.as_bytes(),
        None => false,
    }
}

/// `Lean.Server.Watchdog.RequestData.getUri? d id`.
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestData.getUri?")]
pub fn request_data_get_uri_q(d: RequestData, id: RequestID) -> LOption<LString> {
    LOption::from_option(d.uri_by_request().get(cmp_id, &id).cloned())
}

/// `Lean.Server.Watchdog.RequestData.getRequest? d uri id`.
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestData.getRequest?", boxed)]
pub fn request_data_get_request_q(d: &RequestData, uri: &LString, id: RequestID) -> LOption<Req> {
    match d.request_queues().get(cmp_str, uri) {
        Some(q) => request_queue_map_get_q(q.clone(), id),
        None => LOption::none(),
    }
}

/// `Lean.Server.Watchdog.RequestData.getRequestQueue d uri`.
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestData.getRequestQueue", boxed)]
pub fn request_data_get_request_queue(d: &RequestData, uri: &LString) -> RequestQueueMap {
    d.request_queues()
        .get(cmp_str, uri)
        .cloned()
        .unwrap_or_else(empty_queue_map)
}

// ---------------------------------------------------------------------------------------------
// `RequestDataMutex`.

/// `Lean.Server.Watchdog.RequestDataMutex.new` (BaseIO).
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestDataMutex.new", world, boxed)]
pub fn request_data_mutex_new() -> Mutex<RequestData> {
    ::lean_obj::retype(slean_init::system::lean_std::sync::mutex::mutex_new(
        ::lean_obj::retype(RequestData::mk(TreeMap::empty(), TreeMap::empty())),
    ))
}

/// `Lean.Server.Watchdog.RequestDataMutex.clearWorkerRequestData m uri` (BaseIO).
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.RequestDataMutex.clearWorkerRequestData",
    world,
    boxed
)]
pub fn request_data_mutex_clear_worker_request_data(m: Mutex<RequestData>, uri: LString) {
    atomically(&m, |r| {
        r.modify(|d| request_data_clear_worker_request_data(d, &uri))
    })
}

/// `Lean.Server.Watchdog.RequestDataMutex.enqueue m uri req` (BaseIO).
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestDataMutex.enqueue", world, boxed)]
pub fn request_data_mutex_enqueue(m: Mutex<RequestData>, uri: LString, req: Req) {
    atomically(&m, |r| r.modify(|d| request_data_enqueue(d, uri, req)))
}

/// `Lean.Server.Watchdog.RequestDataMutex.erase m uri id` (BaseIO).
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestDataMutex.erase", world, boxed)]
pub fn request_data_mutex_erase(m: Mutex<RequestData>, uri: LString, id: RequestID) {
    atomically(&m, |r| r.modify(|d| request_data_erase(d, uri, id)))
}

/// `Lean.Server.Watchdog.RequestDataMutex.contains m uri id` (BaseIO).
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestDataMutex.contains", world, boxed)]
pub fn request_data_mutex_contains(m: Mutex<RequestData>, uri: LString, id: RequestID) -> bool {
    atomically(&m, |r| request_data_contains(r.get(), &uri, id))
}

/// `Lean.Server.Watchdog.RequestDataMutex.getUri? m id` (BaseIO).
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestDataMutex.getUri?", world, boxed)]
pub fn request_data_mutex_get_uri_q(m: Mutex<RequestData>, id: RequestID) -> LOption<LString> {
    atomically(&m, |r| request_data_get_uri_q(r.get(), id))
}

/// `Lean.Server.Watchdog.RequestDataMutex.getRequestQueue m uri` (BaseIO).
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestDataMutex.getRequestQueue", world, boxed)]
pub fn request_data_mutex_get_request_queue(
    m: Mutex<RequestData>,
    uri: LString,
) -> RequestQueueMap {
    atomically(&m, |r| request_data_get_request_queue(&r.get(), &uri))
}

// ---------------------------------------------------------------------------------------------
// `FileWorker`.

/// `Lean.Server.Watchdog.FileWorker.stdin fw`: `FS.Stream.ofHandle fw.proc.stdin`.
#[lean_obj::lean_export("Lean.Server.Watchdog.FileWorker.stdin")]
pub fn file_worker_stdin(fw: FileWorker) -> Stream {
    slean_init::system::init::system::io::of_handle(fw.proc().stdin().clone())
}

/// `Lean.Server.Watchdog.FileWorker.stdout fw`.
#[lean_obj::lean_export("Lean.Server.Watchdog.FileWorker.stdout")]
pub fn file_worker_stdout(fw: FileWorker) -> Stream {
    slean_init::system::init::system::io::of_handle(fw.proc().stdout().clone())
}

/// `Lean.Server.Watchdog.FileWorker.waitForProc fw` (IO): the worker's exit code, waited for once.
#[lean_obj::lean_export("Lean.Server.Watchdog.FileWorker.waitForProc", io, boxed)]
pub fn file_worker_wait_for_proc(fw: FileWorker) -> Result<u32, IoError> {
    atomically(fw.exit_code(), |r| match r.get().get() {
        Some(code) => Ok(code.get()),
        None => {
            let code = lean_types::externs::init::system::io::child_wait(&worker_cfg(), fw.proc())?;
            r.set(LOption::some(lean_types::Boxed::new(code)));
            Ok(code)
        }
    })
}

/// `Lean.Server.Watchdog.FileWorker.killProcAndWait fw` (IO).
#[lean_obj::lean_export("Lean.Server.Watchdog.FileWorker.killProcAndWait", io, boxed)]
pub fn file_worker_kill_proc_and_wait(fw: FileWorker) -> Result<u32, IoError> {
    atomically(fw.exit_code(), |r| match r.get().get() {
        // The process is already dead.
        Some(code) => Ok(code.get()),
        None => {
            kill_child(&worker_cfg(), fw.proc())?;
            let code = lean_types::externs::init::system::io::child_wait(&worker_cfg(), fw.proc())?;
            r.set(LOption::some(lean_types::Boxed::new(code)));
            Ok(code)
        }
    })
}

/// `workerCfg` (its value; the configuration is erased in the process calls).
/// `Lean.Server.Watchdog.workerCfg`: piped stdin and stdout; the workers' stderr goes through to the editor.
#[lean_obj::lean_export("Lean.Server.Watchdog.workerCfg", module = "Lean.Server.Watchdog")]
pub fn worker_cfg() -> lean_types::init::system::io::StdioConfig {
    use lean_types::init::system::io::{Stdio, StdioConfig};
    StdioConfig::mk(Stdio::Piped, Stdio::Piped, Stdio::Inherit)
}

// ---------------------------------------------------------------------------------------------
// Import data, server requests and references.

type UriSet = lean_types::lean_std::data::tree_set::basic::TreeSet<LString>;

/// `Lean.Server.Watchdog.ImportData.update d uri imports`: `uri`'s imports replaced, the
/// importers of the added and removed ones updated.
#[lean_obj::lean_export("Lean.Server.Watchdog.ImportData.update")]
pub fn import_data_update(
    d: lean_types::lean::server::watchdog::ImportData,
    uri: LString,
    imports: UriSet,
) -> lean_types::lean::server::watchdog::ImportData {
    use slean_rt::containers::tree_set::TreeSetExt;
    let old_imports = d
        .imports()
        .get(cmp_str, &uri)
        .cloned()
        .unwrap_or_else(UriSet::empty);
    // `oldImports.eraseMany imports`, `imports.eraseMany oldImports`.
    let removed = imports.foldl(old_imports.clone(), |acc, k| acc.erase(cmp_str, k));
    let added = old_imports.foldl(imports.clone(), |acc, k| acc.erase(cmp_str, k));
    let mut imported_by = d.imported_by().clone();
    for removed_import in removed.foldl(Vec::new(), |mut v, k| {
        v.push(k.clone());
        v
    }) {
        // `importedBy.get! removedImport |>.erase uri`.
        let set = match imported_by.get(cmp_str, &removed_import) {
            Some(s) => s.clone(),
            None => {
                let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                    &LString::new("Std.Data.DTreeMap.Internal.Queries"),
                    &LString::new("Std.DTreeMap.Internal.Impl.Const.get!"),
                    Nat::small(227),
                    Nat::small(13),
                    &LString::new("Key is not present in map"),
                );
                lean_types::externs::init::prelude::panic_core::<UriSet>(
                    &lean_types::init::prelude::Inhabited::from_obj(UriSet::empty().into_obj()),
                    msg,
                )
            }
        };
        let set = set.erase(cmp_str, &uri);
        imported_by = if set.is_empty() {
            imported_by.erase(cmp_str, &removed_import)
        } else {
            imported_by.insert(cmp_str, removed_import, set)
        };
    }
    for added_import in added.foldl(Vec::new(), |mut v, k| {
        v.push(k.clone());
        v
    }) {
        let set = imported_by
            .get(cmp_str, &added_import)
            .cloned()
            .unwrap_or_else(UriSet::empty)
            .insert(cmp_str, uri.clone());
        imported_by = imported_by.insert(cmp_str, added_import, set);
    }
    let new_imports = if imports.is_empty() {
        d.imports().clone().erase(cmp_str, &uri)
    } else {
        d.imports().clone().insert(cmp_str, uri, imports)
    };
    lean_types::lean::server::watchdog::ImportData::mk(new_imports, imported_by)
}

/// `Lean.Server.Watchdog.ImportData.eraseImportsOf d uri`.
#[lean_obj::lean_export("Lean.Server.Watchdog.ImportData.eraseImportsOf")]
pub fn import_data_erase_imports_of(
    d: lean_types::lean::server::watchdog::ImportData,
    uri: LString,
) -> lean_types::lean::server::watchdog::ImportData {
    use slean_rt::containers::tree_set::TreeSetExt;
    import_data_update(d, uri, UriSet::empty())
}

/// `(n : RequestID)` for a natural number (`.num (JsonNumber.fromNat n)`).
fn request_id_of_nat(n: Nat) -> RequestID {
    RequestID::num(crate::data::data::json::from_nat(n))
}

/// `Lean.Server.Watchdog.ServerRequestData.trackOutboundRequest data sourceUri localID`: a fresh
/// global id for a worker's request to the client.
#[lean_obj::lean_export("Lean.Server.Watchdog.ServerRequestData.trackOutboundRequest")]
pub fn server_request_data_track_outbound_request(
    data: lean_types::lean::server::watchdog::ServerRequestData,
    source_uri: LString,
    local_id: RequestID,
) -> Prod<RequestID, lean_types::lean::server::watchdog::ServerRequestData> {
    let global_id = data.fresh_server_request_id().clone();
    let pending = data.pending_server_requests().clone().insert(
        cmp_id,
        request_id_of_nat(global_id.clone()),
        lean_types::lean::server::watchdog::RequestIDTranslation::mk(source_uri, local_id),
    );
    let data = lean_types::lean::server::watchdog::ServerRequestData::mk(
        pending,
        global_id.add(&Nat::small(1)),
    );
    Prod::new(request_id_of_nat(global_id), data)
}

/// `Lean.Server.Watchdog.ServerRequestData.translateInboundResponse data globalID`.
#[lean_obj::lean_export("Lean.Server.Watchdog.ServerRequestData.translateInboundResponse")]
pub fn server_request_data_translate_inbound_response(
    data: lean_types::lean::server::watchdog::ServerRequestData,
    global_id: RequestID,
) -> Prod<
    LOption<lean_types::lean::server::watchdog::RequestIDTranslation>,
    lean_types::lean::server::watchdog::ServerRequestData,
> {
    let translation = data
        .pending_server_requests()
        .get(cmp_id, &global_id)
        .cloned();
    let pending = data
        .pending_server_requests()
        .clone()
        .erase(cmp_id, &global_id);
    Prod::new(
        LOption::from_option(translation),
        data.with_pending_server_requests(pending),
    )
}

type ReferenceData = lean_types::lean::server::watchdog::ReferenceData;

/// `References.empty`: no ileans, no workers.
fn references_empty() -> lean_types::lean::server::references::References {
    lean_types::lean::server::references::References::mk(TreeMap::empty(), TreeMap::empty())
}

/// `Lean.Server.Watchdog.ReferenceData.modifyReferences rd f`: `f` on the references, taken out
/// first so that `f` can update them in place.
#[lean_obj::lean_export("Lean.Server.Watchdog.ReferenceData.modifyReferences")]
pub fn reference_data_modify_references(rd: ReferenceData, f: Obj) -> ReferenceData {
    let refs = rd.references().clone();
    let rd = rd.with_references(references_empty());
    let refs = lean_types::lean::server::references::References::from_obj(
        Closure::from_obj(f).apply1(refs.into_obj()),
    );
    rd.with_references(refs)
}

/// `Lean.Server.Watchdog.ReferenceData.modifyPendingWaitForILeanRequests rd f`.
#[lean_obj::lean_export("Lean.Server.Watchdog.ReferenceData.modifyPendingWaitForILeanRequests")]
pub fn reference_data_modify_pending_wait_for_i_lean_requests(
    rd: ReferenceData,
    f: Obj,
) -> ReferenceData {
    let pending = rd.pending_wait_for_i_lean_requests().clone();
    let rd = rd.with_pending_wait_for_i_lean_requests(lean_obj::LArray::new());
    let pending = lean_obj::LArray::from_obj(Closure::from_obj(f).apply1(pending.into_obj()));
    rd.with_pending_wait_for_i_lean_requests(pending)
}

/// `Lean.Server.Watchdog.ReferenceData.modifyFinalizedWorkerILeanVersions rd f`.
#[lean_obj::lean_export("Lean.Server.Watchdog.ReferenceData.modifyFinalizedWorkerILeanVersions")]
pub fn reference_data_modify_finalized_worker_i_lean_versions(
    rd: ReferenceData,
    f: Obj,
) -> ReferenceData {
    let finalized = rd.finalized_worker_i_lean_versions().clone();
    let rd = rd.with_finalized_worker_i_lean_versions(TreeMap::empty());
    let finalized = TreeMap::from_obj(Closure::from_obj(f).apply1(finalized.into_obj()));
    rd.with_finalized_worker_i_lean_versions(finalized)
}

// ---------------------------------------------------------------------------------------------
// `ServerM`.

use lean_types::lean::data::json_rpc::{ErrorCode, Message, MessageApi};
use lean_types::lean::data::lsp::internal::{LeanILeanHeaderSetupInfoParams, LeanIleanInfoParams};
use lean_types::lean::server::references::References;
use lean_types::lean::server::watchdog::{ServerContext, WaitForILeanRequest, WorkerState};

type FileWorkers = TreeMap<LString, FileWorker>;

fn file_workers_ref(ctx: &ServerContext) -> lean_obj::monad::LeanRef<FileWorkers> {
    lean_obj::monad::LeanRef::new(ctx.file_workers_ref().clone())
        .expect("fileWorkersRef is an IO.Ref")
}

/// The log channel, when logging is on: `logChan.sync.send m`.
fn log_message(ctx: &ServerContext, m: lean_types::lean::server::watchdog::LogMsg) {
    if let Some(ch) = ctx.log_data().chan_q().get() {
        let fw = crate::server::server::file_worker::channel_sync(ch);
        let _ = crate::server::server::file_worker::channel_sync_send(fw, m);
    }
}

/// `Lean.Server.Watchdog.readMessage` (ServerM): the next client message, logged.
#[lean_obj::lean_export("Lean.Server.Watchdog.readMessage", io, boxed)]
pub fn read_message(ctx: &ServerContext) -> Result<Message, IoError> {
    use lean_types::lean::server::watchdog::{LogMsg, LogMsgApi as _};
    let msg = crate::data::data::stream_io::read_lsp_message(ctx.h_in().clone())?;
    log_message(
        ctx,
        LogMsg::deserialized(
            lean_types::lean::data::json_rpc::MessageDirection::ClientToServer,
            msg.clone(),
        ),
    );
    Ok(msg)
}

/// `Lean.Server.Watchdog.writeMessage msg` (ServerM): the message logged and written to the client.
#[lean_obj::lean_export("Lean.Server.Watchdog.writeMessage", io, boxed, types(ret = "()"))]
pub fn write_message(msg: Message, ctx: &ServerContext) -> Result<Obj, IoError> {
    use lean_types::lean::server::watchdog::{LogMsg, LogMsgApi as _};
    log_message(
        ctx,
        LogMsg::deserialized(
            lean_types::lean::data::json_rpc::MessageDirection::ServerToClient,
            msg.clone(),
        ),
    );
    crate::data::data::stream_io::write_lsp_message(ctx.h_out().clone(), msg)
}

/// `{ id, code, message : ResponseError Unit }` as a message.
fn response_error(id: RequestID, code: ErrorCode, message: LString) -> Message {
    Message::response_error(id, code, message, LOption::none())
}

/// `Lean.Server.Watchdog.updateFileWorkers val` (ServerM).
#[lean_obj::lean_export("Lean.Server.Watchdog.updateFileWorkers", io, boxed, types(ret = "()"))]
pub fn update_file_workers(val: FileWorker, ctx: &ServerContext) -> Result<Obj, IoError> {
    let uri = val.doc().uri().clone();
    file_workers_ref(ctx).modify(|fws| fws.insert(cmp_str, uri, val));
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.getReferences` (ServerM).
#[lean_obj::lean_export("Lean.Server.Watchdog.getReferences", io, boxed)]
pub fn get_references(ctx: &ServerContext) -> Result<References, IoError> {
    Ok(atomically(ctx.reference_data(), |r| {
        r.get().references().clone()
    }))
}

/// `Lean.Server.Watchdog.modifyReferences f` (ServerM).
#[lean_obj::lean_export("Lean.Server.Watchdog.modifyReferences", io, boxed, types(ret = "()"))]
pub fn watchdog_modify_references(f: Obj, ctx: &ServerContext) -> Result<Obj, IoError> {
    atomically(ctx.reference_data(), |r| {
        r.modify(|rd| reference_data_modify_references(rd, f))
    });
    Ok(Obj::boxed(0))
}

/// `rd.modifyReferencesM (m := IO) f` under the reference data's mutex.
fn modify_references_io_with(
    ctx: &ServerContext,
    f: impl FnOnce(References) -> Result<References, IoError>,
) -> Result<(), IoError> {
    atomically(ctx.reference_data(), |r| {
        let rd = r.get();
        let refs = rd.references().clone();
        let rd = rd.with_references(references_empty());
        let refs = f(refs)?;
        r.set(rd.with_references(refs));
        Ok(())
    })
}

/// `Lean.Server.Watchdog.modifyReferencesIO f` (ServerM).
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.modifyReferencesIO",
    io,
    boxed,
    types(ret = "()")
)]
pub fn modify_references_io(f: Obj, ctx: &ServerContext) -> Result<Obj, IoError> {
    modify_references_io_with(ctx, |refs| {
        crate::server::support::run_io(&f, vec![refs.into_obj()])
            .map(References::from_obj)
            .map_err(IoError::from_obj)
    })?;
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.getFileWorker? uri` (ServerM).
#[lean_obj::lean_export("Lean.Server.Watchdog.getFileWorker?", io, boxed)]
pub fn get_file_worker_q(
    uri: &LString,
    ctx: &ServerContext,
) -> Result<LOption<FileWorker>, IoError> {
    Ok(LOption::from_option(
        file_workers_ref(ctx).get().get(cmp_str, uri).cloned(),
    ))
}

/// `Lean.Server.Watchdog.fileWorkerExists uri` (ServerM).
#[lean_obj::lean_export("Lean.Server.Watchdog.fileWorkerExists", io, boxed)]
pub fn file_worker_exists(uri: &LString, ctx: &ServerContext) -> Result<bool, IoError> {
    Ok(get_file_worker_q(uri, ctx)?.get().is_some())
}

/// `Lean.Server.Watchdog.eraseFileWorker uri` (ServerM): the worker forgotten with its imports,
/// references and pending `$/lean/waitForILeans` requests (answered `contentModified`).
#[lean_obj::lean_export("Lean.Server.Watchdog.eraseFileWorker", io, boxed, types(ret = "()"))]
pub fn erase_file_worker(uri: LString, ctx: &ServerContext) -> Result<Obj, IoError> {
    let import_data =
        lean_obj::monad::LeanRef::<lean_types::lean::server::watchdog::ImportData>::new(
            ctx.import_data().clone(),
        )
        .expect("importData is an IO.Ref");
    import_data.modify(|d| import_data_erase_imports_of(d, uri.clone()));
    let mut module = None;
    file_workers_ref(ctx).modify(|fws| {
        module = fws.get(cmp_str, &uri).map(|fw| fw.doc().r#mod().clone());
        fws.erase(cmp_str, &uri)
    });
    let Some(module) = module else {
        return Ok(Obj::boxed(0));
    };
    atomically(ctx.reference_data(), |r| {
        let mut pending: Vec<WaitForILeanRequest> = Vec::new();
        r.modify(|rd| {
            let refs = rd.references().clone();
            let rd = rd.with_references(references_empty());
            let rd = rd.with_references(
                crate::server::server::references::references_remove_worker_refs(refs, &module),
            );
            let (p, rest): (Vec<_>, Vec<_>) = rd
                .pending_wait_for_i_lean_requests()
                .iter()
                .cloned()
                .partition(|w| w.uri().as_bytes() == uri.as_bytes());
            pending = p;
            let rd = rd.with_pending_wait_for_i_lean_requests(lean_obj::LArray::from_vec(rest));
            let finalized = rd.finalized_worker_i_lean_versions().clone();
            let rd = rd.with_finalized_worker_i_lean_versions(TreeMap::empty());
            rd.with_finalized_worker_i_lean_versions(finalized.erase(cmp_str, &uri))
        });
        for w in pending {
            write_message(
                response_error(
                    w.id().clone(),
                    ErrorCode::ContentModified,
                    LString::new(&format!(
                        "The file worker for {} has been terminated.",
                        uri.as_str()
                    )),
                ),
                ctx,
            )?;
        }
        Ok(Obj::boxed(0))
    })
}

/// `Lean.Server.Watchdog.setWorkerState fw s` (ServerM).
#[lean_obj::lean_export("Lean.Server.Watchdog.setWorkerState", io, boxed, repr(x1 = u8), types(ret = "()"))]
pub fn set_worker_state(
    fw: FileWorker,
    s: WorkerState,
    _ctx: &ServerContext,
) -> Result<Obj, IoError> {
    atomically(fw.state(), |r| r.set(lean_types::Boxed::new(s)));
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.getWorkerState fw` (ServerM).
#[lean_obj::lean_export("Lean.Server.Watchdog.getWorkerState", io, boxed, ret_repr = u8)]
pub fn get_worker_state(fw: FileWorker, _ctx: &ServerContext) -> Result<WorkerState, IoError> {
    Ok(atomically(fw.state(), |r| r.get().get()))
}

/// `Lean.Server.Watchdog.errorPendingRequests uri code msg` (ServerM): the document's queued
/// requests answered with an error.
#[lean_obj::lean_export("Lean.Server.Watchdog.errorPendingRequests", io, boxed, repr(x1 = u8), types(ret = "()"))]
pub fn error_pending_requests(
    uri: LString,
    code: ErrorCode,
    msg: LString,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let pending = atomically(ctx.request_data(), |r| {
        let d = r.get();
        let pending = request_data_get_request_queue(&d, &uri);
        r.set(request_data_clear_worker_request_data(d, &uri));
        pending
    });
    for (id, _) in queue_entries(&pending) {
        write_message(response_error(id, code, msg.clone()), ctx)?;
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.eraseGetPendingRequest uri id` (ServerM).
#[lean_obj::lean_export("Lean.Server.Watchdog.eraseGetPendingRequest", io, boxed)]
pub fn erase_get_pending_request(
    uri: LString,
    id: RequestID,
    ctx: &ServerContext,
) -> Result<LOption<Req>, IoError> {
    Ok(atomically(ctx.request_data(), |r| {
        let d = r.get();
        let req = request_data_get_request_q(&d, &uri, id.clone());
        r.set(request_data_erase(d, uri, id));
        req
    }))
}

/// `Lean.Server.Watchdog.erasePendingRequest uri id` (ServerM).
#[lean_obj::lean_export("Lean.Server.Watchdog.erasePendingRequest", io, boxed)]
pub fn erase_pending_request(
    uri: LString,
    id: RequestID,
    ctx: &ServerContext,
) -> Result<bool, IoError> {
    Ok(erase_get_pending_request(uri, id, ctx)?.get().is_some())
}

/// `Lean.Server.Watchdog.handleILeanHeaderSetupInfo fw params` (ServerM).
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.handleILeanHeaderSetupInfo",
    io,
    boxed,
    types(ret = "()")
)]
pub fn handle_i_lean_header_setup_info(
    fw: FileWorker,
    params: LeanILeanHeaderSetupInfoParams,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let module = fw.doc().r#mod().clone();
    let uri = fw.doc().uri().clone();
    modify_references_io_with(ctx, |refs| {
        crate::server::server::references::references_update_worker_setup_info(
            refs,
            module,
            uri,
            params.version().clone(),
            params.direct_imports(),
            params.is_setup_failure(),
        )
    })?;
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.handleIleanInfoUpdate fw params` (ServerM).
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.handleIleanInfoUpdate",
    io,
    boxed,
    types(ret = "()")
)]
pub fn handle_ilean_info_update(
    fw: FileWorker,
    params: LeanIleanInfoParams,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let module = fw.doc().r#mod().clone();
    let uri = fw.doc().uri().clone();
    modify_references_io_with(ctx, |refs| {
        crate::server::server::references::references_update_worker_refs(
            refs,
            module,
            uri,
            params.version().clone(),
            params.references().clone(),
            params.decls().clone(),
        )
    })?;
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.handleIleanInfoFinal fw params` (ServerM): the worker's final
/// references, answering the `$/lean/waitForILeans` requests they satisfy.
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.handleIleanInfoFinal",
    io,
    boxed,
    types(ret = "()")
)]
pub fn handle_ilean_info_final(
    fw: FileWorker,
    params: LeanIleanInfoParams,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let module = fw.doc().r#mod().clone();
    let uri = fw.doc().uri().clone();
    atomically(ctx.reference_data(), |r| {
        let rd = r.get();
        let refs = rd.references().clone();
        let rd = rd.with_references(references_empty());
        let refs = crate::server::server::references::references_finalize_worker_refs(
            refs,
            module,
            uri.clone(),
            params.version().clone(),
            params.references().clone(),
            params.decls().clone(),
        )?;
        let rd = rd.with_references(refs);
        let (pending, rest): (Vec<_>, Vec<_>) = rd
            .pending_wait_for_i_lean_requests()
            .iter()
            .cloned()
            .partition(|w| w.uri().as_bytes() == uri.as_bytes());
        let rd = rd.with_pending_wait_for_i_lean_requests(lean_obj::LArray::from_vec(rest));
        let finalized = rd.finalized_worker_i_lean_versions().clone();
        let rd = rd.with_finalized_worker_i_lean_versions(TreeMap::empty());
        let rd = rd.with_finalized_worker_i_lean_versions(finalized.insert(
            cmp_str,
            uri.clone(),
            params.version().clone(),
        ));
        r.set(rd);
        for w in pending {
            if w.uri().as_bytes() == uri.as_bytes() && w.version() <= params.version() {
                let to_json =
                    crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_WAIT_FOR_I_LEANS
                        .get()
                        .clone();
                let j = Json::from_obj(Closure::from_obj(to_json.into_obj()).apply1(Obj::boxed(0)));
                write_message(Message::response(w.id().clone(), j), ctx)?;
            }
        }
        Ok(Obj::boxed(0))
    })
}

// ---------------------------------------------------------------------------------------------
// Module queries, definitions and responses.

use lean_types::init::data::ord::basic::Ordering as LOrdering;
use lean_types::init::prelude::Name;
use lean_types::lean::data::lsp::internal::{LeanModuleQuery, OpenNamespaceView};
use lean_types::lean::server::watchdog::{ModuleQueryMatch, ModuleQueryMatchScore};

/// `Lean.Server.Watchdog.ModuleQueryMatchScore.compare ms1 ms2`: exact matches first, then the
/// score (equal within `0.0001`).
#[lean_obj::lean_export("Lean.Server.Watchdog.ModuleQueryMatchScore.compare", boxed, ret_repr = u8)]
pub fn module_query_match_score_compare(
    ms1: &ModuleQueryMatchScore,
    ms2: &ModuleQueryMatchScore,
) -> LOrdering {
    let (e1, s1) = (ms1.is_exact_match(), ms1.score());
    let (e2, s2) = (ms2.is_exact_match(), ms2.score());
    if e1 && !e2 {
        LOrdering::Gt
    } else if !e1 && e2 {
        LOrdering::Lt
    } else {
        let d = s1 - s2;
        if d >= 0.0001 {
            LOrdering::Gt
        } else if d <= -0.0001 {
            LOrdering::Lt
        } else {
            LOrdering::Eq
        }
    }
}

/// `Lean.Server.Watchdog.ModuleQueryMatch.fastCompare m1 m2`: the score, then the shorter name.
#[lean_obj::lean_export("Lean.Server.Watchdog.ModuleQueryMatch.fastCompare", boxed, ret_repr = u8)]
pub fn module_query_match_fast_compare(m1: &ModuleQueryMatch, m2: &ModuleQueryMatch) -> LOrdering {
    let r = module_query_match_score_compare(
        m1.to_module_query_match_score(),
        m2.to_module_query_match_score(),
    );
    if r != LOrdering::Eq {
        return r;
    }
    let (l1, l2) = (
        m1.decl_as_string().as_str().chars().count(),
        m2.decl_as_string().as_str().chars().count(),
    );
    match l2.cmp(&l1) {
        Ordering::Less => LOrdering::Lt,
        Ordering::Equal => LOrdering::Eq,
        Ordering::Greater => LOrdering::Gt,
    }
}

/// `Lean.Server.Watchdog.ModuleQueryMatch.compare m1 m2`: a declaration whose name is a suffix of
/// the other's is better.
#[lean_obj::lean_export("Lean.Server.Watchdog.ModuleQueryMatch.compare", boxed, ret_repr = u8)]
pub fn module_query_match_compare(m1: &ModuleQueryMatch, m2: &ModuleQueryMatch) -> LOrdering {
    let (d1, d2) = (m1.decl(), m2.decl());
    if crate::data::data::name::is_suffix_of(d2, d1) {
        LOrdering::Lt
    } else if crate::data::data::name::is_suffix_of(d1, d2) {
        LOrdering::Gt
    } else {
        module_query_match_fast_compare(m1, m2)
    }
}

/// `Lean.Server.Watchdog.matchAgainstQuery? query decl`: how well `decl` (or its names under the
/// query's open namespaces) matches the query.
#[lean_obj::lean_export("Lean.Server.Watchdog.matchAgainstQuery?", boxed)]
pub fn match_against_query_q(query: &LeanModuleQuery, decl: Name) -> LOption<ModuleQueryMatch> {
    if crate::core::private_name::is_private_name(&decl) {
        return LOption::none();
    }
    let mut best = match_against_query_match_decl_q(
        query,
        decl.clone(),
        &crate::server::support::name_to_string(&decl),
    );
    for open_namespace in query.open_namespaces().iter() {
        match open_namespace.view() {
            OpenNamespaceView::AllExcept {
                namespace,
                exceptions,
            } => {
                if exceptions.iter().any(|e| *e == decl) {
                    continue;
                }
                if !crate::data::data::name::is_prefix_of(namespace, &decl) {
                    continue;
                }
                let namespaced = slean_init::core_data::init::meta::defs::name_replace_prefix(
                    decl.clone(),
                    namespace,
                    &Name::anonymous(),
                );
                let m = match_against_query_match_decl_q(
                    query,
                    decl.clone(),
                    &crate::server::support::name_to_string(&namespaced),
                );
                best = match_against_query_choose_best_match_q(&best, &m);
            }
            OpenNamespaceView::Renamed { from, to } => {
                if decl != *from {
                    continue;
                }
                let m = match_against_query_match_decl_q(
                    query,
                    decl.clone(),
                    &crate::server::support::name_to_string(to),
                );
                best = match_against_query_choose_best_match_q(&best, &m);
            }
            _ => unreachable!(),
        }
    }
    best
}

/// `matchAgainstQuery?.matchDecl? decl identifier`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Watchdog.0.Lean.Server.Watchdog.matchAgainstQuery?.matchDecl?",
    boxed
)]
pub fn match_against_query_match_decl_q(
    query: &LeanModuleQuery,
    decl: Name,
    identifier: &LString,
) -> LOption<ModuleQueryMatch> {
    let decl_as_string = crate::server::support::name_to_string(&decl);
    if identifier.as_bytes() == query.identifier().as_bytes() {
        return LOption::some(ModuleQueryMatch::mk(
            ModuleQueryMatchScore::mk(true, 1.0),
            decl,
            decl_as_string,
        ));
    }
    match crate::data::data::fuzzy_matching::fuzzy_match_score_with_threshold_q(
        query.identifier(),
        identifier,
        0.2,
    )
    .get()
    {
        Some(score) => LOption::some(ModuleQueryMatch::mk(
            ModuleQueryMatchScore::mk(false, score.get()),
            decl,
            decl_as_string,
        )),
        None => LOption::none(),
    }
}

/// `matchAgainstQuery?.chooseBestMatch? m1? m2?`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Watchdog.0.Lean.Server.Watchdog.matchAgainstQuery?.chooseBestMatch?",
    boxed
)]
pub fn match_against_query_choose_best_match_q(
    a: &LOption<ModuleQueryMatch>,
    b: &LOption<ModuleQueryMatch>,
) -> LOption<ModuleQueryMatch> {
    match (a.get(), b.get()) {
        (None, None) => LOption::none(),
        (None, Some(m)) | (Some(m), None) => LOption::some(m.clone()),
        (Some(m1), Some(m2)) => {
            if module_query_match_compare(m1, m2) == LOrdering::Lt {
                LOption::some(m2.clone())
            } else {
                LOption::some(m1.clone())
            }
        }
    }
}

/// `Lean.Server.Watchdog.handleImportClosure fw params` (ServerM).
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.handleImportClosure",
    io,
    boxed,
    types(ret = "()")
)]
pub fn handle_import_closure(
    fw: FileWorker,
    params: lean_types::lean::data::lsp::internal::LeanImportClosureParams,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    use slean_rt::containers::tree_set::TreeSetExt;
    let import_data =
        lean_obj::monad::LeanRef::<lean_types::lean::server::watchdog::ImportData>::new(
            ctx.import_data().clone(),
        )
        .expect("importData is an IO.Ref");
    // `.ofList params.importClosure.toList`.
    let set = params
        .import_closure()
        .iter()
        .fold(UriSet::empty(), |s, u| s.insert(cmp_str, u.clone()));
    import_data.modify(|d| import_data_update(d, fw.doc().uri().clone(), set));
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.findDefinitions fw p` (ServerM): the definitions of the identifiers at
/// the position, from the .ilean data.
#[lean_obj::lean_export("Lean.Server.Watchdog.findDefinitions", io, boxed)]
pub fn find_definitions(
    fw: &FileWorker,
    p: &lean_types::lean::data::lsp::basic::TextDocumentPositionParams,
    ctx: &ServerContext,
) -> Result<lean_obj::LArray<lean_types::lean::data::lsp::basic::Location>, IoError> {
    let module = fw.doc().r#mod().clone();
    let references = get_references(ctx)?;
    let mut definitions = Vec::new();
    for ident in crate::server::server::references::references_find_at(
        references.clone(),
        &module,
        p.position(),
        true,
    )
    .iter()
    {
        if let Some(info) = crate::server::server::references::references_definition_of_q(
            references.clone(),
            ident.clone(),
        )
        .get()
        {
            definitions.push(info.location().clone());
        }
    }
    Ok(lean_obj::LArray::from_vec(definitions))
}

/// `fromJson? j` at the instance `inst`.
fn from_json_with(inst: &FromJson<Obj>, j: Json) -> Except<LString, Obj> {
    Except::from_obj(Closure::from_obj(inst.clone().into_obj()).apply1(j.into_obj()))
}

/// The message a serialized JSON-RPC message parses to.
fn parse_message(s: LString) -> Result<Message, LString> {
    let j = match crate::data::data::json_parse::parse(s).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => return Err(a0.clone()),
        _ => unreachable!(),
    };
    let inst = FromJson::from_obj(
        crate::lean_globals::lean::data::json_rpc::INST_FROM_JSON_MESSAGE
            .get()
            .clone()
            .into_obj(),
    );
    match from_json_with(&inst, j).view() {
        ExceptView::Ok { a0 } => Ok(Message::from_obj(a0.clone())),
        ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!(),
    }
}

/// `toJson params` of a message's `Option Structured` parameters.
fn params_to_json(params: &LOption<lean_types::lean::data::json::basic::Structured>) -> Json {
    crate::data::data::json_from_to::option_to_json(
        ::lean_obj::retype(
            crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_STRUCTURED
                .get()
                .clone(),
        ),
        ::lean_obj::retype(params.clone()),
    )
}

/// `Lean.Server.Watchdog.parseRequestParams? α request`.
#[lean_obj::lean_export("Lean.Server.Watchdog.parseRequestParams?", erased = [0], red_arg(x1, x2))]
pub fn parse_request_params_q(inst: FromJson<Obj>, request: LString) -> Except<LString, Obj> {
    let msg = match parse_message(request) {
        Ok(m) => m,
        Err(e) => return Except::error(e),
    };
    match msg.view() {
        lean_types::lean::data::json_rpc::MessageView::Request { params_q, .. } => {
            from_json_with(&inst, params_to_json(params_q))
        }
        _ => Except::error(LString::new(
            "Got message that isn't a request in `parseRequestParams?`.",
        )),
    }
}

/// `Lean.Server.Watchdog.parseNotificationParams? α notification`.
#[lean_obj::lean_export("Lean.Server.Watchdog.parseNotificationParams?", erased = [0], red_arg(x1, x2))]
pub fn parse_notification_params_q(
    inst: FromJson<Obj>,
    notification: LString,
) -> Except<LString, Obj> {
    let msg = match parse_message(notification) {
        Ok(m) => m,
        Err(e) => return Except::error(e),
    };
    match msg.view() {
        lean_types::lean::data::json_rpc::MessageView::Notification { params_q, .. } => {
            from_json_with(&inst, params_to_json(params_q))
        }
        _ => Except::error(LString::new(
            "Got message that isn't a notification in `parseNotificationParams?`.",
        )),
    }
}

/// `Lean.Server.Watchdog.parseResponseResult? α response`.
#[lean_obj::lean_export("Lean.Server.Watchdog.parseResponseResult?", erased = [0], red_arg(x1, x2))]
pub fn parse_response_result_q(inst: FromJson<Obj>, response: LString) -> Except<LString, Obj> {
    let msg = match parse_message(response) {
        Ok(m) => m,
        Err(e) => return Except::error(e),
    };
    match msg.view() {
        lean_types::lean::data::json_rpc::MessageView::Response { result, .. } => {
            from_json_with(&inst, result.clone())
        }
        _ => Except::error(LString::new(
            "Got message that isn't a response in `parseResponseResult?`.",
        )),
    }
}

use lean_types::lean::data::lsp::basic::{Location, LocationLink, TextDocumentPositionParams};
use lean_types::lean::data::lsp::internal::{LeanLocationLink, RefIdent};

/// `Lean.Server.Watchdog.bendLocationLinks fw req r` (ServerM): the links' targets moved to the
/// definitions the .ilean data has; the .ilean definitions when every link is a fallback.
#[lean_obj::lean_export("Lean.Server.Watchdog.bendLocationLinks", io, boxed)]
pub fn bend_location_links(
    fw: &FileWorker,
    req: Req,
    r: &lean_obj::LArray<LeanLocationLink>,
    ctx: &ServerContext,
) -> Result<Json, IoError> {
    let refs = get_references(ctx)?;
    let r: Vec<LeanLocationLink> = r
        .iter()
        .map(|ll| {
            let Some(ident) = ll.ident_q().get() else {
                return ll.clone();
            };
            let ident = RefIdent::r#const(
                crate::server::support::name_to_string(ident.module()),
                crate::server::support::name_to_string(ident.decl()),
            );
            let Some(info) =
                crate::server::server::references::references_definition_of_q(refs.clone(), ident)
                    .get()
                    .cloned()
            else {
                return ll.clone();
            };
            let new_target_range = info.location().range().clone();
            ll.clone().with_to_location_link(LocationLink::mk(
                ll.to_location_link().origin_selection_range_q().clone(),
                info.location().uri().clone(),
                new_target_range.clone(),
                new_target_range,
            ))
        })
        .collect();
    if r.iter().all(|ll| ll.is_default()) {
        // The file worker produced fallback location links: better ones from the .ileans, if any.
        let params = parse_params(
            FromJson::from_obj(
                crate::lean_globals::lean::data::lsp::basic::INST_FROM_JSON_TEXT_DOCUMENT_POSITION_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            ),
            req.param().clone(),
        )?;
        let definitions = find_definitions(fw, TextDocumentPositionParams::cast_ref(&params), ctx)?;
        if !definitions.is_empty() {
            let to_json = Closure::from_obj(
                crate::lean_globals::lean::data::lsp::basic::INST_TO_JSON_LOCATION
                    .get()
                    .clone()
                    .into_obj(),
            );
            let items: Vec<Json> = definitions
                .iter()
                .map(|d: &Location| Json::from_obj(to_json.clone().apply1(d.clone().into_obj())))
                .collect();
            return Ok(Json::arr(lean_obj::LArray::from_vec(items)));
        }
    }
    let to_json = Closure::from_obj(
        crate::lean_globals::lean::data::lsp::basic::INST_TO_JSON_LOCATION_LINK
            .get()
            .clone()
            .into_obj(),
    );
    let items: Vec<Json> = r
        .iter()
        .map(|ll| {
            Json::from_obj(
                to_json
                    .clone()
                    .apply1(ll.to_location_link().clone().into_obj()),
            )
        })
        .collect();
    Ok(Json::arr(lean_obj::LArray::from_vec(items)))
}

/// `Lean.Server.Watchdog.handleResponseSpecialCases fw req resp` (ServerM): go-to responses
/// bent to the .ilean data, the others as they are.
#[lean_obj::lean_export("Lean.Server.Watchdog.handleResponseSpecialCases", io, boxed)]
pub fn handle_response_special_cases(
    fw: &FileWorker,
    req: Req,
    resp: LString,
    ctx: &ServerContext,
) -> Result<LString, IoError> {
    match req.method().as_str() {
        "textDocument/definition" | "textDocument/declaration" | "textDocument/typeDefinition" => {
            // `parseResponseResult? (Array LeanLocationLink) resp`.
            let r = match parse_message(resp.clone()) {
                Ok(msg) => match msg.view() {
                    lean_types::lean::data::json_rpc::MessageView::Response { result, .. } => {
                        match crate::data::data::json_from_to::array_from_json_q_as::<LeanLocationLink>(
                            crate::lean_globals::lean::data::lsp::internal::INST_FROM_JSON_LEAN_LOCATION_LINK.get().clone(),
                            result.clone(),
                        )
                        .view()
                        {
                            ExceptView::Ok { a0 } => Some(a0.clone()),
                            _ => None,
                        }
                    }
                    _ => None,
                },
                Err(_) => None,
            };
            match r {
                Some(r) => {
                    let result = bend_location_links(fw, req.clone(), &r, ctx)?;
                    let msg = Message::response(req.id().clone(), result);
                    let to_json = Closure::from_obj(
                        crate::lean_globals::lean::data::json_rpc::INST_TO_JSON_MESSAGE
                            .get()
                            .clone()
                            .into_obj(),
                    );
                    Ok(crate::data::data::json::compress(Json::from_obj(
                        to_json.apply1(msg.into_obj()),
                    )))
                }
                None => Ok(resp),
            }
        }
        _ => Ok(resp),
    }
}

// ---------------------------------------------------------------------------------------------
// Forwarding a worker's messages.

use lean_types::init::system::cancel_token::CancelToken;
use lean_types::lean::data::json_rpc::{MessageMetaData, MessageMetaDataView};
use lean_types::lean::server::server_task::ServerTask;
use lean_types::lean::server::watchdog::WorkerEvent;

type PendingMap = TreeMap<RequestID, Prod<ServerTask<Obj>, CancelToken>>;

/// `Lean.Server.Watchdog.writeSerializedMessage msg` (ServerM): the serialized message logged and
/// written to the client.
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.writeSerializedMessage",
    io,
    boxed,
    types(ret = "()")
)]
pub fn write_serialized_message(msg: LString, ctx: &ServerContext) -> Result<Obj, IoError> {
    use lean_types::lean::server::watchdog::{LogMsg, LogMsgApi as _};
    log_message(
        ctx,
        LogMsg::serialized(
            lean_types::lean::data::json_rpc::MessageDirection::ServerToClient,
            msg.clone(),
        ),
    );
    crate::data::data::stream_io::write_serialized_lsp_message(ctx.h_out().clone(), &msg)
}

/// `Lean.Server.Watchdog.forwardMessages fw` (ServerM): a task forwarding the worker's messages
/// until something the main thread must handle happens.
#[lean_obj::lean_export(
    "_private.Lean.Server.Watchdog.0.Lean.Server.Watchdog.forwardMessages",
    io,
    boxed
)]
pub fn forward_messages(
    fw: FileWorker,
    ctx: &ServerContext,
) -> Result<ServerTask<WorkerEvent>, IoError> {
    let (fw, ctx) = (
        lean_obj::Shared::new(fw),
        lean_obj::Shared::new(ctx.clone()),
    );
    let act = crate::server::support::closure_fn(1, move |_| {
        lean_obj::closure::est_out(
            forward_messages_loop(fw.get().clone(), ctx.get())
                .map(Value::into_obj)
                .map_err(Value::into_obj),
        )
    });
    let task = crate::server::server::server_task::io_as_task(act.into_obj());
    let f = crate::server::support::closure_fn(1, |a| {
        let r = crate::server::support::arg1(a);
        match Except::<IoError, WorkerEvent>::cast_ref(&r).view() {
            ExceptView::Ok { a0 } => a0.clone().into_obj(),
            ExceptView::Error { a0 } => WorkerEvent::io_error(a0.clone()).into_obj(),
            _ => unreachable!(),
        }
    });
    Ok(ServerTask::from_obj(
        crate::server::server::server_task::map_cheap(f.into_obj(), task).into_obj(),
    ))
}

/// `forwardMessages.loop` (ServerM): reads and handles the worker's messages until it exits.
#[lean_obj::lean_export(
    "_private.Lean.Server.Watchdog.0.Lean.Server.Watchdog.forwardMessages.loop",
    io,
    boxed
)]
pub fn forward_messages_loop(fw: FileWorker, ctx: &ServerContext) -> Result<WorkerEvent, IoError> {
    let mut pending: PendingMap = TreeMap::empty();
    loop {
        let msg = match crate::data::data::stream_io::read_lsp_message_as_string(
            file_worker_stdout(fw.clone()),
        ) {
            Ok(m) => m,
            Err(_) => {
                let exit_code = file_worker_wait_for_proc(fw.clone())?;
                // Remove surviving descendant processes, if any, such as from nested builds.
                let _ = kill_child(&worker_cfg(), fw.proc());
                return Ok(match exit_code {
                    0 => WorkerEvent::terminated(),
                    2 => WorkerEvent::imports_changed(),
                    c => WorkerEvent::crashed(c),
                });
            }
        };
        let meta_data =
            match crate::data::data::json_rpc::parse_message_meta_data(msg.clone()).view() {
                ExceptView::Ok { a0 } => a0.clone(),
                _ => continue,
            };
        let r = forward_messages_handle_message(fw.clone(), msg, meta_data, pending, ctx)?;
        let pending2 = r.view().1.clone();
        pending = TreeMap::empty();
        for (id, entry) in pending2.foldl(Vec::new(), |mut v, k, e| {
            v.push((k.clone(), e.clone()));
            v
        }) {
            let task = entry.view().0;
            if slean_init::system::init::system::io::has_finished(
                &lean_types::Task::<Obj>::from_obj(task.clone().into_obj()),
            ) {
                continue;
            }
            pending = pending.insert(cmp_id, id, entry);
        }
    }
}

/// `forwardMessages.handleMessage msg metaData` (`StateT PendingMap ServerM`): one message of the
/// worker, under its state's mutex (nothing once it is terminating).
#[lean_obj::lean_export(
    "_private.Lean.Server.Watchdog.0.Lean.Server.Watchdog.forwardMessages.handleMessage",
    io,
    boxed
)]
pub fn forward_messages_handle_message(
    fw: FileWorker,
    msg: LString,
    meta_data: MessageMetaData,
    pending: PendingMap,
    ctx: &ServerContext,
) -> Result<Prod<Obj, PendingMap>, IoError> {
    atomically(fw.state(), |st| {
        let mut pending = pending;
        if st.get().get() == WorkerState::Terminating {
            return Ok(Prod::new(Obj::boxed(0), pending));
        }
        let uri = fw.doc().uri().clone();
        match meta_data.view() {
            MessageMetaDataView::Response { id } => {
                let req = erase_get_pending_request(uri, id.clone(), ctx)?;
                // Only responses to requests still pending are emitted.
                if let Some(req) = req.get() {
                    let resp = handle_response_special_cases(&fw, req.clone(), msg, ctx)?;
                    write_serialized_message(resp, ctx)?;
                }
            }
            MessageMetaDataView::ResponseError { id, code, .. } => {
                let was_pending = erase_pending_request(uri, id.clone(), ctx)?;
                if code == ErrorCode::RequestCancelled
                    && let Some(entry) = pending.get(cmp_id, id)
                {
                    let _ = slean_init::system::init::system::cancel_token::set(entry.view().1);
                }
                if was_pending {
                    write_serialized_message(msg, ctx)?;
                }
            }
            MessageMetaDataView::Request { id, method } => {
                if method.as_str() == "$/lean/queryModule" {
                    let inst = FromJson::from_obj(
                        crate::lean_globals::lean::data::lsp::internal::INST_FROM_JSON_LEAN_QUERY_MODULE_PARAMS.get().clone().into_obj(),
                    );
                    if let ExceptView::Ok { a0: params } =
                        parse_request_params_q(inst, msg.clone()).view()
                    {
                        let params =
                            lean_types::lean::data::lsp::internal::LeanQueryModuleParams::cast_ref(
                                params,
                            )
                            .clone();
                        let source_id = params.source_request_id().clone();
                        let r = handle_query_module(fw.clone(), id.clone(), params, ctx)?;
                        pending = pending.insert(cmp_id, source_id, r);
                    }
                } else {
                    // `parseRequestParams? (Option Json.Structured) msg`.
                    let params = parse_message(msg.clone()).ok().and_then(|m| match m.view() {
                        lean_types::lean::data::json_rpc::MessageView::Request { params_q, .. } => {
                            let j = params_to_json(params_q);
                            match crate::data::data::json_from_to::option_from_json_q_as::<lean_types::lean::data::json::basic::Structured>(
                                crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_STRUCTURED.get().clone(),
                                j,
                            )
                            .view()
                            {
                                ExceptView::Ok { a0 } => Some(a0.clone()),
                                _ => None,
                            }
                        }
                        _ => None,
                    });
                    if let Some(params) = params {
                        let srd = lean_obj::monad::LeanRef::<
                            lean_types::lean::server::watchdog::ServerRequestData,
                        >::new(ctx.server_request_data().clone())
                        .expect("serverRequestData is an IO.Ref");
                        let mut global_id = None;
                        srd.modify(|d| {
                            let r = server_request_data_track_outbound_request(
                                d,
                                uri.clone(),
                                id.clone(),
                            );
                            let (g, d) = r.view();
                            global_id = Some(g.clone());
                            d.clone()
                        });
                        let global_id = global_id.expect("set by modify");
                        write_message(Message::request(global_id, method.clone(), params), ctx)?;
                    }
                }
            }
            MessageMetaDataView::Notification { method } => {
                let parse =
                    |inst: Obj| parse_notification_params_q(FromJson::from_obj(inst), msg.clone());
                match method.as_str() {
                    "$/lean/ileanHeaderSetupInfo" => {
                        let inst = crate::lean_globals::lean::data::lsp::internal::INST_FROM_JSON_LEAN_I_LEAN_HEADER_SETUP_INFO_PARAMS.get().clone().into_obj();
                        if let ExceptView::Ok { a0 } = parse(inst).view() {
                            handle_i_lean_header_setup_info(
                                fw.clone(),
                                LeanILeanHeaderSetupInfoParams::cast_ref(a0).clone(),
                                ctx,
                            )?;
                        }
                    }
                    "$/lean/ileanInfoUpdate" => {
                        let inst = crate::lean_globals::lean::data::lsp::internal::INST_FROM_JSON_LEAN_ILEAN_INFO_PARAMS.get().clone().into_obj();
                        if let ExceptView::Ok { a0 } = parse(inst).view() {
                            handle_ilean_info_update(
                                fw.clone(),
                                LeanIleanInfoParams::cast_ref(a0).clone(),
                                ctx,
                            )?;
                        }
                    }
                    "$/lean/ileanInfoFinal" => {
                        let inst = crate::lean_globals::lean::data::lsp::internal::INST_FROM_JSON_LEAN_ILEAN_INFO_PARAMS.get().clone().into_obj();
                        if let ExceptView::Ok { a0 } = parse(inst).view() {
                            handle_ilean_info_final(
                                fw.clone(),
                                LeanIleanInfoParams::cast_ref(a0).clone(),
                                ctx,
                            )?;
                        }
                    }
                    "$/lean/importClosure" => {
                        let inst = crate::lean_globals::lean::data::lsp::internal::INST_FROM_JSON_LEAN_IMPORT_CLOSURE_PARAMS.get().clone().into_obj();
                        if let ExceptView::Ok { a0 } = parse(inst).view() {
                            handle_import_closure(
                                fw.clone(),
                                lean_types::lean::data::lsp::internal::LeanImportClosureParams::cast_ref(a0).clone(),
                                ctx,
                            )?;
                        }
                    }
                    _ => {
                        write_serialized_message(msg, ctx)?;
                    }
                }
            }
            _ => unreachable!(),
        }
        Ok(Prod::new(Obj::boxed(0), pending))
    })
}

/// `Lean.Server.Watchdog.emitServerRequestResponse r` (IO): the response written to a running
/// worker (write errors ignored).
#[lean_obj::lean_export("Lean.Server.Watchdog.emitServerRequestResponse", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed, types(ret = "()"))]
pub fn emit_server_request_response(
    to_json: lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
    fw: FileWorker,
    r: lean_types::lean::data::json_rpc::Response<Obj>,
) -> Result<Obj, IoError> {
    if atomically(fw.state(), |s| s.get().get()) != WorkerState::Running {
        return Ok(Obj::boxed(0));
    }
    let _ = crate::data::data::stream_io::write_lsp_response(to_json, file_worker_stdin(fw), r);
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.emitServerRequestResponseError r` (IO).
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.emitServerRequestResponseError",
    io,
    boxed,
    types(ret = "()")
)]
pub fn emit_server_request_response_error(
    fw: FileWorker,
    r: lean_types::lean::data::json_rpc::ResponseError<Obj>,
) -> Result<Obj, IoError> {
    if atomically(fw.state(), |s| s.get().get()) != WorkerState::Running {
        return Ok(Obj::boxed(0));
    }
    let _ = crate::data::data::stream_io::write_lsp_response_error(file_worker_stdin(fw), r);
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.handleQueryModule fw id params` (ServerM): the worker's module query
/// answered in its own task (cancellable), the ten best matches per query.
#[lean_obj::lean_export("Lean.Server.Watchdog.handleQueryModule", io, boxed)]
pub fn handle_query_module(
    fw: FileWorker,
    id: RequestID,
    params: lean_types::lean::data::lsp::internal::LeanQueryModuleParams,
    ctx: &ServerContext,
) -> Result<Prod<ServerTask<Obj>, CancelToken>, IoError> {
    use lean_types::lean::data::lsp::internal::LeanIdentifier;
    use lean_types::lean::server::references::MatchedDefinition;
    let cancel_tk = slean_init::system::init::system::cancel_token::new();
    let refs = get_references(ctx)?;
    let (fw, id, params, refs, tk) = (
        lean_obj::Shared::new(fw),
        lean_obj::Shared::new(id),
        lean_obj::Shared::new(params),
        lean_obj::Shared::new(refs),
        lean_obj::Shared::new(cancel_tk.clone()),
    );
    let act = crate::server::support::closure_fn(1, move |_| {
        let r: Result<Obj, IoError> = (|| {
            let mut query_results = Vec::new();
            for query in params.get().queries().iter() {
                let q = lean_obj::Shared::new(query.clone());
                let filter_map_ident = crate::server::support::closure_fn(1, move |a| {
                    match_against_query_q(q.get(), Name::from_obj(crate::server::support::arg1(a)))
                        .into_obj()
                });
                let symbols = crate::server::server::references::references_definitions_matching(
                    refs.get().clone(),
                    filter_map_ident.into_obj(),
                    LOption::some(tk.get().clone()),
                );
                let v: Vec<MatchedDefinition<Obj>> = symbols.iter().cloned().collect();
                let sorted = crate::server::support::merge_sort(
                    &v,
                    &mut |a: &MatchedDefinition<Obj>, b: &MatchedDefinition<Obj>| {
                        module_query_match_fast_compare(
                            ModuleQueryMatch::cast_ref(a.ident()),
                            ModuleQueryMatch::cast_ref(b.ident()),
                        ) == LOrdering::Gt
                    },
                );
                let result: Vec<LeanIdentifier> = sorted
                    .iter()
                    .take(10)
                    .map(|m| {
                        let ident = ModuleQueryMatch::cast_ref(m.ident());
                        LeanIdentifier::mk(
                            m.r#mod().clone(),
                            ident.decl().clone(),
                            ident.to_module_query_match_score().is_exact_match(),
                        )
                    })
                    .collect();
                query_results.push(lean_obj::LArray::from_vec(result));
            }
            if slean_init::system::init::system::cancel_token::is_set(tk.get()) {
                emit_server_request_response_error(
                    fw.get().clone(),
                    lean_types::lean::data::json_rpc::ResponseError::mk(
                        id.get().clone(),
                        ErrorCode::RequestCancelled,
                        LString::new(""),
                        LOption::none(),
                    ),
                )?;
                return Ok(Obj::boxed(0));
            }
            // `LeanQueryModuleResponse` is represented by its `queryResults`.
            let response = lean_obj::LArray::from_vec(query_results);
            emit_server_request_response(
                Value::from_obj(
                    crate::lean_globals::lean::data::lsp::internal::INST_TO_JSON_LEAN_QUERY_MODULE_RESPONSE
                        .get()
                        .clone()
                        .into_obj(),
                ),
                fw.get().clone(),
                lean_types::lean::data::json_rpc::Response::mk(
                    id.get().clone(),
                    response.into_obj(),
                ),
            )
        })();
        lean_obj::closure::est_out(r.map_err(Value::into_obj))
    });
    let task = crate::server::server::server_task::io_as_task(act.into_obj());
    let to_unit = crate::server::support::closure_fn(1, |_| Obj::boxed(0));
    let task = crate::server::server::server_task::map_cheap(to_unit.into_obj(), task);
    Ok(Prod::new(ServerTask::from_obj(task.into_obj()), cancel_tk))
}

// ---------------------------------------------------------------------------------------------
// Starting, terminating and writing to workers.

use lean_types::lean::data::json_rpc::{Notification, Request as JRequest};
use lean_types::lean::data::lsp::extra::{
    DependencyBuildMode, LeanDidOpenTextDocumentParams, LeanFileProgressKind,
};
use lean_types::lean::server::utils::DocumentMeta;

/// `(toStructured? j).toOption`: the JSON as structured parameters, when it is an object or an
/// array.
fn to_structured_q(j: Json) -> LOption<lean_types::lean::data::json::basic::Structured> {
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

/// `toJson x` at the instance global `inst`.
fn to_json_at(inst: Obj, x: Obj) -> Json {
    Json::from_obj(Closure::from_obj(inst).apply1(x))
}

/// A `Notification α` as a message (`CoeOut`), its parameters encoded by `to_json`.
fn notification_message(method: LString, param_json: Json) -> Message {
    Message::notification(method, to_structured_q(param_json))
}

/// A `Request Json` as a message (`CoeOut`).
fn request_message(req: &Req) -> Message {
    Message::request(
        req.id().clone(),
        req.method().clone(),
        to_structured_q(req.param().clone()),
    )
}

/// `Lean.Server.Watchdog.startFileWorker m` (ServerM): spawns the worker, starts forwarding its
/// messages, initializes it and replays the document's queued requests.
#[lean_obj::lean_export("Lean.Server.Watchdog.startFileWorker", io, boxed, types(ret = "()"))]
pub fn start_file_worker(m: DocumentMeta, ctx: &ServerContext) -> Result<Obj, IoError> {
    let progress = crate::server::server::utils::mk_file_progress_at_pos_notification(
        m.clone(),
        &lean_types::init::prelude::PosRaw::mk(Nat::small(0)),
        LeanFileProgressKind::Processing,
    );
    let progress_json = to_json_at(
        crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_FILE_PROGRESS_PARAMS
            .get()
            .clone()
            .into_obj(),
        progress.param().clone().into_obj(),
    );
    write_message(
        notification_message(progress.method().clone(), progress_json),
        ctx,
    )?;
    let mut args = vec![LString::new("--worker")];
    args.extend(ctx.args().iter().cloned());
    args.push(m.uri().clone());
    let spawn_args = lean_types::init::system::io::SpawnArgs::mk(
        worker_cfg(),
        ctx.worker_path().to_string().clone(),
        lean_obj::LArray::from_vec(args),
        LOption::none(),
        worker_env(ctx.worker_path().to_string().as_str()),
        true,
        // Open a session for `kill`.
        true,
    );
    let worker_proc = lean_types::externs::init::system::io::spawn(spawn_args)?;
    let exit_code: lean_types::lean_std::sync::mutex::Mutex<LOption<lean_types::Boxed<u32>>> =
        lean_obj::retype(slean_init::system::lean_std::sync::mutex::mutex_new(
            LOption::<lean_types::Boxed<u32>>::none().into_obj(),
        ));
    let initial_mode = m.dependency_build_mode();
    // Sending the first `didOpen` builds the dependencies once: no builds after.
    let updated_mode = if initial_mode == DependencyBuildMode::Once {
        DependencyBuildMode::Never
    } else {
        initial_mode
    };
    let state: lean_types::lean_std::sync::mutex::Mutex<lean_types::Boxed<WorkerState>> =
        lean_obj::retype(slean_init::system::lean_std::sync::mutex::mutex_new(
            lean_types::Boxed::new(WorkerState::Running).into_obj(),
        ));
    let fw = FileWorker::mk(
        m.clone().with_dependency_build_mode(updated_mode),
        worker_proc,
        exit_code,
        LOption::none(),
        state,
    );
    // Added without `commTask` so that `forwardMessages` can find it.
    update_file_workers(fw.clone(), ctx)?;
    let comm_task = forward_messages(fw.clone(), ctx)?;
    let fw = fw.with_comm_task_q(LOption::some(comm_task));
    let init_json = to_json_at(
        crate::lean_globals::lean::data::lsp::init_shutdown::INST_TO_JSON_INITIALIZE_PARAMS
            .get()
            .clone()
            .into_obj(),
        ctx.init_params().clone().into_obj(),
    );
    let init = Message::request(
        request_id_of_nat(Nat::small(0)),
        LString::new("initialize"),
        to_structured_q(init_json),
    );
    crate::data::data::stream_io::write_lsp_message(file_worker_stdin(fw.clone()), init)?;
    let item = lean_types::lean::data::lsp::basic::TextDocumentItem::mk(
        m.uri().clone(),
        LString::new("lean"),
        m.version().clone(),
        m.text().source().clone(),
    );
    let did_open = LeanDidOpenTextDocumentParams::mk(
        lean_types::lean::data::lsp::text_sync::DidOpenTextDocumentParams::mk(item),
        LOption::some(lean_types::Boxed::new(initial_mode)),
    );
    let did_open_json = to_json_at(
        crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_DID_OPEN_TEXT_DOCUMENT_PARAMS
            .get()
            .clone()
            .into_obj(),
        did_open.into_obj(),
    );
    crate::data::data::stream_io::write_lsp_message(
        file_worker_stdin(fw.clone()),
        notification_message(LString::new("textDocument/didOpen"), did_open_json),
    )?;
    update_file_workers(fw.clone(), ctx)?;
    let req_queue =
        request_data_mutex_get_request_queue(ctx.request_data().clone(), m.uri().clone());
    for (_, msg) in queue_entries(&req_queue) {
        if crate::data::data::stream_io::write_lsp_message(
            file_worker_stdin(fw.clone()),
            request_message(&msg),
        )
        .is_err()
        {
            set_worker_state(fw.clone(), WorkerState::CannotWrite, ctx)?;
            break;
        }
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.terminateFileWorker uri` (ServerM): the worker forgotten, its pending
/// requests answered `contentModified`, its diagnostics cleared, then `exit` sent.
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.terminateFileWorker",
    io,
    boxed,
    types(ret = "()")
)]
pub fn terminate_file_worker(uri: LString, ctx: &ServerContext) -> Result<Obj, IoError> {
    let Some(fw) = get_file_worker_q(&uri, ctx)?.get().cloned() else {
        return Ok(Obj::boxed(0));
    };
    set_worker_state(fw.clone(), WorkerState::Terminating, ctx)?;
    erase_file_worker(uri.clone(), ctx)?;
    let r: Result<(), IoError> = (|| {
        error_pending_requests(
            uri.clone(),
            ErrorCode::ContentModified,
            LString::new(&format!(
                "The file worker for {} has been terminated.",
                uri.as_str()
            )),
            ctx,
        )?;
        // Clear the diagnostics so that stale errors do not stay in the editor.
        let n = crate::server::server::utils::mk_publish_diagnostics_notification(
            fw.doc().clone(),
            lean_obj::LArray::new(),
            LOption::none(),
        );
        let j = to_json_at(
            crate::lean_globals::lean::data::lsp::diagnostics::INST_TO_JSON_PUBLISH_DIAGNOSTICS_PARAMS
                .get()
                .clone()
                .into_obj(),
            n.param().clone().into_obj(),
        );
        write_message(notification_message(n.method().clone(), j), ctx).map(|_| ())
    })();
    // The client closed stdout: the worker is still terminated.
    let _ = r;
    // A worker crashing during termination counts as terminated.
    let _ = crate::data::data::stream_io::write_lsp_message(
        file_worker_stdin(fw),
        Message::notification(LString::new("exit"), LOption::none()),
    );
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.tryWriteMessage uri msg` (ServerM): a request queued, then the message
/// written to a running worker (a crashed one restarted on `didChange`).
#[lean_obj::lean_export("Lean.Server.Watchdog.tryWriteMessage", io, boxed, types(ret = "()"))]
pub fn try_write_message(uri: LString, msg: Message, ctx: &ServerContext) -> Result<Obj, IoError> {
    let Some(fw) = get_file_worker_q(&uri, ctx)?.get().cloned() else {
        return Ok(Obj::boxed(0));
    };
    if let Some(req) = crate::data::data::json_rpc::request_of_message_q(msg.clone()).get() {
        request_data_mutex_enqueue(ctx.request_data().clone(), uri.clone(), req.clone());
    }
    match get_worker_state(fw.clone(), ctx)? {
        WorkerState::CannotWrite | WorkerState::Terminating => {}
        WorkerState::Crashed => {
            let is_did_change = matches!(
                msg.view(),
                lean_types::lean::data::json_rpc::MessageView::Notification { method, .. }
                    if method.as_str() == "textDocument/didChange"
            );
            // Only `didChange` restarts a crashed worker.
            if is_did_change {
                erase_file_worker(uri, ctx)?;
                start_file_worker(fw.doc().clone(), ctx)?;
            }
        }
        WorkerState::Running => {
            if crate::data::data::stream_io::write_lsp_message(file_worker_stdin(fw.clone()), msg)
                .is_err()
            {
                set_worker_state(fw, WorkerState::CannotWrite, ctx)?;
            }
        }
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.notifyAboutStaleDependency uri staleDependency` (ServerM).
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.notifyAboutStaleDependency",
    io,
    boxed,
    types(ret = "()")
)]
pub fn notify_about_stale_dependency(
    uri: LString,
    stale_dependency: LString,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let params =
        lean_types::lean::data::lsp::internal::LeanStaleDependencyParams::mk(stale_dependency);
    let j = to_json_at(
        crate::lean_globals::lean::data::lsp::internal::INST_TO_JSON_LEAN_STALE_DEPENDENCY_PARAMS
            .get()
            .clone()
            .into_obj(),
        params.into_obj(),
    );
    try_write_message(
        uri,
        notification_message(LString::new("$/lean/staleDependency"), j),
        ctx,
    )
}

#[allow(dead_code)]
fn _unused_watchdog(_: Notification<Obj>, _: JRequest<Obj>) {}

// ---------------------------------------------------------------------------------------------
// Reference requests (`ReaderT ReferenceRequestContext IO`).

use lean_types::lean::data::lsp::language_features::{CallHierarchyItem, SymbolKind};
use lean_types::lean::server::watchdog::{CallHierarchyItemData, ReferenceRequestContext};

/// `Lean.Server.Watchdog.handleReference p`: the locations referring to the identifiers at the
/// position.
#[lean_obj::lean_export("Lean.Server.Watchdog.handleReference", io, boxed)]
pub fn handle_reference(
    p: &lean_types::lean::data::lsp::language_features::ReferenceParams,
    ctx: &ReferenceRequestContext,
) -> Result<lean_obj::LArray<Location>, IoError> {
    let tdpp = p.to_text_document_position_params();
    let Some(module) = ctx
        .file_worker_mods()
        .get(cmp_str, tdpp.text_document().uri())
        .cloned()
    else {
        return Ok(lean_obj::LArray::new());
    };
    let references = ctx.references().clone();
    let mut result = Vec::new();
    for ident in crate::server::server::references::references_find_at(
        references.clone(),
        &module,
        tdpp.position(),
        true,
    )
    .iter()
    {
        let ident_refs = crate::server::server::references::references_referring_to(
            references.clone(),
            ident.clone(),
            p.context(),
        );
        result.extend(ident_refs.iter().map(|r| r.location().clone()));
    }
    Ok(lean_obj::LArray::from_vec(result))
}

/// `Lean.Server.Watchdog.CallHierarchyItemData.fromItem? item`.
#[lean_obj::lean_export("Lean.Server.Watchdog.CallHierarchyItemData.fromItem?")]
pub fn call_hierarchy_item_data_from_item_q(
    item: CallHierarchyItem,
) -> LOption<CallHierarchyItemData> {
    let Some(data) = item.data_q().get() else {
        return LOption::none();
    };
    let inst = crate::lean_globals::lean::server::watchdog::INST_FROM_JSON_CALL_HIERARCHY_ITEM_DATA
        .get()
        .clone();
    match Except::<LString, Obj>::from_obj(
        Closure::from_obj(inst.into_obj()).apply1(data.clone().into_obj()),
    )
    .view()
    {
        ExceptView::Ok { a0 } => LOption::some(CallHierarchyItemData::cast_ref(a0).clone()),
        _ => LOption::none(),
    }
}

fn call_hierarchy_data_json(module: Name, name: Name) -> Json {
    to_json_at(
        crate::lean_globals::lean::server::watchdog::INST_TO_JSON_CALL_HIERARCHY_ITEM_DATA
            .get()
            .clone()
            .into_obj(),
        CallHierarchyItemData::mk(module, name).into_obj(),
    )
}

/// `privateToUserName? n |>.getD n`, as a string.
fn user_label(n: &Name) -> LString {
    let label = crate::core::private_name::private_to_user_name_q(n.clone())
        .get()
        .cloned()
        .unwrap_or_else(|| n.clone());
    crate::server::support::name_to_string(&label)
}

/// `Lean.Server.Watchdog.callHierarchyItemOf? refs ident`: the call hierarchy item of the
/// identifier's definition (its parent declaration for a local).
#[lean_obj::lean_export(
    "_private.Lean.Server.Watchdog.0.Lean.Server.Watchdog.callHierarchyItemOf?"
)]
pub fn call_hierarchy_item_of_q(refs: References, ident: RefIdent) -> LOption<CallHierarchyItem> {
    let Some(info) =
        crate::server::server::references::references_definition_of_q(refs, ident.clone())
            .get()
            .cloned()
    else {
        return LOption::none();
    };
    let definition_location = info.location();
    match ident.view() {
        lean_types::lean::data::lsp::internal::RefIdentView::Const {
            module_name,
            ident_name,
        } => {
            let definition_name =
                slean_init::core_data::init::meta::defs::string_to_name(ident_name.clone());
            LOption::some(CallHierarchyItem::mk(
                user_label(&definition_name),
                SymbolKind::Constant,
                LOption::none(),
                LOption::none(),
                definition_location.uri().clone(),
                definition_location.range().clone(),
                definition_location.range().clone(),
                LOption::some(call_hierarchy_data_json(
                    slean_init::core_data::init::meta::defs::string_to_name(module_name.clone()),
                    definition_name,
                )),
            ))
        }
        _ => {
            let Some(parent) = info.parent_info_q().get() else {
                return LOption::none();
            };
            let parent_decl_name =
                slean_init::core_data::init::meta::defs::string_to_name(parent.name().clone());
            LOption::some(CallHierarchyItem::mk(
                user_label(&parent_decl_name),
                SymbolKind::Constant,
                LOption::none(),
                LOption::none(),
                definition_location.uri().clone(),
                parent.range().clone(),
                parent.selection_range().clone(),
                // The parent declaration of a reference lives in the reference's module.
                LOption::some(call_hierarchy_data_json(
                    info.module().clone(),
                    parent_decl_name,
                )),
            ))
        }
    }
}

/// `Lean.Server.Watchdog.handlePrepareCallHierarchy p`: the call hierarchy items at the
/// position, by name.
#[lean_obj::lean_export("Lean.Server.Watchdog.handlePrepareCallHierarchy", io, boxed)]
pub fn handle_prepare_call_hierarchy(
    p: &lean_types::lean::data::lsp::language_features::CallHierarchyPrepareParams,
    ctx: &ReferenceRequestContext,
) -> Result<lean_obj::LArray<CallHierarchyItem>, IoError> {
    let tdpp = p.to_text_document_position_params();
    let Some(module) = ctx
        .file_worker_mods()
        .get(cmp_str, tdpp.text_document().uri())
        .cloned()
    else {
        return Ok(lean_obj::LArray::new());
    };
    let references = ctx.references().clone();
    let idents = crate::server::server::references::references_find_at(
        references.clone(),
        &module,
        tdpp.position(),
        true,
    );
    let mut items: Vec<CallHierarchyItem> = idents
        .iter()
        .filter_map(|ident| {
            call_hierarchy_item_of_q(references.clone(), ident.clone())
                .get()
                .cloned()
        })
        .collect();
    crate::server::support::qsort(
        &mut items,
        &mut |a: &CallHierarchyItem, b: &CallHierarchyItem| {
            a.name().as_bytes() < b.name().as_bytes()
        },
    );
    Ok(lean_obj::LArray::from_vec(items))
}

use lean_types::lean::data::lsp::extra::{LeanImport, LeanImportKind, LeanModule};
use lean_types::lean::server::references::ModuleImport;

/// `Lean.Server.Watchdog.handlePrepareModuleHierarchy p`: the document's module.
#[lean_obj::lean_export("Lean.Server.Watchdog.handlePrepareModuleHierarchy", io, boxed)]
pub fn handle_prepare_module_hierarchy(
    p: lean_types::lean::data::lsp::extra::LeanPrepareModuleHierarchyParams,
    ctx: &ReferenceRequestContext,
) -> Result<LOption<LeanModule>, IoError> {
    let uri = p.text_document().uri().clone();
    let Some(module) = ctx.file_worker_mods().get(cmp_str, &uri).cloned() else {
        return Ok(LOption::none());
    };
    Ok(LOption::some(LeanModule::mk(
        crate::server::support::name_to_string(&module),
        uri,
        LOption::none(),
    )))
}

/// `Lean.Server.Watchdog.sortModuleImports imports`: by module name (`List.mergeSort` with `<`).
#[lean_obj::lean_export("Lean.Server.Watchdog.sortModuleImports")]
pub fn sort_module_imports(
    imports: lean_obj::LArray<ModuleImport>,
) -> lean_obj::LArray<ModuleImport> {
    let v: Vec<ModuleImport> = imports.iter().cloned().collect();
    let sorted =
        crate::server::support::merge_sort(&v, &mut |a: &ModuleImport, b: &ModuleImport| {
            crate::server::support::name_to_string(a.module()).as_bytes()
                < crate::server::support::name_to_string(b.module()).as_bytes()
        });
    lean_obj::LArray::from_vec(sorted)
}

fn lean_import_of(i: &ModuleImport) -> LeanImport {
    LeanImport::mk(
        LeanModule::mk(
            crate::server::support::name_to_string(i.module()),
            i.uri().clone(),
            LOption::none(),
        ),
        LeanImportKind::mk(i.is_private(), i.is_all(), i.meta_kind()),
    )
}

/// `Lean.Server.Watchdog.handleModuleHierarchyImportedBy p`: the modules importing the module.
#[lean_obj::lean_export("Lean.Server.Watchdog.handleModuleHierarchyImportedBy", io, boxed)]
pub fn handle_module_hierarchy_imported_by(
    p: lean_types::lean::data::lsp::extra::LeanModuleHierarchyImportedByParams,
    ctx: &ReferenceRequestContext,
) -> Result<lean_obj::LArray<LeanImport>, IoError> {
    let module = slean_init::core_data::init::meta::defs::string_to_name(p.module().name().clone());
    let imported_by = crate::server::server::references::references_imported_by(
        ctx.references().clone(),
        &module,
    );
    let imported_by = sort_module_imports(imported_by);
    Ok(lean_obj::LArray::from_vec(
        imported_by.iter().map(lean_import_of).collect(),
    ))
}

/// `Lean.Server.Watchdog.handlePrepareRename p`: the range of the renameable identifier at the
/// position.
#[lean_obj::lean_export("Lean.Server.Watchdog.handlePrepareRename", io, boxed)]
pub fn handle_prepare_rename(
    p: &lean_types::lean::data::lsp::language_features::PrepareRenameParams,
    ctx: &ReferenceRequestContext,
) -> Result<LOption<lean_types::lean::data::lsp::basic_aux::Range>, IoError> {
    let tdpp = p.to_text_document_position_params();
    let Some(module) = ctx
        .file_worker_mods()
        .get(cmp_str, tdpp.text_document().uri())
        .cloned()
    else {
        return Ok(LOption::none());
    };
    Ok(crate::server::server::references::references_find_range_q(
        ctx.references().clone(),
        &module,
        tdpp.position(),
        true,
    ))
}

// ---------------------------------------------------------------------------------------------
// Notifications.

/// `Lean.Server.Watchdog.handleDidOpen p` (ServerM): a worker for the document.
#[lean_obj::lean_export("Lean.Server.Watchdog.handleDidOpen", io, boxed, types(ret = "()"))]
pub fn handle_did_open(
    p: LeanDidOpenTextDocumentParams,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let doc = p.to_did_open_text_document_params().text_document();
    let module = crate::server::server::utils::module_from_document_uri(doc.uri().clone())?;
    // LSP refers to characters by (line, column): converting CRLF to LF keeps both.
    let text = crate::data::data::position::string_to_file_map(
        slean_init::core_data::init::data::string::extra::string_crlf_to_lf(doc.text()),
    );
    let mode = p
        .dependency_build_mode_q()
        .get()
        .map(|m| m.get())
        .unwrap_or(DependencyBuildMode::Always);
    start_file_worker(
        DocumentMeta::mk(doc.uri().clone(), module, doc.version().clone(), text, mode),
        ctx,
    )
}

/// `Lean.Server.Watchdog.handleDidChange p` (ServerM): the worker's document updated, the change
/// forwarded.
#[lean_obj::lean_export("Lean.Server.Watchdog.handleDidChange", io, boxed, types(ret = "()"))]
pub fn handle_did_change(
    p: lean_types::lean::data::lsp::text_sync::DidChangeTextDocumentParams,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let doc = p.text_document().clone();
    let changes = p.content_changes().clone();
    // Global search and replace in VS Code sends `didChange` to files never opened.
    let Some(fw) = get_file_worker_q(doc.uri(), ctx)?.get().cloned() else {
        return Ok(Obj::boxed(0));
    };
    let old_doc = fw.doc().clone();
    let new_version = doc
        .version_q()
        .get()
        .cloned()
        .unwrap_or_else(|| Nat::small(0));
    if changes.is_empty() {
        return Ok(Obj::boxed(0));
    }
    let new_text =
        crate::server::server::utils::fold_document_changes(&changes, old_doc.text().clone());
    let new_doc = old_doc.with_version(new_version).with_text(new_text);
    update_file_workers(fw.with_doc(new_doc), ctx)?;
    let j = to_json_at(
        crate::lean_globals::lean::data::lsp::text_sync::INST_TO_JSON_DID_CHANGE_TEXT_DOCUMENT_PARAMS
            .get()
            .clone()
            .into_obj(),
        p.into_obj(),
    );
    try_write_message(
        doc.uri().clone(),
        notification_message(LString::new("textDocument/didChange"), j),
        ctx,
    )
}

/// `Lean.Server.Watchdog.handleDidSave p` (ServerM): the open dependents of the saved file told
/// that it is stale.
#[lean_obj::lean_export("Lean.Server.Watchdog.handleDidSave", io, boxed, types(ret = "()"))]
pub fn handle_did_save(
    p: lean_types::lean::data::lsp::text_sync::DidSaveTextDocumentParams,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    use slean_rt::containers::tree_set::TreeSetExt;
    let fws = file_workers_ref(ctx).get();
    let import_data =
        lean_obj::monad::LeanRef::<lean_types::lean::server::watchdog::ImportData>::new(
            ctx.import_data().clone(),
        )
        .expect("importData is an IO.Ref")
        .get();
    let saved = p.text_document().uri().clone();
    let dependents = import_data
        .imported_by()
        .get(cmp_str, &saved)
        .cloned()
        .unwrap_or_else(UriSet::empty);
    let uris = fws.foldl(Vec::new(), |mut v, k, _| {
        v.push(k.clone());
        v
    });
    for uri in uris {
        if !dependents.contains(cmp_str, &uri) {
            continue;
        }
        notify_about_stale_dependency(uri, saved.clone(), ctx)?;
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.handleDidClose p` (ServerM).
#[lean_obj::lean_export("Lean.Server.Watchdog.handleDidClose", io, boxed, types(ret = "()"))]
pub fn handle_did_close(
    p: lean_types::lean::data::lsp::text_sync::DidCloseTextDocumentParams,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    terminate_file_worker(p.text_document().uri().clone(), ctx)
}

/// `Lean.Server.Watchdog.handleCancelRequest p` (ServerM): forwarded to the worker the request
/// went to.
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.handleCancelRequest",
    io,
    boxed,
    types(ret = "()")
)]
pub fn handle_cancel_request(
    p: lean_types::lean::data::lsp::cancel_params::CancelParams,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let Some(uri) = request_data_mutex_get_uri_q(ctx.request_data().clone(), p.id().clone())
        .get()
        .cloned()
    else {
        return Ok(Obj::boxed(0));
    };
    let j = to_json_at(
        crate::lean_globals::lean::data::lsp::cancel_params::INST_TO_JSON_CANCEL_PARAMS
            .get()
            .clone()
            .into_obj(),
        p.into_obj(),
    );
    try_write_message(
        uri,
        notification_message(LString::new("$/cancelRequest"), j),
        ctx,
    )
}

/// `Lean.Server.Watchdog.forwardNotification method params` (ServerM): to the worker of the
/// parameters' document.
#[lean_obj::lean_export("Lean.Server.Watchdog.forwardNotification", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, x5 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn forward_notification(
    to_json: lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
    file_source: lean_types::lean::server::file_source::FileSource<Obj>,
    method: LString,
    params: Obj,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let uri = LString::from_obj(Closure::from_obj(file_source.into_obj()).apply1(params.clone()));
    let j = to_json_at(to_json.into_obj(), params);
    try_write_message(uri, notification_message(method, j), ctx)
}

// ---------------------------------------------------------------------------------------------
// Messages from the client.

fn from_json_inst<T: Value>(inst: &T) -> FromJson<Obj> {
    FromJson::from_obj(inst.clone().into_obj())
}

/// `Lean.Server.Watchdog.forwardRequestToWorker id method params` (ServerM): the request
/// queued for and written to the worker of its document (an error for a closed one).
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.forwardRequestToWorker",
    io,
    boxed,
    types(ret = "()")
)]
pub fn forward_request_to_worker(
    id: RequestID,
    method: LString,
    params: Json,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let file_id = if method.as_str() == "$/lean/rpc/connect" {
        let ps = parse_params(
            from_json_inst(
                crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_RPC_CONNECT_PARAMS
                    .get(),
            ),
            params.clone(),
        )?;
        let fs =
            crate::lean_globals::lean::server::file_source::INST_FILE_SOURCE_RPC_CONNECT_PARAMS
                .get()
                .clone();
        LString::from_obj(Closure::from_obj(fs.into_obj()).apply1(ps))
    } else if crate::server::snapshot_rpc::is_snapshot_method(method.as_str()) {
        // slean's proof-state snapshot RPC (spec 032 FR6): routed by its `textDocument.uri`.
        match crate::server::snapshot_rpc::route(method.as_str(), &params) {
            crate::server::snapshot_rpc::Route::Worker(uri) => uri,
            crate::server::snapshot_rpc::Route::Answer(j) => {
                write_message(Message::response(id, j), ctx)?;
                return Ok(Obj::boxed(0));
            }
            crate::server::snapshot_rpc::Route::Invalid(msg) => {
                write_message(
                    response_error(id, ErrorCode::InvalidParams, LString::new(&msg)),
                    ctx,
                )?;
                return Ok(Obj::boxed(0));
            }
        }
    } else {
        match crate::server::server::requests::route_lsp_request(&method, params.clone())?.view() {
            ExceptView::Error { a0: e } => {
                let re = crate::server::server::requests::request_error_to_lsp_response_error(
                    id.clone(),
                    e,
                );
                write_message(
                    response_error(re.id().clone(), re.code(), re.message().clone()),
                    ctx,
                )?;
                return Ok(Obj::boxed(0));
            }
            ExceptView::Ok { a0 } => a0.clone(),
            _ => unreachable!(),
        }
    };
    if !file_worker_exists(&file_id, ctx)? {
        // Clients send requests to closed files (and, VS Code, before opening them):
        // `contentModified` shows no "request failed" popup.
        write_message(
            response_error(
                id,
                ErrorCode::ContentModified,
                LString::new(&format!(
                    "Cannot process request to closed file '{}'",
                    file_id.as_str()
                )),
            ),
            ctx,
        )?;
        return Ok(Obj::boxed(0));
    }
    let r = Message::request(id, method, to_structured_q(params));
    try_write_message(file_id, r, ctx)
}

/// `Lean.Server.Watchdog.handleNotification method params` (ServerM).
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.handleNotification",
    io,
    boxed,
    types(ret = "()")
)]
pub fn handle_notification(
    method: LString,
    params: Json,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let parse = |inst: Obj| parse_params(FromJson::from_obj(inst), params.clone());
    match method.as_str() {
        "textDocument/didOpen" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_LEAN_DID_OPEN_TEXT_DOCUMENT_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_did_open(LeanDidOpenTextDocumentParams::from_obj(p), ctx)
        }
        "textDocument/didChange" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::text_sync::INST_FROM_JSON_DID_CHANGE_TEXT_DOCUMENT_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_did_change(Value::from_obj(p), ctx)
        }
        "textDocument/didClose" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::text_sync::INST_FROM_JSON_DID_CLOSE_TEXT_DOCUMENT_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_did_close(Value::from_obj(p), ctx)
        }
        "textDocument/didSave" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::text_sync::INST_FROM_JSON_DID_SAVE_TEXT_DOCUMENT_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_did_save(Value::from_obj(p), ctx)
        }
        "workspace/didChangeWatchedFiles" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::workspace::INST_FROM_JSON_DID_CHANGE_WATCHED_FILES_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            crate::server::server::watchdog::handle_did_change_watched_files(
                &Value::from_obj(p),
                ctx,
            )
        }
        "$/cancelRequest" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::cancel_params::INST_FROM_JSON_CANCEL_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            handle_cancel_request(Value::from_obj(p), ctx)
        }
        "$/lean/rpc/release" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_RPC_RELEASE_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            forward_notification(
                Value::from_obj(
                    crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_RPC_RELEASE_PARAMS
                        .get()
                        .clone()
                        .into_obj(),
                ),
                Value::from_obj(
                    crate::lean_globals::lean::server::file_source::INST_FILE_SOURCE_RPC_RELEASE_PARAMS
                        .get()
                        .clone()
                        .into_obj(),
                ),
                method.clone(),
                p,
                ctx,
            )
        }
        "$/lean/rpc/keepAlive" => {
            let p = parse(
                crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_RPC_KEEP_ALIVE_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            )?;
            forward_notification(
                Value::from_obj(
                    crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_RPC_KEEP_ALIVE_PARAMS
                        .get()
                        .clone()
                        .into_obj(),
                ),
                Value::from_obj(
                    crate::lean_globals::lean::server::file_source::INST_FILE_SOURCE_RPC_KEEP_ALIVE_PARAMS
                        .get()
                        .clone()
                        .into_obj(),
                ),
                method.clone(),
                p,
                ctx,
            )
        }
        _ => Ok(Obj::boxed(0)),
    }
}

/// `serverRequestData.modifyGet (·.translateInboundResponse id)`.
fn translate_inbound(
    id: RequestID,
    ctx: &ServerContext,
) -> Option<lean_types::lean::server::watchdog::RequestIDTranslation> {
    let srd =
        lean_obj::monad::LeanRef::<lean_types::lean::server::watchdog::ServerRequestData>::new(
            ctx.server_request_data().clone(),
        )
        .expect("serverRequestData is an IO.Ref");
    let mut translation = None;
    srd.modify(|d| {
        let r = server_request_data_translate_inbound_response(d, id);
        let (t, d) = r.view();
        translation = t.get().cloned();
        d.clone()
    });
    translation
}

/// `Lean.Server.Watchdog.handleResponse id result` (ServerM): a client's response routed to the
/// worker whose request it answers.
#[lean_obj::lean_export("Lean.Server.Watchdog.handleResponse", io, boxed, types(ret = "()"))]
pub fn handle_response(id: RequestID, result: Json, ctx: &ServerContext) -> Result<Obj, IoError> {
    let Some(t) = translate_inbound(id, ctx) else {
        return Ok(Obj::boxed(0));
    };
    try_write_message(
        t.source_uri().clone(),
        Message::response(t.local_id().clone(), result),
        ctx,
    )
}

/// `Lean.Server.Watchdog.handleResponseError id code message data?` (ServerM).
#[lean_obj::lean_export("Lean.Server.Watchdog.handleResponseError", io, boxed, repr(x1 = u8), types(ret = "()"))]
pub fn handle_response_error(
    id: RequestID,
    code: ErrorCode,
    message: LString,
    data_q: LOption<Json>,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let Some(t) = translate_inbound(id, ctx) else {
        return Ok(Obj::boxed(0));
    };
    try_write_message(
        t.source_uri().clone(),
        Message::response_error(t.local_id().clone(), code, message, data_q),
        ctx,
    )
}

// ---------------------------------------------------------------------------------------------
// Main loop.

use lean_types::lean::server::watchdog::{ServerEvent, ServerEventView, WorkerEventView};

/// `throwServerError msg`: `IO.userError msg`.
fn server_error<T>(msg: String) -> Result<T, IoError> {
    Err(IoError::user_error(LString::new(&msg)))
}

/// `Lean.Server.Watchdog.shutdown` (ServerM): every worker terminated, then killed.
#[lean_obj::lean_export("Lean.Server.Watchdog.shutdown", io, boxed, types(ret = "()"))]
pub fn shutdown(ctx: &ServerContext) -> Result<Obj, IoError> {
    let file_workers = file_workers_ref(ctx).get();
    let entries = file_workers.foldl(Vec::new(), |mut v, k, fw| {
        v.push((k.clone(), fw.clone()));
        v
    });
    for (uri, _) in &entries {
        let _ = terminate_file_worker(uri.clone(), ctx);
    }
    for (_, fw) in entries {
        let _ = file_worker_kill_proc_and_wait(fw);
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.runClientTask` (ServerM): a task reading the client's next message.
#[lean_obj::lean_export("Lean.Server.Watchdog.runClientTask", io, boxed)]
pub fn run_client_task(ctx: &ServerContext) -> Result<ServerTask<ServerEvent>, IoError> {
    let st = lean_obj::Shared::new(ctx.clone());
    let read_msg = crate::server::support::closure_fn(1, move |_| {
        lean_obj::closure::est_out(
            read_message(st.get())
                .map(|msg| ServerEvent::client_msg(msg).into_obj())
                .map_err(Value::into_obj),
        )
    });
    let task = crate::server::server::server_task::io_as_task(read_msg.into_obj());
    let f = crate::server::support::closure_fn(1, |a| {
        let r = crate::server::support::arg1(a);
        match Except::<IoError, ServerEvent>::cast_ref(&r).view() {
            ExceptView::Ok { a0 } => a0.clone().into_obj(),
            ExceptView::Error { a0 } => ServerEvent::client_error(a0.clone()).into_obj(),
            _ => unreachable!(),
        }
    });
    Ok(ServerTask::from_obj(
        crate::server::server::server_task::map_cheap(f.into_obj(), task).into_obj(),
    ))
}

/// spec 031 FR124: the frontend a deferring start-up left, then the references, before the first
/// message past the handshake.
fn ensure_frontend(ctx: &ServerContext) -> Result<(), IoError> {
    static STARTED: std::sync::Once = std::sync::Once::new();
    let mut r = Ok(());
    if slean_leanobj::port::frontend_deferred() {
        slean_leanobj::port::frontend_needed();
        STARTED.call_once(|| r = start_loading_references(ctx.reference_data().clone()).map(drop));
    }
    r
}

/// `Lean.Server.Watchdog.mainLoop clientTask` (ServerM): handles the client's messages and the
/// workers' events until `shutdown`.
#[lean_obj::lean_export("Lean.Server.Watchdog.mainLoop", io, boxed, types(ret = "()"))]
pub fn main_loop(
    client_task: ServerTask<ServerEvent>,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let mut client_task = client_task;
    loop {
        let workers = file_workers_ref(ctx).get();
        let mut worker_tasks: Vec<ServerTask<Obj>> = Vec::new();
        for fw in workers.foldl(Vec::new(), |mut v, _, fw| {
            v.push(fw.clone());
            v
        }) {
            let Some(comm_task) = fw.comm_task_q().get().cloned() else {
                continue;
            };
            if get_worker_state(fw.clone(), ctx)? == WorkerState::Crashed {
                continue;
            }
            let fw = lean_obj::Shared::new(fw);
            let to_event = crate::server::support::closure_fn(1, move |a| {
                ServerEvent::worker_event(
                    fw.get().clone(),
                    WorkerEvent::from_obj(crate::server::support::arg1(a)),
                )
                .into_obj()
            });
            worker_tasks.push(crate::server::server::server_task::map_cheap(
                to_event.into_obj(),
                ServerTask::from_obj(comm_task.into_obj()),
            ));
        }
        worker_tasks.push(ServerTask::from_obj(client_task.clone().into_obj()));
        let ev = ServerEvent::from_obj(crate::server::server::server_task::wait_any(
            lean_types::List::from_vec(worker_tasks),
        ));
        match ev.view() {
            ServerEventView::ClientMsg { msg } => match msg.view() {
                lean_types::lean::data::json_rpc::MessageView::Request {
                    id,
                    method,
                    params_q,
                } => {
                    if method.as_str() == "shutdown" {
                        shutdown(ctx)?;
                        write_message(Message::response(id.clone(), Json::null()), ctx)?;
                        return Ok(Obj::boxed(0));
                    }
                    let Some(params) = params_q.get() else {
                        return server_error("Got invalid JSON-RPC message".into());
                    };
                    ensure_frontend(ctx)?;
                    let j = to_json_at(
                        crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_STRUCTURED
                            .get()
                            .clone()
                            .into_obj(),
                        params.clone().into_obj(),
                    );
                    crate::server::server::watchdog::handle_request(
                        id.clone(),
                        method.clone(),
                        j,
                        ctx,
                    )?;
                    client_task = run_client_task(ctx)?;
                }
                lean_types::lean::data::json_rpc::MessageView::Response { id, result } => {
                    handle_response(id.clone(), result.clone(), ctx)?;
                    client_task = run_client_task(ctx)?;
                }
                lean_types::lean::data::json_rpc::MessageView::ResponseError {
                    id,
                    code,
                    message,
                    data_q,
                } => {
                    handle_response_error(id.clone(), code, message.clone(), data_q.clone(), ctx)?;
                    client_task = run_client_task(ctx)?;
                }
                lean_types::lean::data::json_rpc::MessageView::Notification {
                    method,
                    params_q,
                } => {
                    let Some(params) = params_q.get() else {
                        return server_error("Got invalid JSON-RPC message".into());
                    };
                    ensure_frontend(ctx)?;
                    let j = to_json_at(
                        crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_STRUCTURED
                            .get()
                            .clone()
                            .into_obj(),
                        params.clone().into_obj(),
                    );
                    handle_notification(method.clone(), j, ctx)?;
                    client_task = run_client_task(ctx)?;
                }
                _ => unreachable!(),
            },
            ServerEventView::ClientError { e } => return Err(e.clone()),
            ServerEventView::WorkerEvent { fw, ev } => {
                let doc = fw.doc().clone();
                let uri = doc.uri().clone();
                match ev.view() {
                    WorkerEventView::IoError { e } => {
                        let s = slean_init::system::init::system::io_error::to_string(e.clone());
                        return server_error(format!(
                            "IO error while processing events for {}: {}",
                            uri.as_str(),
                            s.as_str()
                        ));
                    }
                    WorkerEventView::Crashed { exit_code } => {
                        let (error_code, cause) = if exit_code == 1 {
                            (ErrorCode::WorkerExited, "see stderr for exception")
                        } else {
                            (
                                ErrorCode::WorkerCrashed,
                                "likely due to a stack overflow or a bug",
                            )
                        };
                        error_pending_requests(
                            uri.clone(),
                            error_code,
                            LString::new(&format!(
                                "Server process for {} crashed, {}.",
                                uri.as_str(),
                                cause
                            )),
                            ctx,
                        )?;
                        let n = crate::server::server::utils::mk_file_progress_at_pos_notification(
                            doc,
                            &lean_types::init::prelude::PosRaw::mk(Nat::small(0)),
                            LeanFileProgressKind::FatalError,
                        );
                        let j = to_json_at(
                            crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_FILE_PROGRESS_PARAMS.get().clone().into_obj(),
                            n.param().clone().into_obj(),
                        );
                        write_message(notification_message(n.method().clone(), j), ctx)?;
                        set_worker_state(fw.clone(), WorkerState::Crashed, ctx)?;
                    }
                    WorkerEventView::Terminated => {
                        return server_error(
                            "Internal server error: Got termination event for worker that should have been removed".into(),
                        );
                    }
                    WorkerEventView::ImportsChanged => {
                        start_file_worker(doc, ctx)?;
                    }
                    _ => unreachable!(),
                }
            }
            _ => unreachable!(),
        }
    }
}

/// `Lean.Server.Watchdog.findWorkerPath` (IO): this executable, `$LEAN_SYSROOT/bin/lean` or
/// `$LEAN_WORKER_PATH`.
#[lean_obj::lean_export("Lean.Server.Watchdog.findWorkerPath", io, boxed)]
pub fn find_worker_path() -> Result<lean_types::init::system::file_path::FilePath, IoError> {
    use lean_types::init::system::file_path::FilePath;
    let mut worker_path = lean_types::externs::init::system::io::app_path()?;
    if let Some(path) =
        lean_types::externs::init::system::io::get_env(&LString::new("LEAN_SYSROOT")).get()
    {
        let p = slean_init::system::init::system::file_path::join(
            FilePath::mk(path.clone()),
            FilePath::mk(LString::new("bin")),
        );
        let p = slean_init::system::init::system::file_path::join(
            p,
            FilePath::mk(LString::new("lean")),
        );
        worker_path = slean_init::system::init::system::file_path::add_extension(
            p,
            slean_init::lean_globals::init::system::file_path::EXE_EXTENSION.get(),
        );
    }
    if let Some(path) =
        lean_types::externs::init::system::io::get_env(&LString::new("LEAN_WORKER_PATH")).get()
    {
        worker_path = FilePath::mk(path.clone());
    }
    Ok(worker_path)
}

/// `Lean.Server.Watchdog.handleWorkspaceSymbol p`: the definitions fuzzily matching the query,
/// best first (at most 1000).
#[lean_obj::lean_export("Lean.Server.Watchdog.handleWorkspaceSymbol", io, boxed)]
pub fn handle_workspace_symbol(
    p: lean_types::lean::data::lsp::language_features::WorkspaceSymbolParams,
    ctx: &ReferenceRequestContext,
) -> Result<
    lean_obj::LArray<lean_types::lean::data::lsp::language_features::SymbolInformation>,
    IoError,
> {
    use lean_types::lean::server::references::MatchedDefinition;
    if p.query().as_bytes().is_empty() {
        return Ok(lean_obj::LArray::new());
    }
    let query = lean_obj::Shared::new(p.query().clone());
    let filter_map_ident = crate::server::support::closure_fn(1, move |a| {
        let ident = Name::from_obj(crate::server::support::arg1(a));
        let ident = crate::core::private_name::private_to_user_name_q(ident.clone())
            .get()
            .cloned()
            .unwrap_or(ident);
        let ident = crate::server::support::name_to_string(&ident);
        match crate::data::data::fuzzy_matching::fuzzy_match_score_with_threshold_q(
            query.get(),
            &ident,
            0.2,
        )
        .get()
        {
            Some(score) => LOption::some(Prod::new(ident, score.clone())).into_obj(),
            None => LOption::<Obj>::none().into_obj(),
        }
    });
    let symbols = crate::server::server::references::references_definitions_matching(
        ctx.references().clone(),
        filter_map_ident.into_obj(),
        LOption::none(),
    );
    let key = |m: &MatchedDefinition<Obj>| -> (LString, f64) {
        let pr = Prod::<LString, lean_types::Boxed<f64>>::cast_ref(m.ident());
        let (i, s) = pr.view();
        (i.clone(), s.get())
    };
    let v: Vec<MatchedDefinition<Obj>> = symbols.iter().cloned().collect();
    let sorted = crate::server::support::merge_sort(
        &v,
        &mut |a: &MatchedDefinition<Obj>, b: &MatchedDefinition<Obj>| {
            let (i1, s1) = key(a);
            let (i2, s2) = key(b);
            if s1 == s2 {
                i1.as_str().chars().count() < i2.as_str().chars().count()
            } else {
                s1 > s2
            }
        },
    );
    let out: Vec<_> = sorted
        .iter()
        .take(1000)
        .map(|m| {
            lean_types::lean::data::lsp::language_features::SymbolInformation::mk(
                key(m).0,
                SymbolKind::Constant,
                lean_obj::LArray::new(),
                Location::mk(m.mod_uri().clone(), m.range().clone()),
                LOption::none(),
            )
        })
        .collect();
    Ok(lean_obj::LArray::from_vec(out))
}

/// `modifyReferences f` with a Rust `f`.
fn modify_references_with(ctx: &ServerContext, f: impl FnOnce(References) -> References) {
    atomically(ctx.reference_data(), |r| {
        r.modify(|rd| {
            let refs = rd.references().clone();
            let rd = rd.with_references(references_empty());
            rd.with_references(f(refs))
        })
    });
}

/// `Lean.Server.Watchdog.handleDidChangeWatchedFiles p` (ServerM): dependents of changed .lean
/// files told they are stale; changed .ilean files (re)loaded or forgotten.
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.handleDidChangeWatchedFiles",
    io,
    boxed,
    types(ret = "()")
)]
pub fn handle_did_change_watched_files(
    p: &lean_types::lean::data::lsp::workspace::DidChangeWatchedFilesParams,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    use lean_types::init::system::file_path::FilePath;
    use lean_types::lean::data::lsp::workspace::FileChangeType;
    use slean_rt::containers::tree_set::TreeSetExt;
    let changes: Vec<(lean_types::lean::data::lsp::workspace::FileEvent, FilePath)> = p
        .changes()
        .iter()
        .filter_map(|c| {
            crate::core::rt::compat::file_uri_to_path_q(c.uri())
                .get()
                .cloned()
                .map(|path| (c.clone(), path))
        })
        .collect();
    let ext_is = |path: &FilePath, e: &str| {
        slean_init::system::init::system::file_path::extension(path.clone())
            .get()
            .is_some_and(|x| x.as_str() == e)
    };
    let lean_changes: Vec<_> = changes
        .iter()
        .filter(|(_, path)| ext_is(path, "lean"))
        .cloned()
        .collect();
    // spec 031 FR118: a module's `.slean` changing changes the `.ilean` it holds.
    let ilean_changes: Vec<_> = changes
        .iter()
        .filter_map(|(c, path)| {
            if ext_is(path, "ilean") {
                return Some((c.clone(), path.clone()));
            }
            if !ext_is(path, "slean") {
                return None;
            }
            use lean_types::init::system::file_path::FilePathApi as _;
            let ilean = std::path::Path::new(path.to_string().as_str()).with_extension("ilean");
            let deleted = c.r#type() == FileChangeType::Deleted;
            (deleted || slean_pack::ilean::held(&ilean)).then(|| {
                (
                    c.clone(),
                    FilePath::mk(LString::new(&ilean.to_string_lossy())),
                )
            })
        })
        .collect();
    if !lean_changes.is_empty() {
        let import_data =
            lean_obj::monad::LeanRef::<lean_types::lean::server::watchdog::ImportData>::new(
                ctx.import_data().clone(),
            )
            .expect("importData is an IO.Ref")
            .get();
        for (c, _) in &lean_changes {
            let dependents = import_data
                .imported_by()
                .get(cmp_str, c.uri())
                .cloned()
                .unwrap_or_else(UriSet::empty);
            for dependent in dependents.foldl(Vec::new(), |mut v, k| {
                v.push(k.clone());
                v
            }) {
                notify_about_stale_dependency(dependent, c.uri().clone(), ctx)?;
            }
        }
    }
    if !ilean_changes.is_empty() {
        let olean_search_path = lean_types::List::<FilePath>::from_obj(
            lean_obj::monad::LeanRef::<Obj>::new(
                crate::lean_globals::lean::util::path::SEARCH_PATH_REF
                    .get()
                    .clone(),
            )
            .expect("searchPathRef is an IO.Ref")
            .get(),
        );
        for (c, path) in ilean_changes {
            if c.r#type() == FileChangeType::Deleted {
                modify_references_with(ctx, |refs| {
                    crate::server::server::references::references_remove_ilean(refs, &path)
                });
                continue;
            }
            let in_search_path = crate::data::util::path::search_module_name_of_file_name(
                path.clone(),
                &olean_search_path,
            )?
            .get()
            .is_some();
            if !in_search_path {
                continue;
            }
            let r: Result<(), IoError> = (|| {
                let ilean = crate::server::server::references::ilean_load(&path)?;
                if c.r#type() == FileChangeType::Changed {
                    modify_references_io_with(ctx, |refs| {
                        let refs =
                            crate::server::server::references::references_remove_ilean(refs, &path);
                        crate::server::server::references::references_add_ilean(
                            refs,
                            path.clone(),
                            ilean,
                        )
                    })
                } else {
                    modify_references_io_with(ctx, |refs| {
                        crate::server::server::references::references_add_ilean(
                            refs,
                            path.clone(),
                            ilean,
                        )
                    })
                }
            })();
            match r {
                Ok(()) => {}
                // The .ilean vanished.
                Err(e)
                    if matches!(
                        e.view(),
                        lean_types::init::system::io_error::ErrorView::NoFileOrDirectory { .. }
                    ) =>
                {
                    modify_references_with(ctx, |refs| {
                        crate::server::server::references::references_remove_ilean(refs, &path)
                    });
                }
                Err(e) => return Err(e),
            }
        }
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.startLoadingReferences referenceData` (IO): the .ileans of the search
/// path loaded in a task (load errors ignored), the task recorded as the loading task.
///
/// version-diff 4.36..4.37 (V4_37): from v4.37 an .ilean reached twice through the search path
/// (the same real path) is loaded once. v4.37's experimental memory-backed .ileans
/// (`LEAN_EXPERIMENTAL_CHECK_FOR_MEMORY_BACKED_ILEANS`) are not read: the .ilean itself is, with the
/// same references (DIFFERENCES.md).
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.startLoadingReferences",
    io,
    boxed,
    types(ret = "()")
)]
pub fn start_loading_references(
    reference_data: lean_types::lean_std::sync::mutex::Mutex<
        lean_types::lean::server::watchdog::ReferenceData,
    >,
) -> Result<Obj, IoError> {
    let rd_mutex = lean_obj::Shared::new(reference_data.clone());
    let act = crate::server::support::closure_fn(1, move |_| {
        let r: Result<Obj, IoError> = (|| {
            let olean_search_path =
                lean_types::List::<lean_types::init::system::file_path::FilePath>::from_obj(
                    lean_obj::monad::LeanRef::<Obj>::new(
                        crate::lean_globals::lean::util::path::SEARCH_PATH_REF
                            .get()
                            .clone(),
                    )
                    .expect("searchPathRef is an IO.Ref")
                    .get(),
                );
            use lean_types::init::system::file_path::FilePathApi as _;
            let mut visited_paths = std::collections::HashSet::<std::path::PathBuf>::new();
            let mut paths: Vec<lean_types::init::system::file_path::FilePath> =
                crate::data::util::path::find_all_with_ext(
                    &olean_search_path,
                    LString::new("ilean"),
                )?
                .iter()
                .cloned()
                .collect();
            // spec 031 FR118: and the `.ilean` files the search path's packs hold.
            // Each once: a search path naming a directory twice (the toolchain's) lists its
            // `.ilean` files twice, and a second load replaces the first with the same data.
            let mut seen = std::collections::HashSet::new();
            paths.retain(|p| seen.insert(p.to_string().as_str().to_owned()));
            for dir in olean_search_path.iter() {
                for p in slean_pack::ilean::under(std::path::Path::new(dir.to_string().as_str())) {
                    let s = p.to_string_lossy().into_owned();
                    if seen.insert(s.clone()) {
                        paths.push(lean_types::init::system::file_path::FilePath::mk(
                            LString::new(&s),
                        ));
                    }
                }
            }
            // spec 042 FR5: each module's source looked up once for the whole load.
            let src = crate::data::util::path::get_src_search_path()?;
            crate::data::util::path::with_source_lookups(src, || {
                for path in paths.iter() {
                    let loaded: Result<(), IoError> = (|| {
                        if false {
                            // `FS.realPath` failing is a load error like any other: skipped.
                            let Ok(real) = std::fs::canonicalize(path.to_string().as_str()) else {
                                return Ok(());
                            };
                            if !visited_paths.insert(real) {
                                return Ok(());
                            }
                        }
                        let ilean = crate::server::server::references::ilean_load(path)?;
                        atomically(rd_mutex.get(), |r| {
                            let rd = r.get();
                            let refs = rd.references().clone();
                            let rd = rd.with_references(references_empty());
                            let refs = crate::server::server::references::references_add_ilean(
                                refs,
                                path.clone(),
                                ilean,
                            )?;
                            r.set(rd.with_references(refs));
                            Ok(())
                        })
                    })();
                    // A race with the build system, for example: not fatal.
                    let _ = loaded;
                }
            });
            Ok(Obj::boxed(0))
        })();
        lean_obj::closure::est_out(r.map_err(Value::into_obj))
    });
    let task = crate::server::server::server_task::io_as_task(act.into_obj());
    let to_unit = crate::server::support::closure_fn(1, |_| Obj::boxed(0));
    let loading = crate::server::server::server_task::map_cheap(to_unit.into_obj(), task);
    atomically(&reference_data, |r| {
        r.modify(|rd| rd.with_loading_task(ServerTask::from_obj(loading.into_obj())))
    });
    Ok(Obj::boxed(0))
}

// ---------------------------------------------------------------------------------------------
// Requests handled by the watchdog.

/// A `α → ReaderT ReferenceRequestContext IO β` handler closure of a Rust function.
fn ref_handler(f: fn(Obj, &ReferenceRequestContext) -> Result<Obj, IoError>) -> Obj {
    crate::server::support::closure_fn(3, move |args| {
        let mut a = args.into_iter();
        let p = a.next().unwrap();
        let rctx = ReferenceRequestContext::from_obj(a.next().unwrap());
        lean_obj::closure::est_out(f(p, &rctx).map_err(Value::into_obj))
    })
    .into_obj()
}

/// `toString id` of a request id.
fn request_id_string(id: &RequestID) -> String {
    use lean_types::lean::data::json_rpc::RequestIDView;
    match id.view() {
        RequestIDView::Str { s } => format!("\"{}\"", s.as_str()),
        RequestIDView::Num { n } => crate::data::data::json::to_string(n.clone())
            .as_str()
            .to_string(),
        _ => "null".to_string(),
    }
}

/// `Lean.Server.Watchdog.handleReferenceRequest α β id params handler` (ServerM): the handler
/// run on the current references in its own task, its result or error written.
#[lean_obj::lean_export("Lean.Server.Watchdog.handleReferenceRequest", erased = [0, 1], io, boxed, red_arg(x2, x3, x4, x5, x6, x7 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn handle_reference_request(
    from_json: FromJson<Obj>,
    to_json: lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
    id: RequestID,
    params: Json,
    handler: Obj,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let file_worker_mods = file_workers_ref(ctx)
        .get()
        .foldl(TreeMap::empty(), |m: TreeMap<LString, Name>, k, fw| {
            m.insert(cmp_str, k.clone(), fw.doc().r#mod().clone())
        });
    let references = get_references(ctx)?;
    let (ctx, from_json, to_json) = (
        lean_obj::Shared::new(ctx.clone()),
        lean_obj::Shared::new(from_json),
        lean_obj::Shared::new(to_json),
    );
    let (id, params, handler) = (
        lean_obj::Shared::new(id),
        lean_obj::Shared::new(params),
        lean_obj::Shared::new(handler),
    );
    let (file_worker_mods, references) = (
        lean_obj::Shared::new(file_worker_mods),
        lean_obj::Shared::new(references),
    );
    let act = crate::server::support::closure_fn(1, move |_| {
        let (ctx, from_json, to_json) = (ctx.get(), from_json.get(), to_json.get());
        let (id, params, handler) = (id.get(), params.get(), handler.get());
        let (file_worker_mods, references) = (file_worker_mods.get(), references.get());
        let r: Result<(), IoError> = (|| {
            let p = parse_params(from_json.clone(), params.clone())?;
            let rctx = ReferenceRequestContext::mk(file_worker_mods.clone(), references.clone());
            let result = crate::server::support::run_io(handler, vec![p, rctx.into_obj()])
                .map_err(IoError::from_obj)?;
            let j = to_json_at(to_json.clone().into_obj(), result);
            write_message(Message::response(id.clone(), j), ctx).map(|_| ())
        })();
        let r = match r {
            Ok(()) => Ok(Obj::boxed(0)),
            Err(e) => {
                let e_s = slean_init::system::init::system::io_error::to_string(e);
                write_message(
                    response_error(
                        id.clone(),
                        ErrorCode::InternalError,
                        LString::new(&format!(
                            "Failed to process request {}: {}",
                            request_id_string(id),
                            e_s.as_str()
                        )),
                    ),
                    ctx,
                )
                .map(|_| Obj::boxed(0))
            }
        };
        lean_obj::closure::est_out(r.map_err(Value::into_obj))
    });
    let _ = crate::server::server::server_task::io_as_task(act.into_obj());
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.handleRequest id method params` (ServerM): reference requests answered
/// here, `$/lean/waitForILeans` answered once the worker's .ilean data is final, everything else
/// forwarded to the document's worker.
#[lean_obj::lean_export("Lean.Server.Watchdog.handleRequest", io, boxed, types(ret = "()"))]
pub fn handle_request(
    id: RequestID,
    method: LString,
    params: Json,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    use lean_types::lean::data::json::from_to_json::basic::ToJson;
    let fj = |inst: Obj| FromJson::<Obj>::from_obj(inst);
    let arr = |inst: Obj| {
        ToJson::<Obj>::from_obj(
            crate::data::data::json_from_to::inst_to_json_array(ToJson::from_obj(inst)).into_obj(),
        )
    };
    let opt = |inst: Obj| {
        ToJson::<Obj>::from_obj(
            crate::data::data::json_from_to::inst_to_json_option(ToJson::from_obj(inst)).into_obj(),
        )
    };
    let handle = |from_json: FromJson<Obj>, to_json: ToJson<Obj>, handler: Obj| {
        handle_reference_request(from_json, to_json, id.clone(), params.clone(), handler, ctx)
    };
    match method.as_str() {
        "textDocument/references" => handle(
            fj(
                crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_REFERENCE_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            ),
            arr(crate::lean_globals::lean::data::lsp::basic::INST_TO_JSON_LOCATION
                .get()
                .clone()
                .into_obj()),
            ref_handler(|p, c| handle_reference(&Value::from_obj(p), c).map(Value::into_obj)),
        ),
        "workspace/symbol" => handle(
            fj(
                crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_WORKSPACE_SYMBOL_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            ),
            arr(
                crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_SYMBOL_INFORMATION
                    .get()
                    .clone()
                    .into_obj(),
            ),
            ref_handler(|p, c| handle_workspace_symbol(Value::from_obj(p), c).map(Value::into_obj)),
        ),
        "textDocument/prepareCallHierarchy" => handle(
            fj(
                crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_CALL_HIERARCHY_PREPARE_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            ),
            arr(
                crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_CALL_HIERARCHY_ITEM
                    .get()
                    .clone()
                    .into_obj(),
            ),
            ref_handler(|p, c| {
                handle_prepare_call_hierarchy(&Value::from_obj(p), c).map(Value::into_obj)
            }),
        ),
        "callHierarchy/incomingCalls" => handle(
            fj(
                crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_CALL_HIERARCHY_INCOMING_CALLS_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            ),
            arr(
                crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_CALL_HIERARCHY_INCOMING_CALL
                    .get()
                    .clone()
                    .into_obj(),
            ),
            ref_handler(|p, c| {
                crate::server::server::watchdog::hashed::handle_call_hierarchy_incoming_calls(
                    Value::from_obj(p),
                    c,
                )
                .map(Value::into_obj)
            }),
        ),
        "callHierarchy/outgoingCalls" => handle(
            fj(
                crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_CALL_HIERARCHY_OUTGOING_CALLS_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            ),
            arr(
                crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_CALL_HIERARCHY_OUTGOING_CALL
                    .get()
                    .clone()
                    .into_obj(),
            ),
            ref_handler(|p, c| {
                crate::server::server::watchdog::hashed::handle_call_hierarchy_outgoing_calls(
                    Value::from_obj(p),
                    c,
                )
                .map(Value::into_obj)
            }),
        ),
        "$/lean/prepareModuleHierarchy" => handle(
            fj(
                crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_LEAN_PREPARE_MODULE_HIERARCHY_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            ),
            opt(crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_MODULE
                .get()
                .clone()
                .into_obj()),
            ref_handler(|p, c| {
                handle_prepare_module_hierarchy(Value::from_obj(p), c).map(Value::into_obj)
            }),
        ),
        "$/lean/moduleHierarchy/imports" => handle(
            fj(
                crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_LEAN_MODULE_HIERARCHY_IMPORTS_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            ),
            arr(crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_IMPORT
                .get()
                .clone()
                .into_obj()),
            ref_handler(|p, c| {
                crate::server::server::watchdog::hashed::handle_module_hierarchy_imports(
                    Value::from_obj(p),
                    c,
                )
                .map(Value::into_obj)
            }),
        ),
        "$/lean/moduleHierarchy/importedBy" => handle(
            fj(
                crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_LEAN_MODULE_HIERARCHY_IMPORTED_BY_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            ),
            arr(crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_IMPORT
                .get()
                .clone()
                .into_obj()),
            ref_handler(|p, c| {
                handle_module_hierarchy_imported_by(Value::from_obj(p), c).map(Value::into_obj)
            }),
        ),
        "textDocument/prepareRename" => handle(
            fj(
                crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_PREPARE_RENAME_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            ),
            opt(crate::lean_globals::lean::data::lsp::basic_aux::INST_TO_JSON_RANGE
                .get()
                .clone()
                .into_obj()),
            ref_handler(|p, c| handle_prepare_rename(&Value::from_obj(p), c).map(Value::into_obj)),
        ),
        "textDocument/rename" => handle(
            fj(crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_RENAME_PARAMS
                .get()
                .clone()
                .into_obj()),
            ToJson::from_obj(
                crate::lean_globals::lean::data::lsp::basic::INST_TO_JSON_WORKSPACE_EDIT
                    .get()
                    .clone()
                    .into_obj(),
            ),
            ref_handler(|p, c| {
                crate::server::server::watchdog::hashed::handle_rename(Value::from_obj(p), c)
                    .map(Value::into_obj)
            }),
        ),
        "$/lean/waitForILeans" => {
            let rd = atomically(ctx.reference_data(), |r| r.get());
            let _ = crate::server::server::server_task::wait(rd.loading_task().clone());
            let p = parse_params(
                fj(crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_WAIT_FOR_I_LEANS_PARAMS
                    .get()
                    .clone()
                    .into_obj()),
                params,
            )?;
            let p = lean_types::lean::data::lsp::extra::WaitForILeansParams::from_obj(p);
            let wait_response = |ctx: &ServerContext| {
                let to_json = crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_WAIT_FOR_I_LEANS
                    .get()
                    .clone();
                let j = to_json_at(to_json.into_obj(), Obj::boxed(0));
                write_message(Message::response(id.clone(), j), ctx)
            };
            let (Some(uri), Some(version)) =
                (p.uri_q().get().cloned(), p.version_q().get().cloned())
            else {
                wait_response(ctx)?;
                return Ok(Obj::boxed(0));
            };
            if get_file_worker_q(&uri, ctx)?.get().is_none() {
                write_message(
                    response_error(
                        id.clone(),
                        ErrorCode::ContentModified,
                        LString::new(&format!(
                            "Cannot process '$/lean/waitForILeans' request to closed file '{}'",
                            uri.as_str()
                        )),
                    ),
                    ctx,
                )?;
                return Ok(Obj::boxed(0));
            }
            atomically(ctx.reference_data(), |r| {
                let defer_response = || {
                    r.modify(|rd| {
                        rd.update_pending_wait_for_i_lean_requests(|pending| pending.push(
                            WaitForILeanRequest::mk(uri.clone(), id.clone(), version.clone()),
                        ))
                    })
                };
                let Some(last) = r
                    .get()
                    .finalized_worker_i_lean_versions()
                    .get(cmp_str, &uri)
                    .cloned()
                else {
                    defer_response();
                    return Ok(Obj::boxed(0));
                };
                if last < version {
                    defer_response();
                    return Ok(Obj::boxed(0));
                }
                wait_response(ctx)?;
                Ok(Obj::boxed(0))
            })
        }
        _ => forward_request_to_worker(id, method, params, ctx),
    }
}

// ---------------------------------------------------------------------------------------------
// Initialization.

lean_obj::import! {
    /// `Std.Channel.new`
    pub fn channel_new<T0: lean_obj::Value>(capacity1: lean_types::Option<lean_obj::Nat>) -> lean_types::lean_std::sync::channel::Channel<T0> = "l_Std_Channel_new"(_, capacity1);
}

/// `Lean.Server.Watchdog.initAndRunWatchdog args i o` (IO): the server state set up, the
/// `initialize` request answered, then the main loop.
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.initAndRunWatchdog",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_and_run_watchdog(
    args: lean_types::List<LString>,
    i: lean_types::init::system::io::Stream,
    o: lean_types::init::system::io::Stream,
) -> Result<Obj, IoError> {
    use lean_types::lean::server::watchdog::{
        ImportData, LogData, ReferenceData, RequestData, ServerRequestData,
    };
    let worker_path = find_worker_path()?;
    let reference_data: lean_types::lean_std::sync::mutex::Mutex<ReferenceData> =
        lean_obj::retype(slean_init::system::lean_std::sync::mutex::mutex_new(
            ReferenceData::mk(
                ServerTask::from_obj(
                    crate::server::server::server_task::pure(Obj::boxed(0)).into_obj(),
                ),
                references_empty(),
                TreeMap::empty(),
                lean_obj::LArray::new(),
            )
            .into_obj(),
        ));
    // spec 031 FR124: else with the frontend, on the first message past the handshake.
    if !slean_leanobj::port::frontend_deferred() {
        start_loading_references(reference_data.clone())?;
    }
    let file_workers_ref = lean_obj::monad::LeanRef::alloc(FileWorkers::empty());
    let server_request_data =
        lean_obj::monad::LeanRef::alloc(ServerRequestData::mk(TreeMap::empty(), Nat::small(0)));
    let import_data =
        lean_obj::monad::LeanRef::alloc(ImportData::mk(TreeMap::empty(), TreeMap::empty()));
    let request_data: lean_types::lean_std::sync::mutex::Mutex<RequestData> =
        request_data_mutex_new();
    let init_request = crate::data::data::stream_io::read_lsp_request_as_typed::<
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
    let result = lean_types::lean::data::lsp::init_shutdown::InitializeResult::mk(
        crate::lean_globals::lean::server::watchdog::MK_LEAN_SERVER_CAPABILITIES
            .get()
            .clone(),
        LOption::some(lean_types::lean::data::lsp::init_shutdown::ServerInfo::mk(
            LString::new("Lean 4 Server"),
            LOption::some(LString::new("0.3.0")),
        )),
    );
    // spec 032 FR1: the proof-state snapshot methods advertised in `capabilities.experimental`.
    crate::data::data::stream_io::write_lsp_response(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_JSON
                .get()
                .clone(),
        )),
        o.clone(),
        lean_types::lean::data::json_rpc::Response::mk(
            init_request.id().clone(),
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                crate::server::snapshot_rpc::initialize_result_json(result),
            )),
        ),
    )?;
    let params = init_request.param().clone();
    let log_cfg_q = params
        .initialization_options_q()
        .get()
        .and_then(|o| o.log_cfg_q().get().cloned());
    let log_cfg =
        crate::server::server::logging::of_lsp_log_config(LOption::from_option(log_cfg_q))?;
    let log_chan = if log_cfg.is_enabled() {
        LOption::some(channel_new(LOption::some(Nat::small(1024))))
    } else {
        LOption::none()
    };
    let log_data = LogData::mk(log_cfg, log_chan);
    run_message_logging_task(log_data.clone())?;
    let ctx = ServerContext::mk(
        i,
        o,
        log_data,
        args,
        file_workers_ref.as_obj().clone(),
        params,
        worker_path,
        reference_data,
        server_request_data.as_obj().clone(),
        import_data.as_obj().clone(),
        request_data,
    );
    init_and_run_watchdog_aux(&ctx)
}

/// `Lean.Server.Watchdog.watchdogMain args` (IO): the watchdog on stdin/stdout, the process
/// exiting at the end (1 after an error, printed to stderr).
#[lean_obj::lean_export("Lean.Server.Watchdog.watchdogMain", io, boxed)]
pub fn watchdog_main(args: lean_types::List<LString>) -> Result<u32, IoError> {
    let i = lean_types::externs::init::system::io::get_stdin();
    let o = lean_types::externs::init::system::io::get_stdout();
    let e = lean_types::externs::init::system::io::get_stderr();
    let r: Result<u32, IoError> = match init_and_run_watchdog(args, i, o) {
        Ok(_) => lean_types::externs::init::system::io::force_exit::<lean_types::Boxed<u32>>(0)
            .map(|b| b.get()),
        Err(err) => {
            let s = slean_init::system::init::system::io_error::to_string(err);
            slean_init::system::init::system::io::stream_put_str_ln(
                e,
                LString::new(&format!("Watchdog error: {}", s.as_str())),
            )
            .and_then(|_| {
                lean_types::externs::init::system::io::force_exit::<lean_types::Boxed<u32>>(1)
                    .map(|b| b.get())
            })
        }
    };
    // `finally`
    let _ = r;
    lean_types::externs::init::system::io::force_exit::<lean_types::Boxed<u32>>(1).map(|b| b.get())
}

/// `Lean.Server.Watchdog.initAndRunWatchdogAux` (ServerM): after `initialized`, the file
/// watchers registered and the main loop run (everything shut down on an error); then requests
/// are refused until `exit`.
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.initAndRunWatchdogAux",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_and_run_watchdog_aux(ctx: &ServerContext) -> Result<Obj, IoError> {
    use lean_types::lean::data::lsp::client::{Registration, RegistrationParams};
    use lean_types::lean::data::lsp::workspace::{
        DidChangeWatchedFilesRegistrationOptions, FileSystemWatcher,
    };
    let r: Result<(), IoError> = (|| {
        let _ = crate::data::data::stream_io::read_lsp_notification_as(
            ctx.h_in().clone(),
            LString::new("initialized"),
            FromJson::from_obj(
                crate::lean_globals::lean::data::lsp::init_shutdown::INST_FROM_JSON_INITIALIZED_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            ),
        )?;
        let watchers =
            DidChangeWatchedFilesRegistrationOptions::mk(lean_obj::LArray::from_vec(vec![
                FileSystemWatcher::mk(LString::new("**/*.lean"), LOption::none()),
                FileSystemWatcher::mk(LString::new("**/*.ilean"), LOption::none()),
                // spec 031 FR118: a native build's modules keep their `.ilean` in their `.slean`.
                FileSystemWatcher::mk(LString::new("**/*.slean"), LOption::none()),
            ]));
        let options = to_json_at(
            crate::lean_globals::lean::data::lsp::workspace::INST_TO_JSON_DID_CHANGE_WATCHED_FILES_REGISTRATION_OPTIONS.get().clone().into_obj(),
            watchers.into_obj(),
        );
        let params = RegistrationParams::mk(lean_obj::LArray::from_vec(vec![Registration::mk(
            LString::new("lean_watcher"),
            LString::new("workspace/didChangeWatchedFiles"),
            LOption::some(options),
        )]));
        // `toJson (some params)`.
        let param_json = to_json_at(
            crate::lean_globals::lean::data::lsp::client::INST_TO_JSON_REGISTRATION_PARAMS
                .get()
                .clone()
                .into_obj(),
            params.into_obj(),
        );
        write_message(
            Message::request(
                RequestID::str(LString::new("register_lean_watcher")),
                LString::new("client/registerCapability"),
                to_structured_q(param_json),
            ),
            ctx,
        )?;
        let client_task = run_client_task(ctx)?;
        main_loop(client_task, ctx)?;
        Ok(())
    })();
    if let Err(err) = r {
        shutdown(ctx)?;
        return Err(err);
    }
    loop {
        // VS Code sometimes closes the stream instead of sending `exit`: as if it had.
        let msg = crate::data::data::stream_io::read_lsp_message(ctx.h_in().clone())
            .unwrap_or_else(|_| Message::notification(LString::new("exit"), LOption::none()));
        match msg.view() {
            lean_types::lean::data::json_rpc::MessageView::Notification { method, params_q }
                if method.as_str() == "exit" && params_q.get().is_none() =>
            {
                break;
            }
            lean_types::lean::data::json_rpc::MessageView::Request { id, .. } => {
                // The LSP spec suggests erroring requests after `shutdown` this way.
                write_message(
                    response_error(
                        id.clone(),
                        ErrorCode::InvalidRequest,
                        LString::new("Request received after 'shutdown' request."),
                    ),
                    ctx,
                )?;
            }
            _ => continue,
        }
    }
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    /// `Std.Channel.recv`
    pub fn channel_recv<T0: lean_obj::Value>(inst1: lean_types::init::prelude::Inhabited<T0>, ch2: lean_types::lean_std::sync::channel::Channel<T0>) -> lean_types::Task<T0> = "l_Std_Channel_recv"(_, inst1, ch2);
}

/// `Option.get!` of `none`: its panic, then the default.
fn option_get_panic<T: Value>(inhabited: &lean_types::init::prelude::Inhabited<T>) -> T {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Init.Data.Option.BasicAux"),
        &LString::new("Option.get!"),
        Nat::small(22),
        Nat::small(14),
        &LString::new("value is none"),
    );
    lean_types::externs::init::prelude::panic_core::<T>(inhabited, msg)
}

/// `Lean.Server.Watchdog.runMessageLoggingTask logData` (IO): with logging on, a task writing
/// every message of the log channel to the log file.
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.runMessageLoggingTask",
    io,
    boxed,
    types(ret = "()")
)]
pub fn run_message_logging_task(
    log_data: lean_types::lean::server::watchdog::LogData,
) -> Result<Obj, IoError> {
    use lean_types::lean::server::watchdog::{LogMsg, LogMsgView};
    use slean_rt::containers::hash_map::raw;
    use slean_rt::containers::key::Instances;
    let Some(ch) = log_data.chan_q().get().cloned() else {
        return Ok(Obj::boxed(0));
    };
    let (log_data, ch) = (lean_obj::Shared::new(log_data), lean_obj::Shared::new(ch));
    let act = crate::server::support::closure_fn(1, move |_| {
        let r: Result<Obj, IoError> = (|| {
            let (log_data, ch) = (log_data.get(), ch.get());
            // `FS.Mode.append`.
            let log_file = lean_types::externs::init::system::io::mk(log_data.cfg().log_file(), 4)?;
            let mut pending = raw::empty(slean_rt::containers::hash_map::DEFAULT_CAPACITY);
            let beq = crate::lean_globals::lean::data::json_rpc::INST_B_EQ_REQUEST_ID
                .get()
                .clone()
                .into_obj();
            let hash = crate::lean_globals::lean::data::json_rpc::INST_HASHABLE_REQUEST_ID
                .get()
                .clone()
                .into_obj();
            let ops = Instances {
                beq: &beq,
                hash: &hash,
            };
            loop {
                let task = channel_recv(
                    crate::lean_globals::lean::server::watchdog::INST_INHABITED_LOG_MSG
                        .get()
                        .clone(),
                    ch.clone(),
                );
                let msg: LogMsg = lean_types::externs::init::system::io::io_wait(task);
                let (direction, msg) = match msg.view() {
                    LogMsgView::Deserialized { direction, msg } => (direction, msg.clone()),
                    LogMsgView::Serialized { direction, msg } => {
                        let parsed = parse_message(msg.clone()).ok();
                        let msg = match parsed {
                            Some(m) => m,
                            None => {
                                option_get_panic(&lean_types::init::prelude::Inhabited::from_obj(
                                    crate::lean_globals::lean::data::json_rpc::INST_INHABITED_MESSAGE
                                        .get()
                                        .clone()
                                        .into_obj(),
                                ))
                            }
                        };
                        (direction, msg)
                    }
                    _ => unreachable!(),
                };
                let pending_map =
                    lean_types::lean_std::data::hash_map::basic::HashMap::from_obj(pending.clone());
                crate::server::server::logging::write_log_entry(
                    log_data.cfg(),
                    &pending_map,
                    &log_file,
                    lean_types::lean::data::json_rpc::MessageDirection::from_repr(direction as u8),
                    msg.clone(),
                )?;
                match msg.view() {
                    lean_types::lean::data::json_rpc::MessageView::Request { id, .. } => {
                        let method = match crate::server::server::logging::message_method_q(msg.clone()).get() {
                            Some(m) => m.clone(),
                            None => option_get_panic(&lean_types::init::prelude::Inhabited::from_obj(
                                crate::lean_globals::lean::server::logging::INST_INHABITED_MESSAGE_METHOD.get().clone().into_obj(),
                            )),
                        };
                        pending = raw::insert(
                            &ops,
                            pending,
                            id.clone().into_obj(),
                            method.into_obj(),
                            true,
                        );
                    }
                    lean_types::lean::data::json_rpc::MessageView::Response { id, .. }
                    | lean_types::lean::data::json_rpc::MessageView::ResponseError { id, .. } => {
                        pending = raw::erase(&ops, pending, &id.clone().into_obj());
                    }
                    _ => {}
                }
            }
        })();
        lean_obj::closure::est_out(r.map_err(Value::into_obj))
    });
    let _ = crate::server::server::server_task::io_as_task(act.into_obj());
    Ok(Obj::boxed(0))
}

// The module's constants and instances, built here (spec 002 FR16).

/// `Lean.Server.Watchdog.RequestData.empty`.
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.RequestData.empty",
    module = "Lean.Server.Watchdog"
)]
pub fn request_data_empty() -> lean_types::lean::server::watchdog::RequestData {
    use lean_types::lean::server::watchdog::{RequestData, RequestDataApi as _};
    use slean_rt::containers::tree_map::TreeMapExt as _;
    RequestData::mk(
        lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
        lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
    )
}

/// `Lean.Server.Watchdog.RequestQueueMap.empty`: `⟨0, {}, {}⟩`.
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.RequestQueueMap.empty",
    module = "Lean.Server.Watchdog"
)]
pub fn request_queue_map_empty() -> lean_types::lean::server::watchdog::RequestQueueMap {
    use lean_types::lean::server::watchdog::{RequestQueueMap, RequestQueueMapApi as _};
    use slean_rt::containers::tree_map::TreeMapExt as _;
    RequestQueueMap::mk(
        Nat::small(0),
        lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
        lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
    )
}

/// `Lean.Server.Watchdog.RequestQueueMap.instEmptyCollection`.
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.RequestQueueMap.instEmptyCollection",
    module = "Lean.Server.Watchdog"
)]
pub fn request_queue_map_inst_empty_collection()
-> lean_types::init::core::EmptyCollection<lean_types::lean::server::watchdog::RequestQueueMap> {
    lean_types::init::core::EmptyCollection::from_obj(request_queue_map_empty().into_obj())
}

/// `Lean.Server.Watchdog.mkLeanServerCapabilities`: what the server announces in its
/// `initialize` response.
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.mkLeanServerCapabilities",
    module = "Lean.Server.Watchdog"
)]
pub fn mk_lean_server_capabilities() -> lean_types::lean::data::lsp::capabilities::ServerCapabilities
{
    use lean_types::Boxed;
    use lean_types::lean::data::lsp::capabilities::{
        LeanServerCapabilities, LeanServerCapabilitiesApi as _, ServerCapabilities,
        ServerCapabilitiesApi as _,
    };
    use lean_types::lean::data::lsp::code_actions::{CodeActionOptions, CodeActionOptionsApi as _};
    use lean_types::lean::data::lsp::extra::{
        HighlightMatchesOptions, ModuleHierarchyOptions, RpcOptions, RpcOptionsApi as _,
    };
    use lean_types::lean::data::lsp::language_features::{
        CompletionOptions, CompletionOptionsApi as _, InlayHintOptions, InlayHintOptionsApi as _,
        SemanticTokensLegend, SemanticTokensLegendApi as _, SemanticTokensOptions,
        SemanticTokensOptionsApi as _, SignatureHelpOptions, SignatureHelpOptionsApi as _,
    };
    use lean_types::lean::data::lsp::text_sync::{
        TextDocumentSyncKind, TextDocumentSyncOptions, TextDocumentSyncOptionsApi as _,
    };
    let strs =
        |xs: &[&str]| lean_obj::LArray::from_vec(xs.iter().map(|s| LString::new(s)).collect());
    let text_document_sync = TextDocumentSyncOptions::mk(
        true,
        TextDocumentSyncKind::Incremental,
        false,
        false,
        // `save? := some { includeText := true }`.
        LOption::some(Boxed::new(true)),
    );
    let completion = CompletionOptions::mk(LOption::some(strs(&["."])), LOption::none(), true);
    let semantic_tokens = SemanticTokensOptions::mk(
        SemanticTokensLegend::mk(
            crate::lean_globals::lean::data::lsp::language_features::SEMANTIC_TOKEN_TYPE_NAMES
                .get()
                .clone(),
            crate::lean_globals::lean::data::lsp::language_features::SEMANTIC_TOKEN_MODIFIER_NAMES
                .get()
                .clone(),
        ),
        true,
        true,
    );
    let code_action = CodeActionOptions::mk(
        false,
        LOption::some(strs(&["quickfix", "refactor", "source.organizeImports"])),
        LOption::some(Boxed::new(true)),
    );
    let inlay_hint = InlayHintOptions::mk(false, LOption::some(Boxed::new(false)));
    let signature_help =
        SignatureHelpOptions::mk(false, LOption::some(strs(&[" "])), LOption::none());
    // `{}`: the empty structures, and `RpcWireFormat.v1`.
    let experimental = LeanServerCapabilities::mk(
        LOption::some(ModuleHierarchyOptions::from_obj(Obj::boxed(0))),
        LOption::some(RpcOptions::mk(
            LOption::some(HighlightMatchesOptions::from_obj(Obj::boxed(0))),
            LOption::some(Boxed::new(
                lean_types::lean::server::rpc::basic::RpcWireFormat::from_repr(1),
            )),
        )),
    );
    ServerCapabilities::mk(
        LOption::some(text_document_sync),
        LOption::some(completion),
        true,
        true,
        true,
        true,
        true,
        true,
        true,
        true,
        // `renameProvider? := some { prepareProvider := true }`.
        LOption::some(Boxed::new(true)),
        true,
        true,
        LOption::some(semantic_tokens),
        LOption::some(code_action),
        LOption::some(inlay_hint),
        LOption::some(signature_help),
        // `colorProvider? := some {}`.
        LOption::some(Boxed::new(false)),
        LOption::some(experimental),
    )
}

// The monad-generic definitions (plain Rust over the caller's `Monad` dictionary).

/// `Lean.Server.Watchdog.ReferenceData.modifyReferencesM rd f`: `f` runs on the references while
/// `rd` holds `.empty` (so they stay unshared), then the result is stored back.
#[lean_obj::lean_export("Lean.Server.Watchdog.ReferenceData.modifyReferencesM", erased = [0], red_arg(x1, x2, x3))]
pub fn reference_data_modify_references_m(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    rd: lean_types::lean::server::watchdog::ReferenceData,
    f: Obj,
) -> Obj {
    use lean_types::lean::server::watchdog::ReferenceDataApi as _;
    let d = crate::data::monad::Dict::new(&inst_monad);
    let refs = rd.references().clone();
    let rd = rd.with_references(crate::server::server::references::references_empty());
    // The instance and `rd` are the continuation's captures (spec 003 FR13).
    d.bind_with(
        lean_obj::closure::Closure::from_obj(f).apply1(refs.into_obj()),
        vec![d.inst(), rd.into_obj()],
        |c, refs| {
            let rd = lean_types::lean::server::watchdog::ReferenceData::from_obj(c[1].clone());
            crate::data::monad::Dict::of(&c[0]).pure(
                rd.with_references(lean_types::lean::server::references::References::from_obj(
                    refs,
                ))
                .into_obj(),
            )
        },
    )
}

/// The `forIn` of `RequestQueueMap.instForIn…`: `map.queue.forIn (fun _ a b => f a b) init`, the
/// queue's entries in key order until `f` answers `.done`.
fn request_queue_map_for_in(d: &crate::data::monad::Dict, map: Obj, init: Obj, f: Obj) -> Obj {
    use lean_types::lean::server::watchdog::{RequestQueueMap, RequestQueueMapApi as _};
    let entries: Vec<Obj> =
        RequestQueueMap::from_obj(map)
            .queue()
            .foldl(Vec::new(), |mut acc, _, a| {
                acc.push(a.clone().into_obj());
                acc
            });
    // The continuation's Lean values (the instance, the entries, `f`) are its captures.
    fn go(
        d: &crate::data::monad::Dict,
        entries: &lean_obj::LArray<Obj>,
        i: usize,
        b: Obj,
        f: &Obj,
    ) -> Obj {
        let Some(e) = entries.get(i) else {
            return d.pure(b);
        };
        let step = lean_obj::closure::Closure::cast_ref(f).apply2(e.clone(), b);
        let caps = vec![d.inst(), entries.clone().into_obj(), f.clone()];
        d.bind_with(step, caps, move |c, step| {
            let d = crate::data::monad::Dict::of(&c[0]);
            match lean_types::init::core::ForInStep::<Obj>::cast_ref(&step).view() {
                lean_types::init::core::ForInStepView::Done { a0 } => d.pure(a0.clone()),
                lean_types::init::core::ForInStepView::Yield { a0 } => go(
                    &d,
                    lean_obj::LArray::<Obj>::cast_ref(&c[1]),
                    i + 1,
                    a0.clone(),
                    &c[2],
                ),
                _ => unreachable!(),
            }
        })
    }
    go(d, &lean_obj::LArray::from_vec(entries), 0, init, &f)
}

/// `Lean.Server.Watchdog.RequestQueueMap.instForInProdRequestIDRequestJsonOfMonad`: `forIn` over
/// the queue, in order.
#[lean_obj::lean_export("Lean.Server.Watchdog.RequestQueueMap.instForInProdRequestIDRequestJsonOfMonad", erased = [0])]
pub fn request_queue_map_inst_for_in(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
) -> lean_types::init::core::ForIn<Obj, lean_types::lean::server::watchdog::RequestQueueMap> {
    let inst = lean_obj::Shared::new(inst_monad);
    // `forIn {β} map init f`.
    let f = crate::server::support::closure_fn(4, move |args| {
        let mut a = args.into_iter().skip(1);
        let (map, init, f) = (a.next().unwrap(), a.next().unwrap(), a.next().unwrap());
        let d = crate::data::monad::Dict::new(inst.get());
        request_queue_map_for_in(&d, map, init, f)
    });
    Value::from_obj(f.into_obj())
}

/// `Lean.Server.Watchdog.RequestQueueMap.instForInProdRequestIDRequestJsonOfMonad._redArg`.
#[lean_obj::lean_export(
    "Lean.Server.Watchdog.RequestQueueMap.instForInProdRequestIDRequestJsonOfMonad._redArg"
)]
pub fn request_queue_map_inst_for_in_red_arg(inst_monad: Obj) -> Obj {
    request_queue_map_inst_for_in(Value::from_obj(inst_monad)).into_obj()
}

// ---------------------------------------------------------------------------------------------
// The handlers of Watchdog.lean that depend on hash map order (meta-match's share).

pub mod hashed {
    //! Call hierarchies, module hierarchy imports and renaming in Lean's hash map order.
    use crate::server::server::file_worker::request_handling::handlers::*;
    use crate::server::server::references::combine::*;

    // ---------------------------------------------------------------------------------------------
    // The HashMap-order handlers of Watchdog.lean (meta-match's share).

    pub(crate) use lean_types::lean::data::lsp::basic::{
        Location as LspLocation, LocationApi as LspLocationApi,
    };
    pub(crate) use lean_types::lean::data::lsp::language_features::{
        CallHierarchyIncomingCall, CallHierarchyIncomingCallApi, CallHierarchyIncomingCallsParams,
        CallHierarchyIncomingCallsParamsApi, CallHierarchyItem, CallHierarchyItemApi,
        CallHierarchyOutgoingCall, CallHierarchyOutgoingCallApi, CallHierarchyOutgoingCallsParams,
        CallHierarchyOutgoingCallsParamsApi,
    };
    pub(crate) use lean_types::lean::server::references::{
        DocumentRefInfo, DocumentRefInfoApi, ParentDecl, ParentDeclApi,
    };
    pub(crate) use lean_types::lean::server::watchdog::{
        CallHierarchyItemData, CallHierarchyItemDataApi, ReferenceRequestContext,
        ReferenceRequestContextApi,
    };
    pub(crate) use lean_types::lean_std::data::tree_map::basic::TreeMap;
    pub(crate) use slean_rt::containers::tree_map::TreeMapExt;

    /// `Name.toString n`.
    pub(crate) fn wd_name_to_string(n: &Name) -> LString {
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
    }

    /// `xs.groupByKey key` (compiled), then `grouped.toArray` in its iteration order.
    pub(crate) fn group_by_key_entries<T: Value>(
        xs: LArray<T>,
        key: Closure,
    ) -> Vec<(Obj, LArray<T>)> {
        let grouped = slean_init::core_data::lean_std::data::hash_map::basic::array_group_by_key(
            lean_obj::retype(crate::lean_globals::lean::data::lsp::language_features::INST_B_EQ_CALL_HIERARCHY_ITEM.get().clone()),
            lean_obj::retype(crate::lean_globals::lean::data::lsp::language_features::INST_HASHABLE_CALL_HIERARCHY_ITEM.get().clone()),
            key.into_obj(),
            lean_obj::retype(xs),
        );
        slean_rt::containers::hash_map::raw::fold(grouped.obj(), Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), LArray::<T>::from_obj(v.clone())));
            acc
        })
    }

    /// `group[0]!`.
    pub(crate) fn array_get0_bang<T: Value + Clone>(group: &LArray<T>) -> T {
        match group.get(0) {
            Some(x) => x.clone(),
            None => {
                let inst: lean_types::init::prelude::Inhabited<T> = Value::from_obj(Obj::boxed(0));
                lean_types::externs::init::prelude::panic_core(
                    &inst,
                    LString::new("Error: index out of bounds"),
                )
            }
        }
    }

    /// `handleCallHierarchyIncomingCalls p`: the declarations referring to the item, one call per
    /// caller, sorted by name.
    #[lean_obj::lean_export("Lean.Server.Watchdog.handleCallHierarchyIncomingCalls", io, boxed)]
    pub fn handle_call_hierarchy_incoming_calls(
        p: CallHierarchyIncomingCallsParams,
        ctx: &ReferenceRequestContext,
    ) -> Result<LArray<CallHierarchyIncomingCall>, IoError> {
        let Some(item_data) =
            crate::server::server::watchdog::call_hierarchy_item_data_from_item_q(p.item().clone())
                .get()
                .cloned()
        else {
            return Ok(LArray::new());
        };
        let references = ctx.references().clone();
        let ident = RefIdent::r#const(
            wd_name_to_string(item_data.module()),
            wd_name_to_string(item_data.name()),
        );
        let ident_refs =
            crate::server::server::references::references_referring_to(references, ident, false);
        let mut incoming = Vec::with_capacity(ident_refs.len());
        for r in ident_refs.iter() {
            let location: &LspLocation = r.location();
            let (name_s, range, sel) = match r.parent_info_q().get() {
                Some(pd) => (
                    pd.name().clone(),
                    pd.range().clone(),
                    pd.selection_range().clone(),
                ),
                None => (
                    LString::new("[anonymous]"),
                    location.range().clone(),
                    location.range().clone(),
                ),
            };
            let parent_decl_name = slean_init::core_data::init::meta::defs::string_to_name(name_s);
            let label = crate::core::private_name::private_to_user_name_q(parent_decl_name.clone())
                .get()
                .cloned()
                .unwrap_or_else(|| parent_decl_name.clone());
            let data =
                ::lean_types::lean::server::watchdog::lean_server_watchdog_inst_to_json_call_hierarchy_item_data_to_json::<crate::data::derive_rt::Rt>(
                    CallHierarchyItemData::mk(r.module().clone(), parent_decl_name),
                );
            let from = CallHierarchyItem::mk(
                wd_name_to_string(&label),
                SymbolKind::Constant,
                LOption::none(),
                LOption::none(),
                location.uri().clone(),
                range,
                sel,
                LOption::some(data),
            );
            incoming.push(CallHierarchyIncomingCall::mk(
                from,
                LArray::from_vec(vec![location.range().clone()]),
            ));
        }
        let collapsed: Vec<CallHierarchyIncomingCall> =
            collapse_same_incoming_calls(&LArray::from_vec(incoming))
                .iter()
                .cloned()
                .collect();
        let sorted = lean_qsort(collapsed, |a, b| {
            a.from().name().as_str() < b.from().name().as_str()
        });
        Ok(LArray::from_vec(sorted))
    }

    /// `handleCallHierarchyOutgoingCalls p`: the constants the item's declaration uses, one call per
    /// callee, sorted by name.
    #[lean_obj::lean_export("Lean.Server.Watchdog.handleCallHierarchyOutgoingCalls", io, boxed)]
    pub fn handle_call_hierarchy_outgoing_calls(
        p: CallHierarchyOutgoingCallsParams,
        ctx: &ReferenceRequestContext,
    ) -> Result<LArray<CallHierarchyOutgoingCall>, IoError> {
        let Some(item_data) =
            crate::server::server::watchdog::call_hierarchy_item_data_from_item_q(p.item().clone())
                .get()
                .cloned()
        else {
            return Ok(LArray::new());
        };
        let references = ctx.references().clone();
        let Some(m) = crate::server::server::references::references_get_module_refs_q(
            references.clone(),
            item_data.module(),
        )
        .get()
        .cloned() else {
            return Ok(LArray::new());
        };
        let refs = m.snd().fst().clone();
        // `refs.toArray`: the tree map's entries in order.
        let entries = refs.foldl(Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        });
        let mut items = Vec::new();
        for (ident, info) in entries {
            use lean_types::lean::data::lsp::internal::RefInfoApi;
            let outgoing: Vec<_> = info
                .usages()
                .iter()
                .filter(
                    |u| match crate::data::data::lsp::ref_location_parent_decl_q(u).get() {
                        None => false,
                        Some(pd) => lean_types::externs::init::prelude::name_beq(
                            item_data.name(),
                            &slean_init::core_data::init::meta::defs::string_to_name(pd.clone()),
                        ),
                    },
                )
                .map(crate::data::data::lsp::ref_location_range)
                .collect();
            if outgoing.is_empty() {
                continue;
            }
            let Some(item) = crate::server::server::watchdog::call_hierarchy_item_of_q(
                references.clone(),
                ident,
            )
            .get()
            .cloned() else {
                continue;
            };
            // Local definitions are not outgoing calls.
            if item.name().as_str() == p.item().name().as_str() {
                continue;
            }
            items.push(CallHierarchyOutgoingCall::mk(
                item,
                LArray::from_vec(outgoing),
            ));
        }
        let collapsed: Vec<CallHierarchyOutgoingCall> =
            collapse_same_outgoing_calls(&LArray::from_vec(items))
                .iter()
                .cloned()
                .collect();
        let sorted = lean_qsort(collapsed, |a, b| {
            a.to().name().as_str() < b.to().name().as_str()
        });
        Ok(LArray::from_vec(sorted))
    }

    /// `handleCallHierarchyIncomingCalls.collapseSameIncomingCalls`: the calls from one item merged
    /// (`groupByKey (·.from)`, in the hash map's order), their ranges concatenated.
    #[lean_obj::lean_export(
        "_private.Lean.Server.Watchdog.0.Lean.Server.Watchdog.handleCallHierarchyIncomingCalls.collapseSameIncomingCalls",
        boxed
    )]
    pub fn collapse_same_incoming_calls(
        incoming_calls: &LArray<CallHierarchyIncomingCall>,
    ) -> LArray<CallHierarchyIncomingCall> {
        let key = crate::server::support::closure_fn(1, |a| {
            CallHierarchyIncomingCall::cast_ref(&a[0])
                .from()
                .clone()
                .into_obj()
        });
        let collapsed: Vec<CallHierarchyIncomingCall> =
            group_by_key_entries(incoming_calls.clone(), key)
                .into_iter()
                .map(|(_, group)| {
                    let ranges: Vec<_> = group
                        .iter()
                        .flat_map(|c| c.from_ranges().iter().cloned().collect::<Vec<_>>())
                        .collect();
                    CallHierarchyIncomingCall::mk(
                        array_get0_bang(&group).from().clone(),
                        LArray::from_vec(ranges),
                    )
                })
                .collect();
        LArray::from_vec(collapsed)
    }

    /// `handleCallHierarchyOutgoingCalls.collapseSameOutgoingCalls`: the calls to one item merged
    /// (`groupByKey (·.to)`, in the hash map's order), their ranges concatenated.
    #[lean_obj::lean_export(
        "_private.Lean.Server.Watchdog.0.Lean.Server.Watchdog.handleCallHierarchyOutgoingCalls.collapseSameOutgoingCalls",
        boxed
    )]
    pub fn collapse_same_outgoing_calls(
        outgoing_calls: &LArray<CallHierarchyOutgoingCall>,
    ) -> LArray<CallHierarchyOutgoingCall> {
        let key = crate::server::support::closure_fn(1, |a| {
            CallHierarchyOutgoingCall::cast_ref(&a[0])
                .to()
                .clone()
                .into_obj()
        });
        let collapsed: Vec<CallHierarchyOutgoingCall> =
            group_by_key_entries(outgoing_calls.clone(), key)
                .into_iter()
                .map(|(_, group)| {
                    let ranges: Vec<_> = group
                        .iter()
                        .flat_map(|c| c.from_ranges().iter().cloned().collect::<Vec<_>>())
                        .collect();
                    CallHierarchyOutgoingCall::mk(
                        array_get0_bang(&group).to().clone(),
                        LArray::from_vec(ranges),
                    )
                })
                .collect();
        LArray::from_vec(collapsed)
    }

    /// `handleModuleHierarchyImports p`: the module's direct imports, identical imports collapsed,
    /// sorted by module name.
    #[lean_obj::lean_export("Lean.Server.Watchdog.handleModuleHierarchyImports", io, boxed)]
    pub fn handle_module_hierarchy_imports(
        p: lean_types::lean::data::lsp::extra::LeanModuleHierarchyImportsParams,
        ctx: &ReferenceRequestContext,
    ) -> Result<LArray<lean_types::lean::data::lsp::extra::LeanImport>, IoError> {
        use lean_types::lean::data::lsp::extra::{
            LeanImport, LeanImportApi, LeanImportKind, LeanImportKindApi, LeanModule,
            LeanModuleApi, LeanModuleHierarchyImportsParamsApi,
        };
        use lean_types::lean::server::references::{
            DirectImportsApi, ModuleImport, ModuleImportApi,
        };
        let module =
            slean_init::core_data::init::meta::defs::string_to_name(p.module().name().clone());
        let direct: LArray<ModuleImport> =
            match crate::server::server::references::references_get_direct_imports_q(
                ctx.references(),
                &module,
            )
            .get()
            {
                Some(d) => d.ordered().clone(),
                None => LArray::new(),
            };
        // `directImports.groupByKey (·.module) |>.valuesArray`
        let key = crate::server::support::closure_fn(1, |a| {
            ModuleImport::cast_ref(&a[0]).module().clone().into_obj()
        });
        let grouped = slean_init::core_data::lean_std::data::hash_map::basic::array_group_by_key(
            ::lean_obj::retype(
                slean_init::lean_globals::init::prelude::INST_B_EQ
                    .get()
                    .clone(),
            ),
            ::lean_obj::retype(
                slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME
                    .get()
                    .clone(),
            ),
            key.into_obj(),
            ::lean_obj::retype(direct),
        );
        let values: Vec<LArray<ModuleImport>> = slean_rt::containers::hash_map::raw::fold(
            grouped.obj(),
            Vec::new(),
            |mut acc, _, v| {
                acc.push(LArray::<ModuleImport>::from_obj(v.clone()));
                acc
            },
        );
        let collapsed: Vec<ModuleImport> = values
            .iter()
            .map(|g| {
                let r = crate::server::server::references::module_import_collapse_identical_imports_q(g);
                match r.get() {
                    Some(i) => i.clone(),
                    None => option_get_panic(
                        crate::lean_globals::lean::server::references::INST_INHABITED_MODULE_IMPORT_DEFAULT
                            .get()
                            .clone(),
                    ),
                }
            })
            .collect();
        let sorted =
            crate::server::server::watchdog::sort_module_imports(LArray::from_vec(collapsed));
        let out: Vec<LeanImport> = sorted
            .iter()
            .map(|i| {
                LeanImport::mk(
                    LeanModule::mk(
                        wd_name_to_string(i.module()),
                        i.uri().clone(),
                        LOption::none(),
                    ),
                    LeanImportKind::mk(i.is_private(), i.is_all(), i.meta_kind()),
                )
            })
            .collect();
        Ok(LArray::from_vec(out))
    }

    /// `handleRename p`: every reference of the identifier renamed, per document in position order
    /// without overlaps.
    #[lean_obj::lean_export("Lean.Server.Watchdog.handleRename", io, boxed)]
    pub fn handle_rename(
        p: lean_types::lean::data::lsp::language_features::RenameParams,
        ctx: &ReferenceRequestContext,
    ) -> Result<lean_types::lean::data::lsp::basic::WorkspaceEdit, IoError> {
        use lean_types::lean::data::lsp::basic::{
            TextEdit, TextEditApi, WorkspaceEdit, WorkspaceEditApi,
        };
        use lean_types::lean::data::lsp::basic_aux::{Position, PositionApi};
        use lean_types::lean::data::lsp::language_features::{
            ReferenceParams, ReferenceParamsApi, RenameParamsApi,
        };
        let new_name = p.new_name().clone();
        if matches!(
            slean_init::core_data::init::meta::defs::string_to_name(new_name.clone()).view(),
            lean_types::init::prelude::NameView::Anonymous
        ) {
            return Err(IoError::user_error(LString::new(&format!(
                "Can't rename: `{}` is not an identifier",
                new_name.as_str()
            ))));
        }
        let pos_cmp = |a: &Position, b: &Position| {
            a.line()
                .cmp(b.line())
                .then_with(|| a.character().cmp(b.character()))
        };
        let ops = StrKeyOps {
            hash: slean_init::lean_globals::init::prelude::INST_HASHABLE_STRING
                .get()
                .clone()
                .into_obj(),
        };
        let mut refs = hm_empty();
        let rp = ReferenceParams::mk(p.to_text_document_position_params().clone(), true);
        for loc in crate::server::server::watchdog::handle_reference(&rp, ctx)?.iter() {
            let uri = loc.uri().clone().into_obj();
            let map: TreeMap<Position, Position> = match hm_get(&ops, &refs, &uri) {
                Some(m) => Value::from_obj(m),
                None => TreeMap::empty(),
            };
            let map = map.insert(
                pos_cmp,
                loc.range().start().clone(),
                loc.range().end().clone(),
            );
            refs = hm_insert(&ops, refs, uri, map.into_obj());
        }
        let str_cmp = |a: &LString, b: &LString| a.as_str().cmp(b.as_str());
        let mut changes: TreeMap<LString, LArray<TextEdit>> = TreeMap::empty();
        for (uri, map) in hm_entries(&refs) {
            let map: TreeMap<Position, Position> = Value::from_obj(map);
            let mut last = Position::mk(Nat::small(0), Nat::small(0));
            let mut arr = Vec::new();
            for (start, stop) in map.foldl(Vec::new(), |mut acc, k, v| {
                acc.push((k.clone(), v.clone()));
                acc
            }) {
                // `last ≤ start`
                if pos_cmp(&last, &start) != std::cmp::Ordering::Greater {
                    arr.push(TextEdit::mk(
                        LspRange::mk(start, stop.clone()),
                        new_name.clone(),
                        LOption::none(),
                        LOption::none(),
                    ));
                    last = stop;
                }
            }
            changes = changes.insert(str_cmp, LString::from_obj(uri), LArray::from_vec(arr));
        }
        Ok(WorkspaceEdit::mk(
            LOption::some(changes),
            LOption::none(),
            LOption::none(),
        ))
    }

    #[allow(dead_code)]
    pub(crate) fn _wd_types(_: &DocumentRefInfo, _: &ParentDecl) {}

    /// `BEq String` (`decEq`) and `Hashable String` (`String.hash`).
    pub(crate) struct StrKeyOps {
        hash: Obj,
    }

    impl KeyOps for StrKeyOps {
        fn hash(&self, k: &Obj) -> u64 {
            hash_with(&self.hash, k)
        }
        fn eq(&self, a: &Obj, b: &Obj) -> bool {
            LString::cast_ref(a).as_str() == LString::cast_ref(b).as_str()
        }
    }
}

/// `child.kill` (`IO.Process.Child.kill`): from v4.37 with `force := true`, its default (the
/// kill v4.36 always did).
fn kill_child(
    cfg: &lean_types::init::system::io::StdioConfig,
    child: &lean_types::init::system::io::Child,
) -> Result<Obj, IoError> {
    lean_types::externs::init::system::io::kill(cfg, child)
}

// ---------------------------------------------------------------------------------------------
// spec 044 FR23: workers run as sessions of a session server.

/// The session server's socket, once started (`None`: workers are spawned as before).
static SESSION_SERVER: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();

/// The environment the watchdog gives its workers: the session server's socket in
/// `SLEAN_INTERNAL_SESSION_SERVER`, which makes `lean --worker` run as a session of the server,
/// once the server is started (on the first worker); nothing when it could not start (a build
/// without slean's runtime rejects the option).
fn worker_env(worker_path: &str) -> lean_obj::LArray<lean_types::Prod<LString, LOption<LString>>> {
    use lean_types::ProdApi as _;
    match SESSION_SERVER.get_or_init(|| start_session_server(worker_path)) {
        Some(sock) => lean_obj::LArray::from_vec(vec![lean_types::Prod::new(
            LString::new("SLEAN_INTERNAL_SESSION_SERVER"),
            LOption::some(LString::new(sock)),
        )]),
        None => lean_obj::LArray::new(),
    }
}

/// Starts `worker_path --slean-session-server <socket>`, which ends with the watchdog, and waits
/// for its `ready` line: its socket, or `None` when it did not start.
#[cfg(target_os = "linux")]
fn start_session_server(worker_path: &str) -> Option<String> {
    use std::io::BufRead as _;
    let sock =
        std::env::temp_dir().join(format!("slean-session-server-{}.sock", std::process::id()));
    let mut child = std::process::Command::new(worker_path)
        .arg("--slean-session-server")
        .arg(&sock)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::inherit())
        .spawn()
        .ok()?;
    // `bound` once its socket is, then `ready` once it is set up
    let mut out = std::io::BufReader::new(child.stdout.take()?);
    let mut line = String::new();
    while out.read_line(&mut line).ok()? > 0 {
        match line.trim() {
            "ready" => return Some(sock.to_string_lossy().into_owned()),
            "bound" => line.clear(),
            _ => return None,
        }
    }
    None
}

/// No session server off Linux: workers are spawned as before.
#[cfg(not(target_os = "linux"))]
fn start_session_server(_worker_path: &str) -> Option<String> {
    None
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "watchdog/derived.rs"]
pub mod derived;
