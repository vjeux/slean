//! Port of `Lean.Server.Watchdog` (`src/Lean/Server/Watchdog.lean`): the language server's main
//! process, which starts a file worker per document and routes messages between the client and
//! them. Constants (`workerCfg`, `RequestQueueMap.empty`, `RequestData.empty`, the server
//! capabilities), derived instances and the `ForIn` instance stay compiled.
//!
//! `ServerM := ReaderT ServerContext IO` functions take the context last, borrowed.

use crate::server::file_worker::utils::atomically;
use lean_calls::init::system::io as io_calls;
use lean_calls::lean::data::json::printer as printer_calls;
use lean_calls::lean::data::json_rpc as json_rpc_calls;
use lean_containers::tree_map::TreeMapExt;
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
use std::cmp::Ordering;

type Req = Request<Json>;

/// `compare` of request ids (`instOrdRequestID`).
pub(crate) fn cmp_id(a: &RequestID, b: &RequestID) -> Ordering {
    match json_rpc_calls::ord(a.clone(), b.clone()) {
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
pub fn parse_params(inst: FromJson<Obj>, params: Json) -> Result<Obj, IoError> {
    let r = Except::<LString, Obj>::from_obj(
        Closure::from_obj(inst.into_obj()).apply1(params.clone().into_obj()),
    );
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0: inner } => {
            let c = printer_calls::compress(params);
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
pub fn request_queue_map_enqueue(m: RequestQueueMap, req: Req) -> RequestQueueMap {
    let i = m.i().clone();
    let id = req.id().clone();
    let reqs = m
        .reqs()
        .clone()
        .insert(cmp_id, id.clone(), Prod::new(i.clone(), req.clone()));
    let queue = m.queue().clone().insert(cmp_nat, i.clone(), Prod::new(id, req));
    RequestQueueMap::mk(i.add(&Nat::small(1)), reqs, queue)
}

/// `Lean.Server.Watchdog.RequestQueueMap.erase m id`.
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
pub fn request_queue_map_get_q(m: RequestQueueMap, id: RequestID) -> LOption<Req> {
    LOption::from_option(m.reqs().get(cmp_id, &id).map(|e| e.view().1.clone()))
}

/// `Lean.Server.Watchdog.RequestQueueMap.contains m id`.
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
pub fn request_data_contains(d: RequestData, uri: &LString, id: RequestID) -> bool {
    match d.uri_by_request().get(cmp_id, &id) {
        Some(uri2) => uri.as_bytes() == uri2.as_bytes(),
        None => false,
    }
}

/// `Lean.Server.Watchdog.RequestData.getUri? d id`.
pub fn request_data_get_uri_q(d: RequestData, id: RequestID) -> LOption<LString> {
    LOption::from_option(d.uri_by_request().get(cmp_id, &id).cloned())
}

/// `Lean.Server.Watchdog.RequestData.getRequest? d uri id`.
pub fn request_data_get_request_q(d: &RequestData, uri: &LString, id: RequestID) -> LOption<Req> {
    match d.request_queues().get(cmp_str, uri) {
        Some(q) => request_queue_map_get_q(q.clone(), id),
        None => LOption::none(),
    }
}

/// `Lean.Server.Watchdog.RequestData.getRequestQueue d uri`.
pub fn request_data_get_request_queue(d: &RequestData, uri: &LString) -> RequestQueueMap {
    d.request_queues()
        .get(cmp_str, uri)
        .cloned()
        .unwrap_or_else(empty_queue_map)
}

// ---------------------------------------------------------------------------------------------
// `RequestDataMutex`.

/// `Lean.Server.Watchdog.RequestDataMutex.new` (BaseIO).
pub fn request_data_mutex_new() -> Mutex<RequestData> {
    lean_calls::lean_std::sync::mutex::mutex_new(RequestData::mk(TreeMap::empty(), TreeMap::empty()))
}

/// `Lean.Server.Watchdog.RequestDataMutex.clearWorkerRequestData m uri` (BaseIO).
pub fn request_data_mutex_clear_worker_request_data(m: Mutex<RequestData>, uri: LString) {
    atomically(&m, |r| r.modify(|d| request_data_clear_worker_request_data(d, &uri)))
}

/// `Lean.Server.Watchdog.RequestDataMutex.enqueue m uri req` (BaseIO).
pub fn request_data_mutex_enqueue(m: Mutex<RequestData>, uri: LString, req: Req) {
    atomically(&m, |r| r.modify(|d| request_data_enqueue(d, uri, req)))
}

/// `Lean.Server.Watchdog.RequestDataMutex.erase m uri id` (BaseIO).
pub fn request_data_mutex_erase(m: Mutex<RequestData>, uri: LString, id: RequestID) {
    atomically(&m, |r| r.modify(|d| request_data_erase(d, uri, id)))
}

/// `Lean.Server.Watchdog.RequestDataMutex.contains m uri id` (BaseIO).
pub fn request_data_mutex_contains(m: Mutex<RequestData>, uri: LString, id: RequestID) -> bool {
    atomically(&m, |r| request_data_contains(r.get(), &uri, id))
}

/// `Lean.Server.Watchdog.RequestDataMutex.getUri? m id` (BaseIO).
pub fn request_data_mutex_get_uri_q(m: Mutex<RequestData>, id: RequestID) -> LOption<LString> {
    atomically(&m, |r| request_data_get_uri_q(r.get(), id))
}

/// `Lean.Server.Watchdog.RequestDataMutex.getRequestQueue m uri` (BaseIO).
pub fn request_data_mutex_get_request_queue(m: Mutex<RequestData>, uri: LString) -> RequestQueueMap {
    atomically(&m, |r| request_data_get_request_queue(&r.get(), &uri))
}

// ---------------------------------------------------------------------------------------------
// `FileWorker`.

/// `Lean.Server.Watchdog.FileWorker.stdin fw`: `FS.Stream.ofHandle fw.proc.stdin`.
pub fn file_worker_stdin(fw: FileWorker) -> Stream {
    io_calls::of_handle(fw.proc().stdin().clone())
}

/// `Lean.Server.Watchdog.FileWorker.stdout fw`.
pub fn file_worker_stdout(fw: FileWorker) -> Stream {
    io_calls::of_handle(fw.proc().stdout().clone())
}

/// `Lean.Server.Watchdog.FileWorker.waitForProc fw` (IO): the worker's exit code, waited for once.
pub fn file_worker_wait_for_proc(fw: FileWorker) -> Result<u32, IoError> {
    atomically(fw.exit_code(), |r| match r.get().get() {
        Some(code) => Ok(code.get()),
        None => {
            let code = io_calls::child_wait(&worker_cfg(), fw.proc())?;
            r.set(LOption::some(lean_types::Boxed::new(code)));
            Ok(code)
        }
    })
}

/// `Lean.Server.Watchdog.FileWorker.killProcAndWait fw` (IO).
pub fn file_worker_kill_proc_and_wait(fw: FileWorker) -> Result<u32, IoError> {
    atomically(fw.exit_code(), |r| match r.get().get() {
        // The process is already dead.
        Some(code) => Ok(code.get()),
        None => {
            io_calls::kill(&worker_cfg(), fw.proc())?;
            let code = io_calls::child_wait(&worker_cfg(), fw.proc())?;
            r.set(LOption::some(lean_types::Boxed::new(code)));
            Ok(code)
        }
    })
}

/// `workerCfg` (its value; the configuration is erased in the process calls).
fn worker_cfg() -> lean_types::init::system::io::StdioConfig {
    use lean_types::init::system::io::{Stdio, StdioConfig};
    StdioConfig::mk(Stdio::Piped, Stdio::Piped, Stdio::Inherit)
}

// ---------------------------------------------------------------------------------------------
// Import data, server requests and references.

type UriSet = lean_types::lean_std::data::tree_set::basic::TreeSet<LString>;

/// `Lean.Server.Watchdog.ImportData.update d uri imports`: `uri`'s imports replaced, the
/// importers of the added and removed ones updated.
pub fn import_data_update(
    d: lean_types::lean::server::watchdog::ImportData,
    uri: LString,
    imports: UriSet,
) -> lean_types::lean::server::watchdog::ImportData {
    use lean_containers::tree_set::TreeSetExt;
    let old_imports = d.imports().get(cmp_str, &uri).cloned().unwrap_or_else(UriSet::empty);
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
                let msg = lean_calls::init::util::mk_panic_message_with_decl(
                    &LString::new("Std.Data.DTreeMap.Internal.Queries"),
                    &LString::new("Std.DTreeMap.Internal.Impl.Const.get!"),
                    Nat::small(227),
                    Nat::small(14),
                    &LString::new("Key is not present in map"),
                );
                lean_calls::init::prelude::panic_core::<UriSet>(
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
pub fn import_data_erase_imports_of(
    d: lean_types::lean::server::watchdog::ImportData,
    uri: LString,
) -> lean_types::lean::server::watchdog::ImportData {
    use lean_containers::tree_set::TreeSetExt;
    import_data_update(d, uri, UriSet::empty())
}

/// `(n : RequestID)` for a natural number (`.num (JsonNumber.fromNat n)`).
fn request_id_of_nat(n: Nat) -> RequestID {
    RequestID::num(lean_calls::lean::data::json::basic::from_nat(n))
}

/// `Lean.Server.Watchdog.ServerRequestData.trackOutboundRequest data sourceUri localID`: a fresh
/// global id for a worker's request to the client.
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
pub fn server_request_data_translate_inbound_response(
    data: lean_types::lean::server::watchdog::ServerRequestData,
    global_id: RequestID,
) -> Prod<LOption<lean_types::lean::server::watchdog::RequestIDTranslation>, lean_types::lean::server::watchdog::ServerRequestData> {
    let translation = data.pending_server_requests().get(cmp_id, &global_id).cloned();
    let pending = data.pending_server_requests().clone().erase(cmp_id, &global_id);
    Prod::new(LOption::from_option(translation), data.with_pending_server_requests(pending))
}

type ReferenceData = lean_types::lean::server::watchdog::ReferenceData;

/// `References.empty`: no ileans, no workers.
fn references_empty() -> lean_types::lean::server::references::References {
    lean_types::lean::server::references::References::mk(TreeMap::empty(), TreeMap::empty())
}

/// `Lean.Server.Watchdog.ReferenceData.modifyReferences rd f`: `f` on the references, taken out
/// first so that `f` can update them in place.
pub fn reference_data_modify_references(rd: ReferenceData, f: Obj) -> ReferenceData {
    let refs = rd.references().clone();
    let rd = rd.with_references(references_empty());
    let refs = lean_types::lean::server::references::References::from_obj(
        Closure::from_obj(f).apply1(refs.into_obj()),
    );
    rd.with_references(refs)
}

/// `Lean.Server.Watchdog.ReferenceData.modifyPendingWaitForILeanRequests rd f`.
pub fn reference_data_modify_pending_wait_for_i_lean_requests(rd: ReferenceData, f: Obj) -> ReferenceData {
    let pending = rd.pending_wait_for_i_lean_requests().clone();
    let rd = rd.with_pending_wait_for_i_lean_requests(lean_obj::LArray::new());
    let pending = lean_obj::LArray::from_obj(Closure::from_obj(f).apply1(pending.into_obj()));
    rd.with_pending_wait_for_i_lean_requests(pending)
}

/// `Lean.Server.Watchdog.ReferenceData.modifyFinalizedWorkerILeanVersions rd f`.
pub fn reference_data_modify_finalized_worker_i_lean_versions(rd: ReferenceData, f: Obj) -> ReferenceData {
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
    lean_obj::monad::LeanRef::new(ctx.file_workers_ref().clone()).expect("fileWorkersRef is an IO.Ref")
}

fn write_message(msg: Message, ctx: &ServerContext) -> Result<(), IoError> {
    lean_calls::lean::server::watchdog::write_message(msg, ctx).map(|_| ())
}

/// `{ id, code, message : ResponseError Unit }` as a message.
fn response_error(id: RequestID, code: ErrorCode, message: LString) -> Message {
    Message::response_error(id, code, message, LOption::none())
}

/// `Lean.Server.Watchdog.updateFileWorkers val` (ServerM).
pub fn update_file_workers(val: FileWorker, ctx: &ServerContext) -> Result<Obj, IoError> {
    let uri = val.doc().uri().clone();
    file_workers_ref(ctx).modify(|fws| fws.insert(cmp_str, uri, val));
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.getReferences` (ServerM).
pub fn get_references(ctx: &ServerContext) -> Result<References, IoError> {
    Ok(atomically(ctx.reference_data(), |r| r.get().references().clone()))
}

/// `Lean.Server.Watchdog.modifyReferences f` (ServerM).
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
pub fn modify_references_io(f: Obj, ctx: &ServerContext) -> Result<Obj, IoError> {
    modify_references_io_with(ctx, |refs| {
        crate::support::run_io(&f, vec![refs.into_obj()])
            .map(References::from_obj)
            .map_err(IoError::from_obj)
    })?;
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.getFileWorker? uri` (ServerM).
pub fn get_file_worker_q(uri: &LString, ctx: &ServerContext) -> Result<LOption<FileWorker>, IoError> {
    Ok(LOption::from_option(file_workers_ref(ctx).get().get(cmp_str, uri).cloned()))
}

/// `Lean.Server.Watchdog.fileWorkerExists uri` (ServerM).
pub fn file_worker_exists(uri: &LString, ctx: &ServerContext) -> Result<bool, IoError> {
    Ok(get_file_worker_q(uri, ctx)?.get().is_some())
}

/// `Lean.Server.Watchdog.eraseFileWorker uri` (ServerM): the worker forgotten with its imports,
/// references and pending `$/lean/waitForILeans` requests (answered `contentModified`).
pub fn erase_file_worker(uri: LString, ctx: &ServerContext) -> Result<Obj, IoError> {
    let import_data = lean_obj::monad::LeanRef::<lean_types::lean::server::watchdog::ImportData>::new(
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
            let rd = rd.with_references(lean_calls::lean::server::references::remove_worker_refs(refs, &module));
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
pub fn set_worker_state(fw: FileWorker, s: WorkerState, _ctx: &ServerContext) -> Result<Obj, IoError> {
    atomically(fw.state(), |r| r.set(lean_types::Boxed::new(s)));
    Ok(Obj::boxed(0))
}

/// `Lean.Server.Watchdog.getWorkerState fw` (ServerM).
pub fn get_worker_state(fw: FileWorker, _ctx: &ServerContext) -> Result<WorkerState, IoError> {
    Ok(atomically(fw.state(), |r| r.get().get()))
}

/// `Lean.Server.Watchdog.errorPendingRequests uri code msg` (ServerM): the document's queued
/// requests answered with an error.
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
pub fn erase_pending_request(uri: LString, id: RequestID, ctx: &ServerContext) -> Result<bool, IoError> {
    Ok(erase_get_pending_request(uri, id, ctx)?.get().is_some())
}

/// `Lean.Server.Watchdog.handleILeanHeaderSetupInfo fw params` (ServerM).
pub fn handle_i_lean_header_setup_info(
    fw: FileWorker,
    params: LeanILeanHeaderSetupInfoParams,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let module = fw.doc().r#mod().clone();
    let uri = fw.doc().uri().clone();
    modify_references_io_with(ctx, |refs| {
        lean_calls::lean::server::references::update_worker_setup_info(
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
pub fn handle_ilean_info_update(
    fw: FileWorker,
    params: LeanIleanInfoParams,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    let module = fw.doc().r#mod().clone();
    let uri = fw.doc().uri().clone();
    modify_references_io_with(ctx, |refs| {
        lean_calls::lean::server::references::update_worker_refs(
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
        let refs = lean_calls::lean::server::references::finalize_worker_refs(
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
                let to_json = lean_calls::lean::data::lsp::extra::INST_TO_JSON_WAIT_FOR_I_LEANS.get().clone();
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
pub fn module_query_match_score_compare(ms1: &ModuleQueryMatchScore, ms2: &ModuleQueryMatchScore) -> LOrdering {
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
pub fn module_query_match_fast_compare(m1: &ModuleQueryMatch, m2: &ModuleQueryMatch) -> LOrdering {
    let r = module_query_match_score_compare(m1.to_module_query_match_score(), m2.to_module_query_match_score());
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
pub fn module_query_match_compare(m1: &ModuleQueryMatch, m2: &ModuleQueryMatch) -> LOrdering {
    let (d1, d2) = (m1.decl(), m2.decl());
    if lean_calls::lean::data::name::is_suffix_of(d2, d1) {
        LOrdering::Lt
    } else if lean_calls::lean::data::name::is_suffix_of(d1, d2) {
        LOrdering::Gt
    } else {
        module_query_match_fast_compare(m1, m2)
    }
}

/// `Lean.Server.Watchdog.matchAgainstQuery? query decl`: how well `decl` (or its names under the
/// query's open namespaces) matches the query.
pub fn match_against_query_q(query: &LeanModuleQuery, decl: Name) -> LOption<ModuleQueryMatch> {
    if lean_calls::lean::private_name::is_private_name(&decl) {
        return LOption::none();
    }
    let mut best = match_against_query_match_decl_q(query, decl.clone(), &crate::support::name_to_string(&decl));
    for open_namespace in query.open_namespaces().iter() {
        match open_namespace.view() {
            OpenNamespaceView::AllExcept { namespace, exceptions } => {
                if exceptions.iter().any(|e| *e == decl) {
                    continue;
                }
                if !lean_calls::lean::data::name::is_prefix_of(namespace, &decl) {
                    continue;
                }
                let namespaced = lean_calls::init::meta::defs::replace_prefix(decl.clone(), namespace, &Name::anonymous());
                let m = match_against_query_match_decl_q(query, decl.clone(), &crate::support::name_to_string(&namespaced));
                best = match_against_query_choose_best_match_q(&best, &m);
            }
            OpenNamespaceView::Renamed { from, to } => {
                if decl != *from {
                    continue;
                }
                let m = match_against_query_match_decl_q(query, decl.clone(), &crate::support::name_to_string(to));
                best = match_against_query_choose_best_match_q(&best, &m);
            }
            _ => unreachable!(),
        }
    }
    best
}

/// `matchAgainstQuery?.matchDecl? decl identifier`.
pub fn match_against_query_match_decl_q(
    query: &LeanModuleQuery,
    decl: Name,
    identifier: &LString,
) -> LOption<ModuleQueryMatch> {
    let decl_as_string = crate::support::name_to_string(&decl);
    if identifier.as_bytes() == query.identifier().as_bytes() {
        return LOption::some(ModuleQueryMatch::mk(
            ModuleQueryMatchScore::mk(true, 1.0),
            decl,
            decl_as_string,
        ));
    }
    match lean_calls::lean::data::fuzzy_matching::fuzzy_match_score_with_threshold_q(query.identifier(), identifier, 0.2).get() {
        Some(score) => LOption::some(ModuleQueryMatch::mk(
            ModuleQueryMatchScore::mk(false, score.get()),
            decl,
            decl_as_string,
        )),
        None => LOption::none(),
    }
}

/// `matchAgainstQuery?.chooseBestMatch? m1? m2?`.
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
pub fn handle_import_closure(
    fw: FileWorker,
    params: lean_types::lean::data::lsp::internal::LeanImportClosureParams,
    ctx: &ServerContext,
) -> Result<Obj, IoError> {
    use lean_containers::tree_set::TreeSetExt;
    let import_data = lean_obj::monad::LeanRef::<lean_types::lean::server::watchdog::ImportData>::new(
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
pub fn find_definitions(
    fw: &FileWorker,
    p: &lean_types::lean::data::lsp::basic::TextDocumentPositionParams,
    ctx: &ServerContext,
) -> Result<lean_obj::LArray<lean_types::lean::data::lsp::basic::Location>, IoError> {
    let module = fw.doc().r#mod().clone();
    let references = get_references(ctx)?;
    let mut definitions = Vec::new();
    for ident in lean_calls::lean::server::references::references_find_at(references.clone(), &module, p.position(), true).iter() {
        if let Some(info) = lean_calls::lean::server::references::definition_of_q(references.clone(), ident.clone()).get() {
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
    let j = match lean_calls::lean::data::json::parser::parse(s).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => return Err(a0.clone()),
        _ => unreachable!(),
    };
    let inst = FromJson::from_obj(lean_calls::lean::data::json_rpc::INST_FROM_JSON_MESSAGE.get().clone().into_obj());
    match from_json_with(&inst, j).view() {
        ExceptView::Ok { a0 } => Ok(Message::from_obj(a0.clone())),
        ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!(),
    }
}

/// `toJson params` of a message's `Option Structured` parameters.
fn params_to_json(params: &LOption<lean_types::lean::data::json::basic::Structured>) -> Json {
    lean_calls::lean::data::json::from_to_json::basic::option_to_json(
        lean_calls::lean::data::json::from_to_json::basic::INST_TO_JSON_STRUCTURED.get().clone(),
        params.clone(),
    )
}

/// `Lean.Server.Watchdog.parseRequestParams? α request`.
pub fn parse_request_params_q(inst: FromJson<Obj>, request: LString) -> Except<LString, Obj> {
    let msg = match parse_message(request) {
        Ok(m) => m,
        Err(e) => return Except::error(e),
    };
    match msg.view() {
        lean_types::lean::data::json_rpc::MessageView::Request { params_q, .. } => from_json_with(&inst, params_to_json(params_q)),
        _ => Except::error(LString::new("Got message that isn't a request in `parseRequestParams?`.")),
    }
}

/// `Lean.Server.Watchdog.parseNotificationParams? α notification`.
pub fn parse_notification_params_q(inst: FromJson<Obj>, notification: LString) -> Except<LString, Obj> {
    let msg = match parse_message(notification) {
        Ok(m) => m,
        Err(e) => return Except::error(e),
    };
    match msg.view() {
        lean_types::lean::data::json_rpc::MessageView::Notification { params_q, .. } => from_json_with(&inst, params_to_json(params_q)),
        _ => Except::error(LString::new("Got message that isn't a notification in `parseNotificationParams?`.")),
    }
}

/// `Lean.Server.Watchdog.parseResponseResult? α response`.
pub fn parse_response_result_q(inst: FromJson<Obj>, response: LString) -> Except<LString, Obj> {
    let msg = match parse_message(response) {
        Ok(m) => m,
        Err(e) => return Except::error(e),
    };
    match msg.view() {
        lean_types::lean::data::json_rpc::MessageView::Response { result, .. } => from_json_with(&inst, result.clone()),
        _ => Except::error(LString::new("Got message that isn't a response in `parseResponseResult?`.")),
    }
}
