//! Lean/Data/Lsp/Ipc.lean: the test client's side of the server protocol (`IpcM`, a reader of
//! the server process): its streams, typed requests and responses, `shutdown`, waiting for the
//! process, merging diagnostics notifications, waiting for diagnostics and ILeans, and expanding
//! the call and module hierarchies.

use crate::data::data::stream_io::{
    read_lsp_message, read_lsp_request_as, write_lsp_notification, write_lsp_request,
};
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::system::io::{Child, ChildApi, Stream};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
use lean_types::lean::data::json::basic::{Json, JsonApi};
use lean_types::lean::data::json::from_to_json::basic::{FromJson, ToJson};
use lean_types::lean::data::json_rpc::{
    MessageView, Notification, NotificationApi, Request, RequestApi, RequestID, RequestIDApi,
    Response, ResponseApi,
};

type IoResult<T> = Result<T, IoError>;

fn user_error(msg: String) -> IoError {
    IoError::user_error(LString::new(&msg))
}
/// `Ipc.stdin`: the server's input as a stream.
#[lean_obj::lean_export("Lean.Lsp.Ipc.stdin", io, boxed)]
pub fn stdin(child: &Child) -> IoResult<Stream> {
    Ok(slean_init::system::init::system::io::of_handle(
        child.stdin().clone(),
    ))
}
/// `Ipc.stdout`: the server's output as a stream.
#[lean_obj::lean_export("Lean.Lsp.Ipc.stdout", io, boxed)]
pub fn stdout(child: &Child) -> IoResult<Stream> {
    Ok(slean_init::system::init::system::io::of_handle(
        child.stdout().clone(),
    ))
}
/// `Ipc.writeRequest r`.
#[lean_obj::lean_export("Lean.Lsp.Ipc.writeRequest", erased = [0], io, boxed, red_arg(x1, x2, x3 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn write_request(inst: ToJson<Obj>, r: Request<Obj>, child: &Child) -> IoResult<Obj> {
    write_lsp_request(inst, stdin(child)?, r)
}
/// `Ipc.writeNotification n`.
#[lean_obj::lean_export("Lean.Lsp.Ipc.writeNotification", erased = [0], io, boxed, red_arg(x1, x2, x3 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn write_notification(inst: ToJson<Obj>, n: Notification<Obj>, child: &Child) -> IoResult<Obj> {
    write_lsp_notification(inst, stdin(child)?, n)
}
/// `Ipc.readMessage`.
#[lean_obj::lean_export("Lean.Lsp.Ipc.readMessage", io, boxed)]
pub fn read_message(child: &Child) -> IoResult<lean_types::lean::data::json_rpc::Message> {
    read_lsp_message(stdout(child)?)
}
/// `Ipc.readRequestAs expectedMethod α`.
#[lean_obj::lean_export("Lean.Lsp.Ipc.readRequestAs", erased = [1], io, boxed, red_arg(x0, x2, x3 borrowed, void), red_arg_boxed)]
pub fn read_request_as(
    expected_method: LString,
    inst: FromJson<Obj>,
    child: &Child,
) -> IoResult<Request<Obj>> {
    read_lsp_request_as(stdout(child)?, expected_method, inst)
}
fn request_id_string(id: &RequestID) -> String {
    use lean_types::lean::data::json_rpc::RequestIDView;
    match id.view() {
        RequestIDView::Str { s } => format!("\"{}\"", s.as_str()),
        RequestIDView::Num { n } => crate::data::data::json::to_string(n.clone())
            .as_str()
            .to_owned(),
        RequestIDView::Null => "null".to_owned(),
        _ => unreachable!(),
    }
}
fn compress(j: &Json) -> String {
    crate::data::data::json::compress(j.clone())
        .as_str()
        .to_owned()
}
/// `Ipc.readResponseAs expectedID α`: the response, skipping notifications and requests from the
/// server in between.
#[lean_obj::lean_export("Lean.Lsp.Ipc.readResponseAs", erased = [1], io, boxed, red_arg(x0, x2, x3 borrowed, void), red_arg_boxed)]
pub fn read_response_as(
    expected_id: RequestID,
    inst: FromJson<Obj>,
    child: &Child,
) -> IoResult<Response<Obj>> {
    loop {
        let m = read_lsp_message(stdout(child)?)?;
        match m.view() {
            MessageView::Response { id, result } => {
                if !::lean_types::lean::data::json_rpc::lean_json_rpc_inst_beq_request_id_beq::<
                    crate::data::derive_rt::Rt,
                >(id, &expected_id)
                {
                    return Err(user_error(format!(
                        "Expected id {}, got id {}",
                        request_id_string(&expected_id),
                        request_id_string(id)
                    )));
                }
                let r = lean_obj::closure::Closure::cast_ref(inst.as_obj())
                    .apply1(result.clone().into_obj());
                let r = lean_types::init::prelude::Except::<LString, Obj>::from_obj(r);
                return match r.view() {
                    lean_types::init::prelude::ExceptView::Ok { a0 } => {
                        Ok(Response::mk(expected_id, a0.clone()))
                    }
                    lean_types::init::prelude::ExceptView::Error { a0 } => Err(user_error(
                        format!("Unexpected result '{}'\n{}", compress(result), a0.as_str()),
                    )),
                    _ => unreachable!(),
                };
            }
            MessageView::Notification { .. } | MessageView::Request { .. } => continue,
            _ => {
                let j = Json::from_obj(
                    lean_obj::closure::Closure::cast_ref(
                        crate::lean_globals::lean::data::json_rpc::INST_TO_JSON_MESSAGE
                            .get()
                            .as_obj(),
                    )
                    .apply1(m.clone().into_obj()),
                );
                return Err(user_error(format!(
                    "Expected JSON-RPC response, got: '{}'",
                    compress(&j)
                )));
            }
        }
    }
}
/// `Ipc.waitForExit`: the server's exit code.
#[lean_obj::lean_export("Lean.Lsp.Ipc.waitForExit", io, boxed)]
pub fn wait_for_exit(child: &Child) -> IoResult<u32> {
    lean_types::externs::init::system::io::child_wait(
        crate::lean_globals::lean::data::lsp::ipc::IPC_STDIO_CONFIG.get(),
        child,
    )
}
/// `panic! msg` in `IpcM` as compiled `shutdown` specializes it: the message (printed as Lean
/// prints panics), then `Inhabited (IpcM _)`'s default run on the process: `instInhabitedEIO`'s
/// `throw (default : IO.Error)`.
fn shutdown_panic(msg: LString, _child: &Child) -> Result<Obj, IoError> {
    Err(lean_types::externs::init::prelude::panic_core::<IoError>(
        slean_init::lean_globals::init::system::io_error::INST_INHABITED_ERROR.get(),
        msg,
    ))
}

/// `Ipc.shutdown requestNo`: the `shutdown` request, then `exit` once its response arrives (other
/// messages in between are ignored; a response with a non-null result fails `assert!`).
#[lean_obj::lean_export("Lean.Lsp.Ipc.shutdown", io, boxed, types(ret = "()"))]
pub fn shutdown(request_no: Nat, child: &Child) -> IoResult<Obj> {
    let request_no = &request_no;
    let h_in = stdout(child)?;
    let h_out = stdin(child)?;
    let id = || RequestID::num(crate::data::data::json::from_nat(request_no.clone()));
    // `ToJson Json` is `id`.
    let json_inst = ToJson::<Obj>::from_obj(
        crate::data::data::lsp::closure_fn(1, |mut args| args.pop().expect("the JSON")).into_obj(),
    );
    write_lsp_request(
        json_inst.clone(),
        h_out.clone(),
        Request::mk(id(), LString::new("shutdown"), Json::null().into_obj()),
    )?;
    loop {
        let m = read_lsp_message(h_in.clone())?;
        if let MessageView::Response { id: rid, result } = m.view() {
            if !crate::data::data::json::is_null(result) {
                // `assert! result.isNull`.
                let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                    &LString::new("Lean.Data.Lsp.Ipc"),
                    &LString::new("Lean.Lsp.Ipc.shutdown"),
                    Nat::small(57),
                    Nat::small(6),
                    &LString::new("assertion violation: result.isNull\n      "),
                );
                let step = shutdown_panic(msg, child)?;
                // The default's `ForInStep`: `.done` ends the loop, `.yield` reads on.
                if let lean_types::init::core::ForInStepView::Done { .. } =
                    lean_types::init::core::ForInStep::<Obj>::from_obj(step).view()
                {
                    return Ok(Obj::boxed(0));
                }
                continue;
            }
            if !::lean_types::lean::data::json_rpc::lean_json_rpc_inst_beq_request_id_beq::<
                crate::data::derive_rt::Rt,
            >(rid, &id())
            {
                return Err(user_error(format!(
                    "Expected id {}, got id {}",
                    request_no,
                    request_id_string(rid)
                )));
            }
            write_lsp_notification(
                json_inst,
                h_out,
                Notification::mk(LString::new("exit"), Json::null().into_obj()),
            )?;
            return Ok(Obj::boxed(0));
        }
    }
}

// The rest of Lean/Data/Lsp/Ipc.lean: waiting for diagnostics and ILeans, and expanding the call
// and module hierarchies.

use lean_obj::LArray;
use lean_types::lean::data::lsp::basic::{
    TextDocumentIdentifier, TextDocumentIdentifierApi as _, TextDocumentPositionParams,
    TextDocumentPositionParamsApi as _,
};
use lean_types::lean::data::lsp::basic_aux::{Position as LspPosition, Range as LspRange};
use lean_types::lean::data::lsp::diagnostics::PublishDiagnosticsParams;
use lean_types::lean::data::lsp::extra::{
    LeanImport, LeanImportApi as _, LeanImportKind, LeanImportKindApi as _, LeanImportMetaKind,
    LeanModule, LeanModuleApi as _, LeanModuleHierarchyImportedByParams,
    LeanModuleHierarchyImportedByParamsApi as _, LeanModuleHierarchyImportsParams,
    LeanModuleHierarchyImportsParamsApi as _, LeanPrepareModuleHierarchyParams,
    LeanPrepareModuleHierarchyParamsApi as _, WaitForDiagnosticsParams,
    WaitForDiagnosticsParamsApi as _, WaitForILeansParams, WaitForILeansParamsApi as _,
};
use lean_types::lean::data::lsp::ipc::{
    CallHierarchy, CallHierarchyApi as _, ModuleHierarchy, ModuleHierarchyApi as _,
};
use lean_types::lean::data::lsp::language_features::{
    CallHierarchyIncomingCall, CallHierarchyIncomingCallApi as _, CallHierarchyIncomingCallsParams,
    CallHierarchyIncomingCallsParamsApi as _, CallHierarchyItem, CallHierarchyItemApi as _,
    CallHierarchyOutgoingCall, CallHierarchyOutgoingCallApi as _, CallHierarchyOutgoingCallsParams,
    CallHierarchyOutgoingCallsParamsApi as _, CallHierarchyPrepareParams,
    CallHierarchyPrepareParamsApi as _,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_rt::containers::TreeSetExt as _;

type LOpt<T> = lean_types::Option<T>;

/// A `Nat` request number as a request id (`RequestID.num`).
fn num_id(n: &Nat) -> RequestID {
    RequestID::num(crate::data::data::json::from_nat(n.clone()))
}

fn same_id(a: &RequestID, b: &RequestID) -> bool {
    ::lean_types::lean::data::json_rpc::lean_json_rpc_inst_beq_request_id_beq::<
        crate::data::derive_rt::Rt,
    >(a, b)
}

/// `writeRequest ⟨id, method, param⟩` with `param`'s `ToJson` instance.
fn write_typed_request<P: Value>(
    inst: Obj,
    id: RequestID,
    method: &str,
    param: P,
    child: &Child,
) -> IoResult<Obj> {
    write_request(
        ToJson::from_obj(inst),
        Request::mk(id, LString::new(method), param.into_obj()),
        child,
    )
}

/// `FromJson (Option (Array α))` from `α`'s instance.
fn option_array_inst(inst: Obj) -> FromJson<Obj> {
    let arr = crate::data::data::json_from_to::inst_from_json_array(FromJson::from_obj(inst));
    FromJson::from_obj(
        crate::data::data::json_from_to::inst_from_json_option(::lean_obj::Value::from_obj(
            ::lean_obj::Value::into_obj(arr),
        ))
        .into_obj(),
    )
}

fn string_set_contains(s: &TreeSet<LString>, k: &LString) -> bool {
    s.contains(|a: &LString, b: &LString| a.as_bytes().cmp(b.as_bytes()), k)
}

fn string_set_insert(s: TreeSet<LString>, k: LString) -> TreeSet<LString> {
    s.insert(|a: &LString, b: &LString| a.as_bytes().cmp(b.as_bytes()), k)
}

/// `Ipc.collectDiagnostics waitForDiagnosticsId target version`: the accumulated diagnostics of
/// the document's version, once the server answers `textDocument/waitForDiagnostics`.
#[lean_obj::lean_export("Lean.Lsp.Ipc.collectDiagnostics", io, boxed)]
pub fn collect_diagnostics(
    wait_for_diagnostics_id: RequestID,
    target: LString,
    version: Nat,
    child: &Child,
) -> IoResult<LOpt<Notification<PublishDiagnosticsParams>>> {
    write_typed_request(
        crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_WAIT_FOR_DIAGNOSTICS_PARAMS
            .get()
            .clone()
            .into_obj(),
        wait_for_diagnostics_id.clone(),
        "textDocument/waitForDiagnostics",
        WaitForDiagnosticsParams::mk(target, version),
        child,
    )?;
    collect_diagnostics_loop(&wait_for_diagnostics_id, LOpt::none(), child)
}

/// `Ipc.collectDiagnostics.loop accumulated?` (private): messages read until the response,
/// `publishDiagnostics` notifications merged in.
#[lean_obj::lean_export(
    "_private.Lean.Data.Lsp.Ipc.0.Lean.Lsp.Ipc.collectDiagnostics.loop",
    io,
    boxed
)]
pub fn collect_diagnostics_loop(
    wait_for_diagnostics_id: &RequestID,
    accumulated: LOpt<PublishDiagnosticsParams>,
    child: &Child,
) -> IoResult<LOpt<Notification<PublishDiagnosticsParams>>> {
    let mut accumulated = accumulated;
    loop {
        let m = read_message(child)?;
        match m.view() {
            MessageView::Response { id, .. } => {
                if same_id(id, wait_for_diagnostics_id) {
                    return Ok(match accumulated.get() {
                        Some(p) => LOpt::some(Notification::mk(
                            LString::new("textDocument/publishDiagnostics"),
                            crate::data::data::lsp::normalize_publish_diagnostics_params(p.clone()),
                        )),
                        None => LOpt::none(),
                    });
                }
            }
            MessageView::ResponseError { id, message, .. } => {
                if same_id(id, wait_for_diagnostics_id) {
                    return Err(user_error(format!(
                        "Waiting for diagnostics failed: {}",
                        message.as_str()
                    )));
                }
            }
            MessageView::Notification { method, params_q } => {
                if method.as_str() != "textDocument/publishDiagnostics" {
                    continue;
                }
                let Some(param) = params_q.get() else {
                    continue;
                };
                // `fromJson? (toJson param)`.
                let j = lean_obj::closure::Closure::cast_ref(
                    crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_STRUCTURED
                        .get()
                        .as_obj(),
                )
                .apply1(param.clone().into_obj());
                let r = lean_obj::closure::Closure::cast_ref(
                    crate::lean_globals::lean::data::lsp::diagnostics::INST_FROM_JSON_PUBLISH_DIAGNOSTICS_PARAMS
                        .get()
                        .as_obj(),
                )
                .apply1(j);
                let r = lean_types::init::prelude::Except::<LString, PublishDiagnosticsParams>::from_obj(r);
                match r.view() {
                    lean_types::init::prelude::ExceptView::Ok { a0 } => {
                        accumulated =
                            LOpt::some(crate::data::data::lsp::merge_publish_diagnostics_params(
                                accumulated,
                                a0.clone(),
                            ));
                    }
                    lean_types::init::prelude::ExceptView::Error { a0 } => {
                        return Err(user_error(format!(
                            "Cannot decode publishDiagnostics parameters\n{}",
                            a0.as_str()
                        )));
                    }
                    _ => unreachable!(),
                }
            }
            _ => {}
        }
    }
}

/// The loop of `waitForILeans`/`waitForWatchdogILeans`: messages read until the response.
fn wait_for_i_leans_response(id_: &RequestID, child: &Child) -> IoResult<Obj> {
    loop {
        let m = read_message(child)?;
        match m.view() {
            MessageView::Response { id, .. } if same_id(id, id_) => return Ok(Obj::boxed(0)),
            MessageView::ResponseError { id, message, .. } if same_id(id, id_) => {
                return Err(user_error(format!(
                    "Waiting for ILeans failed: {}",
                    message.as_str()
                )));
            }
            _ => {}
        }
    }
}

/// `Ipc.waitForILeans waitForILeansId target version`.
#[lean_obj::lean_export("Lean.Lsp.Ipc.waitForILeans", io, boxed, types(ret = "()"))]
pub fn wait_for_i_leans(
    wait_for_i_leans_id: RequestID,
    target: LString,
    version: Nat,
    child: &Child,
) -> IoResult<Obj> {
    write_typed_request(
        crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_WAIT_FOR_I_LEANS_PARAMS
            .get()
            .clone()
            .into_obj(),
        wait_for_i_leans_id.clone(),
        "$/lean/waitForILeans",
        WaitForILeansParams::mk(LOpt::some(target), LOpt::some(version)),
        child,
    )?;
    wait_for_i_leans_response(&wait_for_i_leans_id, child)
}

/// `Ipc.waitForWatchdogILeans waitForILeansId`.
#[lean_obj::lean_export("Lean.Lsp.Ipc.waitForWatchdogILeans", io, boxed, types(ret = "()"))]
pub fn wait_for_watchdog_i_leans(wait_for_i_leans_id: RequestID, child: &Child) -> IoResult<Obj> {
    write_typed_request(
        crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_WAIT_FOR_I_LEANS_PARAMS
            .get()
            .clone()
            .into_obj(),
        wait_for_i_leans_id.clone(),
        "$/lean/waitForILeans",
        WaitForILeansParams::mk(LOpt::none(), LOpt::none()),
        child,
    )?;
    wait_for_i_leans_response(&wait_for_i_leans_id, child)
}

/// `textDocument/prepareCallHierarchy` at `pos`: the hierarchy's roots.
fn prepare_call_hierarchy(
    request_no: &Nat,
    uri: LString,
    pos: LspPosition,
    child: &Child,
) -> IoResult<LArray<CallHierarchyItem>> {
    write_typed_request(
        crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_CALL_HIERARCHY_PREPARE_PARAMS
            .get()
            .clone()
            .into_obj(),
        num_id(request_no),
        "textDocument/prepareCallHierarchy",
        CallHierarchyPrepareParams::mk(TextDocumentPositionParams::mk(
            TextDocumentIdentifier::mk(uri),
            pos,
        )),
        child,
    )?;
    let r = read_response_as(
        num_id(request_no),
        option_array_inst(
            crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_CALL_HIERARCHY_ITEM
                .get()
                .clone()
                .into_obj(),
        ),
        child,
    )?;
    let roots = LOpt::<LArray<CallHierarchyItem>>::from_obj(r.result().clone());
    Ok(roots.get().cloned().unwrap_or_else(LArray::new))
}

/// `Ipc.expandIncomingCallHierarchy requestNo uri pos`.
#[lean_obj::lean_export("Lean.Lsp.Ipc.expandIncomingCallHierarchy", io, boxed)]
pub fn expand_incoming_call_hierarchy(
    request_no: Nat,
    uri: LString,
    pos: LspPosition,
    child: &Child,
) -> IoResult<lean_types::Prod<LArray<CallHierarchy>, Nat>> {
    let roots = prepare_call_hierarchy(&request_no, uri, pos, child)?;
    let mut request_no = request_no.add(&Nat::small(1));
    let mut hierarchies = Vec::new();
    for root in roots.iter() {
        let r = expand_incoming_call_hierarchy_go(
            request_no,
            root.clone(),
            LArray::new(),
            TreeSet::empty(),
            child,
        )?;
        request_no = r.snd().clone();
        hierarchies.push(r.fst().clone());
    }
    Ok(lean_types::Prod::new(
        LArray::from_vec(hierarchies),
        request_no,
    ))
}

/// `Ipc.expandIncomingCallHierarchy.go requestNo item fromRanges visited` (private).
#[lean_obj::lean_export(
    "_private.Lean.Data.Lsp.Ipc.0.Lean.Lsp.Ipc.expandIncomingCallHierarchy.go",
    io,
    boxed
)]
pub fn expand_incoming_call_hierarchy_go(
    request_no: Nat,
    item: CallHierarchyItem,
    from_ranges: LArray<LspRange>,
    visited: TreeSet<LString>,
    child: &Child,
) -> IoResult<lean_types::Prod<CallHierarchy, Nat>> {
    if string_set_contains(&visited, item.name()) {
        return Ok(lean_types::Prod::new(
            CallHierarchy::mk(item, LArray::new(), LArray::new()),
            request_no,
        ));
    }
    write_typed_request(
        crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_CALL_HIERARCHY_INCOMING_CALLS_PARAMS
            .get()
            .clone()
            .into_obj(),
        num_id(&request_no),
        "callHierarchy/incomingCalls",
        CallHierarchyIncomingCallsParams::mk(item.clone()),
        child,
    )?;
    let r = read_response_as(
        num_id(&request_no),
        option_array_inst(
            crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_CALL_HIERARCHY_INCOMING_CALL
                .get()
                .clone()
                .into_obj(),
        ),
        child,
    )?;
    let visited = string_set_insert(visited, item.name().clone());
    let mut request_no = request_no.add(&Nat::small(1));
    let children = LOpt::<LArray<CallHierarchyIncomingCall>>::from_obj(r.result().clone());
    let mut child_hierarchies = Vec::new();
    for c in children.get().cloned().unwrap_or_else(LArray::new).iter() {
        let r = expand_incoming_call_hierarchy_go(
            request_no,
            c.from().clone(),
            c.from_ranges().clone(),
            visited.clone(),
            child,
        )?;
        child_hierarchies.push(r.fst().clone());
        request_no = r.snd().clone();
    }
    Ok(lean_types::Prod::new(
        CallHierarchy::mk(item, from_ranges, LArray::from_vec(child_hierarchies)),
        request_no,
    ))
}

/// `Ipc.expandOutgoingCallHierarchy requestNo uri pos`.
#[lean_obj::lean_export("Lean.Lsp.Ipc.expandOutgoingCallHierarchy", io, boxed)]
pub fn expand_outgoing_call_hierarchy(
    request_no: Nat,
    uri: LString,
    pos: LspPosition,
    child: &Child,
) -> IoResult<lean_types::Prod<LArray<CallHierarchy>, Nat>> {
    let roots = prepare_call_hierarchy(&request_no, uri, pos, child)?;
    let mut request_no = request_no.add(&Nat::small(1));
    let mut hierarchies = Vec::new();
    for root in roots.iter() {
        let r = expand_outgoing_call_hierarchy_go(
            request_no,
            root.clone(),
            LArray::new(),
            TreeSet::empty(),
            child,
        )?;
        request_no = r.snd().clone();
        hierarchies.push(r.fst().clone());
    }
    Ok(lean_types::Prod::new(
        LArray::from_vec(hierarchies),
        request_no,
    ))
}

/// `Ipc.expandOutgoingCallHierarchy.go requestNo item fromRanges visited` (private).
#[lean_obj::lean_export(
    "_private.Lean.Data.Lsp.Ipc.0.Lean.Lsp.Ipc.expandOutgoingCallHierarchy.go",
    io,
    boxed
)]
pub fn expand_outgoing_call_hierarchy_go(
    request_no: Nat,
    item: CallHierarchyItem,
    from_ranges: LArray<LspRange>,
    visited: TreeSet<LString>,
    child: &Child,
) -> IoResult<lean_types::Prod<CallHierarchy, Nat>> {
    if string_set_contains(&visited, item.name()) {
        return Ok(lean_types::Prod::new(
            CallHierarchy::mk(item, LArray::new(), LArray::new()),
            request_no,
        ));
    }
    write_typed_request(
        crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_CALL_HIERARCHY_OUTGOING_CALLS_PARAMS
            .get()
            .clone()
            .into_obj(),
        num_id(&request_no),
        "callHierarchy/outgoingCalls",
        CallHierarchyOutgoingCallsParams::mk(item.clone()),
        child,
    )?;
    let r = read_response_as(
        num_id(&request_no),
        option_array_inst(
            crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_CALL_HIERARCHY_OUTGOING_CALL
                .get()
                .clone()
                .into_obj(),
        ),
        child,
    )?;
    let visited = string_set_insert(visited, item.name().clone());
    let mut request_no = request_no.add(&Nat::small(1));
    let children = LOpt::<LArray<CallHierarchyOutgoingCall>>::from_obj(r.result().clone());
    let mut child_hierarchies = Vec::new();
    for c in children.get().cloned().unwrap_or_else(LArray::new).iter() {
        let r = expand_outgoing_call_hierarchy_go(
            request_no,
            c.to().clone(),
            c.from_ranges().clone(),
            visited.clone(),
            child,
        )?;
        child_hierarchies.push(r.fst().clone());
        request_no = r.snd().clone();
    }
    Ok(lean_types::Prod::new(
        CallHierarchy::mk(item, from_ranges, LArray::from_vec(child_hierarchies)),
        request_no,
    ))
}

/// `$/lean/prepareModuleHierarchy` for `uri`: the root import (`{ isAll := false, isPrivate :=
/// false, metaKind := .full }`), if the server knows the module.
fn prepare_module_hierarchy(
    request_no: &Nat,
    uri: LString,
    child: &Child,
) -> IoResult<Option<LeanImport>> {
    write_typed_request(
        crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_PREPARE_MODULE_HIERARCHY_PARAMS
            .get()
            .clone()
            .into_obj(),
        num_id(request_no),
        "$/lean/prepareModuleHierarchy",
        LeanPrepareModuleHierarchyParams::mk(TextDocumentIdentifier::mk(uri)),
        child,
    )?;
    let inst = crate::data::data::json_from_to::inst_from_json_option(::lean_obj::Value::from_obj(
        ::lean_obj::Value::into_obj(
            crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_LEAN_MODULE
                .get()
                .clone(),
        ),
    ));
    let r = read_response_as(
        num_id(request_no),
        FromJson::from_obj(inst.into_obj()),
        child,
    )?;
    let root = LOpt::<LeanModule>::from_obj(r.result().clone());
    Ok(root.get().map(|root| {
        LeanImport::mk(
            root.clone(),
            LeanImportKind::mk(false, false, LeanImportMetaKind::Full),
        )
    }))
}

/// The `go` of `expandModuleHierarchyImports`/`expandModuleHierarchyImportedBy`: `method`'s
/// answers expanded depth-first, each module once per path.
fn expand_module_hierarchy_go(
    method: &str,
    params_inst: Obj,
    mk_params: fn(LeanModule) -> Obj,
    request_no: Nat,
    item: LeanImport,
    visited: TreeSet<LString>,
    child: &Child,
) -> IoResult<lean_types::Prod<ModuleHierarchy, Nat>> {
    if string_set_contains(&visited, item.module().name()) {
        return Ok(lean_types::Prod::new(
            ModuleHierarchy::mk(item, LArray::new()),
            request_no,
        ));
    }
    write_typed_request(
        params_inst.clone(),
        num_id(&request_no),
        method,
        mk_params(item.module().clone()),
        child,
    )?;
    let inst = crate::data::data::json_from_to::inst_from_json_array(::lean_obj::Value::from_obj(
        ::lean_obj::Value::into_obj(
            crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_LEAN_IMPORT
                .get()
                .clone(),
        ),
    ));
    let r = read_response_as(
        num_id(&request_no),
        FromJson::from_obj(inst.into_obj()),
        child,
    )?;
    let visited = string_set_insert(visited, item.module().name().clone());
    let mut request_no = request_no.add(&Nat::small(1));
    let children = LArray::<LeanImport>::from_obj(r.result().clone());
    let mut child_hierarchies = Vec::new();
    for c in children.iter() {
        let r = expand_module_hierarchy_go(
            method,
            params_inst.clone(),
            mk_params,
            request_no,
            c.clone(),
            visited.clone(),
            child,
        )?;
        child_hierarchies.push(r.fst().clone());
        request_no = r.snd().clone();
    }
    Ok(lean_types::Prod::new(
        ModuleHierarchy::mk(item, LArray::from_vec(child_hierarchies)),
        request_no,
    ))
}

fn imports_params(m: LeanModule) -> Obj {
    LeanModuleHierarchyImportsParams::mk(m).into_obj()
}

fn imported_by_params(m: LeanModule) -> Obj {
    LeanModuleHierarchyImportedByParams::mk(m).into_obj()
}

/// `Ipc.expandModuleHierarchyImports.go requestNo item visited` (private).
#[lean_obj::lean_export(
    "_private.Lean.Data.Lsp.Ipc.0.Lean.Lsp.Ipc.expandModuleHierarchyImports.go",
    io,
    boxed
)]
pub fn expand_module_hierarchy_imports_go(
    request_no: Nat,
    item: LeanImport,
    visited: TreeSet<LString>,
    child: &Child,
) -> IoResult<lean_types::Prod<ModuleHierarchy, Nat>> {
    expand_module_hierarchy_go(
        "$/lean/moduleHierarchy/imports",
        crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_MODULE_HIERARCHY_IMPORTS_PARAMS
            .get()
            .clone()
            .into_obj(),
        imports_params,
        request_no,
        item,
        visited,
        child,
    )
}

/// `Ipc.expandModuleHierarchyImportedBy.go requestNo item visited` (private).
#[lean_obj::lean_export(
    "_private.Lean.Data.Lsp.Ipc.0.Lean.Lsp.Ipc.expandModuleHierarchyImportedBy.go",
    io,
    boxed
)]
pub fn expand_module_hierarchy_imported_by_go(
    request_no: Nat,
    item: LeanImport,
    visited: TreeSet<LString>,
    child: &Child,
) -> IoResult<lean_types::Prod<ModuleHierarchy, Nat>> {
    expand_module_hierarchy_go(
        "$/lean/moduleHierarchy/importedBy",
        crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_LEAN_MODULE_HIERARCHY_IMPORTED_BY_PARAMS
            .get()
            .clone()
            .into_obj(),
        imported_by_params,
        request_no,
        item,
        visited,
        child,
    )
}

/// `Ipc.expandModuleHierarchyImports requestNo uri`.
#[lean_obj::lean_export("Lean.Lsp.Ipc.expandModuleHierarchyImports", io, boxed)]
pub fn expand_module_hierarchy_imports(
    request_no: Nat,
    uri: LString,
    child: &Child,
) -> IoResult<lean_types::Prod<LOpt<ModuleHierarchy>, Nat>> {
    let root = prepare_module_hierarchy(&request_no, uri, child)?;
    let request_no = request_no.add(&Nat::small(1));
    let Some(root) = root else {
        return Ok(lean_types::Prod::new(LOpt::none(), request_no));
    };
    let r = expand_module_hierarchy_imports_go(request_no, root, TreeSet::empty(), child)?;
    Ok(lean_types::Prod::new(
        LOpt::some(r.fst().clone()),
        r.snd().clone(),
    ))
}

/// `Ipc.expandModuleHierarchyImportedBy requestNo uri`.
#[lean_obj::lean_export("Lean.Lsp.Ipc.expandModuleHierarchyImportedBy", io, boxed)]
pub fn expand_module_hierarchy_imported_by(
    request_no: Nat,
    uri: LString,
    child: &Child,
) -> IoResult<lean_types::Prod<LOpt<ModuleHierarchy>, Nat>> {
    let root = prepare_module_hierarchy(&request_no, uri, child)?;
    let request_no = request_no.add(&Nat::small(1));
    let Some(root) = root else {
        return Ok(lean_types::Prod::new(LOpt::none(), request_no));
    };
    let r = expand_module_hierarchy_imported_by_go(request_no, root, TreeSet::empty(), child)?;
    Ok(lean_types::Prod::new(
        LOpt::some(r.fst().clone()),
        r.snd().clone(),
    ))
}

/// `Ipc.runWith lean args test`: `test` run against a spawned `lean args` server.
#[lean_obj::lean_export("Lean.Lsp.Ipc.runWith", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed)]
pub fn run_with(lean: LString, args: LArray<LString>, test: Obj) -> IoResult<Obj> {
    use lean_types::init::system::io::{SpawnArgs, SpawnArgsApi as _};
    let spawn_args = SpawnArgs::mk(
        crate::lean_globals::lean::data::lsp::ipc::IPC_STDIO_CONFIG
            .get()
            .clone(),
        lean,
        args,
        LOpt::none(),
        LArray::new(),
        true,
        false,
    );
    let proc_ = lean_types::externs::init::system::io::spawn(spawn_args)?;
    let r = lean_obj::closure::Closure::from_obj(test).into_apply2(proc_.into_obj(), Obj::boxed(0));
    lean_obj::closure::decode_est_out(r).map_err(IoError::from_obj)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "lsp_ipc/derived.rs"]
pub mod derived;
