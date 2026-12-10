//! Port of `Lean.Server.Rpc.RequestHandling` (`src/Lean/Server/Rpc/RequestHandling.lean`): RPC
//! procedures (builtin ones in a table, users' in an environment extension) and the
//! `$/lean/rpc/call` request. `registerRpcProcedure` (it builds its wrapper with a syntax
//! quotation), the tables, the derived `Inhabited` instance and the `implemented_by` evaluation
//! stay compiled.

use crate::server::requests::{
    request_m_as_task, request_m_bind_wait_find_snap, request_m_map_task_cheap, run_request,
};
use crate::server::server_task;
use crate::server::snapshots::{snapshot_end_pos, snapshot_env};
use crate::support;
use lean_calls::init::system::io as io_calls;
use lean_calls::lean::data::lsp::utf16;
use lean_calls::lean::data::persistent_hash_map as phm;
use lean_calls::lean::env_extension as ext_calls;
use lean_calls::lean::server::rpc::request_handling as rh_calls;
use lean_containers::tree_map::TreeMapExt;
use lean_obj::closure::{Closure, est_out};
use lean_obj::monad::LeanRef;
use lean_obj::{LString, Nat, Obj, Shared, Value};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView, Name};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::data::json_rpc::ErrorCode;
use lean_types::lean::data::lsp::extra::RpcCallParams;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::server::file_worker::utils::RpcSession;
use lean_types::lean::server::requests::{RequestContext, RequestError};
use lean_types::lean::server::rpc::basic::RpcEncodable;
use lean_types::lean::server::rpc::request_handling::RpcProcedure;
use lean_types::lean::server::server_task::ServerTask;
use lean_types::lean::server::snapshots::Snapshot;
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption, Prod};

fn builtin_rpc_procedures_ref() -> LeanRef<PersistentHashMap<Name, RpcProcedure>> {
    LeanRef::new(rh_calls::BUILTIN_RPC_PROCEDURES.get().clone())
        .expect("builtinRpcProcedures is an IO.Ref")
}

/// `(← builtinRpcProcedures.get).find? method` (`PHashMap Name`, `Name.hash` and `==`).
fn find_builtin(method: &Name) -> Option<RpcProcedure> {
    let m = builtin_rpc_procedures_ref().get();
    phm::find_q(
        lean_calls::init::prelude::INST_B_EQ.get().clone(),
        lean_calls::init::prelude::INST_HASHABLE_NAME.get().clone(),
        &m,
        method.clone(),
    )
    .get()
    .cloned()
}

/// `Lean.Server.existsBuiltinRpcProcedure method` (IO).
pub fn exists_builtin_rpc_procedure(method: &Name) -> Result<bool, IoError> {
    Ok(find_builtin(method).is_some())
}

/// `userRpcProcedures.find? env method` (the extension's async mode, exported level).
fn find_user(env: lean_types::lean::environment::LeanEnvironment, method: &Name) -> Option<Name> {
    let ext = rh_calls::USER_RPC_PROCEDURES.get();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    ext_calls::find_q(
        lean_calls::init::prelude::INST_INHABITED_NAME.get().clone(),
        ext,
        env,
        method.clone(),
        &mode,
        0,
    )
    .get()
    .cloned()
}

/// `Lean.Server.handleRpcCall p`: a builtin procedure at once (in its own task), a user's once
/// the snapshot defining it (or the call's position) is elaborated.
pub fn handle_rpc_call(p: RpcCallParams, rc: &RequestContext) -> Result<Obj, RequestError> {
    if let Some(proc_) = find_builtin(p.method()) {
        let (proc_, p2) = (Shared::new(proc_), Shared::new(p.clone()));
        let act = Closure::from_fn(2, move |args| {
            let rc = RequestContext::from_obj(args.into_iter().next().expect("the context"));
            let p = p2.get();
            let r = (|| {
                let t = run_request(
                    proc_.get().wrapper(),
                    vec![
                        Boxed::new(p.session_id()).into_obj(),
                        p.params().clone().into_obj(),
                    ],
                    &rc,
                )?;
                let r = server_task::wait(ServerTask::from_obj(t));
                match Except::<RequestError, Obj>::cast_ref(&r).view() {
                    ExceptView::Ok { a0 } => Ok(a0.clone()),
                    ExceptView::Error { a0 } => Err(a0.clone()),
                    _ => unreachable!(),
                }
            })();
            est_out(r.map_err(Value::into_obj))
        });
        return request_m_as_task(act.into_obj(), rc);
    }
    let doc = rc.doc().clone();
    let text = doc.to_editable_document_core().meta().text().clone();
    let call_pos = utf16::lsp_pos_to_utf8_pos(
        &text,
        p.to_text_document_position_params().position().clone(),
    );
    let not_found_err = RequestError::mk(
        ErrorCode::MethodNotFound,
        LString::new(&format!(
            "No RPC method '{}' found",
            support::name_to_string(p.method()).as_str()
        )),
    );
    let nf = Shared::new(not_found_err);
    let throw_not_found = {
        let nf = nf.clone();
        Closure::from_fn(2, move |_| est_out(Err(nf.get().clone().into_obj())))
    };
    let method = Shared::new(p.method().clone());
    let pred = {
        let (method, call_pos) = (method.clone(), Shared::new(call_pos));
        Closure::from_fn(1, move |a| {
            let s = Snapshot::from_obj(support::arg1(a));
            support::of_bool(
                snapshot_end_pos(&s).byte_idx() >= call_pos.get().byte_idx()
                    || find_user(snapshot_env(&s), method.get()).is_some(),
            )
        })
    };
    let p = Shared::new(p);
    let x = Closure::from_fn(3, move |args| {
        let mut a = args.into_iter();
        let (snap, rc) = (
            Snapshot::from_obj(a.next().unwrap()),
            RequestContext::from_obj(a.next().unwrap()),
        );
        let p = p.get();
        let r = (|| match find_user(snapshot_env(&snap), p.method()) {
            Some(proc_name) => {
                let options = match snap.cmd_state().scopes().iter().next() {
                    Some(scope) => scope.opts().clone(),
                    None => {
                        let msg = lean_calls::init::util::mk_panic_message_with_decl(
                            &LString::new("Init.Data.List.BasicAux"),
                            &LString::new("List.head!"),
                            Nat::small(80),
                            Nat::small(12),
                            &LString::new("empty list"),
                        );
                        let _ = lean_calls::init::prelude::panic_core::<Obj>(
                            &lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0)),
                            msg,
                        );
                        lean_calls::lean::data::options::EMPTY.get().clone()
                    }
                };
                match eval_rpc_procedure_unsafe(snapshot_env(&snap), &options, proc_name.clone())
                    .view()
                {
                    ExceptView::Ok { a0: x } => run_request(
                        x.wrapper(),
                        vec![
                            Boxed::new(p.session_id()).into_obj(),
                            p.params().clone().into_obj(),
                        ],
                        &rc,
                    ),
                    ExceptView::Error { a0: e } => Err(RequestError::mk(
                        ErrorCode::InternalError,
                        LString::new(&format!(
                            "Failed to evaluate RPC constant '{}': {}",
                            support::name_to_string(&proc_name).as_str(),
                            e.as_str()
                        )),
                    )),
                    _ => unreachable!(),
                }
            }
            None => Err(nf.get().clone()),
        })();
        est_out(r.map_err(Value::into_obj))
    });
    request_m_bind_wait_find_snap(
        doc,
        pred.into_obj(),
        throw_not_found.into_obj(),
        x.into_obj(),
        rc,
    )
}

/// `Lean.Server.wrapRpcProcedure method paramType respType handler`: the handler on decoded
/// parameters of the call's RPC session, its result encoded in the session.
pub fn wrap_rpc_procedure(
    method: Name,
    inst_param: RpcEncodable<Obj>,
    inst_resp: RpcEncodable<Obj>,
    handler: Obj,
) -> RpcProcedure {
    let (method, dec, enc, handler) = (
        Shared::new(method),
        Shared::new(inst_param.rpc_decode().clone()),
        Shared::new(inst_resp.rpc_encode().clone()),
        Shared::new(handler),
    );
    let wrapper = Closure::from_fn(4, move |args| {
        let mut a = args.into_iter();
        let (sesh_id, j, rc) = (
            Boxed::<u64>::from_obj(a.next().unwrap()).get(),
            Json::from_obj(a.next().unwrap()),
            RequestContext::from_obj(a.next().unwrap()),
        );
        let r = (|| {
            let Some(sesh_ref) = rc
                .rpc_sessions()
                .get(
                    |x: &Boxed<u64>, y: &Boxed<u64>| x.get().cmp(&y.get()),
                    &Boxed::new(sesh_id),
                )
                .cloned()
            else {
                return Err(RequestError::mk(
                    ErrorCode::RpcNeedsReconnect,
                    LString::new("Outdated RPC session"),
                ));
            };
            let sesh_ref = LeanRef::<RpcSession>::new(sesh_ref).expect("an IO.Ref");
            let objects = sesh_ref.get().objects().clone();
            let decoded = Except::<LString, Obj>::from_obj(
                Closure::from_obj(dec.get().clone())
                    .apply(vec![j.clone().into_obj(), objects.into_obj()]),
            );
            let v = match decoded.view() {
                ExceptView::Ok { a0 } => a0.clone(),
                ExceptView::Error { a0: e } => {
                    let c = lean_calls::lean::data::json::printer::compress(j.clone());
                    return Err(RequestError::mk(
                        ErrorCode::InvalidParams,
                        LString::new(&format!(
                            "Cannot decode params in RPC call '{}({})'\n{}",
                            support::name_to_string(method.get()).as_str(),
                            c.as_str(),
                            e.as_str()
                        )),
                    ));
                }
                _ => unreachable!(),
            };
            let t = run_request(handler.get(), vec![v], &rc)?;
            let (enc, sesh_obj) = (enc.clone(), Shared::new(sesh_ref.as_obj().clone()));
            let k = Closure::from_fn(3, move |args| {
                let mut a = args.into_iter();
                let x = a.next().unwrap();
                match Except::<Obj, Obj>::cast_ref(&x).view() {
                    ExceptView::Error { a0 } => est_out(Err(a0.clone())),
                    ExceptView::Ok { a0: ret } => {
                        let sesh_ref =
                            LeanRef::<RpcSession>::new(sesh_obj.get().clone()).expect("an IO.Ref");
                        // `seshRef.modifyGet fun st => rpcEncode ret |>.run st.objects |>.map id
                        // ({st with objects := ·})`.
                        let mut out = None;
                        sesh_ref.modify(|st| {
                            let pr = Prod::<Json, Obj>::from_obj(
                                Closure::from_obj(enc.get().clone())
                                    .apply(vec![ret.clone(), st.objects().clone().into_obj()]),
                            );
                            let (json, objs) = pr.view();
                            let st = st.with_objects(
                                lean_types::lean::server::rpc::basic::RpcObjectStore::from_obj(
                                    objs.clone(),
                                ),
                            );
                            out = Some(json.clone());
                            st
                        });
                        est_out(Ok(out.expect("set by modify").into_obj()))
                    }
                    _ => unreachable!(),
                }
            });
            request_m_map_task_cheap(ServerTask::from_obj(t), k.into_obj(), &rc)
        })();
        est_out(r.map_err(Value::into_obj))
    });
    RpcProcedure::mk(wrapper.into_obj())
}

/// `Lean.Server.registerBuiltinRpcProcedure method paramType respType handler` (IO), at
/// initialization only.
pub fn register_builtin_rpc_procedure(
    method: Name,
    inst_param: RpcEncodable<Obj>,
    inst_resp: RpcEncodable<Obj>,
    handler: Obj,
) -> Result<Obj, IoError> {
    let err_msg = format!(
        "Failed to register builtin RPC call handler for '{}'",
        support::name_to_string(&method).as_str()
    );
    if !io_calls::initializing() {
        return Err(IoError::user_error(LString::new(&format!(
            "{err_msg}: only possible during initialization"
        ))));
    }
    if find_builtin(&method).is_some() {
        return Err(IoError::user_error(LString::new(&format!(
            "{err_msg}: already registered"
        ))));
    }
    let proc_ = wrap_rpc_procedure(method.clone(), inst_param, inst_resp, handler);
    builtin_rpc_procedures_ref().modify(|ps| {
        phm::insert(
            lean_calls::init::prelude::INST_B_EQ.get().clone(),
            lean_calls::init::prelude::INST_HASHABLE_NAME.get().clone(),
            ps,
            method,
            proc_,
        )
    });
    Ok(Obj::boxed(0))
}

#[allow(dead_code)]
fn _unused(_: LOption<Obj>) {}

/// `evalRpcProcedureUnsafe env opts procName` (`evalRpcProcedure`'s implementation): the
/// constant `procName` evaluated, checked to be an `RpcProcedure`.
pub fn eval_rpc_procedure_unsafe(
    env: lean_types::lean::environment::LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    proc_name: Name,
) -> Except<LString, lean_types::lean::server::rpc::request_handling::RpcProcedure> {
    Except::from_obj(lean_calls::lean::environment::eval_const_check(
        env,
        opts,
        support::name(&["Lean", "Server", "RpcProcedure"]),
        proc_name,
    ))
}
