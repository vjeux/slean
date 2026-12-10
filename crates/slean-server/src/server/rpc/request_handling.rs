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
use lean_types::init::prelude::{Except, ExceptView, Name};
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

/// An empty `PersistentHashMap` (the same object whatever its key and value types).
fn empty_phm<T: Value>() -> T {
    use lean_containers::phash_map::PersistentHashMapExt as _;
    let m: lean_types::lean::data::persistent_hash_map::PersistentHashMap<Nat, Obj> =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty();
    T::from_obj(m.into_obj())
}

/// The contexts and states `MetaM.run'`/`TermElabM.run'` start from by default (`{}`), as the
/// compiled `registerRpcProcedure` builds them.
fn default_meta_context() -> lean_types::lean::meta::basic::Context {
    use lean_types::init::meta_types::{EtaStructMode, TransparencyMode};
    use lean_types::lean::meta::basic::{
        Config, ConfigApi as _, ConfigWithKey, ConfigWithKeyApi as _, Context, ContextApi as _,
        ProjReductionKind,
    };
    let config = Config::mk(
        false,
        false,
        false,
        false,
        false,
        true,
        true,
        false,
        true,
        TransparencyMode::from_repr(1),
        EtaStructMode::from_repr(0),
        true,
        true,
        true,
        ProjReductionKind::from_repr(2),
        true,
        true,
        true,
        true,
        false,
    );
    let key = lean_calls::lean::meta::basic::to_key(&config);
    Context::mk(
        ConfigWithKey::mk(config, key),
        false,
        lean_types::lean_std::data::tree_set::basic::TreeSet::from_obj(
            lean_calls::lean::expr::INST_EMPTY_COLLECTION_F_VAR_ID_SET
                .get()
                .clone()
                .into_obj(),
        ),
        lean_calls::lean::local_context::EMPTY.get().clone(),
        lean_obj::LArray::new(),
        LOption::none(),
        Nat::small(0),
        LOption::none(),
        false,
        false,
        true,
    )
}

fn default_meta_state() -> lean_types::lean::meta::basic::State {
    use lean_containers::persistent_array::PersistentArrayExt as _;
    use lean_types::lean::meta::basic::{
        Cache, CacheApi as _, Diagnostics, DiagnosticsApi as _, State, StateApi as _,
    };
    let mctx = lean_types::lean::metavar_context::MetavarContext::from_obj(
        lean_calls::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
            .get()
            .clone()
            .into_obj(),
    );
    State::mk(
        mctx,
        Cache::mk(
            empty_phm(),
            empty_phm(),
            empty_phm(),
            empty_phm(),
            empty_phm(),
            empty_phm(),
        ),
        lean_types::lean_std::data::tree_set::basic::TreeSet::from_obj(
            lean_calls::lean::expr::INST_EMPTY_COLLECTION_F_VAR_ID_SET
                .get()
                .clone()
                .into_obj(),
        ),
        lean_types::lean::data::persistent_array::PersistentArray::empty(),
        Diagnostics::mk(
            empty_phm(),
            empty_phm(),
            empty_phm(),
            empty_phm(),
            empty_phm(),
        ),
    )
}

/// `{ errToSorry := false }` (the default term context under `withoutErrToSorry`).
fn default_term_context_without_err_to_sorry() -> lean_types::lean::elab::term::term_elab_m::Context
{
    use lean_types::lean::elab::term::term_elab_m::{Context, ContextApi as _};
    // An empty `Std.TreeMap` (`DTreeMap.Internal.Impl.leaf`, the second constructor).
    let leaf = || {
        use lean_containers::tree_map::TreeMapExt as _;
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Nat, Obj>::empty().into_obj()
    };
    let forbidden = lean_obj::closure::Closure::from_fn(1, |_| support::of_bool(false));
    Context::mk(
        LOption::none(),
        lean_types::List::nil(),
        true,
        false,
        LOption::none(),
        forbidden.into_obj(),
        leaf(),
        leaf(),
        true,
        true,
        false,
        false,
        false,
        false,
        LOption::none(),
        true,
        false,
        true,
        lean_obj::LArray::new(),
    )
}

fn default_term_state() -> lean_types::lean::elab::term::term_elab_m::TermState {
    use lean_types::lean::elab::term::term_elab_m::{TermState, TermStateApi as _};
    // An empty `Std.TreeMap` (`DTreeMap.Internal.Impl.leaf`, the second constructor).
    let leaf = || {
        use lean_containers::tree_map::TreeMapExt as _;
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Nat, Obj>::empty().into_obj()
    };
    TermState::mk(
        lean_types::List::nil(),
        leaf(),
        lean_types::List::nil(),
        lean_types::List::nil(),
        lean_types::List::nil(),
        leaf(),
        lean_types::List::nil(),
    )
}

/// `quote n` for a name: the name literal when it can be written, else `quoteNameMk n`.
fn quote_name(n: &Name) -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _};
    match lean_calls::init::meta::defs::get_escaped_name_parts_q(lean_types::List::nil(), n.clone())
        .get()
    {
        Some(parts) => {
            let s: Vec<String> = parts.iter().map(|p| p.as_str().to_string()).collect();
            let lit = lean_calls::init::meta::defs::mk_name_lit(
                LString::new(&format!("`{}", s.join("."))),
                SourceInfo::none(),
            );
            Syntax::node(
                SourceInfo::none(),
                support::name(&["Lean", "Parser", "Term", "quotedName"]),
                lean_obj::LArray::from_vec(vec![Syntax::from_obj(lit.into_obj())]),
            )
        }
        None => Syntax::from_obj(lean_calls::init::meta::defs::quote_name_mk(n.clone()).into_obj()),
    }
}

/// `Lean.Server.registerRpcProcedure method` (CoreM): `method`'s handler wrapped as an
/// `RpcProcedure` (`method ++ _rpc_wrapped`) and registered for the user.
pub fn register_rpc_procedure(
    m: &mut lean_types::monad::CoreM<'_>,
    method: Name,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, DefinitionSafety,
        DefinitionVal, DefinitionValApi as _, ReducibilityHints, ReducibilityHintsApi as _,
    };
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    use slean_core::rt::core_m::CoreOps as _;
    let text = |s: &str| lean_calls::lean::message::string_to_message_data(LString::new(s));
    let env = m.env();
    let err_msg = MessageData::compose(
        MessageData::compose(
            text("Failed to register RPC call handler for '"),
            lean_calls::lean::message::of_name(method.clone()),
        ),
        text("'"),
    );
    // `throwError msg` in CoreM: the message under the environment and options.
    let throw = |m: &mut lean_types::monad::CoreM<'_>,
                 msg: MessageData|
     -> Result<Obj, lean_types::lean::exception::Exception> {
        use lean_types::lean::exception::{Exception, ExceptionApi as _};
        let r = m.ref_();
        let msg = slean_core::rt::trace::TraceM::add_message_context(m, msg)?;
        Err(Exception::error(r, msg))
    };
    if find_builtin(&method).is_some() {
        return throw(
            m,
            MessageData::compose(err_msg, text(": already registered (builtin)")),
        );
    }
    let ext = rh_calls::USER_RPC_PROCEDURES.get();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    if lean_calls::lean::env_extension::contains(
        lean_calls::init::prelude::INST_INHABITED_NAME.get().clone(),
        ext,
        env,
        method.clone(),
        &mode,
    ) {
        return throw(
            m,
            MessageData::compose(err_msg, text(": already registered")),
        );
    }
    let wrapped_name =
        lean_calls::init::prelude::name_append(method.clone(), support::name(&["_rpc_wrapped"]));
    let proc_t = lean_calls::lean::expr::mk_const(
        support::name(&["Lean", "Server", "RpcProcedure"]),
        lean_types::List::nil(),
    );
    let (meth, pt) = (method.clone(), proc_t.clone());
    let action = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        move |m, _| {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            use slean_elab::quot::Quot;
            let q = {
                let ctx = m.inner().inner().ctx();
                let cold = ctx.to_cold();
                Quot::new(
                    ctx.r#ref(),
                    cold.quot_context().clone(),
                    cold.curr_macro_scope().clone(),
                )
            };
            // ``(wrapRpcProcedure $(quote method) _ _ $(mkIdent method))
            let hole = q.node(
                support::name(&["Lean", "Parser", "Term", "hole"]),
                vec![q.atom("_")],
            );
            let full = support::name(&["Lean", "Server", "wrapRpcProcedure"]);
            let stx = q.node(
                support::name(&["Lean", "Parser", "Term", "app"]),
                vec![
                    q.ident_pre(
                        "wrapRpcProcedure",
                        support::name(&["wrapRpcProcedure"]),
                        vec![
                            lean_types::init::prelude::Preresolved::decl(
                                full.clone(),
                                lean_types::List::nil(),
                            ),
                            lean_types::init::prelude::Preresolved::namespace(full),
                        ],
                    ),
                    q.null(vec![
                        quote_name(&meth),
                        hole.clone(),
                        hole,
                        lean_types::init::prelude::Syntax::from_obj(
                            lean_calls::init::meta::defs::lean_mk_ident(meth.clone()).into_obj(),
                        ),
                    ]),
                ],
            );
            let r = (|| {
                let c = lean_calls::lean::elab::term::term_elab_m::elab_term(
                    m,
                    stx,
                    LOption::some(pt.clone()),
                    true,
                    true,
                )?;
                Ok::<_, lean_types::lean::exception::Exception>(
                    slean_meta::basic::MetaOps::instantiate_mvars(m.inner_mut(), c),
                )
            })();
            r.map(Value::into_obj).map_err(Value::into_obj)
        },
    );
    let meta_action = {
        let action = action.clone();
        lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
            0,
            move |m, _| {
                lean_calls::lean::elab::term::term_elab_m::run_prime::<Obj>(
                    m,
                    action.clone().into_obj(),
                    default_term_context_without_err_to_sorry(),
                    default_term_state(),
                )
                .map_err(Value::into_obj)
            },
        )
    };
    let proc_ =
        lean_types::lean::expr::Expr::from_obj(lean_calls::lean::meta::basic::run_prime::<Obj>(
            m,
            meta_action.into_obj(),
            default_meta_context(),
            default_meta_state(),
        )?);
    let decl = Declaration::defn_decl(DefinitionVal::mk(
        ConstantVal::mk(wrapped_name.clone(), lean_types::List::nil(), proc_t),
        proc_,
        ReducibilityHints::opaque(),
        DefinitionSafety::Safe,
        lean_types::List::from_vec(vec![wrapped_name.clone()]),
    ));
    lean_calls::lean::add_decl::add_and_compile(m, decl, true, false)?;
    let ext = rh_calls::USER_RPC_PROCEDURES.get().clone();
    m.modify_env(|env| {
        lean_calls::lean::env_extension::insert(ext, env, method, wrapped_name, false)
    });
    Ok(Obj::boxed(0))
}

// The module's constants and instances, built here (spec 002 FR16).

lean_obj::import! {
    pap fn inst_inhabited_rpc_procedure_default_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Server_instInhabitedRpcProcedure_default___lam__0___boxed" / 4;
}

/// `Lean.Server.instInhabitedRpcProcedure.default` (`deriving Inhabited`: a wrapper answering
/// with the default).
pub fn inst_inhabited_rpc_procedure_default()
-> lean_types::lean::server::rpc::request_handling::RpcProcedure {
    lean_types::lean::server::rpc::request_handling::RpcProcedure::from_obj(
        inst_inhabited_rpc_procedure_default_lam_0_pap().into_obj(),
    )
}

/// `Lean.Server.instInhabitedRpcProcedure`.
pub fn inst_inhabited_rpc_procedure() -> lean_types::init::prelude::Inhabited<
    lean_types::lean::server::rpc::request_handling::RpcProcedure,
> {
    lean_types::init::prelude::Inhabited::from_obj(
        inst_inhabited_rpc_procedure_default().into_obj(),
    )
}
