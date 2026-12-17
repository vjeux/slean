//! Port of Lean v4.36.0's `src/Lean/Server/CodeActions/Basic.lean` (Copyright Lean FRO, Apache
//! 2.0) on SAFETY.md's safe API, its request handlers (the server track ports the module's
//! `getFileSource!` and `addBuiltinCodeActionProvider`): `handleCodeAction` and
//! `handleCodeActionResolve` (`RequestM`, the context last), with `evalCodeActionProvider` in
//! `CoreM`, and `CodeActionResolveData`'s derived JSON instances. The attribute registration stays
//! compiled.

#![forbid(unsafe_code)]

use crate::meta::prelude::{CoreM, CoreOps as _, CoreResult, TraceM as _};
use crate::server::server::requests::{self, run_request};
use lean_obj::closure::{Closure, est_out};
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value};
use lean_types::Prod;
use lean_types::init::prelude::{ExceptView, Name};
use lean_types::lean::data::lsp::basic_aux::RangeApi as _;
use lean_types::lean::data::lsp::code_actions::{
    CodeAction, CodeActionApi as _, CodeActionParams, CodeActionParamsApi as _,
};
use lean_types::lean::server::code_actions::basic::{
    CodeActionResolveData, CodeActionResolveDataApi as _, LazyCodeAction, LazyCodeActionApi as _,
};
use lean_types::lean::server::requests::{RequestContext, RequestContextApi as _, RequestError};
use lean_types::lean::server::snapshots::Snapshot;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use slean_rt::containers::TreeMapExt as _;

/// `builtinCodeActionProviders.get`.
fn builtin_providers() -> TreeMap<Name, Obj> {
    LeanRef::<TreeMap<Name, Obj>>::new(
        crate::lean_globals::lean::server::code_actions::basic::BUILTIN_CODE_ACTION_PROVIDERS
            .get()
            .clone(),
    )
    .expect("builtinCodeActionProviders is an IO.Ref")
    .get()
}

/// `evalCodeActionProvider declName` in `CoreM`: `evalConstCheck CodeActionProvider
/// ``CodeActionProvider declName`, its error string thrown as the message.
pub fn eval_code_action_provider(m: &mut CoreM<'_>, decl_name: &Name) -> CoreResult<Obj> {
    let env = m.env();
    let opts = m.options().clone();
    let type_name = crate::server::support::name(&["Lean", "Server", "CodeActionProvider"]);
    let r: lean_types::init::prelude::Except<LString, Obj> = Value::from_obj(
        crate::env::environment::eval_const_check(env, &opts, type_name, decl_name.clone()),
    );
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => {
            let msg = crate::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::text(a0.clone()),
            );
            let r = m.ref_();
            let msg = m.add_message_context(msg)?;
            Err(lean_types::lean::exception::Exception::error(r, msg))
        }
        _ => unreachable!(),
    }
}

/// The `EditableDocument` of `rc` and `doc.meta.text.lspPosToUtf8Pos pos`.
fn utf8_pos(
    rc: &RequestContext,
    pos: lean_types::lean::data::lsp::basic_aux::Position,
) -> lean_types::init::prelude::PosRaw {
    use lean_types::lean::server::file_worker::utils::EditableDocumentCoreApi as _;
    use lean_types::lean::server::utils::DocumentMetaApi as _;
    let text = rc.doc().to_editable_document_core().meta().text().clone();
    crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(&text, pos)
}

/// `fun s => s.endPos ≥ pos`.
fn end_pos_at_least(pos: lean_types::init::prelude::PosRaw) -> Obj {
    let pos = Shared::new(pos);
    Closure::from_fn(1, move |mut args| {
        let s = Snapshot::from_obj(args.remove(0));
        let r = crate::server::server::snapshots::snapshot_end_pos(&s).byte_idx()
            >= pos.get().byte_idx();
        Obj::boxed(r as usize)
    })
    .into_obj()
}

/// A `Snapshot → RequestM α` closure from a Rust body (its context and world passed last).
fn snap_cont(
    f: impl Fn(Snapshot, &RequestContext) -> Result<Obj, RequestError> + Send + Sync + 'static,
) -> Obj {
    Closure::from_fn(3, move |mut args| {
        let _w = args.pop();
        let rc = RequestContext::from_obj(args.pop().expect("the request context"));
        let snap = Snapshot::from_obj(args.pop().expect("the snapshot"));
        est_out(f(snap, &rc).map_err(Value::into_obj))
    })
    .into_obj()
}

/// A `RequestM α` closure that answers `r`.
fn const_request(r: Result<Obj, RequestError>) -> Obj {
    let (is_ok, v) = match r {
        Ok(v) => (true, v),
        Err(e) => (false, e.into_obj()),
    };
    let v = Shared::new(v);
    Closure::from_fn(2, move |_| {
        est_out(if is_ok {
            Ok(v.get().clone())
        } else {
            Err(v.get().clone())
        })
    })
    .into_obj()
}

/// `Except.ok v`: the value of an `ExceptT RequestError` action that succeeded.
fn except_ok(v: Obj) -> Obj {
    use lean_types::init::prelude::{Except, ExceptApi as _};
    Except::<RequestError, Obj>::ok(v).into_obj()
}

/// The `(providerName, provider)` pairs `handleCodeAction` runs: the builtins, then the
/// declarations `codeActionProviderExt` holds, evaluated.
fn providers(snap: &Snapshot, rc: &RequestContext) -> Result<Vec<(Name, Obj)>, RequestError> {
    use lean_types::monad::CoreFamily;
    // A `RequestT CoreM` action (`runCoreM` applies it to the request context first), so its
    // `CoreM` value is an `Except RequestError _`.
    let c = Closure::from_monadic_fn::<CoreFamily>(1, |m, _| {
        let env = m.env();
        let names = code_action_provider_names(env);
        let mut caps = Vec::new();
        for n in &names {
            caps.push(eval_code_action_provider(m, n).map_err(Value::into_obj)?);
        }
        let mut out: Vec<Obj> = builtin_providers().foldl(Vec::new(), |mut v, k, p| {
            v.push(Prod::new(k.clone(), p.clone()).into_obj());
            v
        });
        out.extend(
            names
                .into_iter()
                .zip(caps)
                .map(|(n, c)| Prod::new(n, c).into_obj()),
        );
        Ok(except_ok(LArray::from_vec(out).into_obj()))
    });
    let r = requests::request_m_run_core_m(snap.clone(), c.into_obj(), rc)?;
    Ok(LArray::<Prod<Name, Obj>>::from_obj(r)
        .iter()
        .map(|p| (p.fst().clone(), p.snd().clone()))
        .collect())
}

/// `codeActionProviderExt.getState env |>.toArray`.
fn code_action_provider_names(env: lean_types::lean::environment::LeanEnvironment) -> Vec<Name> {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    use slean_rt::containers::TreeSetExt as _;
    let ext_obj = crate::lean_globals::lean::server::code_actions::basic::CODE_ACTION_PROVIDER_EXT
        .get()
        .clone();
    let ext: PersistentEnvExtension<Obj, Obj, Obj> =
        PersistentEnvExtension::from_obj(ext_obj.clone());
    let mode = ext.to_env_extension().async_mode().clone();
    let inh = lean_types::init::prelude::Inhabited::mk(TreeSet::<Name>::empty());
    let set: TreeSet<Name> = ::lean_obj::retype(crate::env::env_extension::simple_get_state(
        ::lean_obj::retype(inh),
        &ext_obj,
        env,
        &mode,
        Name::anonymous(),
    ));
    set.foldl(Vec::new(), |mut v, n| {
        v.push(n.clone());
        v
    })
}

/// `handleCodeAction params`.
pub fn handle_code_action(
    params: CodeActionParams,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let pos = utf8_pos(rc, params.range().end().clone());
    let doc = rc.doc().clone();
    let p2 = Shared::new(params);
    let x = snap_cont(move |snap, rc| {
        let params = p2.get().clone();
        let caps = providers(&snap, rc)?;
        let mut out = Vec::new();
        for (provider_name, cap) in caps {
            requests::request_m_check_cancelled(rc)?;
            let cas = run_request(
                &cap,
                vec![params.clone().into_obj(), snap.clone().into_obj()],
                rc,
            )?;
            for (i, lca) in LArray::<LazyCodeAction>::from_obj(cas).iter().enumerate() {
                let data =
                    CodeActionResolveData::mk(params.clone(), provider_name.clone(), Nat::small(i));
                let j = code_action_resolve_data_to_json(&data);
                out.push(
                    lca.eager()
                        .clone()
                        .with_data_q(lean_types::Option::some(j))
                        .into_obj(),
                );
            }
        }
        Ok(LArray::from_vec(out).into_obj())
    });
    let not_found = const_request(Ok(LArray::<Obj>::new().into_obj()));
    requests::request_m_with_wait_find_snap(doc, end_pos_at_least(pos), not_found, x, rc)
}

/// `handleCodeActionResolve param`.
pub fn handle_code_action_resolve(
    param: CodeAction,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let Some(data) = param.data_q().get().cloned() else {
        return Err(requests::request_error_invalid_params(LString::new(
            "Expected a data field on CodeAction.",
        )));
    };
    let data = CodeActionResolveData::from_obj(requests::request_m_parse_request_params(
        Value::from_obj(
            crate::lean_globals::lean::server::code_actions::basic::INST_FROM_JSON_CODE_ACTION_RESOLVE_DATA
                .get()
                .clone()
                .into_obj(),
        ),
        data,
        rc,
    )?);
    let pos = utf8_pos(rc, data.params().range().end().clone());
    let doc = rc.doc().clone();
    let (d2, p2) = (Shared::new(data), Shared::new(param));
    let x = snap_cont(move |snap, rc| {
        let data = d2.get().clone();
        let cap = match builtin_providers()
            .get(slean_rt::containers::name::quick_cmp, data.provider_name())
            .cloned()
        {
            Some(cap) => cap,
            None => {
                use lean_types::monad::CoreFamily;
                // A `RequestT CoreM` action, as in `providers`; the provider's name is the
                // closure's capture (spec 003 FR13).
                let c = Closure::from_monadic_fn_with::<CoreFamily>(
                    vec![data.provider_name().clone().into_obj()],
                    1,
                    |m, caps, _| {
                        eval_code_action_provider(m, Name::cast_ref(&caps[0]))
                            .map(except_ok)
                            .map_err(Value::into_obj)
                    },
                );
                requests::request_m_run_core_m(snap.clone(), c.into_obj(), rc)?
            }
        };
        let cas = run_request(
            &cap,
            vec![data.params().clone().into_obj(), snap.into_obj()],
            rc,
        )?;
        let cas = LArray::<LazyCodeAction>::from_obj(cas);
        let idx = data.provider_result_index().to_u64().unwrap_or(u64::MAX) as usize;
        let Some(ca) = cas.get(idx).cloned() else {
            let msg = format!(
                "Failed to resolve code action index {}.",
                data.provider_result_index()
            );
            return Err(requests::request_error_internal_error(LString::new(&msg)));
        };
        let Some(lazy) = ca.lazy_q().get().cloned() else {
            return Ok(p2.get().clone().into_obj());
        };
        // `liftM lazy`: an IO error becomes a request error.
        match crate::server::support::run_io(&lazy, vec![]) {
            Ok(v) => Ok(v),
            Err(e) => Err(requests::request_error_of_io_error(
                lean_types::init::system::io_error::Error::from_obj(e),
            )),
        }
    });
    let not_found = const_request(Err(requests::request_error_internal_error(LString::new(
        "snapshot not found",
    ))));
    requests::request_m_with_wait_find_snap(doc, end_pos_at_least(pos), not_found, x, rc)
}

// ---------------------------------------------------------------------------------------------
// `CodeActionResolveData`'s JSON

use lean_types::lean::data::json::basic::Json;

/// `instToJsonCodeActionResolveData.toJson x`: the derived instance, which stays compiled
/// (derived instances come from lean-derive, never hand ports).
pub fn code_action_resolve_data_to_json(x: &CodeActionResolveData) -> Json {
    ::lean_types::lean::server::code_actions::basic::lean_server_inst_to_json_code_action_resolve_data_to_json::<crate::data::derive_rt::Rt>(x.clone())
}

/// The compiled entries.
pub mod exports {

    use super::*;

    #[lean_obj::lean_export("Lean.Server.handleCodeAction", io, boxed)]
    pub fn handle_code_action(
        params: CodeActionParams,
        rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        super::handle_code_action(params, rc)
    }
    #[lean_obj::lean_export("Lean.Server.handleCodeActionResolve", io, boxed)]
    pub fn handle_code_action_resolve(
        param: CodeAction,
        rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        super::handle_code_action_resolve(param, rc)
    }
}
