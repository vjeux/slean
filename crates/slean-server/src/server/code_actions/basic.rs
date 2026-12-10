//! Port of `Lean.Server.CodeActions.Basic` (`src/Lean/Server/CodeActions/Basic.lean`): code
//! action providers and the `textDocument/codeAction` and `codeAction/resolve` handlers. The
//! attribute registration and the providers' extension and reference are startup code
//! (compiler-ir's); its `Coe` and `FileSource` instances are built here, the derived ones are
//! lean-derive's.

use lean_calls::lean::server::code_actions::basic as ca_calls;
use lean_obj::monad::LeanRef;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{ExceptView, Name};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::lsp::code_actions::CodeAction;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;

/// `Lean.Server.CodeAction.getFileSource! ca`: the document of the code action's resolve data;
/// panics without one.
pub fn code_action_get_file_source_bang(ca: CodeAction) -> LString {
    let r: Result<LString, LString> = match ca.data_q().get() {
        None => Err(LString::new(&format!(
            "no data param on code action {}",
            ca.title().as_str()
        ))),
        Some(data) => match ca_calls::from_json(data.clone()).view() {
            ExceptView::Ok { a0 } => Ok(a0.params().text_document().uri().clone()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!(),
        },
    };
    match r {
        Ok(uri) => uri,
        Err(e) => {
            let msg = lean_calls::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Server.CodeActions.Basic"),
                &LString::new("Lean.Server.CodeAction.getFileSource!"),
                Nat::small(47),
                Nat::small(22),
                &e,
            );
            lean_calls::init::prelude::panic_core::<LString>(
                &lean_types::init::prelude::Inhabited::from_obj(LString::new("").into_obj()),
                msg,
            )
        }
    }
}

/// `Lean.Server.addBuiltinCodeActionProvider decl provider` (IO).
pub fn add_builtin_code_action_provider(decl: Name, provider: Obj) -> Result<Obj, IoError> {
    let r =
        LeanRef::<TreeMap<Name, Obj>>::new(ca_calls::BUILTIN_CODE_ACTION_PROVIDERS.get().clone())
            .expect("builtinCodeActionProviders is an IO.Ref");
    r.modify(|m| {
        use lean_containers::tree_map::TreeMapExt;
        m.insert(lean_containers::name::quick_cmp, decl, provider)
    });
    Ok(Obj::boxed(0))
}

// The module's constants and instances, built here (spec 002 FR16).

lean_obj::import! {
    pap fn inst_coe_code_action_lazy_code_action_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Server_instCoeCodeActionLazyCodeAction___lam__0" / 1;
    pap fn code_action_get_file_source_bang_pap() -> lean_obj::closure::Closure = "l_Lean_Server_CodeAction_getFileSource_x21" / 1;
}

/// `Lean.Server.instCoeCodeActionLazyCodeAction`: `⟨fun c => { eager := c }⟩`.
pub fn inst_coe_code_action_lazy_code_action()
-> lean_types::init::coe::Coe<lean_types::lean::server::code_actions::basic::LazyCodeAction> {
    lean_types::init::coe::Coe::from_obj(
        inst_coe_code_action_lazy_code_action_lam_0_pap().into_obj(),
    )
}

/// `Lean.Server.instFileSourceCodeAction`: `CodeAction.getFileSource!`.
pub fn inst_file_source_code_action() -> lean_types::lean::server::file_source::FileSource<
    lean_types::lean::data::lsp::code_actions::CodeAction,
> {
    lean_types::lean::server::file_source::FileSource::from_obj(
        code_action_get_file_source_bang_pap().into_obj(),
    )
}

// ## Evaluating providers and the request handlers

use crate::server::requests::{
    request_error_internal_error, request_error_invalid_params, request_error_of_io_error,
    request_m_check_cancelled, request_m_parse_request_params, request_m_run_core_m,
    request_m_with_wait_find_snap, run_request,
};
use crate::server::snapshots::snapshot_end_pos;
use lean_obj::closure::{Closure, est_out};
use lean_obj::{LArray, Shared};
use lean_types::lean::data::lsp::code_actions::CodeActionParams;
use lean_types::lean::server::code_actions::basic::{CodeActionResolveData, LazyCodeAction};
use lean_types::lean::server::requests::{RequestContext, RequestError};
use lean_types::lean::server::snapshots::Snapshot;

fn code_action_provider_name() -> Name {
    crate::support::name(&["Lean", "Server", "CodeActionProvider"])
}

/// `Lean.Server.evalCodeActionProviderUnsafe declName` (monad-generic, over the caller's
/// dictionaries): `evalConstCheck CodeActionProvider ``CodeActionProvider declName`.
pub fn eval_code_action_provider_unsafe(
    inst_env: lean_types::lean::environment::MonadEnv<Obj>,
    inst_opts: lean_types::lean::data::options::MonadOptions<Obj>,
    inst_err: lean_types::lean::exception::MonadError<Obj>,
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    decl_name: Name,
) -> Obj {
    lean_calls::lean::monad_env::eval_const_check::<Obj>(
        inst_monad,
        inst_env,
        inst_err,
        inst_opts,
        code_action_provider_name(),
        decl_name,
    )
}

/// `evalCodeActionProvider declName` at `CoreM` (what `RequestM.runCoreM` runs).
fn eval_code_action_provider_core(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use slean_core::rt::core_m::CoreOps as _;
    use slean_core::rt::trace::TraceM as _;
    let env = m.env();
    if lean_calls::lean::monad_env::has_compile_error(env.clone(), decl_name.clone()) {
        return Err(slean_elab::exception::abort_command_exception());
    }
    let r = lean_calls::lean::environment::eval_const_check(
        env,
        m.options(),
        code_action_provider_name(),
        decl_name,
    );
    match lean_types::init::prelude::Except::<LString, Obj>::from_obj(r).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => {
            // `ofExcept`: `throwError (toString e)`.
            let msg = lean_calls::lean::message::string_to_message_data(a0.clone());
            let msg = m.add_message_context(msg)?;
            Err(lean_types::lean::exception::Exception::error(m.ref_(), msg))
        }
        _ => unreachable!(),
    }
}

/// `(← builtinCodeActionProviders.get)`, in name order.
fn builtin_code_action_providers() -> Vec<(Name, Obj)> {
    let r =
        LeanRef::<TreeMap<Name, Obj>>::new(ca_calls::BUILTIN_CODE_ACTION_PROVIDERS.get().clone())
            .expect("an IO.Ref");
    lean_containers::tree_map::raw::foldl(r.get().as_obj(), Vec::new(), |mut acc, k, v| {
        acc.push((Name::from_obj(k.clone()), v.clone()));
        acc
    })
}

/// `p := fun s => s.endPos ≥ pos`.
fn snap_ends_after(pos: lean_types::init::prelude::PosRaw) -> Obj {
    let pos = Shared::new(pos);
    Closure::from_fn(1, move |a| {
        let s = Snapshot::from_obj(crate::support::arg1(a));
        crate::support::of_bool(snapshot_end_pos(&s).byte_idx() >= pos.get().byte_idx())
    })
    .into_obj()
}

/// `Lean.Server.handleCodeAction params` (RequestM): every provider's code actions at the
/// snapshot containing the range's end, each with the resolve data of its provider and index.
pub fn handle_code_action(
    params: CodeActionParams,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let doc = rc.doc().clone();
    let text = doc.to_editable_document_core().meta().text().clone();
    let pos = lean_calls::lean::data::lsp::utf16::lsp_pos_to_utf8_pos(
        &text,
        params.range().end().clone(),
    );
    // `notFoundX := return #[]`.
    let not_found = Closure::from_fn(2, |_| est_out(Ok(LArray::<CodeAction>::new().into_obj())));
    let params = Shared::new(params);
    let x = Closure::from_fn(3, move |a| {
        let mut a = a.into_iter();
        let (snap, rc) = (
            Snapshot::from_obj(a.next().unwrap()),
            RequestContext::from_obj(a.next().unwrap()),
        );
        est_out(handle_code_action_at(params.get().clone(), snap, &rc).map_err(Value::into_obj))
    });
    request_m_with_wait_find_snap(
        doc,
        snap_ends_after(pos),
        not_found.into_obj(),
        x.into_obj(),
        rc,
    )
}

fn handle_code_action_at(
    params: CodeActionParams,
    snap: Snapshot,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    // `RequestM.runCoreM snap do ...`: the extension's providers evaluated, after the builtin ones.
    let c = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(1, |m, _rc| {
        use slean_core::rt::core_m::CoreOps as _;
        let ext = ca_calls::CODE_ACTION_PROVIDER_EXT.get().clone();
        let async_mode = {
            use lean_types::lean::environment::{
                EnvExtensionApi as _, PersistentEnvExtensionApi as _,
            };
            lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(&ext)
                .to_env_extension()
                .async_mode()
                .clone()
        };
        let state: Obj = lean_calls::lean::env_extension::get_state::<Obj>(
            Value::from_obj(lean_containers::tree_map::raw::empty()),
            &ext,
            m.env(),
            &async_mode,
            Name::anonymous(),
        );
        let names: Vec<Name> =
            lean_containers::tree_map::raw::foldl(&state, Vec::new(), |mut acc, k, _| {
                acc.push(Name::from_obj(k.clone()));
                acc
            });
        let mut caps = Vec::with_capacity(names.len());
        for n in &names {
            caps.push(eval_code_action_provider_core(m, n.clone()).map_err(Value::into_obj)?);
        }
        let mut all: Vec<lean_types::Prod<Name, Obj>> = builtin_code_action_providers()
            .into_iter()
            .map(|(n, p)| lean_types::Prod::new(n, p))
            .collect();
        all.extend(
            names
                .into_iter()
                .zip(caps)
                .map(|(n, p)| lean_types::Prod::new(n, p)),
        );
        Ok(lean_types::init::prelude::Except::<RequestError, Obj>::ok(
            LArray::from_vec(all).into_obj(),
        )
        .into_obj())
    });
    let caps = LArray::<lean_types::Prod<Name, Obj>>::from_obj(request_m_run_core_m(
        snap.clone(),
        c.into_obj(),
        rc,
    )?);
    let to_json = ca_calls::INST_TO_JSON_CODE_ACTION_RESOLVE_DATA
        .get()
        .clone();
    let mut out = Vec::new();
    for pc in caps.iter() {
        let (provider_name, cap) = (pc.fst().clone(), pc.snd().clone());
        request_m_check_cancelled(rc)?;
        let cas = LArray::<LazyCodeAction>::from_obj(run_request(
            &cap,
            vec![params.clone().into_obj(), snap.clone().into_obj()],
            rc,
        )?);
        for (i, lca) in cas.iter().enumerate() {
            use lean_types::lean::server::code_actions::basic::{
                CodeActionResolveDataApi as _, LazyCodeActionApi as _,
            };
            let data =
                CodeActionResolveData::mk(params.clone(), provider_name.clone(), Nat::small(i));
            let j = Closure::from_obj(to_json.clone().into_obj()).apply1(data.into_obj());
            out.push(
                lca.eager()
                    .clone()
                    .with_data_q(lean_types::Option::some(Value::from_obj(j))),
            );
        }
    }
    Ok(LArray::from_vec(out).into_obj())
}

/// `Lean.Server.handleCodeActionResolve param` (RequestM): the lazy part of the code action its
/// data names (an eager one unchanged).
pub fn handle_code_action_resolve(
    param: CodeAction,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let doc = rc.doc().clone();
    let Some(data) = param.data_q().get().cloned() else {
        return Err(request_error_invalid_params(LString::new(
            "Expected a data field on CodeAction.",
        )));
    };
    let data = CodeActionResolveData::from_obj(request_m_parse_request_params(
        Value::from_obj(
            ca_calls::INST_FROM_JSON_CODE_ACTION_RESOLVE_DATA
                .get()
                .clone()
                .into_obj(),
        ),
        data,
        rc,
    )?);
    use lean_types::lean::server::code_actions::basic::CodeActionResolveDataApi as _;
    let text = doc.to_editable_document_core().meta().text().clone();
    let pos = lean_calls::lean::data::lsp::utf16::lsp_pos_to_utf8_pos(
        &text,
        data.params().range().end().clone(),
    );
    let not_found = Closure::from_fn(2, |_| {
        est_out(Err(request_error_internal_error(LString::new(
            "snapshot not found",
        ))
        .into_obj()))
    });
    let (param, data) = (Shared::new(param), Shared::new(data));
    let x = Closure::from_fn(3, move |a| {
        let mut a = a.into_iter();
        let (snap, rc) = (
            Snapshot::from_obj(a.next().unwrap()),
            RequestContext::from_obj(a.next().unwrap()),
        );
        est_out(
            handle_code_action_resolve_at(param.get().clone(), data.get().clone(), snap, &rc)
                .map_err(Value::into_obj),
        )
    });
    request_m_with_wait_find_snap(
        doc,
        snap_ends_after(pos),
        not_found.into_obj(),
        x.into_obj(),
        rc,
    )
}

fn handle_code_action_resolve_at(
    param: CodeAction,
    data: CodeActionResolveData,
    snap: Snapshot,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    use lean_types::lean::server::code_actions::basic::{
        CodeActionResolveDataApi as _, LazyCodeActionApi as _,
    };
    let provider_name = data.provider_name().clone();
    let cap = match builtin_code_action_providers()
        .into_iter()
        .find(|(n, _)| *n == provider_name)
    {
        Some((_, cap)) => cap,
        None => {
            let n = provider_name.clone();
            let c = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(1, move |m, _rc| {
                let p = eval_code_action_provider_core(m, n.clone()).map_err(Value::into_obj)?;
                Ok(lean_types::init::prelude::Except::<RequestError, Obj>::ok(p).into_obj())
            });
            request_m_run_core_m(snap.clone(), c.into_obj(), rc)?
        }
    };
    let cas = LArray::<LazyCodeAction>::from_obj(run_request(
        &cap,
        vec![data.params().clone().into_obj(), snap.into_obj()],
        rc,
    )?);
    let idx = data.provider_result_index();
    let Some(ca) = idx.to_u64().and_then(|i| cas.get(i as usize)).cloned() else {
        return Err(request_error_internal_error(LString::new(&format!(
            "Failed to resolve code action index {}.",
            idx
        ))));
    };
    let Some(lazy) = ca.lazy_q().get().cloned() else {
        // An eager code action: unchanged.
        return Ok(param.into_obj());
    };
    // `liftM lazy`: an `IO` action, its error as `RequestError.ofIoError`.
    crate::support::run_io(&lazy, vec![])
        .map_err(|e| request_error_of_io_error(IoError::from_obj(e)))
}
