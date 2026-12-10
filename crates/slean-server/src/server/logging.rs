//! Port of `Lean/Server/Logging.lean` (which messages the LSP log records).

use lean_containers::hash_map::raw::find_entry;
use lean_containers::key::Instances;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Except, ExceptView};
use lean_types::lean::data::json_rpc::{Message, MessageView, RequestID};
use lean_types::lean::server::logging::{LogConfig, MessageMethod, MessageMethodView};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;

/// `Lean.Server.Logging.MessageMethod.all m`: the methods a message counts as.
pub fn message_method_all(m: MessageMethod) -> LArray<LString> {
    match m.view() {
        MessageMethodView::Request { method } | MessageMethodView::Notification { method } => {
            LArray::from_vec(vec![method.clone()])
        }
        MessageMethodView::RpcRequest { method } => {
            LArray::from_vec(vec![LString::new("$/lean/rpc/call"), method.clone()])
        }
        _ => unreachable!(),
    }
}

/// `Lean.Server.Logging.messageMethod? msg`: an RPC call's procedure, or the request's or
/// notification's method.
pub fn message_method_q(msg: Message) -> LOption<MessageMethod> {
    match msg.view() {
        MessageView::Request {
            method, params_q, ..
        } => {
            if method.as_str() == "$/lean/rpc/call" {
                let params = lean_calls::lean::data::json::from_to_json::basic::option_to_json(
                    lean_calls::lean::data::json::from_to_json::basic::INST_TO_JSON_STRUCTURED
                        .get()
                        .clone(),
                    params_q.clone(),
                );
                let inst = lean_calls::lean::data::lsp::extra::INST_FROM_JSON_RPC_CALL_PARAMS
                    .get()
                    .clone();
                if let ExceptView::Ok { a0 } = Except::<LString, Obj>::from_obj(
                    Closure::from_obj(inst.into_obj()).apply1(params.into_obj()),
                )
                .view()
                {
                    let call = lean_types::lean::data::lsp::extra::RpcCallParams::cast_ref(a0);
                    return LOption::some(MessageMethod::rpc_request(
                        crate::support::name_to_string(call.method()),
                    ));
                }
            }
            LOption::some(MessageMethod::request(method.clone()))
        }
        MessageView::Notification { method, .. } => {
            LOption::some(MessageMethod::notification(method.clone()))
        }
        _ => LOption::none(),
    }
}

/// `Lean.Server.Logging.messageId? msg`.
pub fn message_id_q(msg: &Message) -> LOption<RequestID> {
    match msg.view() {
        MessageView::Request { id, .. }
        | MessageView::Response { id, .. }
        | MessageView::ResponseError { id, .. } => LOption::some(id.clone()),
        _ => LOption::none(),
    }
}

fn string_set_contains(set: &Obj, s: &LString) -> bool {
    static BEQ: LeanLazy<Obj> = LeanLazy::new(|| {
        crate::support::closure_fn(2, |a| {
            crate::support::of_bool(
                LString::cast_ref(&a[0]).as_bytes() == LString::cast_ref(&a[1]).as_bytes(),
            )
        })
        .into_obj()
    });
    let hash = lean_calls::init::prelude::INST_HASHABLE_STRING
        .get()
        .clone()
        .into_obj();
    find_entry(
        &Instances {
            beq: BEQ.get(),
            hash: &hash,
        },
        set,
        &s.clone().into_obj(),
    )
    .is_some()
}

/// `Lean.Server.Logging.isMsgAllowed cfg pending msg`: whether the log records the message.
pub fn is_msg_allowed(
    cfg: &LogConfig,
    pending: &HashMap<RequestID, MessageMethod>,
    msg: Message,
) -> bool {
    if !cfg.is_enabled() {
        return false;
    }
    let Some(method) = is_msg_allowed_method_q(pending, msg).get().cloned() else {
        return false;
    };
    let all = message_method_all(method);
    if let Some(allowed) = cfg.allowed_methods_q().get()
        && all
            .iter()
            .any(|m| !string_set_contains(allowed.as_obj(), m))
    {
        return false;
    }
    if let Some(disallowed) = cfg.disallowed_methods_q().get()
        && all
            .iter()
            .any(|m| string_set_contains(disallowed.as_obj(), m))
    {
        return false;
    }
    true
}

/// `isMsgAllowed.method?`: the message's method, or the pending request's it answers.
pub fn is_msg_allowed_method_q(
    pending: &HashMap<RequestID, MessageMethod>,
    msg: Message,
) -> LOption<MessageMethod> {
    if let Some(m) = message_method_q(msg.clone()).get() {
        return LOption::some(m.clone());
    }
    let Some(id) = message_id_q(&msg).get().cloned() else {
        return LOption::none();
    };
    let beq = lean_calls::lean::data::json_rpc::INST_B_EQ_REQUEST_ID
        .get()
        .clone()
        .into_obj();
    let hash = lean_calls::lean::data::json_rpc::INST_HASHABLE_REQUEST_ID
        .get()
        .clone()
        .into_obj();
    match find_entry(
        &Instances {
            beq: &beq,
            hash: &hash,
        },
        pending.as_obj(),
        &id.into_obj(),
    ) {
        Some((_, v)) => LOption::some(MessageMethod::from_obj(v.clone())),
        None => LOption::none(),
    }
}
