//! Port of `Lean/Server/Logging.lean` (which messages the LSP log records).

use lean_containers::hash_map::raw::find_entry;
use lean_containers::key::Instances;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Except, ExceptView};
use lean_types::lean::data::json::basic::Json;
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

// `LogConfig.ofLspLogConfig` and `writeLogEntry`: the time stamps come from Std.Time's
// `DateTime.now` (which compiled code inlines) and `DateTime.format`.

lean_obj::import! {
    /// `Std.Time.DateTime.now`: the current time in the local time zone.
    fn date_time_now() -> Result<lean_types::lean_std::time::date_time::DateTime, lean_types::init::system::io_error::Error> =
        "l_Std_Time_DateTime_now"();
}

/// `Lean.Server.Logging.LogConfig.ofLspLogConfig lspCfg?`: logging on (to `LSP_<time>.log` in the
/// configured directory, else in `.`) exactly when the client sent a configuration.
pub fn of_lsp_log_config(
    lsp_cfg_q: LOption<lean_types::lean::data::lsp::init_shutdown::LogConfig>,
) -> Result<LogConfig, lean_types::init::system::io_error::Error> {
    use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
    use lean_types::lean::data::lsp::init_shutdown::LogConfigApi as _;
    use lean_types::lean::server::logging::LogConfigApi as _;
    let time = date_time_now()?;
    let time = lean_calls::lean_std::time::format::date_time_format(
        time,
        LString::new("yyyy-MM-dd-HH-mm-ss-SSSSXX"),
    );
    let log_file_name = LString::new(&format!("LSP_{}.log", time.as_str()));
    let join = |dir: FilePath| {
        lean_calls::init::system::file_path::join(dir, FilePath::mk(log_file_name.clone()))
    };
    let default_log_file = join(FilePath::mk(LString::new(".")));
    Ok(match lsp_cfg_q.get() {
        None => LogConfig::mk(false, default_log_file, LOption::none(), LOption::none()),
        Some(lsp_cfg) => {
            let log_file = match lsp_cfg.log_dir_q().get() {
                Some(dir) => join(dir.clone()),
                None => default_log_file,
            };
            LogConfig::mk(
                true,
                log_file,
                lsp_cfg.allowed_methods_q().clone(),
                lsp_cfg.disallowed_methods_q().clone(),
            )
        }
    })
}

/// `Lean.Server.Logging.writeLogEntry cfg pending log direction msg`: an allowed message as one
/// line of JSON (its time, direction, kind and itself), flushed.
pub fn write_log_entry(
    cfg: &LogConfig,
    pending: &HashMap<RequestID, MessageMethod>,
    log: &Obj,
    direction: lean_types::lean::data::json_rpc::MessageDirection,
    msg: Message,
) -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::lean::server::logging::{LogEntry, LogEntryApi as _};
    if !is_msg_allowed(cfg, pending, msg.clone()) {
        return Ok(());
    }
    let time = date_time_now()?;
    let kind = lean_calls::lean::data::json_rpc::of_message(&msg);
    let kind = lean_types::lean::data::json_rpc::MessageKind::from_repr(kind);
    let entry = LogEntry::mk(time, direction, kind, msg);
    let entry = log_entry_to_json(entry);
    let entry = lean_calls::lean::data::json::printer::compress(entry);
    lean_calls::init::system::io::handle_put_str_ln(log, entry)?;
    lean_calls::init::system::io::flush(log)?;
    Ok(())
}

/// `instToJsonLogEntry.toJson e` (derived, private): the object of the entry's time (its ISO 8601
/// string), direction, kind and message, in that order.
pub fn log_entry_to_json(e: lean_types::lean::server::logging::LogEntry) -> Json {
    use lean_types::lean::data::json::basic::JsonApi as _;
    use lean_types::lean::server::logging::LogEntryApi as _;
    let pair = |k: &str, v: Json| vec![lean_types::Prod::new(lean_obj::LString::new(k), v)];
    let time = Json::str(lean_calls::lean_std::time::format::to_iso8601_string(
        e.time().clone(),
    ));
    let direction = lean_calls::lean::data::json_rpc::inst_to_json_message_direction_to_json(
        e.direction() as u8,
    );
    let kind = lean_calls::lean::data::json_rpc::inst_to_json_message_kind_to_json(e.kind() as u8);
    let msg = Json::from_obj(
        lean_obj::closure::Closure::cast_ref(
            lean_calls::lean::data::json_rpc::INST_TO_JSON_MESSAGE
                .get()
                .as_obj(),
        )
        .apply1(e.msg().clone().into_obj()),
    );
    // `mkObj (List.flatten [[time], [direction], [kind], [msg]])`, as the derived instance builds it.
    let fields: Vec<_> = [
        pair("time", time),
        pair("direction", direction),
        pair("kind", kind),
        pair("msg", msg),
    ]
    .into_iter()
    .flatten()
    .collect();
    lean_calls::lean::data::json::basic::mk_obj(&lean_types::List::from_vec(fields))
}
