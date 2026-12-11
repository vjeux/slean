//! Port of Lean v4.36.0's `logAt` (`src/Lean/Log.lean`) and `CoreM`'s `MonadLog` instance
//! (`src/Lean/CoreM.lean`, Copyright Microsoft Corporation, Apache 2.0), written at the monads
//! the elaborator logs from (`CoreM` and every monad over `MetaM`, through `TraceM`), so the ports
//! that log reach no compiled specialization of these monad-generic helpers, plus `CommandElabM`'s
//! `MonadLog` (`src/Lean/Elab/Command.lean`) with its `logAt` and `logException`.
//!
//! Every monad here lifts `MonadLog` from `CoreM` (the reference, file map and name, and
//! `logMessage` are `CoreM`'s) and `addMessageContext` from its `MetaM` layer, or `CoreM`'s.
//!
//! The `CoreM`-stack half is the same port as slean-grind-elab's log.rs: both give way to the
//! runtime track's shared `Lean.Log` port when it lands (the coordinator's plan).

#![forbid(unsafe_code)]

type Res<T> = Result<T, lean_types::lean::exception::Exception>;
use lean_obj::{LString, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::{ColdApi, ContextApi, StateApi};
use lean_types::lean::message::{
    BaseMessage, BaseMessageApi, MessageData, MessageDataView, MessageSeverity, NamingContext,
    NamingContextApi,
};
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_core::rt::trace::TraceM;

fn tag(parts: &[&str]) -> Name {
    crate::quot::name(parts)
}

/// `MessageData.hasTag p msg`.
fn has_tag(p: &impl Fn(&Name) -> bool, msg: &MessageData) -> bool {
    match msg.view() {
        MessageDataView::WithContext { a1, .. }
        | MessageDataView::WithNamingContext { a1, .. }
        | MessageDataView::Nest { a1, .. }
        | MessageDataView::OfOriginatingSyntax { a1, .. } => has_tag(p, a1),
        MessageDataView::Group { a0 } => has_tag(p, a0),
        MessageDataView::Compose { a0, a1 } => has_tag(p, a0) || has_tag(p, a1),
        MessageDataView::Tagged { a0, a1 } => p(a0) || has_tag(p, a1),
        MessageDataView::Trace {
            data,
            msg,
            children,
        } => {
            use lean_types::lean::message::TraceDataApi;
            p(data.cls()) || has_tag(p, msg) || children.iter().any(|c| has_tag(p, c))
        }
        _ => false,
    }
}

/// `logMessage msg` of `CoreM`: dropped when elaboration errors are suppressed (after a parse
/// error) unless tagged as one of the few kept; otherwise added to the message log, under the
/// current naming context.
fn core_log_message(c: &mut CoreM<'_>, msg: BaseMessage<MessageData>) {
    let ctx = c.ctx().clone();
    if ctx.suppress_elab_errors() {
        let keep = |n: &Name| {
            n == &tag(&["Elab", "synthPlaceholder"])
                || n == &tag(&["Tactic", "unsolvedGoals"])
                || n == &tag(&["lean", "inductionWithNoAlts", "_namedError"])
                || n == &tag(&["trace"])
        };
        if !has_tag(&keep, msg.data()) {
            return;
        }
    }
    let cold = ctx.to_cold();
    let naming = NamingContext::mk(cold.curr_namespace().clone(), cold.open_decls().clone());
    let data = MessageData::with_naming_context(naming, msg.data().clone());
    let msg = msg.with_data(data);
    c.state().update(|s| {
        let log = s.messages().clone();
        s.with_messages(lean_calls::lean::message::add(msg, log))
    });
}

/// `logAt ref msg severity isSilent`: nothing for an error carrying a synthetic `sorry`;
/// otherwise the message at `ref` (or the current reference) in its message context, a warning
/// raised to an error under `warningAsError`.
pub fn log_at<'a, H: TraceM<'a>>(
    h: &mut H,
    r: &Syntax,
    msg: MessageData,
    severity: MessageSeverity,
    is_silent: bool,
) -> Res<()> {
    if severity == MessageSeverity::Error
        && lean_calls::lean::message::has_synthetic_sorry(msg.clone())
    {
        return Ok(());
    }
    let opts = h.trace_core().ctx().to_cold().options().clone();
    let severity = if severity == MessageSeverity::Warning && {
        use lean_types::lean::data::options::OptionApi;
        let o = lean_calls::lean::log::WARNING_AS_ERROR.get();
        lean_calls::lean::data::options::option_get_bool(
            opts,
            o.name().clone(),
            o.def_value().get(),
        )
    } {
        MessageSeverity::Error
    } else {
        severity
    };
    let current = h.trace_core().ctx().r#ref().clone();
    let r = lean_calls::init::prelude::replace_ref(r, &current);
    let pos = lean_calls::init::prelude::syntax_get_pos_q(&r, false)
        .get()
        .cloned()
        .unwrap_or_else(|| {
            lean_types::init::prelude::PosRaw::from_obj(lean_obj::Nat::small(0).into_obj())
        });
    let end_pos = lean_calls::init::prelude::syntax_get_tail_pos_q(&r, false)
        .get()
        .cloned()
        .unwrap_or_else(|| pos.clone());
    let cold = h.trace_core().ctx().to_cold().clone();
    let file_map = cold.file_map().clone();
    let msg = h.add_message_context(lean_calls::lean::log::append_description_widget_if_named(
        msg,
    ))?;
    let m = BaseMessage::mk(
        cold.file_name().clone(),
        lean_calls::lean::data::position::to_position(file_map.clone(), &pos),
        lean_types::Option::some(lean_calls::lean::data::position::to_position(
            file_map, &end_pos,
        )),
        false,
        severity,
        is_silent,
        LString::new(""),
        msg,
    );
    core_log_message(h.trace_core_mut(), m);
    Ok(())
}

/// `logAt (← getRef) msg severity`.
pub fn log<'a, H: TraceM<'a>>(h: &mut H, msg: MessageData, severity: MessageSeverity) -> Res<()> {
    let r = h.trace_core().ctx().r#ref().clone();
    log_at(h, &r, msg, severity, false)
}

/// `logInfo msg`.
pub fn log_info<'a, H: TraceM<'a>>(h: &mut H, msg: MessageData) -> Res<()> {
    log(h, msg, MessageSeverity::Information)
}

/// `logWarning msg`.
pub fn log_warning<'a, H: TraceM<'a>>(h: &mut H, msg: MessageData) -> Res<()> {
    log(h, msg, MessageSeverity::Warning)
}

/// `logError msg`.
pub fn log_error<'a, H: TraceM<'a>>(h: &mut H, msg: MessageData) -> Res<()> {
    log(h, msg, MessageSeverity::Error)
}

/// `logWarningAt ref msg`.
pub fn log_warning_at<'a, H: TraceM<'a>>(h: &mut H, r: &Syntax, msg: MessageData) -> Res<()> {
    log_at(h, r, msg, MessageSeverity::Warning, false)
}

/// `logErrorAt ref msg`.
pub fn log_error_at<'a, H: TraceM<'a>>(h: &mut H, r: &Syntax, msg: MessageData) -> Res<()> {
    log_at(h, r, msg, MessageSeverity::Error, false)
}

// ----- `CommandElabM`: its `MonadLog` (`src/Lean/Elab/Command.lean`)

/// `logMessage msg` of `CommandElabM`: dropped when elaboration errors are suppressed unless
/// tagged `trace`; otherwise added under the current scope's naming context.
fn command_log_message(
    m: &mut lean_types::monad::CommandM<'_>,
    msg: BaseMessage<MessageData>,
) -> Res<()> {
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    if m.ctx().suppress_elab_errors() && !has_tag(&|n: &Name| n == &tag(&["trace"]), msg.data()) {
        return Ok(());
    }
    let scope = crate::command::get_scope(m)?;
    let naming = NamingContext::mk(scope.curr_namespace().clone(), scope.open_decls().clone());
    let data = MessageData::with_naming_context(naming, msg.data().clone());
    let msg = msg.with_data(data);
    m.state().update(|s| {
        let log = s.messages().clone();
        s.with_messages(lean_calls::lean::message::add(msg, log))
    });
    Ok(())
}

/// `logAt ref msg severity isSilent` in `CommandElabM`.
pub fn log_at_cmd(
    m: &mut lean_types::monad::CommandM<'_>,
    r: &Syntax,
    msg: MessageData,
    severity: MessageSeverity,
    is_silent: bool,
) -> Res<()> {
    use lean_types::lean::elab::command::ContextApi as _;
    if severity == MessageSeverity::Error
        && lean_calls::lean::message::has_synthetic_sorry(msg.clone())
    {
        return Ok(());
    }
    let opts = {
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        crate::command::get_scope(m)?.opts().clone()
    };
    let severity = if severity == MessageSeverity::Warning && {
        use lean_types::lean::data::options::OptionApi;
        let o = lean_calls::lean::log::WARNING_AS_ERROR.get();
        lean_calls::lean::data::options::option_get_bool(
            opts,
            o.name().clone(),
            o.def_value().get(),
        )
    } {
        MessageSeverity::Error
    } else {
        severity
    };
    let current = crate::command::get_ref(m)?;
    let r = lean_calls::init::prelude::replace_ref(r, &current);
    let pos = lean_calls::init::prelude::syntax_get_pos_q(&r, false)
        .get()
        .cloned()
        .unwrap_or_else(|| {
            lean_types::init::prelude::PosRaw::from_obj(lean_obj::Nat::small(0).into_obj())
        });
    let end_pos = lean_calls::init::prelude::syntax_get_tail_pos_q(&r, false)
        .get()
        .cloned()
        .unwrap_or_else(|| pos.clone());
    let (file_map, file_name) = (m.ctx().file_map().clone(), m.ctx().file_name().clone());
    let msg = crate::syntax::command_add_message_context(
        m,
        lean_calls::lean::log::append_description_widget_if_named(msg),
    )?;
    let bm = BaseMessage::mk(
        file_name,
        lean_calls::lean::data::position::to_position(file_map.clone(), &pos),
        lean_types::Option::some(lean_calls::lean::data::position::to_position(
            file_map, &end_pos,
        )),
        false,
        severity,
        is_silent,
        LString::new(""),
        msg,
    );
    command_log_message(m, bm)
}

/// `logInfo msg` in `CommandElabM`.
pub fn log_info_cmd(m: &mut lean_types::monad::CommandM<'_>, msg: MessageData) -> Res<()> {
    let r = crate::command::get_ref(m)?;
    log_at_cmd(m, &r, msg, MessageSeverity::Information, false)
}

/// `logInfoAt ref msg` in `CommandElabM`.
pub fn log_info_at_cmd(
    m: &mut lean_types::monad::CommandM<'_>,
    r: &Syntax,
    msg: MessageData,
) -> Res<()> {
    log_at_cmd(m, r, msg, MessageSeverity::Information, false)
}

/// `logException ex` in `CommandElabM`: an error at its reference; an internal exception other
/// than an abort or an interrupt as "internal exception: <name>".
pub fn log_exception_cmd(
    m: &mut lean_types::monad::CommandM<'_>,
    ex: lean_types::lean::exception::Exception,
) -> Res<()> {
    use lean_types::lean::exception::ExceptionView;
    match ex.view() {
        ExceptionView::Error { r#ref, msg } => {
            let (r, msg) = (r#ref.clone(), msg.clone());
            log_at_cmd(m, &r, msg, MessageSeverity::Error, false)
        }
        ExceptionView::Internal { id, .. } => {
            let id = id.clone();
            if lean_calls::lean::elab::exception::is_abort_exception_id(&id)
                || lean_obj::Nat::cast_ref(id.as_obj())
                    == lean_obj::Nat::cast_ref(
                        lean_calls::lean::exception::INTERRUPT_EXCEPTION_ID
                            .get()
                            .as_obj(),
                    )
            {
                return Ok(());
            }
            let n = lean_calls::lean::internal_exception_id::get_name(&id).map_err(|e| {
                lean_types::lean::exception::Exception::error(
                    crate::command::get_ref(m)
                        .unwrap_or_else(|_| lean_types::init::prelude::Syntax::missing()),
                    lean_calls::lean::message::string_to_message_data(
                        lean_calls::init::system::io_error::to_string(e),
                    ),
                )
            })?;
            let msg = MessageData::compose(
                MessageData::compose(
                    lean_calls::lean::message::string_to_message_data(LString::new(
                        "internal exception: ",
                    )),
                    lean_calls::lean::message::of_name(n),
                ),
                lean_calls::lean::message::string_to_message_data(LString::new("")),
            );
            log_info_or_error(m, msg)
        }
    }
}

fn log_info_or_error(m: &mut lean_types::monad::CommandM<'_>, msg: MessageData) -> Res<()> {
    let r = crate::command::get_ref(m)?;
    log_at_cmd(m, &r, msg, MessageSeverity::Error, false)
}

/// `logException ex` in a monad at or above `CoreM` (Lean source: src/Lean/Exception.lean): an
/// error at its reference; an internal exception other than an abort or an interrupt as
/// "internal exception: <name>" at the current reference. Added by elab-decl (for `withLogging`
/// at `TermElabM` in MutualDef's port).
pub fn log_exception<'a, H: TraceM<'a>>(
    h: &mut H,
    ex: lean_types::lean::exception::Exception,
) -> Res<()> {
    use lean_types::lean::exception::ExceptionView;
    use slean_core::rt::CoreOps as _;
    match ex.view() {
        ExceptionView::Error { r#ref, msg } => {
            let (r, msg) = (r#ref.clone(), msg.clone());
            log_at(h, &r, msg, MessageSeverity::Error, false)
        }
        ExceptionView::Internal { id, .. } => {
            let id = id.clone();
            if lean_calls::lean::elab::exception::is_abort_exception_id(&id)
                || lean_obj::Nat::cast_ref(id.as_obj())
                    == lean_obj::Nat::cast_ref(
                        lean_calls::lean::exception::INTERRUPT_EXCEPTION_ID
                            .get()
                            .as_obj(),
                    )
            {
                return Ok(());
            }
            let r = h.trace_core().ref_();
            let n = lean_calls::lean::internal_exception_id::get_name(&id).map_err(|e| {
                lean_types::lean::exception::Exception::error(
                    r.clone(),
                    lean_calls::lean::message::string_to_message_data(
                        lean_calls::init::system::io_error::to_string(e),
                    ),
                )
            })?;
            let msg = MessageData::compose(
                MessageData::compose(
                    lean_calls::lean::message::string_to_message_data(LString::new(
                        "internal exception: ",
                    )),
                    lean_calls::lean::message::of_name(n),
                ),
                lean_calls::lean::message::string_to_message_data(LString::new("")),
            );
            log_at(h, &r, msg, MessageSeverity::Error, false)
        }
    }
}
