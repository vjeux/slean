//! Port of Lean v4.36.0's `logAt` and its shorthands (`src/Lean/Log.lean`) and `CoreM`'s
//! `MonadLog` instance (`src/Lean/CoreM.lean`, Copyright Microsoft Corporation, Apache 2.0),
//! generic over [`LogM`]: every monad that lifts `MonadLog` from `CoreM` (its reference, file map and
//! name, and `logMessage`) and `addMessageContext` from its own layer ([`TraceM`]), and
//! `CommandElabM` with its own instances. The one Rust implementation, so no Rust port calls a
//! compiled specialization of these helpers.

use super::trace::TraceM;
use lean_obj::{LString, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::{ColdApi, ContextApi, StateApi};
use lean_types::lean::message::{
    BaseMessage, BaseMessageApi, MessageData, MessageDataView, MessageSeverity, NamingContext,
    NamingContextApi,
};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

use super::core_m::CoreResult;

crate::static_name! {
    TAG_SYNTH_PLACEHOLDER = "Elab.synthPlaceholder";
    TAG_UNSOLVED_GOALS = "Tactic.unsolvedGoals";
    TAG_INDUCTION_WITH_NO_ALTS = "lean.inductionWithNoAlts._namedError";
    TAG_TRACE = "trace";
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
pub fn core_log_message(c: &mut CoreM<'_>, msg: BaseMessage<MessageData>) {
    let ctx = c.ctx().clone();
    core_log_message_at(&ctx, &c.state_ref(), msg);
}

/// [`core_log_message`] on `CoreM`'s context and state reference, as the method of
/// `instMonadLogCoreM` (an exported lambda over them) runs it.
pub fn core_log_message_at(
    ctx: &lean_types::lean::core_m::Context,
    st: &lean_obj::monad::LeanRef<lean_types::lean::core_m::State>,
    msg: BaseMessage<MessageData>,
) {
    if ctx.suppress_elab_errors() {
        let keep = |n: &Name| {
            n == TAG_SYNTH_PLACEHOLDER.get()
                || n == TAG_UNSOLVED_GOALS.get()
                || n == TAG_INDUCTION_WITH_NO_ALTS.get()
                || n == TAG_TRACE.get()
        };
        if !has_tag(&keep, msg.data()) {
            return;
        }
    }
    let cold = ctx.to_cold();
    let naming = NamingContext::mk(cold.curr_namespace().clone(), cold.open_decls().clone());
    let data = MessageData::with_naming_context(naming, msg.data().clone());
    let msg = msg.with_data(data);
    st.modify(|s| {
        let log = s.messages().clone();
        s.with_messages(lean_calls::lean::message::add(msg, log))
    });
}

/// What `logAt` needs of a monad: its `MonadLog` (reference, file map and name, `logMessage`),
/// `AddMessageContext` and `MonadOptions`. Every layer over `CoreM` ([`TraceM`]) lifts them
/// from `CoreM` (and `addMessageContext` from its own layer); `CommandElabM` has its own.
pub trait LogM<'a> {
    /// `getOptions`.
    fn log_options(&self) -> lean_types::lean::data::options::Options;
    /// `MonadLog.getRef`.
    fn log_ref(&self) -> Syntax;
    /// `getFileMap`.
    fn log_file_map(&self) -> lean_types::lean::data::position::FileMap;
    /// `getFileName`.
    fn log_file_name(&self) -> LString;
    /// `addMessageContext msg`.
    fn log_add_message_context(&mut self, msg: MessageData) -> CoreResult<MessageData>;
    /// `logMessage msg`.
    fn log_message(&mut self, msg: BaseMessage<MessageData>);
}

impl<'a, T: TraceM<'a>> LogM<'a> for T {
    fn log_options(&self) -> lean_types::lean::data::options::Options {
        self.trace_core().ctx().to_cold().options().clone()
    }
    fn log_ref(&self) -> Syntax {
        self.trace_core().ctx().r#ref().clone()
    }
    fn log_file_map(&self) -> lean_types::lean::data::position::FileMap {
        self.trace_core().ctx().to_cold().file_map().clone()
    }
    fn log_file_name(&self) -> LString {
        self.trace_core().ctx().to_cold().file_name().clone()
    }
    fn log_add_message_context(&mut self, msg: MessageData) -> CoreResult<MessageData> {
        self.add_message_context(msg)
    }
    fn log_message(&mut self, msg: BaseMessage<MessageData>) {
        core_log_message(self.trace_core_mut(), msg)
    }
}

/// `CommandElabM`'s instances (src/Lean/Elab/Command.lean): the options of the innermost scope,
/// the context's reference, file map and name, `addMessageContextPartial`, and a `logMessage`
/// that keeps only `trace`-tagged messages while elaboration errors are suppressed and adds the
/// rest to the command state's log under the scope's naming context.
impl<'a> LogM<'a> for lean_types::monad::CommandM<'a> {
    fn log_options(&self) -> lean_types::lean::data::options::Options {
        use lean_types::lean::elab::command::StateApi as _;
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        self.with_state(|s| scope_head(s.scopes()).opts().clone())
    }
    fn log_ref(&self) -> Syntax {
        use lean_types::lean::elab::command::ContextApi as _;
        self.ctx().r#ref().clone()
    }
    fn log_file_map(&self) -> lean_types::lean::data::position::FileMap {
        use lean_types::lean::elab::command::ContextApi as _;
        self.ctx().file_map().clone()
    }
    fn log_file_name(&self) -> LString {
        use lean_types::lean::elab::command::ContextApi as _;
        self.ctx().file_name().clone()
    }
    fn log_add_message_context(&mut self, msg: MessageData) -> CoreResult<MessageData> {
        use lean_types::lean::elab::command::StateApi as _;
        let env = self.with_state(|s| s.env().clone());
        let env = super::imports::environment_set_recording_deps(env, false);
        let opts = self.log_options();
        Ok(super::trace::with_context(
            env,
            super::imports::metavar_context_default(),
            super::imports::local_context_empty(),
            opts,
            msg,
        ))
    }
    fn log_message(&mut self, msg: BaseMessage<MessageData>) {
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
        if self.ctx().suppress_elab_errors() {
            let keep = |n: &Name| n == TAG_TRACE.get();
            if !has_tag(&keep, msg.data()) {
                return;
            }
        }
        let (ns, opens) = self.with_state(|s| {
            let sc = scope_head(s.scopes());
            (sc.curr_namespace().clone(), sc.open_decls().clone())
        });
        let data =
            MessageData::with_naming_context(NamingContext::mk(ns, opens), msg.data().clone());
        let msg = msg.with_data(data);
        self.state().update(|s| {
            let log = s.messages().clone();
            s.with_messages(lean_calls::lean::message::add(msg, log))
        });
    }
}

/// `scopes.head!`.
fn scope_head(
    scopes: &lean_types::List<lean_types::lean::elab::command::scope::Scope>,
) -> lean_types::lean::elab::command::scope::Scope {
    scopes
        .iter()
        .next()
        .cloned()
        .expect("Command.State.scopes is never empty")
}

/// `logAt ref msg severity isSilent`: nothing for an error carrying a synthetic `sorry`;
/// otherwise the message at `ref` (or the current reference) in its message context, a warning
/// raised to an error under `warningAsError`.
pub fn log_at<'a, H: LogM<'a>>(
    h: &mut H,
    r: &Syntax,
    msg: MessageData,
    severity: MessageSeverity,
    is_silent: bool,
) -> CoreResult<()> {
    if severity == MessageSeverity::Error
        && lean_calls::lean::message::has_synthetic_sorry(msg.clone())
    {
        return Ok(());
    }
    let opts = h.log_options();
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
    let current = h.log_ref();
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
    let file_map = h.log_file_map();
    let file_name = h.log_file_name();
    let msg = h.log_add_message_context(
        lean_calls::lean::log::append_description_widget_if_named(msg),
    )?;
    let m = BaseMessage::mk(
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
    h.log_message(m);
    Ok(())
}

/// `log msg severity isSilent`: `logAt (← getRef) msg severity isSilent`.
pub fn log<'a, H: LogM<'a>>(
    h: &mut H,
    msg: MessageData,
    severity: MessageSeverity,
    is_silent: bool,
) -> CoreResult<()> {
    let r = h.log_ref();
    log_at(h, &r, msg, severity, is_silent)
}

/// `logInfo msg`.
pub fn log_info<'a, H: LogM<'a>>(h: &mut H, msg: MessageData) -> CoreResult<()> {
    log(h, msg, MessageSeverity::Information, false)
}

/// `logWarning msg`.
pub fn log_warning<'a, H: LogM<'a>>(h: &mut H, msg: MessageData) -> CoreResult<()> {
    log(h, msg, MessageSeverity::Warning, false)
}

/// `logError msg`.
pub fn log_error<'a, H: LogM<'a>>(h: &mut H, msg: MessageData) -> CoreResult<()> {
    log(h, msg, MessageSeverity::Error, false)
}

/// `logInfoAt ref msg`.
pub fn log_info_at<'a, H: LogM<'a>>(h: &mut H, r: &Syntax, msg: MessageData) -> CoreResult<()> {
    log_at(h, r, msg, MessageSeverity::Information, false)
}

/// `logWarningAt ref msg`.
pub fn log_warning_at<'a, H: LogM<'a>>(h: &mut H, r: &Syntax, msg: MessageData) -> CoreResult<()> {
    log_at(h, r, msg, MessageSeverity::Warning, false)
}

/// `logErrorAt ref msg`.
pub fn log_error_at<'a, H: LogM<'a>>(h: &mut H, r: &Syntax, msg: MessageData) -> CoreResult<()> {
    log_at(h, r, msg, MessageSeverity::Error, false)
}

/// `logException ex` (`src/Lean/Elab/Util.lean`): an error at its reference; an internal
/// exception other than an abort or an interrupt as `internal exception: <name>`.
pub fn log_exception<'a, H: LogM<'a>>(
    h: &mut H,
    ex: &lean_types::lean::exception::Exception,
) -> CoreResult<()> {
    use lean_types::lean::exception::{Exception, ExceptionView};
    use lean_types::lean::message::MessageDataApi as _;
    match ex.view() {
        ExceptionView::Error { r#ref, msg } => log_error_at(h, r#ref, msg.clone()),
        ExceptionView::Internal { id, .. } => {
            if lean_calls::lean::elab::exception::is_abort_exception_id(id)
                || lean_calls::lean::exception::is_interrupt(ex)
            {
                return Ok(());
            }
            let name = match lean_calls::lean::internal_exception_id::get_name(id) {
                Ok(n) => n,
                // `liftM` of the `IO` error: `CoreM`'s `liftIOCore` (`↑(toString err)` at the
                // current reference)
                Err(e) => {
                    let s = lean_calls::init::system::io_error::to_string(e);
                    let r = h.log_ref();
                    let fmt = lean_types::init::data::format::basic::Format::text(s);
                    return Err(Exception::error(
                        r,
                        lean_calls::lean::message::of_format(fmt),
                    ));
                }
            };
            let msg = MessageData::compose(
                lean_calls::lean::message::string_to_message_data(LString::new(
                    "internal exception: ",
                )),
                lean_calls::lean::message::of_name(name),
            );
            log_error(h, msg)
        }
        _ => unreachable!("an Exception"),
    }
}
