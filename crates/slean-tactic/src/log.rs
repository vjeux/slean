//! Port of Lean v4.36.0's `logAt` and its wrappers (`src/Lean/Log.lean`), `CoreM`'s `MonadLog`
//! instance (`src/Lean/CoreM.lean`) and `logException` (`src/Lean/Elab/Util.lean`), Copyright
//! Microsoft Corporation, Apache 2.0, at any handle with a `TraceM` view (MetaM and the monads
//! above it log through `CoreM`'s `MonadLog` and MetaM's `addMessageContext`), so the tactic
//! ports reach no compiled specialization of these monad-generic helpers. The same port as
//! slean-grind-elab's `log` (grind-elab's), for this crate and slean-tactic-meta.

use lean_obj::{LString, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::{ColdApi, ContextApi, StateApi};
use lean_types::lean::exception::{Exception, ExceptionView};
use lean_types::lean::message::{
    BaseMessage, BaseMessageApi, MessageData, MessageDataView, MessageSeverity, NamingContext,
    NamingContextApi,
};
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_core::rt::trace::TraceM;

type Res<T> = Result<T, Exception>;

fn dotted(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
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
            *n == dotted(&["Elab", "synthPlaceholder"])
                || *n == dotted(&["Tactic", "unsolvedGoals"])
                || *n == dotted(&["lean", "inductionWithNoAlts", "_namedError"])
                || *n == dotted(&["trace"])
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

/// `logInfoAt ref msg`.
pub fn log_info_at<'a, H: TraceM<'a>>(h: &mut H, r: &Syntax, msg: MessageData) -> Res<()> {
    log_at(h, r, msg, MessageSeverity::Information, false)
}

/// `logException ex`: an error at the exception's reference; an internal exception other than
/// an abort or an interrupt as `internal exception: <its name>`.
pub fn log_exception<'a, H: TraceM<'a>>(h: &mut H, ex: Exception) -> Res<()> {
    match ex.view() {
        ExceptionView::Error { r#ref, msg } => log_error_at(h, r#ref, msg.clone()),
        ExceptionView::Internal { id, .. } => {
            let interrupt = lean_calls::lean::exception::INTERRUPT_EXCEPTION_ID.get();
            if slean_elab::exception::is_abort_exception_id(id)
                || lean_obj::Value::as_obj(id).unbox() == lean_obj::Value::as_obj(interrupt).unbox()
            {
                return Ok(());
            }
            // `id.getName` (registered ids always have one).
            let name = match lean_calls::lean::internal_exception_id::get_name(id) {
                Ok(n) => n,
                Err(_) => Name::anonymous(),
            };
            log_error(h, slean_core::m!("internal exception: ", name))
        }
        _ => Ok(()),
    }
}

/// `MessageData.note note`: `Format.line ++ Format.line ++ "Note: " ++ note`.
pub fn note(m: MessageData) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::message::MessageDataApi as _;
    let head = Format::append(
        Format::append(Format::line(), Format::line()),
        Format::text(LString::new("Note: ")),
    );
    MessageData::compose(slean_core::rt::message::of_format(head), m)
}

/// `Linter.logLint linterOption stx msg` (`Lean/Linter/Init.lean`): a warning at `stx`, from the
/// syntax, tagged with the option's name and as a linter message, ending with how to disable it.
pub fn log_lint<'a, H: TraceM<'a>>(
    h: &mut H,
    option_name: &Name,
    stx: &Syntax,
    msg: MessageData,
) -> Res<()> {
    use lean_types::lean::message::MessageDataApi as _;
    use slean_core::rt::message::{of_name, of_str};
    // `m!"This linter can be disabled with `set_option {linterOption.name} false`"`
    let disable = note(MessageData::compose(
        MessageData::compose(
            of_str("This linter can be disabled with `set_option "),
            of_name(option_name),
        ),
        of_str(" false`"),
    ));
    // `m!"{msg}{disable}"`
    let body = MessageData::compose(msg, disable);
    let tagged = MessageData::tagged(
        option_name.clone(),
        MessageData::tagged(slean_linter::init::linter_message_tag(), body),
    );
    log_warning_at(
        h,
        stx,
        MessageData::of_originating_syntax(stx.clone(), tagged),
    )
}

/// `Linter.getLinterOptions` at any monad over `MetaM`: the core options with the environment's
/// linter sets.
pub fn get_linter_options(
    m: &lean_types::monad::MetaM<'_>,
) -> lean_types::lean::linter::init::LinterOptions {
    use slean_core::rt::core_m::CoreOps as _;
    let core = m.inner();
    slean_linter::sets::to_linter_options(&core.env(), core.options().clone())
}
