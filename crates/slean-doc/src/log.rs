//! Port of Lean v4.36.0's `logAt` (`src/Lean/Log.lean`), `throwError` and `throwErrorAt`
//! (`src/Lean/Exception.lean`) and `CoreM`'s `MonadLog` instance (`src/Lean/CoreM.lean`;
//! Copyright Microsoft Corporation, Apache 2.0), at the monads the docstring elaborator logs and
//! throws from (`DocM`, `TermElabM`, `MetaM`), so its ports reach no compiled specialization of
//! these monad-generic helpers (as slean-grind-elab's `log.rs`, whose code this follows).
//!
//! Every monad here lifts `MonadLog` and `MonadRef` from `CoreM` (the reference, file map and
//! name, and `logMessage` are `CoreM`'s) and `addMessageContext` from its `MetaM` layer.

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

crate::elab::doc_string::names! {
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
pub(crate) fn core_log_message(c: &mut CoreM<'_>, msg: BaseMessage<MessageData>) {
    let ctx = c.ctx().clone();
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

/// A monad's `AddErrorMessageContext` (what `throwError` does to the reference and message).
pub trait ErrorContext<'a>: TraceM<'a> {
    /// `AddErrorMessageContext.add ref msg`.
    fn add_error_context(&mut self, r: Syntax, msg: MessageData) -> Res<(Syntax, MessageData)>;
}

/// `CoreM`'s: `addMessageContext` (partial).
impl<'a> ErrorContext<'a> for CoreM<'a> {
    fn add_error_context(&mut self, r: Syntax, msg: MessageData) -> Res<(Syntax, MessageData)> {
        Ok((r, self.add_message_context(msg)?))
    }
}

/// `MetaM`'s: `addMessageContext` (full).
impl<'a> ErrorContext<'a> for lean_types::monad::MetaM<'a> {
    fn add_error_context(&mut self, r: Syntax, msg: MessageData) -> Res<(Syntax, MessageData)> {
        Ok((r, self.add_message_context(msg)?))
    }
}

/// `TermElabM`'s instance (`getBetterRef` from the macro stack, `addMessageContextFull`,
/// `addMacroStack`): the compiled instance, a declaration.
impl<'a> ErrorContext<'a> for lean_types::monad::TermM<'a> {
    fn add_error_context(&mut self, r: Syntax, msg: MessageData) -> Res<(Syntax, MessageData)> {
        let inst =
            lean_calls::lean::elab::term::term_elab_m::INST_ADD_ERROR_MESSAGE_CONTEXT_TERM_ELAB_M
                .get();
        let p = lean_obj::closure::Closure::cast_ref(inst.as_obj())
            .call(self, vec![r.into_obj(), msg.into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        let p = lean_types::Prod::<Syntax, MessageData>::from_obj(p);
        Ok((p.fst().clone(), p.snd().clone()))
    }
}

/// `DocM`'s: `TermElabM`'s, lifted.
impl<'a> ErrorContext<'a> for lean_types::monad::DocM<'a> {
    fn add_error_context(&mut self, r: Syntax, msg: MessageData) -> Res<(Syntax, MessageData)> {
        crate::elab::doc_string::term(self).add_error_context(r, msg)
    }
}

/// `throwError msg`: `Exception.error` at the current reference, through the monad's
/// `AddErrorMessageContext`.
pub fn throw_error<'a, H: ErrorContext<'a>, T>(h: &mut H, msg: MessageData) -> Res<T> {
    let r = h.trace_core().ctx().r#ref().clone();
    let (r, msg) = h.add_error_context(r, msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `throwErrorAt ref msg`: `withRef ref (throwError msg)` (`ref` when it has a position, else the
/// current reference).
pub fn throw_error_at<'a, H: ErrorContext<'a>, T>(
    h: &mut H,
    r: &Syntax,
    msg: MessageData,
) -> Res<T> {
    let current = h.trace_core().ctx().r#ref().clone();
    let r = lean_calls::init::prelude::replace_ref(r, &current);
    let (r, msg) = h.add_error_context(r, msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `mkUnknownIdentifierMessage msg declHint`: `msg` (with `mkUnknownIdentifierMessageCore`'s note
/// when `declHint` exists but the module system hides it here) tagged
/// `unknownIdentifierMessageTag`.
pub fn mk_unknown_identifier_message<'a, H: TraceM<'a>>(
    h: &mut H,
    msg: MessageData,
    decl_hint: &Name,
) -> MessageData {
    use lean_calls::lean::environment as env_calls;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    use slean_core::rt::core_m::CoreOps as _;
    let env = h.trace_core().env().clone();
    let mut msg = msg;
    let private_env = || env_calls::set_exporting(env.clone(), false);
    if decl_hint != &Name::anonymous()
        && env.is_exporting()
        && env_calls::contains(private_env(), decl_hint.clone(), true)
    {
        // `.withContext { env := env.setExporting false, opts := {}, mctx := {}, lctx := {} }`.
        let ctx = lean_types::lean::message::MessageDataContext::mk(
            private_env(),
            // `Inhabited` is a one-field structure: the instance is the default (`{}`).
            lean_types::lean::metavar_context::MetavarContext::from_obj(
                lean_calls::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
                    .get()
                    .clone()
                    .into_obj(),
            ),
            lean_calls::lean::local_context::EMPTY.get().clone(),
            lean_types::lean::data::options::Options::from_obj(lean_obj::Obj::boxed(0)),
        );
        let c = MessageData::with_context(
            ctx,
            lean_calls::lean::message::of_const_name(decl_hint.clone(), false),
        );
        let s = |t: &str| lean_calls::lean::message::string_to_message_data(LString::new(t));
        let note = match env_calls::get_module_idx_for_q(&env, decl_hint).get() {
            None => compose_all(vec![
                s("A private declaration `"),
                c,
                s("` (from the current module) exists but would need to be public to access here."),
            ]),
            Some(idx) => {
                let header = env_calls::header(&env);
                let names = header.module_names();
                let module = idx
                    .to_small()
                    .and_then(|i| names.get(i).cloned())
                    .unwrap_or_else(Name::anonymous);
                let module = lean_calls::lean::message::of_name(module);
                if lean_calls::lean::private_name::is_private_name(decl_hint) {
                    compose_all(vec![
                        s("A private declaration `"),
                        c,
                        s("` (from `"),
                        module,
                        s("`) exists but would need to be public to access here."),
                    ])
                } else {
                    compose_all(vec![
                        s("A public declaration `"),
                        c,
                        s("` exists but is imported privately; consider adding `public import "),
                        module,
                        s("`."),
                    ])
                }
            }
        };
        msg = MessageData::compose(msg, lean_calls::lean::message::note(note));
    }
    MessageData::tagged(
        lean_calls::lean::exception::UNKNOWN_IDENTIFIER_MESSAGE_TAG
            .get()
            .clone(),
        msg,
    )
}

/// `m!` interpolation: the parts composed left to right.
fn compose_all(parts: Vec<MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().expect("at least one part");
    it.fold(first, MessageData::compose)
}

/// `getConstInfo constName`: the constant, else `throwUnknownConstant constName` (at the current
/// reference: ``Unknown constant `c` `` as an unknown identifier).
pub fn get_const_info<'a, H: ErrorContext<'a>>(
    h: &mut H,
    const_name: &Name,
) -> Res<lean_types::lean::declaration::ConstantInfo> {
    use slean_core::rt::core_m::CoreOps as _;
    let env = h.trace_core().env().clone();
    if let Some(c) =
        lean_calls::lean::environment::environment_find_q_(env, const_name.clone(), false).get()
    {
        return Ok(c.clone());
    }
    throw_unknown_constant(h, const_name)
}

/// `throwUnknownConstant constName`: `throwUnknownConstantAt (← getRef) constName`.
pub fn throw_unknown_constant<'a, H: ErrorContext<'a>, T>(h: &mut H, const_name: &Name) -> Res<T> {
    let r = h.trace_core().ctx().r#ref().clone();
    let s = |t: &str| lean_calls::lean::message::string_to_message_data(LString::new(t));
    let msg = compose_all(vec![
        s("Unknown constant `"),
        lean_calls::lean::message::of_const_name(const_name.clone(), false),
        s("`"),
    ]);
    let msg = mk_unknown_identifier_message(h, msg, const_name);
    throw_error_at(h, &r, msg)
}

/// `nestedExceptionToMessageData ex`: the exception's message, prefixed with its `line:column`
/// when it is at another position than the current reference.
pub fn nested_exception_to_message_data<'a, H: TraceM<'a>>(
    h: &mut H,
    ex: &lean_types::lean::exception::Exception,
) -> MessageData {
    use lean_types::lean::data::position::PositionApi as _;
    let ctx = h.trace_core().ctx();
    // `getRefPos`: the reference's position, else 0.
    let pos = lean_calls::init::prelude::syntax_get_pos_q(ctx.r#ref(), false)
        .get()
        .cloned()
        .unwrap_or_else(|| {
            lean_types::init::prelude::PosRaw::from_obj(lean_obj::Nat::small(0).into_obj())
        });
    let ex_ref = lean_calls::lean::exception::get_ref(ex);
    let ex_msg = lean_calls::lean::exception::to_message_data(ex.clone());
    match lean_calls::init::prelude::syntax_get_pos_q(&ex_ref, false).get() {
        None => ex_msg,
        Some(ex_pos)
            if {
                use lean_types::init::prelude::PosRawApi as _;
                ex_pos.byte_idx() == pos.byte_idx()
            } =>
        {
            ex_msg
        }
        Some(ex_pos) => {
            let file_map = ctx.to_cold().file_map().clone();
            let p = lean_calls::lean::data::position::to_position(file_map, ex_pos);
            let s = |t: String| lean_calls::lean::message::string_to_message_data(LString::new(&t));
            compose_all(vec![
                s(p.line().to_string()),
                s(":".to_string()),
                s(p.column().to_string()),
                s(" ".to_string()),
                ex_msg,
            ])
        }
    }
}

/// `throwErrorWithNestedErrors msg exs`: ``throwError "{msg}, errors {toMessageList …}"``, each
/// exception's message nested (`nestedExceptionToMessageData`).
pub fn throw_error_with_nested_errors<'a, H: ErrorContext<'a>, T>(
    h: &mut H,
    msg: MessageData,
    exs: &lean_obj::LArray<lean_types::lean::exception::Exception>,
) -> Res<T> {
    let msgs: Vec<MessageData> = exs
        .iter()
        .map(|ex| nested_exception_to_message_data(h, ex))
        .collect();
    let list = lean_calls::lean::message::to_message_list(lean_obj::LArray::from_vec(msgs));
    let s = |t: &str| lean_calls::lean::message::string_to_message_data(LString::new(t));
    throw_error(h, compose_all(vec![msg, s(", errors "), list]))
}

/// `Term.mkFreshBinderName` (Lean/Elab/Term/TermElabM.lean) at a `CoreM`-based monad:
/// `withFreshMacroScope (MonadQuotation.addMacroScope `x)` with `CoreM`'s quotation instance (the
/// fresh scope `Core.State.nextMacroScope`, bumped; the context `Core.Context.quotContext`).
pub fn mk_fresh_binder_name<'a, H: TraceM<'a>>(h: &mut H) -> Name {
    let core = h.trace_core_mut();
    let mut fresh = None;
    core.state().update(|s| {
        let n = s.next_macro_scope().clone();
        let next = n.add(&lean_obj::Nat::small(1));
        fresh = Some(n);
        s.with_next_macro_scope(next)
    });
    let quot_ctx = core.ctx().to_cold().quot_context().clone();
    let x = Name::str(Name::anonymous(), LString::new("x"));
    lean_calls::init::prelude::lean_add_macro_scope(quot_ctx, x, fresh.expect("set by the update"))
}
