//! Port of Lean v4.36.0's `throwError` and `throwErrorAt` (`src/Lean/Exception.lean`, Copyright
//! Microsoft Corporation, Apache 2.0) through each monad's `AddErrorMessageContext`, at the monads
//! the docstring elaborator throws from (`DocM`, `TermElabM`, `MetaM`, `CoreM`), with the
//! unknown-constant and nested-error messages; logging and `getConstInfo` are runtime's one Rust
//! implementation (`crate::core::rt::log`, `crate::core::rt::monad_env`), re-exported here.

type Res<T> = Result<T, lean_types::lean::exception::Exception>;
use crate::core::rt::trace::TraceM;
use lean_obj::{LString, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::{ColdApi, ContextApi, StateApi};
use lean_types::lean::message::MessageData;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

// `logAt` and its shorthands are runtime's one Rust implementation (`crate::core::rt::log`).
pub use crate::core::rt::log::{
    core_log_message, log, log_at, log_error, log_error_at, log_info, log_info_at, log_warning,
    log_warning_at,
};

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
            crate::lean_globals::lean::elab::term::term_elab_m::INST_ADD_ERROR_MESSAGE_CONTEXT_TERM_ELAB_M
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
        crate::doc::elab::doc_string::term(self).add_error_context(r, msg)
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
    let r = slean_init::core_data::init::prelude::replace_ref(r, &current);
    let (r, msg) = h.add_error_context(r, msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `getConstInfo constName` through the monad's `AddErrorMessageContext` (runtime's
/// `crate::core::rt::monad_env`).
pub fn get_const_info<'a, H: ErrorContext<'a>>(
    h: &mut H,
    const_name: &Name,
) -> Res<lean_types::lean::declaration::ConstantInfo> {
    crate::core::rt::monad_env::get_const_info_with(
        h,
        const_name.clone(),
        &mut |h: &mut H, r, m| h.add_error_context(r, m),
    )
}

/// `throwUnknownConstant constName` through the monad's `AddErrorMessageContext` (runtime's
/// `crate::core::rt::monad_env`).
pub fn throw_unknown_constant<'a, H: ErrorContext<'a>, T>(h: &mut H, const_name: &Name) -> Res<T> {
    crate::core::rt::monad_env::throw_unknown_constant_with(
        h,
        const_name.clone(),
        &mut |h: &mut H, r, m| h.add_error_context(r, m),
    )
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
    let pos = slean_init::core_data::init::prelude::syntax_get_pos_q(ctx.r#ref(), false)
        .get()
        .cloned()
        .unwrap_or_else(|| {
            lean_types::init::prelude::PosRaw::from_obj(lean_obj::Nat::small(0).into_obj())
        });
    let ex_ref = crate::env::exception::get_ref(ex);
    let ex_msg = crate::env::exception::to_message_data(ex.clone());
    match slean_init::core_data::init::prelude::syntax_get_pos_q(&ex_ref, false).get() {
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
            let p = crate::data::data::position::to_position(file_map, ex_pos);
            let s = |t: String| {
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(&t))
            };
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
    let list =
        crate::data::vocab::message_format::to_message_list(lean_obj::LArray::from_vec(msgs));
    let s =
        |t: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(t));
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
    slean_init::core_data::init::prelude::add_macro_scope(
        quot_ctx,
        x,
        fresh.expect("set by the update"),
    )
}

/// `m!` interpolation: the parts composed left to right.
fn compose_all(parts: Vec<MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().expect("at least one part");
    it.fold(first, MessageData::compose)
}
