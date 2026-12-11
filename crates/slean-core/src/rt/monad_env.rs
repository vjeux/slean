//! Port of Lean v4.36.0's `getConstInfo`/`getAsyncConstInfo` (`src/Lean/MonadEnv.lean`) and the
//! unknown-constant error they throw (`throwUnknownConstant`, `mkUnknownIdentifierMessage`,
//! `src/Lean/Exception.lean`; Copyright Microsoft Corporation, Apache 2.0), generic over every
//! monad lifting `MonadEnv` from `CoreM` ([`TraceM`]): one Rust implementation for the ports that
//! call compiled specializations of them.
//!
//! `throwError`'s `AddErrorMessageContext.add` is the monad's `addMessageContext` here, as in
//! `CoreM`, `MetaM` and the layers between; a monad whose instance adds more (`TermElabM` and
//! `CommandElabM` add the macro stack) passes its own through the `_with` forms.

use super::core_m::CoreResult;
use super::trace::TraceM;
use lean_obj::LString;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::{ContextApi, StateApi};
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::environment::{
    AsyncConstantInfo, EnvironmentHeaderApi, LeanEnvironment, LeanEnvironmentApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi as _, MessageDataContext};
use lean_types::prelude::*;

/// `AddErrorMessageContext.add ref msg` of a monad: `(ref, ← addMessageContext msg)` by default.
pub type AddErrorContext<'f, H> =
    &'f mut dyn FnMut(&mut H, Syntax, MessageData) -> CoreResult<(Syntax, MessageData)>;

fn default_add<'a, H: TraceM<'a>>(
    h: &mut H,
    r: Syntax,
    msg: MessageData,
) -> CoreResult<(Syntax, MessageData)> {
    Ok((r, h.add_message_context(msg)?))
}

fn env_of<'a, H: TraceM<'a>>(h: &H) -> LeanEnvironment {
    h.trace_core().with_state(|s| s.env().clone())
}

fn str_msg(s: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(s))
}

/// `mkUnknownIdentifierMessageCore msg declHint`: `msg` with a note when `declHint` is a
/// declaration hidden by the exporting view (private, or imported privately).
pub fn mk_unknown_identifier_message_core(
    env: &LeanEnvironment,
    msg: MessageData,
    hint: &Name,
) -> MessageData {
    use lean_calls::lean::environment as le;
    if *hint == Name::anonymous() || !env.is_exporting() {
        return msg;
    }
    let private_env = le::set_exporting(env.clone(), false);
    if !le::contains(private_env.clone(), hint.clone(), false) {
        return msg;
    }
    // `.withContext { env := env.setExporting false, opts := {}, mctx := {}, lctx := {} } <|
    // .ofConstName declHint`
    let c = MessageData::with_context(
        MessageDataContext::mk(
            private_env,
            super::imports::metavar_context_default(),
            super::imports::local_context_empty(),
            lean_types::lean::data::options::Options::from_obj(lean_obj::Obj::boxed(0)),
        ),
        lean_calls::lean::message::of_const_name(hint.clone(), false),
    );
    let comp = MessageData::compose;
    let note = match le::get_module_idx_for_q(env, hint).get() {
        None => comp(
            comp(str_msg("A private declaration `"), c),
            str_msg(
                "` (from the current module) exists but would need to be public to access here.",
            ),
        ),
        Some(idx) => {
            let header = le::header(env);
            let i = idx.to_u64().map_or(usize::MAX, |i| i as usize);
            // `env.header.moduleNames[idx]!`
            let m = header
                .module_names()
                .get(i)
                .cloned()
                .unwrap_or_else(Name::anonymous);
            let mod_msg = lean_calls::lean::message::of_name(m);
            if lean_calls::lean::private_name::is_private_name(hint) {
                comp(
                    comp(
                        comp(
                            comp(str_msg("A private declaration `"), c),
                            str_msg("` (from `"),
                        ),
                        mod_msg,
                    ),
                    str_msg("`) exists but would need to be public to access here."),
                )
            } else {
                comp(
                    comp(
                        comp(
                            comp(str_msg("A public declaration `"), c),
                            str_msg(
                                "` exists but is imported privately; consider adding `public import ",
                            ),
                        ),
                        mod_msg,
                    ),
                    str_msg("`."),
                )
            }
        }
    };
    comp(msg, lean_calls::lean::message::note(note))
}

/// `throwUnknownConstant constName`, `AddErrorMessageContext.add` given: `Unknown constant
/// `{.ofConstName constName}``, tagged as an unknown identifier, at the current reference.
pub fn throw_unknown_constant_with<'a, H: TraceM<'a>, T>(
    h: &mut H,
    n: Name,
    add: AddErrorContext<'_, H>,
) -> CoreResult<T> {
    let r = h.trace_core().ctx().r#ref().clone();
    let msg = MessageData::compose(
        MessageData::compose(
            str_msg("Unknown constant `"),
            lean_calls::lean::message::of_const_name(n.clone(), false),
        ),
        str_msg("`"),
    );
    let msg = mk_unknown_identifier_message_core(&env_of(h), msg, &n);
    let msg = MessageData::tagged(
        lean_calls::lean::exception::UNKNOWN_IDENTIFIER_MESSAGE_TAG
            .get()
            .clone(),
        msg,
    );
    // `throwErrorAt ref msg` = `withRef ref (throwError msg)`: `replaceRef ref ref` is `ref`
    let (r, msg) = add(h, r, msg)?;
    Err(Exception::error(r, msg))
}

/// `throwUnknownConstant constName`.
pub fn throw_unknown_constant<'a, H: TraceM<'a>, T>(h: &mut H, n: Name) -> CoreResult<T> {
    throw_unknown_constant_with(h, n, &mut default_add)
}

/// `getConstInfo constName`, `AddErrorMessageContext.add` given.
pub fn get_const_info_with<'a, H: TraceM<'a>>(
    h: &mut H,
    n: Name,
    add: AddErrorContext<'_, H>,
) -> CoreResult<ConstantInfo> {
    match lean_calls::lean::environment::environment_find_q_(env_of(h), n.clone(), false)
        .get()
        .cloned()
    {
        Some(c) => Ok(c),
        None => throw_unknown_constant_with(h, n, add),
    }
}

/// `getConstInfo constName`: the constant, else the unknown-constant error.
pub fn get_const_info<'a, H: TraceM<'a>>(h: &mut H, n: Name) -> CoreResult<ConstantInfo> {
    get_const_info_with(h, n, &mut default_add)
}

/// `getAsyncConstInfo constName skipRealize`, `AddErrorMessageContext.add` given.
pub fn get_async_const_info_with<'a, H: TraceM<'a>>(
    h: &mut H,
    n: Name,
    skip_realize: bool,
    add: AddErrorContext<'_, H>,
) -> CoreResult<AsyncConstantInfo> {
    match lean_calls::lean::environment::find_async_q(env_of(h), n.clone(), skip_realize)
        .get()
        .cloned()
    {
        Some(c) => Ok(c),
        None => throw_unknown_constant_with(h, n, add),
    }
}

/// `getAsyncConstInfo constName skipRealize`: the constant's async info, else the
/// unknown-constant error.
pub fn get_async_const_info<'a, H: TraceM<'a>>(
    h: &mut H,
    n: Name,
    skip_realize: bool,
) -> CoreResult<AsyncConstantInfo> {
    get_async_const_info_with(h, n, skip_realize, &mut default_add)
}
