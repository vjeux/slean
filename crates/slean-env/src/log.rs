//! Lean.Log (src/Lean/Log.lean, runtime's from elab-do): the reference's position and the
//! logging shorthands, monad-generic over `MonadLog` (its fields: the `MonadFileMap` parent's
//! `getFileMap`, `getRef`, `getFileName`, `hasErrors`, `logMessage`).

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Monad, Name, PosRaw, Syntax};
use lean_types::lean::data::options::MonadOptions;
use lean_types::lean::log::MonadLog;
use lean_types::lean::message::{AddMessageContext, MessageData, MessageDataApi as _};
use lean_types::prelude::*;
use slean_data::monad::Dict;

/// The `MonadLog` instance's field `i`.
fn field(mlog: &MonadLog<Obj>, i: usize) -> Obj {
    mlog.as_obj()
        .ctor()
        .expect("a MonadLog instance")
        .field(i)
        .clone()
}

/// `getRefPos : m String.Pos.Raw`: `(← getRef).getPos?.getD 0`.
pub fn get_ref_pos(monad: Monad<Obj>, mlog: MonadLog<Obj>) -> Obj {
    let d = Dict::new(&monad);
    d.bind_with(field(&mlog, 1), vec![d.inst()], |c, r| {
        let r = Syntax::from_obj(r);
        let pos = match lean_calls::init::prelude::syntax_get_pos_q(&r, false).get() {
            Some(p) => p.clone(),
            None => PosRaw::from_obj(lean_obj::Nat::small(0).into_obj()),
        };
        Dict::of(&c[0]).pure(pos.into_obj())
    })
}

/// `getRefPosition : m Position`: `(← getFileMap).toPosition (← getRefPos)`.
pub fn get_ref_position(monad: Monad<Obj>, mlog: MonadLog<Obj>) -> Obj {
    let d = Dict::new(&monad);
    let caps = vec![d.inst(), mlog.clone().into_obj()];
    d.bind_with(field(&mlog, 0), caps, |c, fm| {
        let d = Dict::of(&c[0]);
        let pos = get_ref_pos(
            Monad::from_obj(c[0].clone()),
            MonadLog::from_obj(c[1].clone()),
        );
        d.bind_with(pos, vec![d.inst(), fm], |c, p| {
            let fm = lean_types::lean::data::position::FileMap::from_obj(c[1].clone());
            let p = lean_calls::lean::data::position::to_position(fm, &PosRaw::from_obj(p));
            Dict::of(&c[0]).pure(p.into_obj())
        })
    })
}

/// `logInfoAt ref msgData`: `logAt ref msgData .information`.
pub fn log_info_at(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    r: Syntax,
    msg: MessageData,
) -> Obj {
    // `MessageSeverity.information` is constructor 0
    lean_calls::lean::log::log_at(monad, mlog, ctx, opts, r, msg, 0, false)
}

/// `logUnknownDecl declName`: `logError m!"unknown declaration '{declName}'"`.
pub fn log_unknown_decl(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    decl_name: Name,
) -> Obj {
    use lean_calls::lean::message::{of_name, string_to_message_data};
    let msg = MessageData::compose(
        MessageData::compose(
            string_to_message_data(LString::new("unknown declaration '")),
            of_name(decl_name),
        ),
        string_to_message_data(LString::new("'")),
    );
    lean_calls::lean::log::log_error(monad, mlog, ctx, opts, msg)
}

/// `logWarning msgData`: `log msgData .warning`.
pub fn log_warning(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    msg: MessageData,
) -> Obj {
    // `MessageSeverity`: information 0, warning 1, error 2
    lean_calls::lean::log::log(monad, mlog, ctx, opts, msg, 1, false)
}

/// `logError msgData`: `log msgData .error`.
pub fn log_error(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    msg: MessageData,
) -> Obj {
    lean_calls::lean::log::log(monad, mlog, ctx, opts, msg, 2, false)
}

/// `logInfo msgData`: `log msgData .information`.
pub fn log_info(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    msg: MessageData,
) -> Obj {
    lean_calls::lean::log::log(monad, mlog, ctx, opts, msg, 0, false)
}

/// `logWarningAt ref msgData`: `logAt ref msgData .warning`.
pub fn log_warning_at(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    r: Syntax,
    msg: MessageData,
) -> Obj {
    lean_calls::lean::log::log_at(monad, mlog, ctx, opts, r, msg, 1, false)
}

/// `logErrorAt ref msgData`: `logAt ref msgData .error`.
pub fn log_error_at(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    r: Syntax,
    msg: MessageData,
) -> Obj {
    lean_calls::lean::log::log_at(monad, mlog, ctx, opts, r, msg, 2, false)
}

/// `logNamedErrorAt ref name msgData`: `logAt ref (msgData.tagWithErrorName name) .error`.
pub fn log_named_error_at(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    r: Syntax,
    name: Name,
    msg: MessageData,
) -> Obj {
    let msg = lean_calls::lean::message::tag_with_error_name(msg, name);
    lean_calls::lean::log::log_at(monad, mlog, ctx, opts, r, msg, 2, false)
}

/// `logNamedWarningAt ref name msgData`: `logAt ref (msgData.tagWithErrorName name) .warning`.
pub fn log_named_warning_at(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    r: Syntax,
    name: Name,
    msg: MessageData,
) -> Obj {
    let msg = lean_calls::lean::message::tag_with_error_name(msg, name);
    lean_calls::lean::log::log_at(monad, mlog, ctx, opts, r, msg, 1, false)
}

/// `logNamedError name msgData`: `log (msgData.tagWithErrorName name) .error`.
pub fn log_named_error(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    name: Name,
    msg: MessageData,
) -> Obj {
    let msg = lean_calls::lean::message::tag_with_error_name(msg, name);
    lean_calls::lean::log::log(monad, mlog, ctx, opts, msg, 2, false)
}

/// `logNamedWarning name msgData`: `log (msgData.tagWithErrorName name) .warning`.
pub fn log_named_warning(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    name: Name,
    msg: MessageData,
) -> Obj {
    let msg = lean_calls::lean::message::tag_with_error_name(msg, name);
    lean_calls::lean::log::log(monad, mlog, ctx, opts, msg, 1, false)
}

slean_data::builtin_options! {
    namespace "Lean";
    init_fn_warning_as_error = "warningAsError": Bool = false,
        "treat warnings as errors";
}
