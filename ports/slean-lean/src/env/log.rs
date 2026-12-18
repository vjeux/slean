//! Lean.Log (src/Lean/Log.lean, runtime's from elab-do): the reference's position and the
//! logging shorthands, monad-generic over `MonadLog` (its fields: the `MonadFileMap` parent's
//! `getFileMap`, `getRef`, `getFileName`, `hasErrors`, `logMessage`).

#![forbid(unsafe_code)]

use crate::data::monad::Dict;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Monad, Name, PosRaw, Syntax};
use lean_types::lean::data::options::MonadOptions;
use lean_types::lean::log::MonadLog;
use lean_types::lean::message::{AddMessageContext, MessageData, MessageDataApi as _};
use lean_types::prelude::*;

/// The `MonadLog` instance's field `i`.
fn field(mlog: &MonadLog<Obj>, i: usize) -> Obj {
    mlog.as_obj()
        .ctor()
        .expect("a MonadLog instance")
        .field(i)
        .clone()
}

/// `getRefPos : m String.Pos.Raw`: `(← getRef).getPos?.getD 0`.
#[lean_obj::lean_export("Lean.getRefPos", erased = [0], red_arg(x1, x2))]
pub fn get_ref_pos(monad: Monad<Obj>, mlog: MonadLog<Obj>) -> Obj {
    let d = Dict::new(&monad);
    d.bind_with(field(&mlog, 1), vec![d.inst()], |c, r| {
        let r = Syntax::from_obj(r);
        let pos = match slean_init::core_data::init::prelude::syntax_get_pos_q(&r, false).get() {
            Some(p) => p.clone(),
            None => PosRaw::from_obj(lean_obj::Nat::small(0).into_obj()),
        };
        Dict::of(&c[0]).pure(pos.into_obj())
    })
}

/// `getRefPosition : m Position`: `(← getFileMap).toPosition (← getRefPos)`.
#[lean_obj::lean_export("Lean.getRefPosition", erased = [0], red_arg(x1, x2))]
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
            let p = crate::data::data::position::to_position(fm, &PosRaw::from_obj(p));
            Dict::of(&c[0]).pure(p.into_obj())
        })
    })
}

/// `logInfoAt ref msgData`: `logAt ref msgData .information`.
#[lean_obj::lean_export("Lean.logInfoAt", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
pub fn log_info_at(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    r: Syntax,
    msg: MessageData,
) -> Obj {
    // `MessageSeverity.information` is constructor 0
    crate::env::log::log_at(
        monad,
        mlog,
        ctx,
        opts,
        r,
        msg,
        lean_types::lean::message::MessageSeverity::from_repr(0),
        false,
    )
}

/// `logUnknownDecl declName`: `logError m!"unknown declaration '{declName}'"`.
#[lean_obj::lean_export("Lean.logUnknownDecl", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn log_unknown_decl(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    decl_name: Name,
) -> Obj {
    let msg = MessageData::compose(
        MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "unknown declaration '",
            )),
            crate::data::vocab::message::message_of_name(decl_name),
        ),
        crate::data::vocab::message_format::string_to_message_data_port(LString::new("'")),
    );
    crate::env::log::log_error(monad, mlog, ctx, opts, msg)
}

/// `logWarning msgData`: `log msgData .warning`.
#[lean_obj::lean_export("Lean.logWarning", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn log_warning(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    msg: MessageData,
) -> Obj {
    // `MessageSeverity`: information 0, warning 1, error 2
    crate::env::log::log(
        monad,
        mlog,
        ctx,
        opts,
        msg,
        lean_types::lean::message::MessageSeverity::from_repr(1),
        false,
    )
}

/// `logError msgData`: `log msgData .error`.
#[lean_obj::lean_export("Lean.logError", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn log_error(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    msg: MessageData,
) -> Obj {
    crate::env::log::log(
        monad,
        mlog,
        ctx,
        opts,
        msg,
        lean_types::lean::message::MessageSeverity::from_repr(2),
        false,
    )
}

/// `logInfo msgData`: `log msgData .information`.
#[lean_obj::lean_export("Lean.logInfo", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn log_info(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    msg: MessageData,
) -> Obj {
    crate::env::log::log(
        monad,
        mlog,
        ctx,
        opts,
        msg,
        lean_types::lean::message::MessageSeverity::from_repr(0),
        false,
    )
}

/// `logWarningAt ref msgData`: `logAt ref msgData .warning`.
#[lean_obj::lean_export("Lean.logWarningAt", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
pub fn log_warning_at(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    r: Syntax,
    msg: MessageData,
) -> Obj {
    crate::env::log::log_at(
        monad,
        mlog,
        ctx,
        opts,
        r,
        msg,
        lean_types::lean::message::MessageSeverity::from_repr(1),
        false,
    )
}

/// `logErrorAt ref msgData`: `logAt ref msgData .error`.
#[lean_obj::lean_export("Lean.logErrorAt", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
pub fn log_error_at(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    r: Syntax,
    msg: MessageData,
) -> Obj {
    crate::env::log::log_at(
        monad,
        mlog,
        ctx,
        opts,
        r,
        msg,
        lean_types::lean::message::MessageSeverity::from_repr(2),
        false,
    )
}

/// `logNamedErrorAt ref name msgData`: `logAt ref (msgData.tagWithErrorName name) .error`.
#[lean_obj::lean_export("Lean.logNamedErrorAt", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7))]
pub fn log_named_error_at(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    r: Syntax,
    name: Name,
    msg: MessageData,
) -> Obj {
    let msg = crate::data::vocab::message::tag_with_error_name(msg, name);
    crate::env::log::log_at(
        monad,
        mlog,
        ctx,
        opts,
        r,
        msg,
        lean_types::lean::message::MessageSeverity::from_repr(2),
        false,
    )
}

/// `logNamedWarningAt ref name msgData`: `logAt ref (msgData.tagWithErrorName name) .warning`.
#[lean_obj::lean_export("Lean.logNamedWarningAt", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7))]
pub fn log_named_warning_at(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    r: Syntax,
    name: Name,
    msg: MessageData,
) -> Obj {
    let msg = crate::data::vocab::message::tag_with_error_name(msg, name);
    crate::env::log::log_at(
        monad,
        mlog,
        ctx,
        opts,
        r,
        msg,
        lean_types::lean::message::MessageSeverity::from_repr(1),
        false,
    )
}

/// `logNamedError name msgData`: `log (msgData.tagWithErrorName name) .error`.
#[lean_obj::lean_export("Lean.logNamedError", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
pub fn log_named_error(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    name: Name,
    msg: MessageData,
) -> Obj {
    let msg = crate::data::vocab::message::tag_with_error_name(msg, name);
    crate::env::log::log(
        monad,
        mlog,
        ctx,
        opts,
        msg,
        lean_types::lean::message::MessageSeverity::from_repr(2),
        false,
    )
}

/// `logNamedWarning name msgData`: `log (msgData.tagWithErrorName name) .warning`.
#[lean_obj::lean_export("Lean.logNamedWarning", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
pub fn log_named_warning(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    name: Name,
    msg: MessageData,
) -> Obj {
    let msg = crate::data::vocab::message::tag_with_error_name(msg, name);
    crate::env::log::log(
        monad,
        mlog,
        ctx,
        opts,
        msg,
        lean_types::lean::message::MessageSeverity::from_repr(1),
        false,
    )
}

crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.Log.0.Lean.initFn._@.Lean.Log.3265821404._hygCtx._hyg.4", io, boxed)] init_fn_warning_as_error = "warningAsError": Bool = false,
        "treat warnings as errors";
}

/// `logAt ref msgData severity isSilent` (src/Lean/Log.lean), monad-generic: nothing for an error
/// carrying a synthetic `sorry`; otherwise, in the source's order, `getOptions` (a warning raised
/// to an error under `warningAsError`), `getRef` (`replaceRef ref`), `getFileMap`,
/// `addMessageContext msgData.appendDescriptionWidgetIfNamed`, `getFileName`, then
/// `logMessage`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.logAt", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8), red_arg_boxed, repr(x7 = u8))]
pub fn log_at(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    r: Syntax,
    msg: MessageData,
    severity: lean_types::lean::message::MessageSeverity,
    is_silent: bool,
) -> Obj {
    use lean_types::lean::message::MessageSeverity as S;
    let d = Dict::new(&monad);
    if severity == S::Error && crate::data::vocab::message::message_has_synthetic_sorry(msg.clone())
    {
        return d.pure(Obj::boxed(0));
    }
    // caps: monad, mlog, ctx, ref, msg
    let caps = vec![
        d.inst(),
        mlog.clone().into_obj(),
        ctx.into_obj(),
        r.into_obj(),
        msg.into_obj(),
    ];
    // `getOptions`: unboxed closure on <= v4.35, field 0 of 2-field ctor on >= v4.36.
    let get_options = {
        use lean_types::lean::data::options::MonadOptionsApi as _;
        opts.get_options().clone()
    };
    d.bind_with(get_options, caps, move |c, o| {
        use lean_types::lean::data::options::OptionApi as _;
        let o = lean_types::lean::data::options::Options::from_obj(o);
        let w = crate::lean_globals::lean::log::WARNING_AS_ERROR.get();
        let severity = if severity == S::Warning
            && crate::data::data::options::option_get_bool(o, w.name().clone(), w.def_value().get())
        {
            S::Error
        } else {
            severity
        };
        let d = Dict::of(&c[0]);
        let mlog = MonadLog::<Obj>::from_obj(c[1].clone());
        d.bind_with(field(&mlog, 1), c.to_vec(), move |c, cur| {
            let r = slean_init::core_data::init::prelude::replace_ref(
                Syntax::cast_ref(&c[3]),
                &Syntax::from_obj(cur),
            );
            let pos = match slean_init::core_data::init::prelude::syntax_get_pos_q(&r, false).get()
            {
                Some(p) => p.clone(),
                None => PosRaw::from_obj(lean_obj::Nat::small(0).into_obj()),
            };
            let end_pos = match slean_init::core_data::init::prelude::syntax_get_tail_pos_q(
                &r, false,
            )
            .get()
            {
                Some(p) => p.clone(),
                None => pos.clone(),
            };
            let d = Dict::of(&c[0]);
            let mlog = MonadLog::<Obj>::from_obj(c[1].clone());
            // caps: monad, mlog, ctx, msg, pos, endPos
            let caps = vec![
                c[0].clone(),
                c[1].clone(),
                c[2].clone(),
                c[4].clone(),
                pos.into_obj(),
                end_pos.into_obj(),
            ];
            d.bind_with(field(&mlog, 0), caps, move |c, fm| {
                let d = Dict::of(&c[0]);
                let msg = crate::env::log::append_description_widget_if_named(
                    MessageData::from_obj(c[3].clone()),
                );
                // `addMessageContext`: a one-field class is its method
                let with_ctx = lean_obj::closure::Closure::cast_ref(&c[2]).apply1(msg.into_obj());
                // caps: monad, mlog, pos, endPos, fileMap
                let caps = vec![c[0].clone(), c[1].clone(), c[4].clone(), c[5].clone(), fm];
                d.bind_with(with_ctx, caps, move |c, msg| {
                    let d = Dict::of(&c[0]);
                    let mlog = MonadLog::<Obj>::from_obj(c[1].clone());
                    let mut caps = c.to_vec();
                    caps.push(msg);
                    d.bind_with(field(&mlog, 2), caps, move |c, file_name| {
                        use lean_types::lean::message::{BaseMessage, BaseMessageApi as _};
                        let fm = lean_types::lean::data::position::FileMap::from_obj(c[4].clone());
                        let to_pos = |p: &Obj| {
                            crate::data::data::position::to_position(
                                fm.clone(),
                                PosRaw::cast_ref(p),
                            )
                        };
                        let m = BaseMessage::<MessageData>::mk(
                            LString::from_obj(file_name),
                            to_pos(&c[2]),
                            lean_types::Option::some(to_pos(&c[3])),
                            false,
                            severity,
                            is_silent,
                            LString::new(""),
                            MessageData::from_obj(c[5].clone()),
                        );
                        let mlog = MonadLog::<Obj>::from_obj(c[1].clone());
                        lean_obj::closure::Closure::from_obj(field(&mlog, 4)).apply1(m.into_obj())
                    })
                })
            })
        })
    })
}

/// `log msgData severity isSilent` (src/Lean/Log.lean), monad-generic: `logAt (← getRef) msgData
/// severity isSilent`.
#[lean_obj::lean_export("Lean.log", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7), red_arg_boxed, repr(x6 = u8))]
pub fn log(
    monad: Monad<Obj>,
    mlog: MonadLog<Obj>,
    ctx: AddMessageContext<Obj>,
    opts: MonadOptions<Obj>,
    msg: MessageData,
    severity: lean_types::lean::message::MessageSeverity,
    is_silent: bool,
) -> Obj {
    let d = Dict::new(&monad);
    let caps = vec![
        d.inst(),
        mlog.clone().into_obj(),
        ctx.into_obj(),
        opts.into_obj(),
        msg.into_obj(),
    ];
    d.bind_with(field(&mlog, 1), caps, move |c, r| {
        log_at(
            Monad::from_obj(c[0].clone()),
            MonadLog::from_obj(c[1].clone()),
            AddMessageContext::from_obj(c[2].clone()),
            MonadOptions::from_obj(c[3].clone()),
            Syntax::from_obj(r),
            MessageData::from_obj(c[4].clone()),
            severity,
            is_silent,
        )
    })
}

// `MessageData.appendDescriptionWidgetIfNamed` (src/Lean/Log.lean, private): `logAt`'s step that
// gives a named error its error-description widget.

lean_obj::import! {
    pap fn description_widget_props(json: Obj) -> lean_obj::closure::Closure =
        "l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed___lam__0" / 2;
}

/// `"find/?domain=" ++ errorExplanationManualDomain ++ "&name="` (the compiled closed terms).
static FIND_PREFIX: lean_obj::LeanLazy<LString> = lean_obj::LeanLazy::new(|| {
    let mut s = String::from("find/?domain=");
    s.push_str(
        crate::lean_globals::lean::doc_string::links::ERROR_EXPLANATION_MANUAL_DOMAIN
            .get()
            .as_str(),
    );
    s.push_str("&name=");
    LString::new(&s)
});
/// ``errorDescriptionWidget``.
static WIDGET_ID: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| crate::core::rt::names::name(&["Lean", "errorDescriptionWidget"]));
static CODE_KEY: lean_obj::LeanLazy<LString> = lean_obj::LeanLazy::new(|| LString::new("code"));
static URL_KEY: lean_obj::LeanLazy<LString> =
    lean_obj::LeanLazy::new(|| LString::new("explanationUrl"));

/// `msg.appendDescriptionWidgetIfNamed`: for a named error (`msg.stripNestedTags.errorName?`),
/// `msg.composePreservingKind (.ofWidget inst .nil)`, `inst` the `errorDescriptionWidget` with
/// the error's code and the manual's explanation URL as its props; other messages unchanged.
#[lean_obj::lean_export("_private.Lean.Log.0.Lean.MessageData.appendDescriptionWidgetIfNamed")]
pub fn append_description_widget_if_named(msg: MessageData) -> MessageData {
    use crate::data::vocab::message as vm;
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    use lean_types::lean::widget::types::{
        Module, ModuleApi as _, WidgetInstance, WidgetInstanceApi as _,
    };
    let Some(error_name) = vm::message_data_error_name_q(&vm::strip_nested_tags(msg.clone()))
        .get()
        .cloned()
    else {
        return msg;
    };
    // v4.36 ports the constant (generated); other versions read the compiled original's.
    let javascript_hash = {
        lean_obj::global! {
            pub static ERROR_DESCRIPTION_WIDGET: Obj = "l_Lean_errorDescriptionWidget";
        }
        Module::cast_ref(ERROR_DESCRIPTION_WIDGET.get()).javascript_hash()
    };
    let code = slean_init::core_data::init::data::to_string::name::name_to_string(error_name, true);
    let mut url = String::from(
        crate::lean_globals::lean::doc_string::links::MANUAL_ROOT
            .get()
            .as_str(),
    );
    url.push_str(FIND_PREFIX.get().as_str());
    url.push_str(code.as_str());
    let props = crate::data::data::json::mk_obj(&lean_types::List::from_vec(vec![
        lean_types::Prod::new(CODE_KEY.get().clone(), Json::str(code)),
        lean_types::Prod::new(URL_KEY.get().clone(), Json::str(LString::new(&url))),
    ]));
    let inst = WidgetInstance::mk(
        WIDGET_ID.get().clone(),
        javascript_hash,
        description_widget_props(props.into_obj()).into_obj(),
    );
    vm::compose_preserving_kind(
        msg,
        MessageData::of_widget(inst, crate::data::vocab::message_inline::insts::nil()),
    )
}

/// `appendDescriptionWidgetIfNamed`'s props, `return json` in `StateM RpcObjectStore`:
/// `fun s => (json, s)`.
#[lean_obj::lean_export(
    "_private.Lean.Log.0.Lean.MessageData.appendDescriptionWidgetIfNamed._lam_0"
)]
pub fn append_description_widget_if_named_lam_0(json: Obj, s: Obj) -> Obj {
    lean_types::Prod::new(json, s).into_obj()
}

// `instMonadLogOfMonadLift` (src/Lean/Log.lean): `MonadLog` through a `MonadLift`.

lean_obj::import! {
    pap fn log_lift_lam(log_message: Obj, lift: Obj) -> lean_obj::closure::Closure =
        "l_Lean_instMonadLogOfMonadLift___redArg___lam__0" / 3;
}

/// `instMonadLogOfMonadLift` (`[MonadLift m n] [MonadLog m] : MonadLog n`): `getFileMap`,
/// `getRef`, `getFileName` and `hasErrors` lifted (`liftM`), `logMessage msg` as `liftM
/// (logMessage msg)`.
#[lean_obj::lean_export("Lean.instMonadLogOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_log_of_monad_lift(
    lift: lean_types::init::prelude::MonadLift<Obj>,
    inst: MonadLog<Obj>,
) -> MonadLog<Obj> {
    let lift = lift.into_obj();
    use lean_types::lean::data::position::MonadFileMap;
    use lean_types::lean::log::MonadLogApi as _;
    let l = lean_obj::closure::Closure::cast_ref(&lift);
    let up = |x: Obj| l.apply2(Obj::boxed(0), x);
    let file_map = MonadFileMap::<Obj>::from_obj(up(inst.to_monad_file_map().clone().into_obj()));
    MonadLog::mk(
        file_map,
        up(inst.get_ref().clone()),
        up(inst.get_file_name().clone()),
        up(inst.has_errors().clone()),
        log_lift_lam(inst.log_message().clone(), lift.clone()).into_obj(),
    )
}

/// `instMonadLogOfMonadLift`'s `logMessage msg`: `liftM (logMessage msg)`.
#[lean_obj::lean_export("Lean.instMonadLogOfMonadLift._redArg._lam_0")]
pub fn inst_monad_log_of_monad_lift_lam_0(log_message: Obj, lift: Obj, msg: Obj) -> Obj {
    let x = lean_obj::closure::Closure::cast_ref(&log_message).apply1(msg);
    lean_obj::closure::Closure::cast_ref(&lift).apply2(Obj::boxed(0), x)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, s};
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.errorDescriptionWidget", module = "Lean.Log")] pub c_l_lean_errordescriptionwidget "Lean.errorDescriptionWidget" = {
        let v625_x_1 = 14043757810349425459u64;
        let v625_x_2 = s("\nimport { createElement } from 'react';\n\nexport default function ({ code, explanationUrl }) {\n  const sansText = { fontFamily: 'var(--vscode-font-family)' }\n\n  const codeSpan = createElement('span', {}, [\n    createElement('span', { style: sansText }, 'Error code: '), code])\n  const brSpan = createElement('span', {}, '\\n')\n  const linkSpan = createElement('span', { style: sansText },\n    createElement('a', { href: explanationUrl, target: '_blank', rel: 'noreferrer noopener' },\n      'View explanation'))\n\n  const all = createElement('div', { style: { marginTop: '1em' } }, [codeSpan, brSpan, linkSpan])\n  return all\n}");
        ctor(0, [v625_x_2.clone()], 8).u64(0, v625_x_1).finish()
    } }
}
