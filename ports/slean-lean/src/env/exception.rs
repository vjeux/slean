//! Lean/Exception.lean: `Exception.hasSyntheticSorry`.

use lean_types::init::data::format::basic::FormatApi;
use lean_types::init::prelude::SyntaxApi;
use lean_types::lean::exception::{Exception, ExceptionView};

/// `Exception.hasSyntheticSorry ex`: an error whose message has a synthetic `sorry` (an error
/// already reported elsewhere).
#[lean_obj::lean_export("Lean.Exception.hasSyntheticSorry", boxed)]
pub fn has_synthetic_sorry(ex: Exception) -> bool {
    match ex.view() {
        ExceptionView::Error { msg, .. } => {
            crate::data::vocab::message::message_has_synthetic_sorry(msg.clone())
        }
        _ => false,
    }
}

/// `Exception.toMessageData ex`: an internal exception as `internal exception #i`.
#[lean_obj::lean_export("Lean.Exception.toMessageData")]
pub fn to_message_data(ex: Exception) -> lean_types::lean::message::MessageData {
    use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
    match ex.view() {
        ExceptionView::Error { msg, .. } => msg.clone(),
        ExceptionView::Internal { id, .. } => crate::data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(lean_obj::LString::new(&format!(
                "internal exception #{}",
                id.idx()
            ))),
        ),
        _ => unreachable!(),
    }
}
/// `Exception.getRef ex`: no position for an internal exception.
#[lean_obj::lean_export("Lean.Exception.getRef", boxed)]
pub fn get_ref(ex: &Exception) -> lean_types::init::prelude::Syntax {
    match ex.view() {
        ExceptionView::Error { r#ref, .. } => r#ref.clone(),
        _ => lean_types::init::prelude::Syntax::missing(),
    }
}
/// `Exception.isInterrupt ex`.
#[lean_obj::lean_export("Lean.Exception.isInterrupt", boxed)]
pub fn is_interrupt(ex: &Exception) -> bool {
    use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
    match ex.view() {
        ExceptionView::Internal { id, .. } => {
            id.idx()
                == crate::lean_globals::lean::exception::INTERRUPT_EXCEPTION_ID
                    .get()
                    .idx()
        }
        _ => false,
    }
}
/// `Exception.isMaxRecDepth ex`: an error whose message (without nested tags) has kind
/// `runtime.maxRecDepth`.
#[lean_obj::lean_export("Lean.Exception.isMaxRecDepth", boxed)]
pub fn is_max_rec_depth(ex: Exception) -> bool {
    let ex = &ex;
    match ex.view() {
        ExceptionView::Error { msg, .. } => {
            let m = crate::data::vocab::message::strip_nested_tags(msg.clone());
            crate::data::vocab::message::kind(&m)
                == crate::data::data::options::name("runtime.maxRecDepth")
        }
        _ => false,
    }
}

// ----- `instAddErrorMessageContextOfAddMessageContextOfMonad` -----

/// The instance's `pure (ref, msg)` continuation (`_lam_0`, given `ref` and `pure`).
#[lean_obj::lean_export("Lean.instAddErrorMessageContextOfAddMessageContextOfMonad._redArg._lam_0")]
pub fn inst_add_error_message_context_lam_0(
    r: lean_obj::Obj,
    pure: lean_obj::Obj,
    msg: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value;
    use lean_types::ProdApi;
    let pair = lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::new(r, msg).into_obj();
    lean_obj::closure::Closure::cast_ref(&pure).apply2(lean_obj::Obj::boxed(0), pair)
}

/// The instance's `add ref msg` (`_lam_1`, given `pure`, `addMessageContext` and `bind`): `do let
/// msg ← addMessageContext msg; pure (ref, msg)`.
#[lean_obj::lean_export("Lean.instAddErrorMessageContextOfAddMessageContextOfMonad._redArg._lam_1")]
pub fn inst_add_error_message_context_lam_1(
    pure: lean_obj::Obj,
    add_message_context: lean_obj::Obj,
    bind: lean_obj::Obj,
    r: lean_obj::Obj,
    msg: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value;
    let k = inst_add_error_message_context_lam_0_pap(r, pure);
    let x = lean_obj::closure::Closure::cast_ref(&add_message_context).apply1(msg);
    lean_obj::closure::Closure::cast_ref(&bind).apply4(
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        x,
        k.into_obj(),
    )
}

lean_obj::import! {
    pap fn inst_add_error_message_context_lam_0_pap(r: lean_obj::Obj, pure: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg___lam__0" / 3;
    pap fn inst_add_error_message_context_lam_1_pap(pure: lean_obj::Obj, add: lean_obj::Obj, bind: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg___lam__1" / 5;
}

/// `instAddErrorMessageContextOfAddMessageContextOfMonad`: `add ref msg` adds the message
/// context, then pairs it with `ref`.
#[lean_obj::lean_export("Lean.instAddErrorMessageContextOfAddMessageContextOfMonad", erased = [0], red_arg(x1, x2))]
pub fn inst_add_error_message_context(
    add_message_context: lean_types::lean::message::AddMessageContext<lean_obj::Obj>,
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
) -> lean_types::lean::exception::AddErrorMessageContext<lean_obj::Obj> {
    use lean_obj::Value;
    use lean_types::lean::message::AddMessageContextApi;
    use lean_types::prelude::*;
    let pure = monad.to_applicative().to_pure().pure().clone();
    let bind = monad.to_bind().bind().clone();
    let add = add_message_context.add_message_context().clone();
    lean_types::lean::exception::AddErrorMessageContext::from_obj(
        inst_add_error_message_context_lam_1_pap(pure, add, bind).into_obj(),
    )
}

/// `throwInterruptException` (Lean source: src/Lean/Exception.lean): `throw (.internal
/// interruptExceptionId)` through the monad's `MonadError` instance.
#[lean_obj::lean_export("Lean.throwInterruptException", erased = [0, 1], boxed, red_arg(x3))]
pub fn throw_interrupt_exception(
    _monad: &lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    _opts: &lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
) -> lean_obj::Obj {
    use lean_obj::Value;
    use lean_types::lean::exception::ExceptionApi;
    let ex = lean_types::lean::exception::Exception::internal(
        crate::lean_globals::lean::exception::INTERRUPT_EXCEPTION_ID
            .get()
            .clone(),
        // `{}`: an empty `KVMap` (its entry list `[]`)
        lean_types::lean::data::kv_map::KVMap::from_obj(lean_obj::Obj::boxed(0)),
    );
    // `MonadError m`'s `toMonadExceptOf.throw`
    use lean_types::init::prelude::MonadExceptOfApi;
    use lean_types::lean::exception::MonadErrorApi;
    lean_obj::closure::Closure::cast_ref(inst.to_monad_except_of().throw())
        .apply2(lean_obj::Obj::boxed(0), ex.into_obj())
}

// ----- The `MonadError` throws (Lean source: src/Lean/Exception.lean), over any monad -----

/// `throw (.error ref msg)` through `inst`'s `MonadExceptOf Exception`.
fn throw_exception(
    inst: &lean_types::lean::exception::MonadError<lean_obj::Obj>,
    r#ref: lean_types::init::prelude::Syntax,
    msg: lean_types::lean::message::MessageData,
) -> lean_obj::Obj {
    use lean_obj::Value;
    use lean_types::init::prelude::MonadExceptOfApi;
    use lean_types::lean::exception::{ExceptionApi, MonadErrorApi};
    let ex = Exception::error(r#ref, msg);
    lean_obj::closure::Closure::cast_ref(inst.to_monad_except_of().throw())
        .apply2(lean_obj::Obj::boxed(0), ex.into_obj())
}

/// `let ref ← getRef; let (ref, msg) ← AddErrorMessageContext.add ref msg; throw <| .error ref msg`.
fn throw_with_context(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    msg: lean_types::lean::message::MessageData,
) -> lean_obj::Obj {
    use lean_obj::Value;
    use lean_types::init::prelude::MonadRefApi;
    use lean_types::lean::exception::{AddErrorMessageContextApi, MonadError, MonadErrorApi};
    let d = crate::data::monad::Dict::new(&monad);
    let get_ref = inst.to_monad_ref().get_ref().clone();
    d.bind_with(
        get_ref,
        vec![monad.into_obj(), inst.into_obj(), msg.into_obj()],
        |c, r| {
            let d = crate::data::monad::Dict::of(&c[0]);
            let inst = MonadError::<lean_obj::Obj>::cast_ref(&c[1]);
            let added =
                lean_obj::closure::Closure::cast_ref(inst.to_add_error_message_context().add())
                    .apply2(r, c[2].clone());
            d.bind_with(added, vec![c[1].clone()], |c, p| {
                use lean_types::ProdApi;
                let p = lean_types::Prod::<
                    lean_types::init::prelude::Syntax,
                    lean_types::lean::message::MessageData,
                >::from_obj(p);
                throw_exception(
                    MonadError::<lean_obj::Obj>::cast_ref(&c[0]),
                    p.fst().clone(),
                    p.snd().clone(),
                )
            })
        },
    )
}

/// `withRef ref x` through `inst`'s `MonadRef`.
fn with_ref(
    inst: &lean_types::lean::exception::MonadError<lean_obj::Obj>,
    r#ref: lean_types::init::prelude::Syntax,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value;
    use lean_types::init::prelude::MonadRefApi;
    use lean_types::lean::exception::MonadErrorApi;
    lean_obj::closure::Closure::cast_ref(inst.to_monad_ref().with_ref()).apply3(
        lean_obj::Obj::boxed(0),
        r#ref.into_obj(),
        x,
    )
}

/// `throwError msg`: the reference from `getRef`, the message's context added, thrown.
#[lean_obj::lean_export("Lean.throwError", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn throw_error(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    msg: lean_types::lean::message::MessageData,
) -> lean_obj::Obj {
    throw_with_context(monad, inst, msg)
}

/// `throwErrorAt ref msg`: `withRef ref <| throwError msg`.
#[lean_obj::lean_export("Lean.throwErrorAt", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn throw_error_at(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    r#ref: lean_types::init::prelude::Syntax,
    msg: lean_types::lean::message::MessageData,
) -> lean_obj::Obj {
    let x = throw_with_context(monad, inst.clone(), msg);
    with_ref(&inst, r#ref, x)
}

/// `throwNamedError name msg`: `throwError` of the message tagged with the error's name.
#[lean_obj::lean_export("Lean.throwNamedError", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn throw_named_error(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    name: lean_types::init::prelude::Name,
    msg: lean_types::lean::message::MessageData,
) -> lean_obj::Obj {
    let msg = crate::data::vocab::message::tag_with_error_name(msg, name);
    throw_with_context(monad, inst, msg)
}

/// `throwNamedErrorAt ref name msg`: `withRef ref <| throwNamedError name msg`.
#[lean_obj::lean_export("Lean.throwNamedErrorAt", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn throw_named_error_at(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    r#ref: lean_types::init::prelude::Syntax,
    name: lean_types::init::prelude::Name,
    msg: lean_types::lean::message::MessageData,
) -> lean_obj::Obj {
    let x = throw_named_error(monad, inst.clone(), name, msg);
    with_ref(&inst, r#ref, x)
}

/// `ofExcept x` (`[ToMessageData ε]`): `return a`, or `throwError (toMessageData e)`.
#[lean_obj::lean_export("Lean.ofExcept", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn of_except(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    to_message_data: lean_types::lean::message::ToMessageData<lean_obj::Obj>,
    x: lean_types::init::prelude::Except<lean_obj::Obj, lean_obj::Obj>,
) -> lean_obj::Obj {
    use lean_obj::Value;
    use lean_types::init::prelude::ExceptView;
    match x.view() {
        ExceptView::Ok { a0 } => crate::data::monad::Dict::new(&monad).pure(a0.clone()),
        ExceptView::Error { a0 } => {
            // `ToMessageData ε` is its one method
            let msg =
                lean_obj::closure::Closure::cast_ref(to_message_data.as_obj()).apply1(a0.clone());
            throw_with_context(
                monad,
                inst,
                lean_types::lean::message::MessageData::from_obj(msg),
            )
        }
    }
}

/// `throwKernelException ex`: an interrupt as `throwInterruptException`, any other kernel
/// exception as `throwError` of its message under the current options.
#[lean_obj::lean_export("Lean.throwKernelException", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn throw_kernel_exception(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    opts: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    ex: lean_types::lean::environment::Exception,
) -> lean_obj::Obj {
    use lean_obj::Value;
    use lean_types::lean::environment::ExceptionView as KernelExceptionView;
    let d = crate::data::monad::Dict::new(&monad);
    // `if ex matches .interrupted then throwInterruptException`
    let first = if matches!(ex.view(), KernelExceptionView::Interrupted) {
        throw_interrupt_exception(&monad, inst.clone(), &opts)
    } else {
        d.pure(lean_obj::Obj::boxed(0))
    };
    d.bind_with(
        first,
        vec![
            monad.into_obj(),
            inst.into_obj(),
            opts.into_obj(),
            ex.into_obj(),
        ],
        |c, _| {
            use lean_types::lean::data::options::MonadOptionsApi;
            let d = crate::data::monad::Dict::of(&c[0]);
            let opts =
                lean_types::lean::data::options::MonadOptions::<lean_obj::Obj>::cast_ref(&c[2]);
            d.bind_with(
                opts.get_options().clone(),
                vec![c[0].clone(), c[1].clone(), c[3].clone()],
                |c, o| {
                    let msg = crate::data::vocab::message_format::kernel_exception_to_message_data(
                        lean_types::lean::environment::Exception::from_obj(c[2].clone()),
                        lean_types::lean::data::options::Options::from_obj(o),
                    );
                    throw_with_context(
                        lean_types::init::prelude::Monad::from_obj(c[0].clone()),
                        lean_types::lean::exception::MonadError::from_obj(c[1].clone()),
                        msg,
                    )
                },
            )
        },
    )
}

/// `ofExceptKernelException x`: `return a`, or `throwKernelException e`.
#[lean_obj::lean_export("Lean.ofExceptKernelException", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn of_except_kernel_exception(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    opts: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    x: lean_types::init::prelude::Except<lean_types::lean::environment::Exception, lean_obj::Obj>,
) -> lean_obj::Obj {
    use lean_types::init::prelude::ExceptView;
    match x.view() {
        ExceptView::Ok { a0 } => crate::data::monad::Dict::new(&monad).pure(a0.clone()),
        ExceptView::Error { a0 } => throw_kernel_exception(monad, inst, opts, a0.clone()),
    }
}

/// `throwUnknownIdentifierAt ref msg declHint`: `throwErrorAt ref (← mkUnknownIdentifierMessage msg
/// declHint)`.
#[lean_obj::lean_export("Lean.throwUnknownIdentifierAt", erased = [0, 1], red_arg(x2, x3, x4, x5, x6, x7))]
pub fn throw_unknown_identifier_at(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    menv: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    r#ref: lean_types::init::prelude::Syntax,
    msg: lean_types::lean::message::MessageData,
    decl_hint: lean_types::init::prelude::Name,
) -> lean_obj::Obj {
    let d = crate::data::monad::Dict::new(&monad);
    let m = mk_unknown_identifier_message(monad.clone(), menv, &inst, msg, decl_hint);
    d.bind_with(
        m,
        vec![monad.into_obj(), inst.into_obj(), r#ref.into_obj()],
        |c, msg| {
            throw_error_at(
                lean_types::init::prelude::Monad::from_obj(c[0].clone()),
                lean_types::lean::exception::MonadError::from_obj(c[1].clone()),
                lean_types::init::prelude::Syntax::from_obj(c[2].clone()),
                lean_types::lean::message::MessageData::from_obj(msg),
            )
        },
    )
}

/// `throwUnknownConstantAt ref constName`: `throwUnknownIdentifierAt (declHint := constName) ref
/// m!"Unknown constant `{.ofConstName constName}`"`.
#[lean_obj::lean_export("Lean.throwUnknownConstantAt", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn throw_unknown_constant_at(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    menv: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    r#ref: lean_types::init::prelude::Syntax,
    const_name: lean_types::init::prelude::Name,
) -> lean_obj::Obj {
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let msg = MessageData::compose(
        MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new("Unknown constant `"),
            ),
            crate::data::vocab::message_format::of_const_name_port(const_name.clone(), false),
        ),
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
            "`",
        )),
    );
    throw_unknown_identifier_at(monad, menv, inst, r#ref, msg, const_name)
}

/// `throwUnknownConstant constName`: `throwUnknownConstantAt (← getRef) constName`.
#[lean_obj::lean_export("Lean.throwUnknownConstant", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn throw_unknown_constant(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    menv: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    const_name: lean_types::init::prelude::Name,
) -> lean_obj::Obj {
    use lean_types::init::prelude::MonadRefApi;
    use lean_types::lean::exception::MonadErrorApi;
    let d = crate::data::monad::Dict::new(&monad);
    let get_ref = inst.to_monad_ref().get_ref().clone();
    d.bind_with(
        get_ref,
        vec![
            monad.into_obj(),
            menv.into_obj(),
            inst.into_obj(),
            const_name.into_obj(),
        ],
        |c, r| {
            throw_unknown_constant_at(
                lean_types::init::prelude::Monad::from_obj(c[0].clone()),
                lean_types::lean::environment::MonadEnv::from_obj(c[1].clone()),
                lean_types::lean::exception::MonadError::from_obj(c[2].clone()),
                lean_types::init::prelude::Syntax::from_obj(r),
                lean_types::init::prelude::Name::from_obj(c[3].clone()),
            )
        },
    )
}

/// `throwMaxRecDepthAt ref`: `throw` of slean-core's `max_rec_depth_error ref` (`.error ref
/// (.tagged `runtime.maxRecDepth <| .ofFormat (.text maxRecDepthErrorMessage))`).
#[lean_obj::lean_export("Lean.throwMaxRecDepthAt", erased = [0, 1], red_arg(x2, x3))]
pub fn throw_max_rec_depth_at(
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    r#ref: lean_types::init::prelude::Syntax,
) -> lean_obj::Obj {
    use lean_obj::Value;
    use lean_types::init::prelude::MonadExceptOfApi;
    use lean_types::lean::exception::MonadErrorApi;
    let ex = crate::core::rt::core_m::max_rec_depth_error(r#ref);
    lean_obj::closure::Closure::cast_ref(inst.to_monad_except_of().throw())
        .apply2(lean_obj::Obj::boxed(0), ex.into_obj())
}

/// `mkUnknownIdentifierMessageCore msg declHint`: `msg`, with slean-core's note when `declHint` is
/// a declaration the exporting view hides (private, or imported privately).
#[lean_obj::lean_export("Lean.mkUnknownIdentifierMessageCore", erased = [0], boxed, red_arg(x1, x2, x4, x5))]
pub fn mk_unknown_identifier_message_core(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    menv: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    _inst: &lean_types::lean::exception::MonadError<lean_obj::Obj>,
    msg: lean_types::lean::message::MessageData,
    decl_hint: lean_types::init::prelude::Name,
) -> lean_obj::Obj {
    use lean_obj::Value;
    use lean_types::lean::environment::MonadEnvApi;
    let d = crate::data::monad::Dict::new(&monad);
    let get_env = menv.get_env().clone();
    d.bind_with(
        get_env,
        vec![monad.into_obj(), msg.into_obj(), decl_hint.into_obj()],
        |c, env| {
            let m = crate::core::rt::monad_env::mk_unknown_identifier_message_core(
                &lean_types::lean::environment::LeanEnvironment::from_obj(env),
                lean_types::lean::message::MessageData::from_obj(c[1].clone()),
                lean_types::init::prelude::Name::cast_ref(&c[2]),
            );
            crate::data::monad::Dict::new(lean_types::init::prelude::Monad::cast_ref(&c[0]))
                .pure(m.into_obj())
        },
    )
}

/// `mkUnknownIdentifierMessage msg declHint`: [`mk_unknown_identifier_message_core`]'s message,
/// tagged `unknownIdentifierMessageTag`.
#[lean_obj::lean_export("Lean.mkUnknownIdentifierMessage", erased = [0], boxed, red_arg(x1, x2, x4, x5))]
pub fn mk_unknown_identifier_message(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    menv: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    inst: &lean_types::lean::exception::MonadError<lean_obj::Obj>,
    msg: lean_types::lean::message::MessageData,
    decl_hint: lean_types::init::prelude::Name,
) -> lean_obj::Obj {
    use lean_obj::Value;
    let d = crate::data::monad::Dict::new(&monad);
    let m = mk_unknown_identifier_message_core(monad.clone(), menv, inst, msg, decl_hint);
    d.bind_with(m, vec![monad.into_obj()], |c, msg| {
        use lean_types::lean::message::MessageDataApi;
        let tagged = lean_types::lean::message::MessageData::tagged(
            lean_types::init::prelude::Name::from_obj(
                crate::env::globals::unknown_identifier_message_tag(),
            ),
            lean_types::lean::message::MessageData::from_obj(msg),
        );
        crate::data::monad::Dict::new(lean_types::init::prelude::Monad::cast_ref(&c[0]))
            .pure(tagged.into_obj())
    })
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.termThrowErrorAt____", module = "Lean.Exception")] pub c_l_lean_termthrowerrorat "Lean.termThrowErrorAt____" = {
        let x_1 = c_l_lean_termthrowerrorat_00_closed_11();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerrorat_00_closed_0 "Lean.termThrowErrorAt____._closed_0" = {
        let x_1 = s("termThrowErrorAt____");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerrorat_00_closed_1 "Lean.termThrowErrorAt____._closed_1" = {
        let x_1 = c_l_lean_termthrowerrorat_00_closed_0();
        let x_2 = c_l_lean_termthrowerror_00_closed_0();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerrorat_00_closed_10 "Lean.termThrowErrorAt____._closed_10" = {
        let x_1 = c_l_lean_termthrowerror_00_closed_15();
        let x_2 = c_l_lean_termthrowerrorat_00_closed_9();
        let x_3 = c_l_lean_termthrowerror_00_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerrorat_00_closed_11 "Lean.termThrowErrorAt____._closed_11" = {
        let x_1 = c_l_lean_termthrowerrorat_00_closed_10();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_termthrowerrorat_00_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerrorat_00_closed_2 "Lean.termThrowErrorAt____._closed_2" = {
        let x_1 = s("throwErrorAt ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerrorat_00_closed_3 "Lean.termThrowErrorAt____._closed_3" = {
        let x_1 = c_l_lean_termthrowerrorat_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerrorat_00_closed_4 "Lean.termThrowErrorAt____._closed_4" = {
        let x_1 = boxed(1024);
        let x_2 = c_l_lean_termthrowerror_00_closed_12();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerrorat_00_closed_5 "Lean.termThrowErrorAt____._closed_5" = {
        let x_1 = c_l_lean_termthrowerrorat_00_closed_4();
        let x_2 = c_l_lean_termthrowerrorat_00_closed_3();
        let x_3 = c_l_lean_termthrowerror_00_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerrorat_00_closed_6 "Lean.termThrowErrorAt____._closed_6" = {
        let x_1 = s("ppSpace");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerrorat_00_closed_7 "Lean.termThrowErrorAt____._closed_7" = {
        let x_1 = c_l_lean_termthrowerrorat_00_closed_6();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerrorat_00_closed_8 "Lean.termThrowErrorAt____._closed_8" = {
        let x_1 = c_l_lean_termthrowerrorat_00_closed_7();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerrorat_00_closed_9 "Lean.termThrowErrorAt____._closed_9" = {
        let x_1 = c_l_lean_termthrowerrorat_00_closed_8();
        let x_2 = c_l_lean_termthrowerrorat_00_closed_5();
        let x_3 = c_l_lean_termthrowerror_00_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.termThrowError__", module = "Lean.Exception")] pub c_l_lean_termthrowerror "Lean.termThrowError__" = {
        let x_1 = c_l_lean_termthrowerror_00_closed_17();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_0 "Lean.termThrowError__._closed_0" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_1 "Lean.termThrowError__._closed_1" = {
        let x_1 = s("termThrowError__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_10 "Lean.termThrowError__._closed_10" = {
        let x_1 = c_l_lean_termthrowerror_00_closed_9();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_11 "Lean.termThrowError__._closed_11" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_12 "Lean.termThrowError__._closed_12" = {
        let x_1 = c_l_lean_termthrowerror_00_closed_11();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_13 "Lean.termThrowError__._closed_13" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_termthrowerror_00_closed_12();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_14 "Lean.termThrowError__._closed_14" = {
        let x_1 = c_l_lean_termthrowerror_00_closed_13();
        let x_2 = c_l_lean_termthrowerror_00_closed_10();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_15 "Lean.termThrowError__._closed_15" = {
        let x_1 = c_l_lean_termthrowerror_00_closed_13();
        let x_2 = c_l_lean_termthrowerror_00_closed_14();
        let x_3 = c_l_lean_termthrowerror_00_closed_8();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_16 "Lean.termThrowError__._closed_16" = {
        let x_1 = c_l_lean_termthrowerror_00_closed_15();
        let x_2 = c_l_lean_termthrowerror_00_closed_6();
        let x_3 = c_l_lean_termthrowerror_00_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_17 "Lean.termThrowError__._closed_17" = {
        let x_1 = c_l_lean_termthrowerror_00_closed_16();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_termthrowerror_00_closed_2();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_2 "Lean.termThrowError__._closed_2" = {
        let x_1 = c_l_lean_termthrowerror_00_closed_1();
        let x_2 = c_l_lean_termthrowerror_00_closed_0();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_3 "Lean.termThrowError__._closed_3" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_4 "Lean.termThrowError__._closed_4" = {
        let x_1 = c_l_lean_termthrowerror_00_closed_3();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_5 "Lean.termThrowError__._closed_5" = {
        let x_1 = s("throwError ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_6 "Lean.termThrowError__._closed_6" = {
        let x_1 = c_l_lean_termthrowerror_00_closed_5();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_7 "Lean.termThrowError__._closed_7" = {
        let x_1 = s("orelse");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_8 "Lean.termThrowError__._closed_8" = {
        let x_1 = c_l_lean_termthrowerror_00_closed_7();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_termthrowerror_00_closed_9 "Lean.termThrowError__._closed_9" = {
        let x_1 = s("interpolatedStr");
        x_1
    } }
}
