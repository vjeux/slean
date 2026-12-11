//! Lean/Exception.lean: `Exception.hasSyntheticSorry`.

use lean_types::init::data::format::basic::FormatApi;
use lean_types::init::prelude::SyntaxApi;
use lean_types::lean::exception::{Exception, ExceptionView};

/// `Exception.hasSyntheticSorry ex`: an error whose message has a synthetic `sorry` (an error
/// already reported elsewhere).
pub fn has_synthetic_sorry(ex: Exception) -> bool {
    match ex.view() {
        ExceptionView::Error { msg, .. } => {
            slean_data::vocab::message::message_has_synthetic_sorry(msg.clone())
        }
        _ => false,
    }
}

/// `Exception.toMessageData ex`: an internal exception as `internal exception #i`.
pub fn to_message_data(ex: Exception) -> lean_types::lean::message::MessageData {
    use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
    match ex.view() {
        ExceptionView::Error { msg, .. } => msg.clone(),
        ExceptionView::Internal { id, .. } => slean_data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(lean_obj::LString::new(&format!(
                "internal exception #{}",
                id.idx()
            ))),
        ),
        _ => unreachable!(),
    }
}
/// `Exception.getRef ex`: no position for an internal exception.
pub fn get_ref(ex: &Exception) -> lean_types::init::prelude::Syntax {
    match ex.view() {
        ExceptionView::Error { r#ref, .. } => r#ref.clone(),
        _ => lean_types::init::prelude::Syntax::missing(),
    }
}
/// `Exception.isInterrupt ex`.
pub fn is_interrupt(ex: &Exception) -> bool {
    use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
    match ex.view() {
        ExceptionView::Internal { id, .. } => {
            id.idx()
                == lean_calls::lean::exception::INTERRUPT_EXCEPTION_ID
                    .get()
                    .idx()
        }
        _ => false,
    }
}
/// `Exception.isMaxRecDepth ex`: an error whose message (without nested tags) has kind
/// `runtime.maxRecDepth`.
pub fn is_max_rec_depth(ex: Exception) -> bool {
    let ex = &ex;
    match ex.view() {
        ExceptionView::Error { msg, .. } => {
            let m = slean_data::vocab::message::strip_nested_tags(msg.clone());
            slean_data::vocab::message::kind(&m)
                == slean_data::data::options::name("runtime.maxRecDepth")
        }
        _ => false,
    }
}

// ----- `instAddErrorMessageContextOfAddMessageContextOfMonad` -----

/// The instance's `pure (ref, msg)` continuation (`_lam_0`, given `ref` and `pure`).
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
pub fn throw_interrupt_exception(
    _monad: &lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    _opts: &lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
) -> lean_obj::Obj {
    use lean_obj::Value;
    let inst = inst.into_obj();
    use lean_types::lean::exception::ExceptionApi;
    let ex = lean_types::lean::exception::Exception::internal(
        lean_calls::lean::exception::INTERRUPT_EXCEPTION_ID
            .get()
            .clone(),
        // `{}`: an empty `KVMap` (its entry list `[]`)
        lean_types::lean::data::kv_map::KVMap::from_obj(lean_obj::Obj::boxed(0)),
    );
    // `MonadError m`'s `toMonadExceptOf.throw`
    let of = inst
        .ctor()
        .expect("MonadError: a structure")
        .field(0)
        .clone();
    let throw = of
        .ctor()
        .expect("MonadExceptOf: a structure")
        .field(0)
        .clone();
    lean_obj::closure::Closure::from_obj(throw).apply2(lean_obj::Obj::boxed(0), ex.into_obj())
}
