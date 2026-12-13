//! Port of Lean v4.36.0's `src/Lean/Elab/Exception.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the elaborator's internal exceptions. The exception ids are registered by the module's
//! initializer (Lean's); the `[MonadExcept…]` throwers apply their instance's `throw`.

use lean_obj::closure::Closure;
use lean_obj::{LString, LeanLazy, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Monad, MonadExcept, MonadExceptOf, Name, PosRaw};
use lean_types::lean::data::kv_map::DataValue;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::exception::{Exception, ExceptionView, MonadError};
use lean_types::lean::internal_exception_id::InternalExceptionId;
use lean_types::lean::message::{BaseMessage, MessageData, MessageSeverity};
use lean_types::prelude::*;

/// The derived `BEq InternalExceptionId`: equal indices.
fn same_id(a: &InternalExceptionId, b: &InternalExceptionId) -> bool {
    a.idx() == b.idx()
}

/// `throw ex` through a `MonadExcept(Of)` instance's `throw` field (`α` erased).
fn throw_with(throw: &Obj, ex: Exception) -> Obj {
    Closure::cast_ref(throw).apply2(Obj::boxed(0), ex.into_obj())
}

/// `Exception.internal id` (no extra data).
pub fn internal(id: &InternalExceptionId) -> Exception {
    Exception::internal(
        id.clone(),
        slean_data::lean_globals::lean::data::kv_map::EMPTY
            .get()
            .clone(),
    )
}

/// `Exception.internal abortTermExceptionId`: what `throwAbortTerm` throws.
pub fn abort_term_exception() -> Exception {
    internal(crate::lean_globals::lean::elab::exception::ABORT_TERM_EXCEPTION_ID.get())
}

/// `Exception.internal postponeExceptionId`: what `throwPostpone` throws.
pub fn postpone_exception() -> Exception {
    internal(crate::lean_globals::lean::elab::exception::POSTPONE_EXCEPTION_ID.get())
}

/// `throwPostpone := throw $ Exception.internal postponeExceptionId`
pub fn throw_postpone(inst: MonadExceptOf<Obj>) -> Obj {
    throw_with(
        inst.throw(),
        internal(crate::lean_globals::lean::elab::exception::POSTPONE_EXCEPTION_ID.get()),
    )
}

/// `throwUnsupportedSyntax := throw $ Exception.internal unsupportedSyntaxExceptionId`
pub fn throw_unsupported_syntax(inst: MonadExceptOf<Obj>) -> Obj {
    throw_with(
        inst.throw(),
        internal(crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID.get()),
    )
}

static ILL_FORMED_SYNTAX: LeanLazy<MessageData> = LeanLazy::new(|| {
    slean_data::vocab::message_format::string_to_message_data_port(LString::new(
        "ill-formed syntax",
    ))
});

/// `throwIllFormedSyntax := throwError "ill-formed syntax"`
pub fn throw_ill_formed_syntax(monad: Monad<Obj>, error: MonadError<Obj>) -> Obj {
    slean_env::exception::throw_error(monad, error, ILL_FORMED_SYNTAX.get().clone())
}

static LOCAL_ID: LeanLazy<Name> =
    LeanLazy::new(|| Name::str(Name::anonymous(), LString::new("localId")));
static X: LeanLazy<Name> = LeanLazy::new(|| Name::str(Name::anonymous(), LString::new("x")));

/// `throwAutoBoundImplicitLocal n := throw $ Exception.internal autoBoundImplicitExceptionId <|
/// KVMap.empty.insert `localId n`
pub fn throw_auto_bound_implicit_local(inst: MonadExceptOf<Obj>, n: Name) -> Obj {
    let extra = slean_data::data::kv_map::insert(
        slean_data::lean_globals::lean::data::kv_map::EMPTY
            .get()
            .clone(),
        LOCAL_ID.get().clone(),
        DataValue::of_name(n),
    );
    let ex = Exception::internal(
        crate::lean_globals::lean::elab::exception::AUTO_BOUND_IMPLICIT_EXCEPTION_ID
            .get()
            .clone(),
        extra,
    );
    throw_with(inst.throw(), ex)
}

/// `isAutoBoundImplicitLocalException? ex`: the local's name of an auto-bound-implicit exception.
pub fn is_auto_bound_implicit_local_exception_q(ex: &Exception) -> LOption<Name> {
    match ex.view() {
        ExceptionView::Internal { id, extra }
            if same_id(
                id,
                crate::lean_globals::lean::elab::exception::AUTO_BOUND_IMPLICIT_EXCEPTION_ID.get(),
            ) =>
        {
            LOption::some(slean_data::data::kv_map::get_name(
                extra,
                LOCAL_ID.get(),
                X.get(),
            ))
        }
        _ => LOption::none(),
    }
}

static UNIVERSE_LEVEL_NAMED: LeanLazy<MessageData> = LeanLazy::new(|| {
    slean_data::vocab::message_format::string_to_message_data_port(LString::new(
        "a universe level named `",
    ))
});
static ALREADY_DECLARED: LeanLazy<MessageData> = LeanLazy::new(|| {
    slean_data::vocab::message_format::string_to_message_data_port(LString::new(
        "` has already been declared",
    ))
});

/// The message of `throwAlreadyDeclaredUniverseLevel u`.
pub(crate) fn already_declared_universe_level_msg(u: Name) -> MessageData {
    MessageData::compose(
        MessageData::compose(
            UNIVERSE_LEVEL_NAMED.get().clone(),
            slean_data::vocab::message::message_of_name(u),
        ),
        ALREADY_DECLARED.get().clone(),
    )
}

/// `throwAlreadyDeclaredUniverseLevel u := throwError "a universe level named `{u}` has already
/// been declared"`
pub fn throw_already_declared_universe_level(
    monad: Monad<Obj>,
    error: MonadError<Obj>,
    u: Name,
) -> Obj {
    let msg = MessageData::compose(
        MessageData::compose(
            UNIVERSE_LEVEL_NAMED.get().clone(),
            slean_data::vocab::message::message_of_name(u),
        ),
        ALREADY_DECLARED.get().clone(),
    );
    slean_env::exception::throw_error(monad, error, msg)
}

/// `throwAbortCommand := throw <| Exception.internal abortCommandExceptionId`
pub fn throw_abort_command(inst: MonadExcept<Obj>) -> Obj {
    throw_with(
        inst.throw(),
        internal(crate::lean_globals::lean::elab::exception::ABORT_COMMAND_EXCEPTION_ID.get()),
    )
}

/// `throwAbortTerm := throw <| Exception.internal abortTermExceptionId`
pub fn throw_abort_term(inst: MonadExcept<Obj>) -> Obj {
    throw_with(
        inst.throw(),
        internal(crate::lean_globals::lean::elab::exception::ABORT_TERM_EXCEPTION_ID.get()),
    )
}

/// `throwAbortTactic := throw <| Exception.internal abortTacticExceptionId`
pub fn throw_abort_tactic(inst: MonadExcept<Obj>) -> Obj {
    throw_with(
        inst.throw(),
        internal(crate::lean_globals::lean::elab::exception::ABORT_TACTIC_EXCEPTION_ID.get()),
    )
}

/// `isAbortTacticException ex`
pub fn is_abort_tactic_exception(ex: &Exception) -> bool {
    match ex.view() {
        ExceptionView::Internal { id, .. } => same_id(
            id,
            crate::lean_globals::lean::elab::exception::ABORT_TACTIC_EXCEPTION_ID.get(),
        ),
        _ => false,
    }
}

/// `isAbortExceptionId id`: one of the abort exceptions (command, term, tactic).
pub fn is_abort_exception_id(id: &InternalExceptionId) -> bool {
    same_id(
        id,
        crate::lean_globals::lean::elab::exception::ABORT_COMMAND_EXCEPTION_ID.get(),
    ) || same_id(
        id,
        crate::lean_globals::lean::elab::exception::ABORT_TERM_EXCEPTION_ID.get(),
    ) || same_id(
        id,
        crate::lean_globals::lean::elab::exception::ABORT_TACTIC_EXCEPTION_ID.get(),
    )
}

/// `isAbortException ex`
pub fn is_abort_exception(ex: &Exception) -> bool {
    match ex.view() {
        ExceptionView::Internal { id, .. } => is_abort_exception_id(id),
        _ => false,
    }
}

/// `mkMessageCore fileName fileMap data severity pos endPos`: positions from the file map.
pub fn mk_message_core(
    file_name: LString,
    file_map: FileMap,
    data: MessageData,
    severity: MessageSeverity,
    pos: &PosRaw,
    end_pos: &PosRaw,
) -> BaseMessage<MessageData> {
    let pos = slean_data::data::position::to_position(file_map.clone(), pos);
    let end_pos = slean_data::data::position::to_position(file_map, end_pos);
    BaseMessage::mk(
        file_name,
        pos,
        LOption::some(end_pos),
        false,
        severity,
        false,
        LString::new(""),
        data,
    )
}

/// Whether `ex` is `Exception.internal postponeExceptionId`.
pub fn is_postpone_exception(ex: &Exception) -> bool {
    matches!(ex.view(), ExceptionView::Internal { id, .. } if same_id(id, crate::lean_globals::lean::elab::exception::POSTPONE_EXCEPTION_ID.get()))
}

/// `Exception.internal abortCommandExceptionId`: what `throwAbortCommand` throws.
pub fn abort_command_exception() -> Exception {
    internal(crate::lean_globals::lean::elab::exception::ABORT_COMMAND_EXCEPTION_ID.get())
}

/// Whether `ex` is `Exception.internal unsupportedSyntaxExceptionId`.
pub fn is_unsupported_syntax_exception(ex: &Exception) -> bool {
    matches!(ex.view(), ExceptionView::Internal { id, .. } if same_id(id, crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID.get()))
}

/// Whether `ex` is `Exception.internal abortTermExceptionId`.
pub fn is_abort_term_exception(ex: &Exception) -> bool {
    matches!(ex.view(), ExceptionView::Internal { id, .. } if same_id(id, crate::lean_globals::lean::elab::exception::ABORT_TERM_EXCEPTION_ID.get()))
}

/// `Exception.internal unsupportedSyntaxExceptionId`: what `throwUnsupportedSyntax` throws.
pub fn unsupported_syntax_exception() -> Exception {
    internal(crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID.get())
}

/// The exception `throwAutoBoundImplicitLocal n` throws.
pub fn auto_bound_implicit_local_exception(n: Name) -> Exception {
    let extra = slean_data::data::kv_map::insert(
        slean_data::lean_globals::lean::data::kv_map::EMPTY
            .get()
            .clone(),
        LOCAL_ID.get().clone(),
        DataValue::of_name(n),
    );
    Exception::internal(
        crate::lean_globals::lean::elab::exception::AUTO_BOUND_IMPLICIT_EXCEPTION_ID
            .get()
            .clone(),
        extra,
    )
}

// ---------------------------------------------------------------------------------------------
// Startup code: the `builtin_initialize`d exception ids' `initFn`s (each
// `registerInternalExceptionId name`), in the module's order.

type InitIoError = lean_types::init::system::io_error::Error;
type InitResult = Result<lean_types::lean::internal_exception_id::InternalExceptionId, InitIoError>;

fn register(name: &str) -> InitResult {
    slean_env::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(slean_core::rt::names::name(&[name])).into_inner(),
    )
}

/// `builtin_initialize postponeExceptionId ← registerInternalExceptionId `postpone`: its `initFn`.
pub fn init_fn_postpone_exception_id() -> InitResult {
    register("postpone")
}

/// `builtin_initialize unsupportedSyntaxExceptionId ← registerInternalExceptionId
/// `unsupportedSyntax`: its `initFn`.
pub fn init_fn_unsupported_syntax_exception_id() -> InitResult {
    register("unsupportedSyntax")
}

/// `builtin_initialize abortCommandExceptionId ← registerInternalExceptionId `abortCommandElab`:
/// its `initFn`.
pub fn init_fn_abort_command_exception_id() -> InitResult {
    register("abortCommandElab")
}

/// `builtin_initialize abortTermExceptionId ← registerInternalExceptionId `abortTermElab`: its
/// `initFn`.
pub fn init_fn_abort_term_exception_id() -> InitResult {
    register("abortTermElab")
}

/// `builtin_initialize abortTacticExceptionId ← registerInternalExceptionId `abortTactic`: its
/// `initFn`.
pub fn init_fn_abort_tactic_exception_id() -> InitResult {
    register("abortTactic")
}

/// `builtin_initialize autoBoundImplicitExceptionId ← registerInternalExceptionId
/// `autoBoundImplicit`: its `initFn`.
pub fn init_fn_auto_bound_implicit_exception_id() -> InitResult {
    register("autoBoundImplicit")
}
