//! `CoreM`'s dictionaries, built once (spec 002 FR16), and the generic declarations the pretty
//! printer's ports call on them (`throwError`, `getConstInfo`, `evalConst`), in place of the
//! call-site specializations compiled code calls, which the all-Rust binary does not have.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::{Exception, MonadError};
use lean_types::lean::message::MessageData;
use lean_types::monad::CoreM;

/// `CoreM`'s `MonadError`, a class abbreviation: its `MonadExceptOf Exception`, `MonadRef` and
/// `AddErrorMessageContext` (from `AddMessageContext` and `Monad`) instances.
static CORE_MONAD_ERROR: lean_obj::LeanLazy<MonadError<Obj>> = lean_obj::LeanLazy::new(|| {
    use lean_calls::lean::core_m as c;
    use lean_types::lean::exception::MonadErrorApi as _;
    MonadError::mk(
        c::INST_MONAD_EXCEPT_OF_EXCEPTION_CORE_M.get().clone(),
        c::INST_MONAD_REF_CORE_M.get().clone(),
        lean_calls::lean::exception::inst_add_error_message_context_of_add_message_context_of_monad::<
            Obj,
        >(
            c::INST_ADD_MESSAGE_CONTEXT_CORE_M.get().clone(),
            c::INST_MONAD_CORE_M.get().clone(),
        ),
    )
});

/// `CoreM`'s `MonadError`.
pub fn monad_error() -> MonadError<Obj> {
    CORE_MONAD_ERROR.get().clone()
}

/// A `CoreM` action run.
pub fn run(m: &mut CoreM<'_>, action: Obj) -> Result<Obj, Exception> {
    Closure::cast_ref(&action)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// `throwError msg` in `CoreM`.
pub fn throw_error(m: &mut CoreM<'_>, msg: MessageData) -> Result<Obj, Exception> {
    let action = lean_calls::lean::exception::throw_error::<Obj>(
        lean_calls::lean::core_m::INST_MONAD_CORE_M.get().clone(),
        monad_error(),
        msg,
    );
    run(m, action)
}

/// `getConstInfo c` in `CoreM`.
pub fn get_const_info(
    m: &mut CoreM<'_>,
    c: Name,
) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> {
    use lean_calls::lean::core_m as cm;
    let action = lean_calls::lean::monad_env::get_const_info::<Obj>(
        cm::INST_MONAD_CORE_M.get().clone(),
        cm::INST_MONAD_ENV_CORE_M.get().clone(),
        monad_error(),
        c,
    );
    run(m, action).map(lean_types::lean::declaration::ConstantInfo::from_obj)
}

/// `evalConst α c checkMeta` in `CoreM`.
pub fn eval_const(m: &mut CoreM<'_>, c: Name, check_meta: bool) -> Result<Obj, Exception> {
    use lean_calls::lean::core_m as cm;
    let action = lean_calls::lean::monad_env::eval_const::<Obj>(
        cm::INST_MONAD_CORE_M.get().clone(),
        cm::INST_MONAD_ENV_CORE_M.get().clone(),
        monad_error(),
        cm::INST_MONAD_OPTIONS_CORE_M.get().clone(),
        c,
        check_meta,
    );
    run(m, action)
}
