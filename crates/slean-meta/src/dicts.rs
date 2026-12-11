//! The `CoreM` and `MetaM` dictionaries that generic Lean declarations take (`Monad`, `MonadEnv`,
//! `MonadError`, `MonadOptions`), built once (spec 002 FR16) from the monads' instances, so that a
//! port calls the generic declaration (ported or compiled) instead of a call-site specialization
//! that the all-Rust binary does not have (oracle's aux tracking, Dec 11). Added by elab-decl.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::OptionApi as _;
use lean_types::lean::exception::{Exception, MonadError, MonadErrorApi as _};
use lean_types::monad::{CoreM, MetaM};

/// `CoreM`'s `MonadError` (a class abbreviation): its `MonadExceptOf Exception`, `MonadRef` and
/// `AddErrorMessageContext` (from `AddMessageContext` and `Monad`) instances.
static CORE_MONAD_ERROR: lean_obj::LeanLazy<MonadError<Obj>> = lean_obj::LeanLazy::new(|| {
    use lean_calls::lean::core_m as c;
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

/// `MetaM`'s `MonadError`: `CoreM`'s exceptions and reference lifted through `MetaM`'s `StateRefT`
/// and `ReaderT` layers, `MetaM`'s message context.
static META_MONAD_ERROR: lean_obj::LeanLazy<MonadError<Obj>> = lean_obj::LeanLazy::new(|| {
    use lean_calls::init::control::state_ref as st;
    use lean_calls::init::prelude as p;
    use lean_calls::lean::core_m as c;
    let except = p::inst_monad_except_of::<Obj>(st::inst_monad_except_of::<Obj>(
        c::INST_MONAD_EXCEPT_OF_EXCEPTION_CORE_M.get().clone(),
    ));
    let core_ref = c::INST_MONAD_REF_CORE_M.get().clone();
    let st_ref = p::inst_monad_ref_of_monad_lift_of_monad_functor::<Obj, Obj>(
        st::inst_monad_lift(),
        st::inst_monad_functor(),
        core_ref,
    );
    let meta_ref = p::inst_monad_ref_of_monad_lift_of_monad_functor::<Obj, Obj>(
        p::inst_monad_lift(),
        p::inst_monad_functor(),
        st_ref,
    );
    MonadError::mk(
        except,
        meta_ref,
        lean_calls::lean::exception::inst_add_error_message_context_of_add_message_context_of_monad::<
            Obj,
        >(
            lean_calls::lean::meta::basic::INST_ADD_MESSAGE_CONTEXT_META_M
                .get()
                .clone(),
            lean_calls::lean::meta::basic::INST_MONAD_META_M
                .get()
                .clone(),
        ),
    )
});

/// `CoreM`'s `MonadError`.
pub fn core_monad_error() -> MonadError<Obj> {
    CORE_MONAD_ERROR.get().clone()
}

/// `MetaM`'s `MonadError`.
pub fn meta_monad_error() -> MonadError<Obj> {
    META_MONAD_ERROR.get().clone()
}

/// A `CoreM` action run.
pub fn run_core(m: &mut CoreM<'_>, action: Obj) -> Result<Obj, Exception> {
    Closure::cast_ref(&action)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// A `MetaM` action run.
pub fn run_meta(m: &mut MetaM<'_>, action: Obj) -> Result<Obj, Exception> {
    Closure::cast_ref(&action)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// `throwUnknownConstant c` in `CoreM` (the generic declaration on `CoreM`'s dictionaries).
pub fn throw_unknown_constant_core<T: Value>(
    m: &mut CoreM<'_>,
    c: lean_types::init::prelude::Name,
) -> Result<T, Exception> {
    use lean_calls::lean::core_m as cm;
    let action = lean_calls::lean::exception::throw_unknown_constant::<Obj>(
        cm::INST_MONAD_CORE_M.get().clone(),
        cm::INST_MONAD_ENV_CORE_M.get().clone(),
        core_monad_error(),
        c,
    );
    run_core(m, action).map(T::from_obj)
}

/// `getConstInfo c` in `CoreM`: the environment's constant, else `throwUnknownConstant`.
pub fn get_const_info_core(
    m: &mut CoreM<'_>,
    c: lean_types::init::prelude::Name,
) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> {
    use slean_core::rt::core_m::CoreOps;
    let env = m.env();
    match lean_calls::lean::environment::environment_find_q_(env, c.clone(), false).get() {
        Some(info) => Ok(info.clone()),
        None => throw_unknown_constant_core(m, c),
    }
}

/// `getConstInfo c` in `MetaM`: the environment's constant, else `throwUnknownConstant` (with
/// `MetaM`'s message context).
pub fn get_const_info_meta(
    m: &mut MetaM<'_>,
    c: lean_types::init::prelude::Name,
) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> {
    use slean_core::rt::core_m::CoreOps;
    let env = m.inner().env();
    match lean_calls::lean::environment::environment_find_q_(env, c.clone(), false).get() {
        Some(info) => Ok(info.clone()),
        None => crate::imports::throw_unknown_constant(m, c),
    }
}

/// `MonadLiftT m m` (`instMonadLiftT`, the reflexive lift), for generic declarations instantiated
/// at the monad they lift from (`MonadLiftT MetaM MetaM`, `MonadLiftT CoreM CoreM`).
pub fn lift_t_refl() -> lean_types::init::prelude::MonadLiftT<Obj, Obj> {
    lean_calls::init::prelude::inst_monad_lift_t::<Obj>()
}

/// `MonadControlT m m` from the monad's `Pure` (`instMonadControlTOfPure`).
fn control_t_refl(
    monad: &lean_types::init::prelude::Monad<Obj>,
) -> lean_types::init::control::basic::MonadControlT<Obj, Obj> {
    use lean_types::init::prelude::{ApplicativeApi as _, MonadApi as _};
    lean_calls::init::control::basic::inst_monad_control_t_of_pure::<Obj>(
        monad.to_applicative().to_pure().clone(),
    )
}

/// `MonadControlT MetaM MetaM`.
pub fn meta_control_t_refl() -> lean_types::init::control::basic::MonadControlT<Obj, Obj> {
    control_t_refl(lean_calls::lean::meta::basic::INST_MONAD_META_M.get())
}

/// `MonadControlT CoreM CoreM`.
pub fn core_control_t_refl() -> lean_types::init::control::basic::MonadControlT<Obj, Obj> {
    control_t_refl(lean_calls::lean::core_m::INST_MONAD_CORE_M.get())
}
