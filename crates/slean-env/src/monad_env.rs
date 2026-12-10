//! Lean/MonadEnv.lean: environment queries (`isInductiveCore`, `isRecCore`, `isInductiveCore?`)
//! and their monad-generic forms over any `MonadEnv`, through the instances' `bind`, `pure`,
//! `getEnv` and `modifyEnv` closures, as compiled code calls them. The forms whose errors build
//! `MessageData` (`getConstInfoDefn` and friends), `withEnv` (`MonadFinally`) and `evalConst` stay
//! Lean's.

use crate::environment::{contains, find_async_q, find_const_val_q, find_q};
use lean_calls::lean::exception as exc;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Monad, Name};
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantValApi, ConstructorVal, DefinitionVal, InductiveVal, RecursorVal,
};
use lean_types::lean::environment::{
    AsyncConstantInfoApi, ConstantKind, LeanEnvironment, MonadEnv, MonadEnvApi,
};
use lean_types::lean::exception::MonadError;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::{Level, LevelApi};
use lean_types::prelude::*;
use slean_data::monad::Dict;

type LOption<T> = lean_types::Option<T>;

macro_rules! orig {
    ($f:ident($($a:expr),*)) => {
        crate::exports::lean_monadenv::originals::$f($($a),*)
    };
}

fn kind_is(env: LeanEnvironment, n: Name, k: ConstantKind) -> bool {
    find_async_q(env, n, false)
        .get()
        .is_some_and(|c| c.kind() == k)
}
/// `isInductiveCore env declName`.
pub fn is_inductive_core(env: LeanEnvironment, n: Name) -> bool {
    kind_is(env, n, ConstantKind::Induct)
}
/// `isRecCore env declName`.
pub fn is_rec_core(env: LeanEnvironment, n: Name) -> bool {
    kind_is(env, n, ConstantKind::Recursor)
}
/// The `ConstantInfo` of a constant of kind `k`, `None` for another kind or none, `Err` where
/// Lean's `unreachable!` panics (the kind and the info disagree).
fn info_of_kind<T>(
    env: LeanEnvironment,
    n: Name,
    k: ConstantKind,
    pick: impl Fn(&ConstantInfoView<'_>) -> Option<T>,
) -> Result<Option<T>, ()> {
    match find_async_q(env, n, false).get() {
        Some(c) if c.kind() == k => match pick(&c.const_info().get().view()) {
            Some(v) => Ok(Some(v)),
            None => Err(()),
        },
        _ => Ok(None),
    }
}
fn induct_of(v: &ConstantInfoView<'_>) -> Option<InductiveVal> {
    match v {
        ConstantInfoView::InductInfo { val } => Some((*val).clone()),
        _ => None,
    }
}
/// `isInductiveCore? env declName`.
pub fn is_inductive_core_q(env: LeanEnvironment, n: Name) -> LOption<InductiveVal> {
    match info_of_kind(env.clone(), n.clone(), ConstantKind::Induct, induct_of) {
        Ok(v) => LOption::from_option(v),
        Err(()) => orig!(is_inductive_core_q(env, n)),
    }
}

// ----- Monad-generic forms -----

fn bool_obj(b: bool) -> Obj {
    Obj::boxed(b as usize)
}
/// `return f (← getEnv)`.
fn with_env(
    monad: &Monad<Obj>,
    menv: &MonadEnv<Obj>,
    f: impl Fn(LeanEnvironment) -> Obj + 'static,
) -> Obj {
    let d = Dict::new(monad);
    let k = d.clone();
    d.bind(menv.get_env().clone(), move |e| {
        k.pure(f(LeanEnvironment::from_obj(e)))
    })
}
/// `setEnv env`: `modifyEnv fun _ => env`.
pub fn set_env(menv: MonadEnv<Obj>, env: LeanEnvironment) -> Obj {
    let f = Closure::from_fn_local(1, move |_| env.clone().into_obj());
    Closure::cast_ref(menv.modify_env()).apply1(f.into_obj())
}
/// `isInductive declName`.
pub fn is_inductive(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    with_env(&monad, &menv, move |env| {
        bool_obj(is_inductive_core(env, n.clone()))
    })
}
/// `isRec declName`.
pub fn is_rec(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    with_env(&monad, &menv, move |env| {
        bool_obj(is_rec_core(env, n.clone()))
    })
}
/// `hasConst constName skipRealize`.
pub fn has_const(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name, skip_realize: bool) -> Obj {
    with_env(&monad, &menv, move |env| {
        bool_obj(contains(env, n.clone(), skip_realize))
    })
}
/// `isInductive? declName`.
pub fn is_inductive_q(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    with_env(&monad, &menv, move |env| {
        is_inductive_core_q(env, n.clone()).into_obj()
    })
}
/// The found value, or `throwUnknownConstant constName`.
fn or_unknown(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
    find: impl Fn(LeanEnvironment, Name) -> Option<Obj> + 'static,
) -> Obj {
    let d = Dict::new(&monad);
    let k = d.clone();
    let get = menv.get_env().clone();
    d.bind(get, move |e| {
        match find(LeanEnvironment::from_obj(e), n.clone()) {
            Some(v) => k.pure(v),
            None => {
                exc::throw_unknown_constant(monad.clone(), menv.clone(), merr.clone(), n.clone())
            }
        }
    })
}
/// `getConstInfo constName`.
pub fn get_const_info(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
) -> Obj {
    or_unknown(monad, menv, merr, n, |env, n| {
        find_q(env, n, false).get().map(|c| c.clone().into_obj())
    })
}
/// `getConstVal constName`.
pub fn get_const_val(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
) -> Obj {
    or_unknown(monad, menv, merr, n, |env, n| {
        find_const_val_q(env, n, false)
            .get()
            .map(|c| c.clone().into_obj())
    })
}
/// `getAsyncConstInfo constName skipRealize`.
pub fn get_async_const_info(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
    skip_realize: bool,
) -> Obj {
    or_unknown(monad, menv, merr, n, move |env, n| {
        find_async_q(env, n, skip_realize)
            .get()
            .map(|c| c.clone().into_obj())
    })
}
fn defn_of(v: &ConstantInfoView<'_>) -> Option<DefinitionVal> {
    match v {
        ConstantInfoView::DefnInfo { val } => Some((*val).clone()),
        _ => None,
    }
}
fn ctor_of(v: &ConstantInfoView<'_>) -> Option<ConstructorVal> {
    match v {
        ConstantInfoView::CtorInfo { val } => Some((*val).clone()),
        _ => None,
    }
}
fn rec_of(v: &ConstantInfoView<'_>) -> Option<RecursorVal> {
    match v {
        ConstantInfoView::RecInfo { val } => Some((*val).clone()),
        _ => None,
    }
}
/// `isDefn? constName`; a kind and info that disagree panic as the original does.
pub fn is_defn_q(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    let (m, e) = (monad.clone(), menv.clone());
    with_env(&monad, &menv, move |env| {
        match info_of_kind(env, n.clone(), ConstantKind::Defn, defn_of) {
            Ok(v) => LOption::from_option(v).into_obj(),
            Err(()) => orig!(is_defn_q(m.clone(), e.clone(), n.clone())),
        }
    })
}
/// `isCtor? constName`.
pub fn is_ctor_q(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    let (m, e) = (monad.clone(), menv.clone());
    with_env(&monad, &menv, move |env| {
        match info_of_kind(env, n.clone(), ConstantKind::Ctor, ctor_of) {
            Ok(v) => LOption::from_option(v).into_obj(),
            Err(()) => orig!(is_ctor_q(m.clone(), e.clone(), n.clone())),
        }
    })
}
/// `isRec? constName`.
pub fn is_rec_q(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    let (m, e) = (monad.clone(), menv.clone());
    with_env(&monad, &menv, move |env| {
        match info_of_kind(env, n.clone(), ConstantKind::Recursor, rec_of) {
            Ok(v) => LOption::from_option(v).into_obj(),
            Err(()) => orig!(is_rec_q(m.clone(), e.clone(), n.clone())),
        }
    })
}
/// `mkConstWithLevelParams constName`: the constant at its own universe parameters.
pub fn mk_const_with_level_params(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
) -> Obj {
    let d = Dict::new(&monad);
    let k = d.clone();
    let info = get_const_val(monad, menv, merr, n.clone());
    d.bind(info, move |v| {
        let v = lean_types::lean::declaration::ConstantVal::from_obj(v);
        let us: Vec<Level> = v
            .level_params()
            .iter()
            .map(|p| Level::param(p.clone()))
            .collect();
        k.pure(Expr::r#const(n.clone(), List::from_vec(us)).into_obj())
    })
}
