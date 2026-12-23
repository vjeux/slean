//! Lean/MonadEnv.lean: environment queries (`isInductiveCore`, `isRecCore`, `isInductiveCore?`)
//! and their monad-generic forms over any `MonadEnv`, through the instances' `bind`, `pure`,
//! `getEnv` and `modifyEnv` closures, as compiled code calls them. The forms whose errors build
//! `MessageData` (`getConstInfoDefn` and friends), `withEnv` (`MonadFinally`) and `evalConst` stay
//! Lean's. And `withoutModifyingEnv` in the elaborator's monads, for the ports that use it.

use crate::data::monad::Dict;
use crate::env::environment::{find_async_q, find_const_val_q, find_q};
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

type LOption<T> = lean_types::Option<T>;

/// Lean's `unreachable!` at `decl` (src/Lean/MonadEnv.lean, line `line`, column 11) in a
/// function returning an `Option`: `panic!` with the message `mkPanicMessageWithDecl` builds, at
/// `Inhabited`'s `none`, as the compiled code panics (`lean_panic_fn` reports it unless panics
/// are off, then returns the default).
fn unreachable_none<T: Value>(decl: &str, line: u64) -> LOption<T> {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &lean_obj::LString::new("Lean.MonadEnv"),
        &lean_obj::LString::new(decl),
        lean_obj::Nat::from_u64(line),
        lean_obj::Nat::from_u64(11),
        &lean_obj::LString::new("unreachable code has been reached"),
    );
    lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::<LOption<T>>::from_obj(Obj::boxed(0)),
        msg,
    )
}

fn kind_is(env: LeanEnvironment, n: Name, k: ConstantKind) -> bool {
    find_async_q(env, n, false)
        .get()
        .is_some_and(|c| c.kind() == k)
}
/// `isInductiveCore env declName`.
#[lean_obj::lean_export("Lean.isInductiveCore", boxed)]
pub fn is_inductive_core(env: LeanEnvironment, n: Name) -> bool {
    kind_is(env, n, ConstantKind::Induct)
}
/// `isRecCore env declName`.
#[lean_obj::lean_export("Lean.isRecCore", boxed)]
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
        Some(c) if c.kind() == k => match pick(&c.const_info_unrecorded().get().view()) {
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
#[lean_obj::lean_export("Lean.isInductiveCore?")]
pub fn is_inductive_core_q(env: LeanEnvironment, n: Name) -> LOption<InductiveVal> {
    match info_of_kind(env, n, ConstantKind::Induct, induct_of) {
        Ok(v) => LOption::from_option(v),
        Err(()) => unreachable_none("Lean.isInductiveCore?", 105),
    }
}

// ----- `withoutModifyingEnv` -----

/// `MonadEnv` in the elaborator's monads, for Rust callers.
pub trait EnvM<'a> {
    /// `getEnv`.
    fn get_env(&self) -> LeanEnvironment;
    /// `setEnv env`: the monad's `modifyEnv`, with the caches it empties.
    fn set_env(&mut self, env: LeanEnvironment);
}

impl<'a, M: crate::core::rt::trace::TraceM<'a>> EnvM<'a> for M {
    fn get_env(&self) -> LeanEnvironment {
        crate::core::rt::CoreOps::env(self.trace_core())
    }
    fn set_env(&mut self, env: LeanEnvironment) {
        self.modify_env_m(|_| env);
    }
}

impl<'a> EnvM<'a> for lean_types::monad::CommandM<'a> {
    fn get_env(&self) -> LeanEnvironment {
        use lean_types::lean::elab::command::StateApi as _;
        self.with_state(|s| s.env().clone())
    }
    fn set_env(&mut self, env: LeanEnvironment) {
        use lean_types::lean::elab::command::StateApi as _;
        self.state().update(|s| s.with_env(env));
    }
}

/// `withoutModifyingEnv x`: `withEnv (← getEnv).unlockAsync x`. `x` may add declarations and change
/// extensions outside the asynchronous prefix, a theorem's name while its proof is elaborated: the
/// environment is put back whatever `x` does (`tryFinally`: when it is interrupted or meets a limit
/// too), so nothing of it stays.
pub fn without_modifying_env<'a, M: EnvM<'a>, T, E>(
    m: &mut M,
    x: impl FnOnce(&mut M) -> Result<T, E>,
) -> Result<T, E> {
    let saved = m.get_env();
    m.set_env(crate::env::environment::unlock_async(saved.clone()));
    let r = x(m);
    m.set_env(saved);
    r
}

// ----- Monad-generic forms -----

fn bool_obj(b: bool) -> Obj {
    Obj::boxed(b as usize)
}
/// `return f (← getEnv)`: `f` reads the environment and the Lean values `caps`, held as the
/// continuation's fixed arguments (spec 003 FR13: no Rust capture of a Lean value).
fn with_env(
    monad: &Monad<Obj>,
    menv: &MonadEnv<Obj>,
    caps: Vec<Obj>,
    f: fn(LeanEnvironment, &[Obj]) -> Obj,
) -> Obj {
    let d = Dict::new(monad);
    let mut all = vec![d.inst()];
    all.extend(caps);
    d.bind_with(menv.get_env().clone(), all, move |c, e| {
        Dict::of(&c[0]).pure(f(LeanEnvironment::from_obj(e), &c[1..]))
    })
}
/// `setEnv env`: `modifyEnv fun _ => env`.
pub fn set_env(menv: MonadEnv<Obj>, env: LeanEnvironment) -> Obj {
    let f = Closure::from_fn_local(1, move |_| env.clone().into_obj());
    Closure::cast_ref(menv.modify_env()).apply1(f.into_obj())
}
fn name_cap(c: &[Obj], i: usize) -> Name {
    Name::cast_ref(&c[i]).clone()
}
/// `isRec declName`.
pub fn is_rec(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    with_env(&monad, &menv, vec![n.into_obj()], |env, c| {
        bool_obj(is_rec_core(env, name_cap(c, 0)))
    })
}
/// The value `find` gives, or `throwUnknownConstant constName`; `find` reads the environment,
/// the name and the Lean values `extra`, held as the continuation's fixed arguments.
fn or_unknown(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
    extra: Vec<Obj>,
    find: fn(LeanEnvironment, Name, &[Obj]) -> Option<Obj>,
) -> Obj {
    let d = Dict::new(&monad);
    let get = menv.get_env().clone();
    let mut caps = vec![
        d.inst(),
        monad.into_obj(),
        menv.into_obj(),
        merr.into_obj(),
        n.into_obj(),
    ];
    caps.extend(extra);
    d.bind_with(get, caps, move |c, e| {
        let n = name_cap(c, 4);
        match find(LeanEnvironment::from_obj(e), n.clone(), &c[5..]) {
            Some(v) => Dict::of(&c[0]).pure(v),
            None => crate::env::exception::throw_unknown_constant(
                Monad::<Obj>::cast_ref(&c[1]).clone(),
                MonadEnv::<Obj>::cast_ref(&c[2]).clone(),
                MonadError::<Obj>::cast_ref(&c[3]).clone(),
                n,
            ),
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
    or_unknown(monad, menv, merr, n, Vec::new(), |env, n, _| {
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
    or_unknown(monad, menv, merr, n, Vec::new(), |env, n, _| {
        find_const_val_q(env, n, false)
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
/// `isDefn? constName` on the environment `env`: the definition `constName`, if it is one; a kind
/// and info that disagree panic as the original does.
pub fn find_defn(env: LeanEnvironment, n: Name) -> LOption<DefinitionVal> {
    match info_of_kind(env, n, ConstantKind::Defn, defn_of) {
        Ok(v) => LOption::from_option(v),
        Err(()) => unreachable_none::<DefinitionVal>("Lean.isDefn?", 115),
    }
}
/// `isDefn? constName`; a kind and info that disagree panic as the original does.
#[lean_obj::lean_export("Lean.isDefn?", erased = [0], red_arg(x1, x2, x3))]
pub fn is_defn_q(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    with_env(&monad, &menv, vec![n.into_obj()], |env, c| {
        find_defn(env, name_cap(c, 0)).into_obj()
    })
}
/// `isCtor? constName`.
#[lean_obj::lean_export("Lean.isCtor?", erased = [0], red_arg(x1, x2, x3))]
pub fn is_ctor_q(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    with_env(
        &monad,
        &menv,
        vec![n.into_obj()],
        |env, c| match info_of_kind(env, name_cap(c, 0), ConstantKind::Ctor, ctor_of) {
            Ok(v) => LOption::from_option(v).into_obj(),
            Err(()) => unreachable_none::<ConstructorVal>("Lean.isCtor?", 122).into_obj(),
        },
    )
}
/// `isRec? constName`.
#[lean_obj::lean_export("Lean.isRec?", erased = [0], red_arg(x1, x2, x3))]
pub fn is_rec_q(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    with_env(
        &monad,
        &menv,
        vec![n.into_obj()],
        |env, c| match info_of_kind(env, name_cap(c, 0), ConstantKind::Recursor, rec_of) {
            Ok(v) => LOption::from_option(v).into_obj(),
            Err(()) => unreachable_none::<RecursorVal>("Lean.isRec?", 129).into_obj(),
        },
    )
}
/// `mkConstWithLevelParams constName`: the constant at its own universe parameters.
pub fn mk_const_with_level_params(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
) -> Obj {
    let d = Dict::new(&monad);
    let info = get_const_val(monad, menv, merr, n.clone());
    d.bind_with(info, vec![d.inst(), n.into_obj()], |c, v| {
        let v = lean_types::lean::declaration::ConstantVal::from_obj(v);
        let us: Vec<Level> = v
            .level_params()
            .iter()
            .map(|p| Level::param(p.clone()))
            .collect();
        Dict::of(&c[0]).pure(Expr::r#const(name_cap(c, 1), List::from_vec(us)).into_obj())
    })
}

// ----- matchConst and friends, getConstInfoDefn/…, isLargeEliminating, findModuleOf?,
// isEnumType, withEnv (src/Lean/MonadEnv.lean; runtime, from elab-do) -----
//
// Continuations carry their Lean values as captures (spec 003 FR13).

/// `findModuleOf? declName`: the constant checked to exist (`getConstInfo`), then the module that
/// defines it (`none` for the current module).
pub fn find_module_of_q(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
) -> Obj {
    let d = Dict::new(&monad);
    let ci = get_const_info(monad.clone(), menv.clone(), merr, n.clone());
    let caps = vec![d.inst(), menv.into_obj(), n.into_obj()];
    d.bind_with(ci, caps, |c, _| {
        let d = Dict::of(&c[0]);
        let menv = MonadEnv::<Obj>::cast_ref(&c[1]);
        d.bind_with(
            menv.get_env().clone(),
            vec![d.inst(), c[2].clone()],
            |c, env| {
                let env = LeanEnvironment::from_obj(env);
                let n = Name::from_obj(c[1].clone());
                let r = match crate::env::environment::get_module_idx_for_q(&env, &n).get() {
                    None => LOption::<Name>::none(),
                    Some(idx) => {
                        let names = crate::env::environment::all_imported_module_names(&env);
                        let i = idx.to_u64().map_or(usize::MAX, |i| i as usize);
                        // `allImportedModuleNames[modIdx.toNat]!`
                        let m = match names.get(i).cloned() {
                            Some(m) => m,
                            None => {
                                Name::from_obj(lean_array_get_panic(Name::anonymous().into_obj()))
                            }
                        };
                        LOption::some(m)
                    }
                };
                Dict::of(&c[0]).pure(r.into_obj())
            },
        )
    })
}

lean_obj::import! {
    /// `a[i]!` out of bounds (`lean_array_get`'s slow path): the panic, then the default.
    fn lean_array_get_panic(def_val: Obj) -> Obj = "lean_array_get_panic";
}

// ---- `evalConst`, `evalConstCheck` (`unsafe`, src/Lean/MonadEnv.lean) ----

/// `ofExcept r` with a string error: the value, else `throwError (toString e)`.
fn of_except_str(c_monad: &Obj, c_merr: &Obj, r: Obj) -> Obj {
    use lean_types::init::prelude::{Except, ExceptView};
    match Except::<lean_obj::LString, Obj>::cast_ref(&r).view() {
        ExceptView::Ok { a0 } => Dict::of(c_monad).pure(a0.clone()),
        ExceptView::Error { a0 } => crate::env::exception::throw_error(
            Monad::from_obj(c_monad.clone()),
            MonadError::from_obj(c_merr.clone()),
            crate::data::vocab::message_format::string_to_message_data_port(a0.clone()),
        ),
    }
}

/// `getEnv` then `getOptions`, then `k env opts` (caps: the monad, `MonadError`, then `extra`).
fn with_env_opts(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    mopts: lean_types::lean::data::options::MonadOptions<Obj>,
    extra: Vec<Obj>,
    k: fn(&[Obj], LeanEnvironment, &lean_types::lean::data::options::Options) -> Obj,
) -> Obj {
    use lean_types::lean::data::options::MonadOptionsApi as _;
    let d = Dict::new(&monad);
    let mut caps = vec![d.inst(), merr.into_obj(), mopts.into_obj()];
    caps.extend(extra);
    d.bind_with(menv.get_env().clone(), caps, move |c, env| {
        let get_opts = lean_types::lean::data::options::MonadOptions::<Obj>::cast_ref(&c[2])
            .get_options()
            .clone();
        let mut caps = c.to_vec();
        caps.push(env);
        Dict::of(&c[0]).bind_with(get_opts, caps, move |c, opts| {
            let env = LeanEnvironment::cast_ref(&c[c.len() - 1]).clone();
            let r = k(
                &c[..c.len() - 1],
                env,
                lean_types::lean::data::options::Options::cast_ref(&opts),
            );
            of_except_str(&c[0], &c[1], r)
        })
    })
}

/// `evalConstCheck α typeName constName`: `ofExcept <| (← getEnv).evalConstCheck α (← getOptions)
/// typeName constName`.
pub fn eval_const_check_m(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    mopts: lean_types::lean::data::options::MonadOptions<Obj>,
    type_name: Name,
    const_name: Name,
) -> Obj {
    with_env_opts(
        monad,
        menv,
        merr,
        mopts,
        vec![type_name.into_obj(), const_name.into_obj()],
        |c, env, opts| {
            crate::env::environment::eval_const_check(env, opts, name_cap(c, 3), name_cap(c, 4))
        },
    )
}
