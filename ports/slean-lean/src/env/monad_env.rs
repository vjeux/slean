//! Lean/MonadEnv.lean: environment queries (`isInductiveCore`, `isRecCore`, `isInductiveCore?`)
//! and their monad-generic forms over any `MonadEnv`, through the instances' `bind`, `pure`,
//! `getEnv` and `modifyEnv` closures, as compiled code calls them. The forms whose errors build
//! `MessageData` (`getConstInfoDefn` and friends), `withEnv` (`MonadFinally`) and `evalConst` stay
//! Lean's.

use crate::data::monad::Dict;
use crate::env::environment::{contains, find_async_q, find_const_val_q, find_q};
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
#[lean_obj::lean_export("Lean.isInductiveCore?")]
pub fn is_inductive_core_q(env: LeanEnvironment, n: Name) -> LOption<InductiveVal> {
    match info_of_kind(env, n, ConstantKind::Induct, induct_of) {
        Ok(v) => LOption::from_option(v),
        Err(()) => unreachable_none("Lean.isInductiveCore?", 105),
    }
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
#[lean_obj::lean_export("Lean.setEnv", erased = [0], red_arg(x1, x2))]
pub fn set_env(menv: MonadEnv<Obj>, env: LeanEnvironment) -> Obj {
    let f = Closure::from_fn_local(1, move |_| env.clone().into_obj());
    Closure::cast_ref(menv.modify_env()).apply1(f.into_obj())
}
fn name_cap(c: &[Obj], i: usize) -> Name {
    Name::cast_ref(&c[i]).clone()
}
/// `isInductive declName`.
#[lean_obj::lean_export("Lean.isInductive", erased = [0], red_arg(x1, x2, x3))]
pub fn is_inductive(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    with_env(&monad, &menv, vec![n.into_obj()], |env, c| {
        bool_obj(is_inductive_core(env, name_cap(c, 0)))
    })
}
/// `isRec declName`.
#[lean_obj::lean_export("Lean.isRec", erased = [0], red_arg(x1, x2, x3))]
pub fn is_rec(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    with_env(&monad, &menv, vec![n.into_obj()], |env, c| {
        bool_obj(is_rec_core(env, name_cap(c, 0)))
    })
}
/// `hasConst constName skipRealize`.
#[lean_obj::lean_export("Lean.hasConst", erased = [0], boxed, red_arg(x1, x2, x3, x4), red_arg_boxed)]
pub fn has_const(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name, skip_realize: bool) -> Obj {
    with_env(
        &monad,
        &menv,
        vec![n.into_obj(), bool_obj(skip_realize)],
        |env, c| bool_obj(contains(env, name_cap(c, 0), c[1].unbox() == Some(1))),
    )
}
/// `isInductive? declName`.
#[lean_obj::lean_export("Lean.isInductive?", erased = [0], red_arg(x1, x2, x3))]
pub fn is_inductive_q(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    with_env(&monad, &menv, vec![n.into_obj()], |env, c| {
        is_inductive_core_q(env, name_cap(c, 0)).into_obj()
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
#[lean_obj::lean_export("Lean.getConstInfo", erased = [0], red_arg(x1, x2, x3, x4))]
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
#[lean_obj::lean_export("Lean.getConstVal", erased = [0], red_arg(x1, x2, x3, x4))]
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
/// `getAsyncConstInfo constName skipRealize`.
#[lean_obj::lean_export("Lean.getAsyncConstInfo", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed)]
pub fn get_async_const_info(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
    skip_realize: bool,
) -> Obj {
    or_unknown(
        monad,
        menv,
        merr,
        n,
        vec![bool_obj(skip_realize)],
        |env, n, c| {
            find_async_q(env, n, c[0].unbox() == Some(1))
                .get()
                .map(|c| c.clone().into_obj())
        },
    )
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
#[lean_obj::lean_export("Lean.mkConstWithLevelParams", erased = [0], red_arg(x1, x2, x3, x4))]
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

/// `matchConst e failK k` filtered by `pick` (`matchConstInduct` and the rest): `k` of the
/// constant's info (as `pick` projects it) and levels, else `failK ()`.
fn match_const_with(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    e: Expr,
    fail_k: Obj,
    k: Obj,
    pick: fn(&lean_types::lean::declaration::ConstantInfo) -> Option<Obj>,
) -> Obj {
    use lean_types::lean::expr::ExprView;
    let ExprView::Const { decl_name, us } = e.view() else {
        return Closure::from_obj(fail_k).apply1(Obj::boxed(0));
    };
    let d = Dict::new(&monad);
    let caps = vec![
        decl_name.clone().into_obj(),
        us.clone().into_obj(),
        fail_k,
        k,
    ];
    d.bind_with(menv.get_env().clone(), caps, move |c, env| {
        let env = LeanEnvironment::from_obj(env);
        let found = find_q(env, Name::from_obj(c[0].clone()), false);
        match found.get().and_then(pick) {
            Some(v) => Closure::cast_ref(&c[3]).apply2(v, c[1].clone()),
            None => Closure::cast_ref(&c[2]).apply1(Obj::boxed(0)),
        }
    })
}

/// `matchConst e failK k`.
#[lean_obj::lean_export("Lean.matchConst", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn match_const(monad: Monad<Obj>, menv: MonadEnv<Obj>, e: Expr, fail_k: Obj, k: Obj) -> Obj {
    match_const_with(monad, menv, e, fail_k, k, |ci| Some(ci.clone().into_obj()))
}
/// `matchConstInduct e failK k`.
#[lean_obj::lean_export("Lean.matchConstInduct", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn match_const_induct(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    e: Expr,
    fail_k: Obj,
    k: Obj,
) -> Obj {
    match_const_with(monad, menv, e, fail_k, k, |ci| match ci.view() {
        ConstantInfoView::InductInfo { val } => Some(val.clone().into_obj()),
        _ => None,
    })
}
/// `matchConstCtor e failK k`.
#[lean_obj::lean_export("Lean.matchConstCtor", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn match_const_ctor(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    e: Expr,
    fail_k: Obj,
    k: Obj,
) -> Obj {
    match_const_with(monad, menv, e, fail_k, k, |ci| match ci.view() {
        ConstantInfoView::CtorInfo { val } => Some(val.clone().into_obj()),
        _ => None,
    })
}
/// `matchConstRec e failK k`.
#[lean_obj::lean_export("Lean.matchConstRec", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn match_const_rec(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    e: Expr,
    fail_k: Obj,
    k: Obj,
) -> Obj {
    match_const_with(monad, menv, e, fail_k, k, |ci| match ci.view() {
        ConstantInfoView::RecInfo { val } => Some(val.clone().into_obj()),
        _ => None,
    })
}

/// `m!"`{.ofConstName constName}` {what}"`.
fn not_a_msg(n: Name, what: &str) -> lean_types::lean::message::MessageData {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    MessageData::compose(
        MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new("`"),
            ),
            crate::data::vocab::message_format::of_const_name_port(n, false),
        ),
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
            &format!("` {what}"),
        )),
    )
}

/// `(← q).getDM (throwError msg)`: the value, else the error thrown.
fn get_dm(monad: Monad<Obj>, merr: MonadError<Obj>, q: Obj, n: Name, what: &'static str) -> Obj {
    let d = Dict::new(&monad);
    let caps = vec![d.inst(), merr.into_obj(), n.into_obj()];
    d.bind_with(q, caps, move |c, o| {
        match LOption::<Obj>::cast_ref(&o).get() {
            Some(v) => Dict::of(&c[0]).pure(v.clone()),
            None => crate::env::exception::throw_error(
                Monad::from_obj(c[0].clone()),
                MonadError::from_obj(c[1].clone()),
                not_a_msg(Name::from_obj(c[2].clone()), what),
            ),
        }
    })
}
/// `getConstInfoDefn constName`.
#[lean_obj::lean_export("Lean.getConstInfoDefn", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn get_const_info_defn(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
) -> Obj {
    let q = is_defn_q(monad.clone(), menv, n.clone());
    get_dm(monad, merr, q, n, "is not a definition")
}
/// `getConstInfoInduct constName`.
#[lean_obj::lean_export("Lean.getConstInfoInduct", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn get_const_info_induct(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
) -> Obj {
    let q = is_inductive_q(monad.clone(), menv, n.clone());
    get_dm(monad, merr, q, n, "is not an inductive type")
}
/// `getConstInfoCtor constName`.
#[lean_obj::lean_export("Lean.getConstInfoCtor", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn get_const_info_ctor(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
) -> Obj {
    let q = is_ctor_q(monad.clone(), menv, n.clone());
    get_dm(monad, merr, q, n, "is not a constructor")
}
/// `getConstInfoRec constName`.
#[lean_obj::lean_export("Lean.getConstInfoRec", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn get_const_info_rec(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
) -> Obj {
    let q = is_rec_q(monad.clone(), menv, n.clone());
    get_dm(monad, merr, q, n, "is not a recursor")
}

/// `isLargeEliminating declName`: whether the recursor takes one more universe parameter than the
/// inductive type (`false` for a non-inductive).
#[lean_obj::lean_export("Lean.isLargeEliminating", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn is_large_eliminating(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    n: Name,
) -> Obj {
    let d = Dict::new(&monad);
    let ci = get_const_info(monad.clone(), menv.clone(), merr.clone(), n.clone());
    let caps = vec![d.inst(), menv.into_obj(), merr.into_obj(), n.into_obj()];
    d.bind_with(ci, caps, |c, ci| {
        use lean_types::lean::declaration::{ConstantInfo, InductiveValApi as _};
        let d = Dict::of(&c[0]);
        let ci = ConstantInfo::from_obj(ci);
        let ConstantInfoView::InductInfo { val } = ci.view() else {
            return d.pure(bool_obj(false));
        };
        let ind_params = val.to_constant_val().level_params().len();
        let ind_params = lean_obj::Nat::from_u64(ind_params as u64);
        let rec_name = Name::str(Name::from_obj(c[3].clone()), lean_obj::LString::new("rec"));
        let rec = get_const_info(
            Monad::from_obj(c[0].clone()),
            MonadEnv::from_obj(c[1].clone()),
            MonadError::from_obj(c[2].clone()),
            rec_name,
        );
        d.bind_with(rec, vec![d.inst(), ind_params.into_obj()], |c, r| {
            let r = ConstantInfo::from_obj(r);
            let rec_params = crate::data::vocab::declaration::to_constant_val(&r)
                .level_params()
                .len() as u64;
            let ind = lean_obj::Nat::from_obj(c[1].clone()).to_u64().unwrap_or(0);
            Dict::of(&c[0]).pure(bool_obj(rec_params > ind))
        })
    })
}

/// `findModuleOf? declName`: the constant checked to exist (`getConstInfo`), then the module that
/// defines it (`none` for the current module).
#[lean_obj::lean_export("Lean.findModuleOf?", erased = [0], red_arg(x1, x2, x3, x4))]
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

/// `isEnumType declName`: a non-`Prop`, non-recursive, safe inductive type of one type former, no
/// parameters or indices, and constructors that are all field-less.
#[lean_obj::lean_export("Lean.isEnumType", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn is_enum_type(monad: Monad<Obj>, menv: MonadEnv<Obj>, merr: MonadError<Obj>, n: Name) -> Obj {
    let d = Dict::new(&monad);
    let ci = get_const_info(monad.clone(), menv.clone(), merr.clone(), n);
    let caps = vec![d.inst(), menv.into_obj(), merr.into_obj()];
    d.bind_with(ci, caps, |c, ci| {
        use lean_types::lean::declaration::{ConstantInfo, InductiveValApi as _};
        let d = Dict::of(&c[0]);
        let ci = ConstantInfo::from_obj(ci);
        let ConstantInfoView::InductInfo { val } = ci.view() else {
            return d.pure(bool_obj(false));
        };
        let small = |x: &lean_obj::Nat, v: u64| x.to_u64() == Some(v);
        let ok = !crate::data::vocab::expr::is_prop(val.to_constant_val().r#type())
            && small(&crate::data::vocab::declaration::num_type_formers(val), 1)
            && small(val.num_indices(), 0)
            && small(val.num_params(), 0)
            && val.ctors().iter().next().is_some()
            && !val.is_rec()
            && !val.is_unsafe();
        if !ok {
            return d.pure(bool_obj(false));
        }
        // `info.ctors.allM fun ctorName => do let .ctorInfo info ← getConstInfo ctorName | return
        // false; return info.numFields == 0`, stopping at the first `false`
        let ctors: Vec<Obj> = val.ctors().iter().map(|n| n.clone().into_obj()).collect();
        all_ctors_fieldless(
            &d,
            c[1].clone(),
            c[2].clone(),
            lean_obj::LArray::from_vec(ctors),
            0,
        )
    })
}

fn all_ctors_fieldless(
    d: &Dict,
    menv: Obj,
    merr: Obj,
    ctors: lean_obj::LArray<Obj>,
    i: usize,
) -> Obj {
    let Some(n) = ctors.get(i).cloned() else {
        return d.pure(bool_obj(true));
    };
    let ci = get_const_info(
        Monad::from_obj(d.inst()),
        MonadEnv::from_obj(menv.clone()),
        MonadError::from_obj(merr.clone()),
        Name::from_obj(n),
    );
    d.bind_with(
        ci,
        vec![d.inst(), menv, merr, ctors.into_obj()],
        move |c, ci| {
            use lean_types::lean::declaration::{ConstantInfo, ConstructorValApi as _};
            let d = Dict::of(&c[0]);
            match ConstantInfo::from_obj(ci).view() {
                ConstantInfoView::CtorInfo { val } if val.num_fields().to_u64() == Some(0) => {
                    all_ctors_fieldless(
                        &d,
                        c[1].clone(),
                        c[2].clone(),
                        lean_obj::LArray::from_obj(c[3].clone()),
                        i + 1,
                    )
                }
                _ => d.pure(bool_obj(false)),
            }
        },
    )
}

/// `setEnv env` (`modifyEnv fun _ => env`), its function a closure over `env`.
fn set_env_with(menv: &MonadEnv<Obj>, env: Obj) -> Obj {
    let f = Closure::from_fn_with(vec![env], 1, |c, _| c[0].clone());
    Closure::cast_ref(menv.modify_env()).apply1(f.into_obj())
}

/// `tryFinally x finalizer` (Init): `(·.1) <$> tryFinally' x (fun _ => finalizer)`, the
/// `MonadFinally m` instance being its `tryFinally'`.
fn try_finally(monad: &Monad<Obj>, fin: &Obj, x: Obj, finalizer: Obj) -> Obj {
    use lean_types::init::prelude::{ApplicativeApi as _, FunctorApi as _, MonadApi as _};
    let k = Closure::from_fn_with(vec![finalizer], 1, |c, _| c[0].clone());
    let y = Closure::cast_ref(fin).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj());
    let map = Closure::cast_ref(monad.to_applicative().to_functor().map()).clone();
    let fst = Closure::from_fn_with(vec![], 1, |_, a| {
        a[0].ctor().expect("a pair").field(0).clone()
    });
    map.apply4(Obj::boxed(0), Obj::boxed(0), fst.into_obj(), y)
}

/// `withEnv env x`: `x` under `env`, the saved environment restored afterwards (`try setEnv env;
/// x finally setEnv saved`).
#[lean_obj::lean_export("Lean.withEnv", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn with_env_entry(
    monad: Monad<Obj>,
    fin: lean_types::init::control::except::MonadFinally<Obj>,
    menv: MonadEnv<Obj>,
    env: LeanEnvironment,
    x: Obj,
) -> Obj {
    let d = Dict::new(&monad);
    let caps = vec![
        d.inst(),
        fin.into_obj(),
        menv.clone().into_obj(),
        env.into_obj(),
        x,
    ];
    d.bind_with(menv.get_env().clone(), caps, |c, saved| {
        let monad = Monad::<Obj>::from_obj(c[0].clone());
        let menv = MonadEnv::<Obj>::from_obj(c[2].clone());
        let d = Dict::of(&c[0]);
        let body = d.bind_with(
            set_env_with(&menv, c[3].clone()),
            vec![c[4].clone()],
            |c, _| c[0].clone(),
        );
        try_finally(&monad, &c[1], body, set_env_with(&menv, saved))
    })
}

/// `withoutModifyingEnv x`: `withEnv (← getEnv).unlockAsync x`.
#[lean_obj::lean_export("Lean.withoutModifyingEnv", erased = [0, 4], red_arg(x1, x2, x3, x5))]
pub fn without_modifying_env(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    fin: lean_types::init::control::except::MonadFinally<Obj>,
    x: Obj,
) -> Obj {
    let d = Dict::new(&monad);
    let caps = vec![d.inst(), menv.clone().into_obj(), fin.into_obj(), x];
    d.bind_with(menv.get_env().clone(), caps, |c, env| {
        let env = crate::env::environment::unlock_async(LeanEnvironment::from_obj(env));
        with_env_entry(
            Monad::from_obj(c[0].clone()),
            Value::from_obj(c[2].clone()),
            MonadEnv::from_obj(c[1].clone()),
            env,
            c[3].clone(),
        )
    })
}

/// `withoutModifyingEnv' x`: `x`'s result and the environment it left, the original environment
/// restored afterwards.
#[lean_obj::lean_export("Lean.withoutModifyingEnv'", erased = [0, 4], red_arg(x1, x2, x3, x5))]
pub fn without_modifying_env_prime(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    fin: lean_types::init::control::except::MonadFinally<Obj>,
    x: Obj,
) -> Obj {
    let d = Dict::new(&monad);
    let caps = vec![d.inst(), menv.clone().into_obj(), fin.into_obj(), x];
    d.bind_with(menv.get_env().clone(), caps, |c, env| {
        let monad = Monad::<Obj>::from_obj(c[0].clone());
        let menv = MonadEnv::<Obj>::from_obj(c[1].clone());
        let d = Dict::of(&c[0]);
        // `let a ← x; return (a, ← getEnv)`
        let body = d.bind_with(c[3].clone(), vec![d.inst(), c[1].clone()], |c, a| {
            let d = Dict::of(&c[0]);
            let menv = MonadEnv::<Obj>::cast_ref(&c[1]);
            d.bind_with(menv.get_env().clone(), vec![d.inst(), a], |c, e| {
                let pair = Obj::new_ctor(0, [c[1].clone(), e], 0).finish();
                Dict::of(&c[0]).pure(pair)
            })
        });
        try_finally(&monad, &c[2], body, set_env_with(&menv, env))
    })
}

/// `matchConstStructure`/`matchConstNonRecStructure`'s continuation: a single-constructor
/// inductive (and, `non_rec`, non-recursive with no indices) passes its constructor's value to
/// `k`; anything else is `failK ()`.
fn structure_k(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    fail_k: Obj,
    k: Obj,
    non_rec: bool,
) -> Obj {
    let caps = vec![
        monad.into_obj(),
        menv.into_obj(),
        merr.into_obj(),
        fail_k,
        k,
        Obj::boxed(non_rec as usize),
    ];
    Closure::from_fn_with(caps, 2, |c, a| {
        use lean_types::lean::declaration::{InductiveVal, InductiveValApi as _};
        let fail = || Closure::cast_ref(&c[3]).apply1(Obj::boxed(0));
        let ival = InductiveVal::cast_ref(&a[0]);
        if c[5].unbox() == Some(1)
            && (ival.is_rec() || *ival.num_indices() != lean_obj::Nat::small(0))
        {
            return fail();
        }
        let ctors: Vec<Name> = ival.ctors().iter().cloned().collect();
        let [ctor] = ctors.as_slice() else {
            return fail();
        };
        let q = get_const_info(
            Monad::from_obj(c[0].clone()),
            MonadEnv::from_obj(c[1].clone()),
            MonadError::from_obj(c[2].clone()),
            ctor.clone(),
        );
        let d = Dict::of(&c[0]);
        let caps = vec![c[3].clone(), c[4].clone(), a[0].clone(), a[1].clone()];
        d.bind_with(
            q,
            caps,
            |c, ci| match lean_types::lean::declaration::ConstantInfo::cast_ref(&ci).view() {
                ConstantInfoView::CtorInfo { val } => Closure::cast_ref(&c[1]).apply3(
                    c[2].clone(),
                    c[3].clone(),
                    val.clone().into_obj(),
                ),
                _ => Closure::cast_ref(&c[0]).apply1(Obj::boxed(0)),
            },
        )
    })
    .into_obj()
}

/// `matchConstStructure e failK k`: `e` a constant naming an inductive type with one
/// constructor (`k ival us cval`), else `failK ()`.
#[lean_obj::lean_export("Lean.matchConstStructure", erased = [0, 1], red_arg(x2, x3, x4, x5, x6, x7))]
pub fn match_const_structure(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    e: Expr,
    fail_k: Obj,
    k: Obj,
) -> Obj {
    let k2 = structure_k(monad.clone(), menv.clone(), merr, fail_k.clone(), k, false);
    match_const_induct(monad, menv, e, fail_k, k2)
}

/// `matchConstNonRecStructure e failK k`: as `matchConstStructure`, the inductive type also
/// non-recursive with no indices.
#[lean_obj::lean_export("Lean.matchConstNonRecStructure", erased = [0, 1], red_arg(x2, x3, x4, x5, x6, x7))]
pub fn match_const_non_rec_structure(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    e: Expr,
    fail_k: Obj,
    k: Obj,
) -> Obj {
    let k2 = structure_k(monad.clone(), menv.clone(), merr, fail_k.clone(), k, true);
    match_const_induct(monad, menv, e, fail_k, k2)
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

/// `evalConst α constName checkMeta`: `ofExcept <| (← getEnv).evalConst α (← getOptions)
/// constName checkMeta`.
#[lean_obj::lean_export("Lean.evalConst", erased = [0, 5], boxed, red_arg(x1, x2, x3, x4, x6, x7), red_arg_boxed)]
pub fn eval_const_m(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    merr: MonadError<Obj>,
    mopts: lean_types::lean::data::options::MonadOptions<Obj>,
    const_name: Name,
    check_meta: bool,
) -> Obj {
    let extra = vec![const_name.into_obj(), Obj::boxed(check_meta as usize)];
    with_env_opts(monad, menv, merr, mopts, extra, |c, env, opts| {
        let check_meta = c[4].unbox() == Some(1);
        crate::env::environment::eval_const(&env, opts, &name_cap(c, 3), check_meta).into_obj()
    })
}

/// `evalConstCheck α typeName constName`: `ofExcept <| (← getEnv).evalConstCheck α (← getOptions)
/// typeName constName`.
#[lean_obj::lean_export("Lean.evalConstCheck", erased = [0, 5], red_arg(x1, x2, x3, x4, x6, x7))]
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
