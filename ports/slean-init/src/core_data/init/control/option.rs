//! `Init.Control.Option` (`src/Init/Control/Option.lean`): the `OptionT` monad transformer, its
//! instances (`Monad`, `Alternative`, `MonadLift`, `MonadFunctor`, `MonadExceptOf`, `MonadAttach`,
//! `MonadControl`) and `ToBool (Option α)` (core_data lane, ported by perf-meta as agreed with
//! frontend; spec 002 FR29). The lambdas follow the module's compiled code: each instance is built
//! from partial applications of them over the base monad's dictionary.

use super::dict::{
    app_bind, app_e1, app_pure, app1, bind, bind_fn, erased, none, pap, proj, pure, pure_fn, some,
    unit,
};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::Option as LOption;
use lean_types::init::control::basic::{Alternative, MonadControl, ToBool};
use lean_types::init::control::monad_attach::MonadAttach;
use lean_types::init::prelude::{Inhabited, Monad, MonadExceptOf, MonadFunctor, MonadLift, Pure};

lean_obj::import! {
    pap fn p_bind_lam_0() -> Closure = "l_OptionT_bind___redArg___lam__0" / 3;
    pap fn p_monad_lam_0() -> Closure = "l_OptionT_instMonad___redArg___lam__0" / 3;
    pap fn p_monad_lam_1() -> Closure = "l_OptionT_instMonad___redArg___lam__1" / 5;
    pap fn p_monad_lam_2() -> Closure = "l_OptionT_instMonad___redArg___lam__2" / 3;
    pap fn p_monad_lam_3() -> Closure = "l_OptionT_instMonad___redArg___lam__3" / 5;
    pap fn p_monad_lam_4() -> Closure = "l_OptionT_instMonad___redArg___lam__4" / 3;
    pap fn p_monad_lam_5() -> Closure = "l_OptionT_instMonad___redArg___lam__5" / 4;
    pap fn p_monad_lam_6() -> Closure = "l_OptionT_instMonad___redArg___lam__6" / 5;
    pap fn p_monad_lam_7_boxed() -> Closure = "l_OptionT_instMonad___redArg___lam__7___boxed" / 3;
    pap fn p_monad_lam_8() -> Closure = "l_OptionT_instMonad___redArg___lam__8" / 4;
    pap fn p_monad_lam_9() -> Closure = "l_OptionT_instMonad___redArg___lam__9" / 5;
    pap fn p_monad_lam_10_boxed() -> Closure = "l_OptionT_instMonad___redArg___lam__10___boxed" / 3;
    pap fn p_monad_lam_11() -> Closure = "l_OptionT_instMonad___redArg___lam__11" / 5;
    pap fn p_pure() -> Closure = "l_OptionT_pure" / 4;
    pap fn p_bind() -> Closure = "l_OptionT_bind" / 6;
    pap fn p_fail() -> Closure = "l_OptionT_fail" / 3;
    pap fn p_or_else() -> Closure = "l_OptionT_orElse" / 5;
    pap fn p_lift() -> Closure = "l_OptionT_lift" / 4;
    pap fn p_lift_lam_0() -> Closure = "l_OptionT_lift___redArg___lam__0" / 2;
    pap fn p_or_else_lam_0() -> Closure = "l_OptionT_orElse___redArg___lam__0" / 3;
    pap fn p_try_catch() -> Closure = "l_OptionT_tryCatch" / 5;
    pap fn p_try_catch_lam_0() -> Closure = "l_OptionT_tryCatch___redArg___lam__0" / 3;
    pap fn p_except_of_lam_0() -> Closure = "l_OptionT_instMonadExceptOf___redArg___lam__0" / 3;
    pap fn p_except_of_lam_1() -> Closure = "l_OptionT_instMonadExceptOf___redArg___lam__1" / 4;
    pap fn p_except_of_punit_lam_0() -> Closure = "l_OptionT_instMonadExceptOfPUnit___redArg___lam__0" / 3;
    pap fn p_monad_functor_lam_0() -> Closure = "l_OptionT_instMonadFunctor___redArg___lam__0" / 3;
    pap fn p_attach_lam_0() -> Closure = "l_OptionT_instMonadAttach___redArg___lam__0" / 1;
    pap fn p_attach_lam_1() -> Closure = "l_OptionT_instMonadAttach___redArg___lam__1" / 5;
    pap fn p_control_lam_0_boxed() -> Closure = "l_instMonadControlOptionTOfMonad___redArg___lam__0___boxed" / 2;
    pap fn p_control_lam_1_boxed() -> Closure = "l_instMonadControlOptionTOfMonad___redArg___lam__1___boxed" / 2;
    pap fn p_control_lam_2() -> Closure = "l_instMonadControlOptionTOfMonad___redArg___lam__2" / 4;
    pap fn p_option_is_some_boxed() -> Closure = "l_Option_isSome___boxed" / 2;
}

/// The value of `some v` (`None` for `none`).
fn get(o: &Obj) -> Option<Obj> {
    o.ctor().map(|c| c.field(0).clone())
}

/// The value of an option let go of: what runs next holds it alone, as in compiled code, and updates
/// it in place when nothing else does.
fn take(o: Obj) -> Option<Obj> {
    get(&o)
}

/// `OptionT.run x := x` (Option.lean:31).
#[lean_obj::lean_export("OptionT.run", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn run(x: &Obj) -> Obj {
    x.clone()
}

/// `OptionT.mk x := x`.
#[lean_obj::lean_export("OptionT.mk", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn mk(x: &Obj) -> Obj {
    x.clone()
}

/// `OptionT.bind x f`: `match (← x) with | some a => f a | none => pure none`.
#[lean_obj::lean_export("OptionT.bind", erased = [0, 2, 3], red_arg(x1, x4, x5))]
pub fn bind_(monad: Monad<Obj>, x: Obj, f: Obj) -> Obj {
    let monad = monad.into_obj();
    let k = pap(p_bind_lam_0(), vec![pure_fn(&monad), f]);
    bind(&monad, x, k)
}

/// `OptionT.bind`'s continuation (its `_redArg._lam_0`).
#[lean_obj::lean_export("OptionT.bind._redArg._lam_0")]
pub fn bind_lam_0(pure: Obj, f: Obj, x: Obj) -> Obj {
    match take(x) {
        None => app_pure(&pure, none()),
        Some(a) => app1(f, a),
    }
}

/// `OptionT.pure a := pure (some a)`.
#[lean_obj::lean_export("OptionT.pure", erased = [0, 2], red_arg(x1, x3))]
pub fn pure_(monad: Monad<Obj>, a: Obj) -> Obj {
    let monad = monad.into_obj();
    pure(&monad, some(a))
}

/// `OptionT.fail := pure none`.
#[lean_obj::lean_export("OptionT.fail", erased = [0, 2], red_arg(x1))]
pub fn fail(monad: Monad<Obj>) -> Obj {
    let monad = monad.into_obj();
    pure(&monad, none())
}

/// `OptionT.orElse x y`: `match (← x) with | some a => pure (some a) | _ => y ()`.
#[lean_obj::lean_export("OptionT.orElse", erased = [0, 2], red_arg(x1, x3, x4))]
pub fn or_else(monad: Monad<Obj>, x: Obj, y: Obj) -> Obj {
    let monad = monad.into_obj();
    let k = pap(p_or_else_lam_0(), vec![y, pure_fn(&monad)]);
    bind(&monad, x, k)
}

/// `OptionT.orElse`'s continuation (its `_redArg._lam_0`).
#[lean_obj::lean_export("OptionT.orElse._redArg._lam_0")]
pub fn or_else_lam_0(y: Obj, pure: Obj, x: Obj) -> Obj {
    match get(&x) {
        None => app1(y, unit()),
        Some(_) => app_pure(&pure, x),
    }
}

/// `OptionT.lift x := return some (← x)`.
#[lean_obj::lean_export("OptionT.lift", erased = [0, 2], red_arg(x1, x3))]
pub fn lift(monad: Monad<Obj>, x: Obj) -> Obj {
    let monad = monad.into_obj();
    let k = pap(p_lift_lam_0(), vec![pure_fn(&monad)]);
    bind(&monad, x, k)
}

/// `OptionT.lift`'s continuation (its `_redArg._lam_0`): `pure (some a)`.
#[lean_obj::lean_export("OptionT.lift._redArg._lam_0")]
pub fn lift_lam_0(pure: Obj, a: Obj) -> Obj {
    app_pure(&pure, some(a))
}

/// `OptionT.tryCatch x handle`: `let some a ← x | handle ⟨⟩; pure (some a)`.
#[lean_obj::lean_export("OptionT.tryCatch", erased = [0, 2], red_arg(x1, x3, x4))]
pub fn try_catch(monad: Monad<Obj>, x: Obj, handle: Obj) -> Obj {
    let monad = monad.into_obj();
    let k = pap(p_try_catch_lam_0(), vec![handle, pure_fn(&monad)]);
    bind(&monad, x, k)
}

/// `OptionT.tryCatch`'s continuation (its `_redArg._lam_0`).
#[lean_obj::lean_export("OptionT.tryCatch._redArg._lam_0")]
pub fn try_catch_lam_0(handle: Obj, pure: Obj, x: Obj) -> Obj {
    match get(&x) {
        None => app1(handle, unit()),
        Some(_) => app_pure(&pure, x),
    }
}

/// The `Applicative (OptionT m)` the `Monad` and `Alternative` instances share: `map`, `mapConst`,
/// `pure`, `seq`, `seqLeft` and `seqRight` over the base monad's dictionary.
fn applicative(monad: &Obj) -> Obj {
    let m = || monad.clone();
    let functor = Obj::new_ctor(
        0,
        [
            pap(p_monad_lam_1(), vec![m()]),
            pap(p_monad_lam_3(), vec![m()]),
        ],
        0,
    )
    .finish();
    Obj::new_ctor(
        0,
        [
            functor,
            pap(p_pure(), vec![erased(), m()]),
            pap(p_monad_lam_6(), vec![m()]),
            pap(p_monad_lam_9(), vec![m()]),
            pap(p_monad_lam_11(), vec![m()]),
        ],
        0,
    )
    .finish()
}

/// `instance : Monad (OptionT m)` (`pure := OptionT.pure`, `bind := OptionT.bind`, the rest
/// derived).
#[lean_obj::lean_export("OptionT.instMonad", erased = [0], red_arg(x1))]
pub fn inst_monad(monad: Monad<Obj>) -> Monad<Obj> {
    let monad = monad.into_obj();
    let app = applicative(&monad);
    Monad::from_obj(Obj::new_ctor(0, [app, pap(p_bind(), vec![erased(), monad])], 0).finish())
}

/// `map f x`'s continuation (`_lam_0`): `pure (f <$> a?)`.
#[lean_obj::lean_export("OptionT.instMonad._redArg._lam_0")]
pub fn inst_monad_lam_0(pure: Obj, f: Obj, x: Obj) -> Obj {
    match take(x) {
        None => app_pure(&pure, none()),
        Some(a) => app_pure(&pure, some(app1(f, a))),
    }
}

/// `map f x` (`_lam_1`).
#[lean_obj::lean_export("OptionT.instMonad._redArg._lam_1", erased = [1, 2])]
pub fn inst_monad_lam_1(monad: Obj, f: Obj, x: Obj) -> Obj {
    let k = pap(p_monad_lam_0(), vec![pure_fn(&monad), f]);
    bind(&monad, x, k)
}

/// `mapConst a x`'s continuation (`_lam_2`).
#[lean_obj::lean_export("OptionT.instMonad._redArg._lam_2")]
pub fn inst_monad_lam_2(pure: Obj, a: Obj, x: Obj) -> Obj {
    match take(x) {
        None => app_pure(&pure, none()),
        Some(_) => app_pure(&pure, some(a)),
    }
}

/// `mapConst a x` (`_lam_3`).
#[lean_obj::lean_export("OptionT.instMonad._redArg._lam_3", erased = [1, 2])]
pub fn inst_monad_lam_3(monad: Obj, a: Obj, x: Obj) -> Obj {
    let k = pap(p_monad_lam_2(), vec![pure_fn(&monad), a]);
    bind(&monad, x, k)
}

/// `seq`'s inner continuation (`_lam_4`): applies the function to the argument's value.
#[lean_obj::lean_export("OptionT.instMonad._redArg._lam_4")]
pub fn inst_monad_lam_4(pure: Obj, f: Obj, x: Obj) -> Obj {
    match take(x) {
        None => app_pure(&pure, none()),
        Some(a) => app_pure(&pure, some(app1(f, a))),
    }
}

/// `seq`'s outer continuation (`_lam_5`): on `some f`, runs the argument's thunk.
#[lean_obj::lean_export("OptionT.instMonad._redArg._lam_5")]
pub fn inst_monad_lam_5(pure: Obj, thunk: Obj, bind_fn: Obj, fx: Obj) -> Obj {
    match take(fx) {
        None => app_pure(&pure, none()),
        Some(f) => {
            let k = pap(p_monad_lam_4(), vec![pure, f]);
            app_bind(&bind_fn, app1(thunk, unit()), k)
        }
    }
}

/// `seq mf thunk` (`_lam_6`).
#[lean_obj::lean_export("OptionT.instMonad._redArg._lam_6", erased = [1, 2])]
pub fn inst_monad_lam_6(monad: Obj, mf: Obj, thunk: Obj) -> Obj {
    let b = bind_fn(&monad);
    let k = pap(p_monad_lam_5(), vec![pure_fn(&monad), thunk, b.clone()]);
    app_bind(&b, mf, k)
}

/// `seqLeft`'s inner continuation (`_lam_7`): the first result, once the second is `some`.
#[lean_obj::lean_export("OptionT.instMonad._redArg._lam_7", boxed)]
pub fn inst_monad_lam_7(pure: Obj, first: Obj, second: &Obj) -> Obj {
    match get(second) {
        None => app_pure(&pure, none()),
        Some(_) => app_pure(&pure, first),
    }
}

/// `seqLeft`'s outer continuation (`_lam_8`).
#[lean_obj::lean_export("OptionT.instMonad._redArg._lam_8")]
pub fn inst_monad_lam_8(pure: Obj, thunk: Obj, bind_fn: Obj, first: Obj) -> Obj {
    match get(&first) {
        None => app_pure(&pure, first),
        Some(_) => {
            let k = pap(p_monad_lam_7_boxed(), vec![pure, first]);
            app_bind(&bind_fn, app1(thunk, unit()), k)
        }
    }
}

/// `seqLeft ma thunk` (`_lam_9`).
#[lean_obj::lean_export("OptionT.instMonad._redArg._lam_9", erased = [1, 2])]
pub fn inst_monad_lam_9(monad: Obj, ma: Obj, thunk: Obj) -> Obj {
    let b = bind_fn(&monad);
    let k = pap(p_monad_lam_8(), vec![pure_fn(&monad), thunk, b.clone()]);
    app_bind(&b, ma, k)
}

/// `seqRight`'s continuation (`_lam_10`): on `some`, the second action.
#[lean_obj::lean_export("OptionT.instMonad._redArg._lam_10", boxed)]
pub fn inst_monad_lam_10(pure: Obj, thunk: Obj, first: &Obj) -> Obj {
    match get(first) {
        None => app_pure(&pure, none()),
        Some(_) => app1(thunk, unit()),
    }
}

/// `seqRight ma thunk` (`_lam_11`).
#[lean_obj::lean_export("OptionT.instMonad._redArg._lam_11", erased = [1, 2])]
pub fn inst_monad_lam_11(monad: Obj, ma: Obj, thunk: Obj) -> Obj {
    let k = pap(p_monad_lam_10_boxed(), vec![pure_fn(&monad), thunk]);
    bind(&monad, ma, k)
}

/// `instance [Pure m] : Inhabited (OptionT m α)`: `pure none`.
#[lean_obj::lean_export("OptionT.instInhabitedOfPure", erased = [0, 1], red_arg(x2))]
pub fn inst_inhabited_of_pure(pure: Pure<Obj>) -> Inhabited<Obj> {
    Inhabited::from_obj(app_pure(&pure.into_obj(), none()))
}

/// `instance : Alternative (OptionT m)` (`failure := OptionT.fail`, `orElse := OptionT.orElse`).
#[lean_obj::lean_export("OptionT.instAlternative", erased = [0], red_arg(x1))]
pub fn inst_alternative(monad: Monad<Obj>) -> Alternative<Obj> {
    let monad = monad.into_obj();
    let app = applicative(&monad);
    Alternative::from_obj(
        Obj::new_ctor(
            0,
            [
                app,
                pap(p_fail(), vec![erased(), monad.clone()]),
                pap(p_or_else(), vec![erased(), monad]),
            ],
            0,
        )
        .finish(),
    )
}

/// `instance : MonadLift m (OptionT m) := ⟨OptionT.lift⟩`.
#[lean_obj::lean_export("OptionT.instMonadLift", erased = [0], red_arg(x1))]
pub fn inst_monad_lift(monad: Monad<Obj>) -> MonadLift<Obj> {
    MonadLift::from_obj(pap(p_lift(), vec![erased(), monad.into_obj()]))
}

/// `instance : MonadFunctor m (OptionT m) := ⟨fun f x => f x⟩`.
#[lean_obj::lean_export("OptionT.instMonadFunctor", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_monad_functor() -> MonadFunctor<Obj> {
    MonadFunctor::from_obj(p_monad_functor_lam_0().into_obj())
}

/// `MonadFunctor`'s `fun f x => f x` (its `_redArg._lam_0`).
#[lean_obj::lean_export("OptionT.instMonadFunctor._redArg._lam_0", erased = [0])]
pub fn inst_monad_functor_lam_0(f: Obj, x: Obj) -> Obj {
    app_e1(&f, x)
}

/// `instance : MonadExceptOf PUnit (OptionT m)` (`throw _ := OptionT.fail`, `tryCatch :=
/// OptionT.tryCatch`).
#[lean_obj::lean_export("OptionT.instMonadExceptOfPUnit", erased = [0], red_arg(x1))]
pub fn inst_monad_except_of_punit(monad: Monad<Obj>) -> MonadExceptOf<Obj> {
    let monad = monad.into_obj();
    MonadExceptOf::from_obj(
        Obj::new_ctor(
            0,
            [
                pap(p_except_of_punit_lam_0(), vec![monad.clone()]),
                pap(p_try_catch(), vec![erased(), monad]),
            ],
            0,
        )
        .finish(),
    )
}

/// `throw _ := OptionT.fail` (its `_redArg._lam_0`).
#[lean_obj::lean_export("OptionT.instMonadExceptOfPUnit._redArg._lam_0", erased = [1])]
pub fn inst_monad_except_of_punit_lam_0(monad: Obj, _e: Obj) -> Obj {
    pure(&monad, none())
}

/// `instance [MonadExceptOf ε m] : MonadExceptOf ε (OptionT m)` (`throwThe` and `tryCatchThe` of
/// the base).
#[lean_obj::lean_export("OptionT.instMonadExceptOf", erased = [0, 1], red_arg(x2))]
pub fn inst_monad_except_of(base: MonadExceptOf<Obj>) -> MonadExceptOf<Obj> {
    let base = base.into_obj();
    MonadExceptOf::from_obj(
        Obj::new_ctor(
            0,
            [
                pap(p_except_of_lam_0(), vec![base.clone()]),
                pap(p_except_of_lam_1(), vec![base]),
            ],
            0,
        )
        .finish(),
    )
}

/// `throw e := OptionT.mk <| throwThe ε e` (its `_redArg._lam_0`).
#[lean_obj::lean_export("OptionT.instMonadExceptOf._redArg._lam_0", erased = [1])]
pub fn inst_monad_except_of_lam_0(base: Obj, e: Obj) -> Obj {
    app_e1(&proj(&base, 0), e)
}

/// `tryCatch x handle := OptionT.mk <| tryCatchThe ε x handle` (its `_redArg._lam_1`).
#[lean_obj::lean_export("OptionT.instMonadExceptOf._redArg._lam_1", erased = [1])]
pub fn inst_monad_except_of_lam_1(base: Obj, x: Obj, handle: Obj) -> Obj {
    Closure::from_obj(proj(&base, 1)).into_apply(vec![erased(), x, handle])
}

/// `instance [MonadAttach m] : MonadAttach (OptionT m)`: `attach x := .mk (... <$> MonadAttach.attach
/// x.run)`, a closure over the base functor and `attach`.
#[lean_obj::lean_export("OptionT.instMonadAttach", erased = [0], red_arg(x1, x2))]
pub fn inst_monad_attach(monad: Monad<Obj>, attach: MonadAttach<Obj>) -> MonadAttach<Obj> {
    let functor = proj(&proj(&monad.into_obj(), 0), 0);
    MonadAttach::from_obj(pap(
        p_attach_lam_1(),
        vec![functor, attach.into_obj(), p_attach_lam_0().into_obj()],
    ))
}

/// `MonadAttach`'s value map (its `_redArg._lam_0`): `⟨some a, h⟩ ↦ some ⟨a, h⟩`, `⟨none, _⟩ ↦
/// none` (the subtypes are their values).
#[lean_obj::lean_export("OptionT.instMonadAttach._redArg._lam_0")]
pub fn inst_monad_attach_lam_0(x: Obj) -> Obj {
    match get(&x) {
        None => none(),
        Some(_) => x,
    }
}

/// `attach x` (its `_redArg._lam_1`).
#[lean_obj::lean_export("OptionT.instMonadAttach._redArg._lam_1", erased = [3])]
pub fn inst_monad_attach_lam_1(functor: Obj, attach: Obj, f: Obj, x: Obj) -> Obj {
    let attached = app_e1(&attach, x);
    Closure::from_obj(proj(&functor, 0)).into_apply(vec![erased(), erased(), f, attached])
}

/// `instance : ToBool (Option α) := ⟨Option.isSome⟩`.
#[lean_obj::lean_export("instToBoolOption", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_to_bool_option() -> ToBool<LOption<Obj>> {
    ToBool::from_obj(pap(p_option_is_some_boxed(), vec![erased()]))
}

/// `instance [Monad m] : MonadControl m (OptionT m)` (`liftWith f := liftM <| f fun x => x.run`,
/// `restoreM x := x`).
#[lean_obj::lean_export("instMonadControlOptionTOfMonad", erased = [0], red_arg(x1))]
pub fn inst_monad_control_option_t_of_monad(monad: Monad<Obj>) -> MonadControl<Obj> {
    let monad = monad.into_obj();
    let run = p_control_lam_0_boxed().into_obj();
    MonadControl::from_obj(
        Obj::new_ctor(
            0,
            [
                pap(p_control_lam_2(), vec![monad, run]),
                p_control_lam_1_boxed().into_obj(),
            ],
            0,
        )
        .finish(),
    )
}

/// `fun x => x.run` (its `_redArg._lam_0`).
#[lean_obj::lean_export("instMonadControlOptionTOfMonad._redArg._lam_0", erased = [0], boxed)]
pub fn inst_monad_control_lam_0(x: &Obj) -> Obj {
    x.clone()
}

/// `restoreM x := x` (its `_redArg._lam_1`).
#[lean_obj::lean_export("instMonadControlOptionTOfMonad._redArg._lam_1", erased = [0], boxed)]
pub fn inst_monad_control_lam_1(x: &Obj) -> Obj {
    x.clone()
}

/// `liftWith f := liftM <| f fun x => x.run` (its `_redArg._lam_2`).
#[lean_obj::lean_export("instMonadControlOptionTOfMonad._redArg._lam_2", erased = [2])]
pub fn inst_monad_control_lam_2(monad: Obj, run: Obj, f: Obj) -> Obj {
    let x = app1(f, run);
    let k = pap(p_lift_lam_0(), vec![pure_fn(&monad)]);
    bind(&monad, x, k)
}
