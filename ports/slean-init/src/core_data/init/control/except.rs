//! `Init.Control.Except` (`src/Init/Control/Except.lean`): `Except`'s operations and monad,
//! the `ExceptT` monad transformer and its instances, `MonadFinally` (`tryFinally`, `Id.finally`,
//! `ExceptT.finally`), `MonadExcept.orelse'`, `observing` and `liftExcept` (core_data lane, ported by
//! perf-meta as agreed with frontend; spec 002 FR29). The lambdas follow the module's compiled code:
//! each instance is built from partial applications of them over the base monad's dictionary.

use super::dict::{
    app_bind, app_e1, app_pure, app1, bind_fn, erased, none, pap, proj, pure_fn, some, unit,
};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::Option as LOption;
use lean_types::init::control::basic::MonadControl;
use lean_types::init::control::except::MonadFinally;
use lean_types::init::control::monad_attach::MonadAttach;
use lean_types::init::prelude::{
    Except, Functor, Inhabited, Monad, MonadExcept, MonadExceptOf, MonadFunctor, MonadLift, Pure,
};

lean_obj::import! {
    pap fn p_except_map() -> Closure = "l_Except_map" / 5;
    pap fn p_except_pure() -> Closure = "l_Except_pure" / 3;
    pap fn p_except_bind() -> Closure = "l_Except_bind" / 5;
    pap fn p_except_map_error() -> Closure = "l_Except_mapError" / 5;
    pap fn p_except_try_catch() -> Closure = "l_Except_tryCatch" / 4;
    pap fn p_except_monad_lam_0() -> Closure = "l_Except_instMonad___redArg___lam__0" / 4;
    pap fn p_except_monad_lam_1() -> Closure = "l_Except_instMonad___redArg___lam__1" / 4;
    pap fn p_except_monad_lam_2_boxed() -> Closure = "l_Except_instMonad___redArg___lam__2___boxed" / 4;
    pap fn p_except_monad_lam_3() -> Closure = "l_Except_instMonad___redArg___lam__3" / 4;
    pap fn p_bind_cont() -> Closure = "l_ExceptT_bindCont" / 7;
    pap fn p_map() -> Closure = "l_ExceptT_map" / 7;
    pap fn p_pure() -> Closure = "l_ExceptT_pure" / 5;
    pap fn p_bind() -> Closure = "l_ExceptT_bind" / 7;
    pap fn p_lift() -> Closure = "l_ExceptT_lift" / 5;
    pap fn p_try_catch() -> Closure = "l_ExceptT_tryCatch" / 6;
    pap fn p_monad_lam_0() -> Closure = "l_ExceptT_instMonad___redArg___lam__0" / 3;
    pap fn p_monad_lam_1() -> Closure = "l_ExceptT_instMonad___redArg___lam__1" / 5;
    pap fn p_monad_lam_2() -> Closure = "l_ExceptT_instMonad___redArg___lam__2" / 3;
    pap fn p_monad_lam_3() -> Closure = "l_ExceptT_instMonad___redArg___lam__3" / 4;
    pap fn p_monad_lam_4() -> Closure = "l_ExceptT_instMonad___redArg___lam__4" / 5;
    pap fn p_monad_lam_5_boxed() -> Closure = "l_ExceptT_instMonad___redArg___lam__5___boxed" / 3;
    pap fn p_monad_lam_6() -> Closure = "l_ExceptT_instMonad___redArg___lam__6" / 5;
    pap fn p_monad_lam_7() -> Closure = "l_ExceptT_instMonad___redArg___lam__7" / 5;
    pap fn p_monad_lam_8_boxed() -> Closure = "l_ExceptT_instMonad___redArg___lam__8___boxed" / 2;
    pap fn p_monad_lam_9() -> Closure = "l_ExceptT_instMonad___redArg___lam__9" / 5;
    pap fn p_finally_lam_0() -> Closure = "l_ExceptT_finally___redArg___lam__0" / 2;
    pap fn p_finally_lam_1() -> Closure = "l_ExceptT_finally___redArg___lam__1" / 2;
    pap fn p_finally_lam_2() -> Closure = "l_ExceptT_finally___redArg___lam__2" / 7;
    pap fn p_monad_functor_lam_0() -> Closure = "l_ExceptT_instMonadFunctor___redArg___lam__0" / 3;
    pap fn p_lift_except_lam_0() -> Closure = "l_ExceptT_instMonadLiftExcept___redArg___lam__0" / 3;
    pap fn p_lift_lam_0() -> Closure = "l_ExceptT_lift___redArg___lam__0" / 1;
    pap fn p_map_lam_0() -> Closure = "l_ExceptT_map___redArg___lam__0" / 3;
    pap fn p_run_catch_lam_0() -> Closure = "l_ExceptT_runCatch___redArg___lam__0" / 2;
    pap fn p_run_k_lam_0() -> Closure = "l_ExceptT_runK___redArg___lam__0" / 3;
    pap fn p_try_catch_lam_0() -> Closure = "l_ExceptT_tryCatch___redArg___lam__0" / 3;
    pap fn p_orelse_lam_0_boxed() -> Closure = "l_MonadExcept_orelse_x27___redArg___lam__0___boxed" / 4;
    pap fn p_orelse_lam_1_boxed() -> Closure = "l_MonadExcept_orelse_x27___redArg___lam__1___boxed" / 5;
    pap fn p_attach_lam_0() -> Closure = "l_instMonadAttachExceptTOfMonad___redArg___lam__0" / 1;
    pap fn p_attach_lam_1() -> Closure = "l_instMonadAttachExceptTOfMonad___redArg___lam__1" / 5;
    pap fn p_control_lam_0_boxed() -> Closure = "l_instMonadControlExceptTOfMonad___redArg___lam__0___boxed" / 2;
    pap fn p_control_lam_1_boxed() -> Closure = "l_instMonadControlExceptTOfMonad___redArg___lam__1___boxed" / 2;
    pap fn p_control_lam_2() -> Closure = "l_instMonadControlExceptTOfMonad___redArg___lam__2" / 5;
    pap fn p_except_of_except_lam_0() -> Closure = "l_instMonadExceptOfExcept___redArg___lam__0" / 2;
    pap fn p_except_of_t_lam_0() -> Closure = "l_instMonadExceptOfExceptT___redArg___lam__0" / 3;
    pap fn p_except_of_t_lam_1() -> Closure = "l_instMonadExceptOfExceptT___redArg___lam__1" / 4;
    pap fn p_except_of_t_of_monad_lam_0() -> Closure = "l_instMonadExceptOfExceptTOfMonad___redArg___lam__0" / 3;
    pap fn p_observing_lam_0() -> Closure = "l_observing___redArg___lam__0" / 2;
    pap fn p_observing_lam_1() -> Closure = "l_observing___redArg___lam__1" / 2;
    pap fn p_try_finally_lam_0_boxed() -> Closure = "l_tryFinally___redArg___lam__0___boxed" / 2;
    pap fn p_try_finally_lam_1_boxed() -> Closure = "l_tryFinally___redArg___lam__1___boxed" / 1;
}

/// `Except.error e`.
fn error(e: Obj) -> Obj {
    Obj::new_ctor(0, [e], 0).finish()
}

/// `Except.ok a`.
fn ok(a: Obj) -> Obj {
    Obj::new_ctor(1, [a], 0).finish()
}

/// `Except`'s two cases: `Err(e)` for `.error e`, `Ok(a)` for `.ok a`.
fn view(x: &Obj) -> Result<Obj, Obj> {
    let c = x.ctor().expect("an Except");
    let v = c.field(0).clone();
    if c.tag() == 0 { Err(v) } else { Ok(v) }
}

/// [`view`] of an `Except` let go of: what runs next holds its value alone, as in compiled code, and
/// updates it in place when nothing else does.
fn own(x: Obj) -> Result<Obj, Obj> {
    view(&x)
}

/// The value of an `.ok`, as [`own`] gives it; an `.error` itself.
fn ok_of(x: Obj) -> Result<Obj, Obj> {
    view(&x).map_err(|_| x)
}

/// The error of an `.error`, as [`own`] gives it; an `.ok` itself.
fn error_of(x: Obj) -> Result<Obj, Obj> {
    view(&x).map(|_| x)
}

/// `(a, b)`.
fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}

/// The base monad's `Functor.map`.
fn map_of(monad: &Obj) -> Obj {
    proj(&proj(&proj(monad, 0), 0), 0)
}

/// `ExceptT.bindCont f` over the monad `m`, partially applied (a closure on the result).
fn bind_cont_pap(monad: &Obj, f: Obj) -> Obj {
    pap(
        p_bind_cont(),
        vec![erased(), erased(), monad.clone(), erased(), erased(), f],
    )
}

// ----- Except -----

/// `Except.pure a := .ok a`.
#[lean_obj::lean_export("Except.pure", erased = [0, 1], red_arg(x2))]
pub fn except_pure(a: Obj) -> Except<Obj, Obj> {
    Except::from_obj({ ok(a) })
}

/// `Except.map f`: `.error err ↦ .error err`, `.ok v ↦ .ok (f v)`.
#[lean_obj::lean_export("Except.map", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn except_map(f: Obj, x: Except<Obj, Obj>) -> Except<Obj, Obj> {
    let x = x.into_obj();
    Except::from_obj({
        match ok_of(x) {
            Err(x) => x,
            Ok(v) => ok(app1(f, v)),
        }
    })
}

/// `Except.mapError f`: `.error err ↦ .error (f err)`, `.ok v ↦ .ok v`.
#[lean_obj::lean_export("Except.mapError", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn except_map_error(f: Obj, x: Except<Obj, Obj>) -> Except<Obj, Obj> {
    let x = x.into_obj();
    Except::from_obj({
        match error_of(x) {
            Err(e) => error(app1(f, e)),
            Ok(x) => x,
        }
    })
}

/// `Except.bind ma f`.
#[lean_obj::lean_export("Except.bind", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn except_bind(ma: Except<Obj, Obj>, f: Obj) -> Except<Obj, Obj> {
    let ma = ma.into_obj();
    Except::from_obj({
        match ok_of(ma) {
            Err(ma) => ma,
            Ok(v) => app1(f, v),
        }
    })
}

/// `Except.toBool`: `true` for `.ok`.
#[lean_obj::lean_export("Except.toBool", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn except_to_bool(x: &Except<Obj, Obj>) -> bool {
    let x = x.obj();
    view(x).is_ok()
}

/// `Except.isOk := Except.toBool`.
#[lean_obj::lean_export("Except.isOk", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn except_is_ok(x: &Except<Obj, Obj>) -> bool {
    let x = x.obj();
    view(x).is_ok()
}

/// `Except.toOption`: `.ok a ↦ some a`, `.error _ ↦ none`.
#[lean_obj::lean_export("Except.toOption", erased = [0, 1], red_arg(x2))]
pub fn except_to_option(x: Except<Obj, Obj>) -> LOption<Obj> {
    let x = x.into_obj();
    LOption::from_obj({
        match view(&x) {
            Err(_) => none(),
            Ok(a) => some(a),
        }
    })
}

/// `Except.tryCatch ma handle`: `.ok a ↦ .ok a`, `.error e ↦ handle e`.
#[lean_obj::lean_export("Except.tryCatch", erased = [0, 1], red_arg(x2, x3))]
pub fn except_try_catch(ma: Except<Obj, Obj>, handle: Obj) -> Except<Obj, Obj> {
    let ma = ma.into_obj();
    Except::from_obj({
        match error_of(ma) {
            Err(e) => app1(handle, e),
            Ok(ma) => ma,
        }
    })
}

/// `Except.orElseLazy x y`: `.ok a ↦ .ok a`, `.error _ ↦ y ()`.
#[lean_obj::lean_export("Except.orElseLazy", erased = [0, 1], boxed, red_arg(x2 borrowed, x3), red_arg_boxed)]
pub fn except_or_else_lazy(x: &Except<Obj, Obj>, y: Obj) -> Except<Obj, Obj> {
    let x = x.obj();
    Except::from_obj({
        match view(x) {
            Err(_) => app1(y, unit()),
            Ok(_) => x.clone(),
        }
    })
}

/// `Except.map.match_1.splitter`: the compiled splitter of `Except.map`'s match.
#[lean_obj::lean_export("_private.Init.Control.Except.0.Except.map.match_1.splitter", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn except_map_match_1_splitter(x: Except<Obj, Obj>, on_error: Obj, on_ok: Obj) -> Obj {
    let x = x.into_obj();
    match own(x) {
        Err(e) => app1(on_error, e),
        Ok(v) => app1(on_ok, v),
    }
}

/// `instance : Monad (Except ε)` (`pure`, `bind`, `map`; the rest derived).
#[lean_obj::lean_export("Except.instMonad", erased = [0], red_arg(void), red_arg_boxed)]
pub fn except_inst_monad() -> Monad<Except<Obj, Obj>> {
    Monad::from_obj({
        let functor = Obj::new_ctor(
            0,
            [
                pap(p_except_map(), vec![erased()]),
                p_except_monad_lam_0().into_obj(),
            ],
            0,
        )
        .finish();
        let app = Obj::new_ctor(
            0,
            [
                functor,
                pap(p_except_pure(), vec![erased()]),
                p_except_monad_lam_1().into_obj(),
                p_except_monad_lam_2_boxed().into_obj(),
                p_except_monad_lam_3().into_obj(),
            ],
            0,
        )
        .finish();
        Obj::new_ctor(0, [app, pap(p_except_bind(), vec![erased()])], 0).finish()
    })
}

/// `mapConst a x` (`_lam_0`).
#[lean_obj::lean_export("Except.instMonad._redArg._lam_0", erased = [0, 1])]
pub fn except_inst_monad_lam_0(a: Obj, x: Obj) -> Obj {
    match view(&x) {
        Err(_) => x,
        Ok(_) => ok(a),
    }
}

/// `seq mf thunk` (`_lam_1`).
#[lean_obj::lean_export("Except.instMonad._redArg._lam_1", erased = [0, 1])]
pub fn except_inst_monad_lam_1(mf: Obj, thunk: Obj) -> Obj {
    match ok_of(mf) {
        Err(mf) => mf,
        Ok(f) => {
            let x = app1(thunk, unit());
            match ok_of(x) {
                Err(x) => x,
                Ok(v) => ok(app1(f, v)),
            }
        }
    }
}

/// `seqLeft x thunk` (`_lam_2`).
#[lean_obj::lean_export("Except.instMonad._redArg._lam_2", erased = [0, 1], boxed)]
pub fn except_inst_monad_lam_2(x: &Obj, thunk: Obj) -> Obj {
    match view(x) {
        Err(_) => x.clone(),
        Ok(_) => {
            let y = app1(thunk, unit());
            match view(&y) {
                Err(_) => y,
                Ok(_) => x.clone(),
            }
        }
    }
}

/// `seqRight x thunk` (`_lam_3`).
#[lean_obj::lean_export("Except.instMonad._redArg._lam_3", erased = [0, 1])]
pub fn except_inst_monad_lam_3(x: Obj, thunk: Obj) -> Obj {
    match ok_of(x) {
        Err(x) => x,
        Ok(_) => app1(thunk, unit()),
    }
}

// ----- ExceptT -----

/// `ExceptT.mk x := x`.
#[lean_obj::lean_export("ExceptT.mk", erased = [0, 1, 2], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn mk(x: &Obj) -> Obj {
    x.clone()
}

/// `ExceptT.run x := x`.
#[lean_obj::lean_export("ExceptT.run", erased = [0, 1, 2], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn run(x: &Obj) -> Obj {
    x.clone()
}

/// `ExceptT.runK x ok error := x.run >>= (·.casesOn error ok)`.
#[lean_obj::lean_export("ExceptT.runK", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn run_k(monad: Monad<Obj>, x: Obj, on_ok: Obj, on_error: Obj) -> Obj {
    let monad = monad.into_obj();
    let k = pap(p_run_k_lam_0(), vec![on_error, on_ok]);
    app_bind(&bind_fn(&monad), x, k)
}

/// `runK`'s case split (its `_redArg._lam_0`).
#[lean_obj::lean_export("ExceptT.runK._redArg._lam_0")]
pub fn run_k_lam_0(on_error: Obj, on_ok: Obj, r: Obj) -> Obj {
    match own(r) {
        Err(e) => app1(on_error, e),
        Ok(a) => app1(on_ok, a),
    }
}

/// `ExceptT.runCatch x := x.runK pure pure`.
#[lean_obj::lean_export("ExceptT.runCatch", erased = [0, 1], red_arg(x2, x3))]
pub fn run_catch(monad: Monad<Obj>, x: Obj) -> Obj {
    let monad = monad.into_obj();
    let k = pap(p_run_catch_lam_0(), vec![pure_fn(&monad)]);
    app_bind(&bind_fn(&monad), x, k)
}

/// `runCatch`'s `pure` of either case (its `_redArg._lam_0`).
#[lean_obj::lean_export("ExceptT.runCatch._redArg._lam_0")]
pub fn run_catch_lam_0(pure: Obj, r: Obj) -> Obj {
    let (Ok(v) | Err(v)) = own(r);
    app_pure(&pure, v)
}

/// `ExceptT.pure a := pure (.ok a)`.
#[lean_obj::lean_export("ExceptT.pure", erased = [0, 1, 3], red_arg(x2, x4))]
pub fn pure_(monad: Monad<Obj>, a: Obj) -> Obj {
    let monad = monad.into_obj();
    app_pure(&pure_fn(&monad), ok(a))
}

/// `ExceptT.bindCont f`: `.ok a ↦ f a`, `.error e ↦ pure (.error e)`.
#[lean_obj::lean_export("ExceptT.bindCont", erased = [0, 1, 3, 4], red_arg(x2, x5, x6))]
pub fn bind_cont(monad: Monad<Obj>, f: Obj, r: Except<Obj, Obj>) -> Obj {
    let monad = monad.into_obj();
    let r = r.into_obj();
    match ok_of(r) {
        Err(r) => app_pure(&pure_fn(&monad), r),
        Ok(a) => app1(f, a),
    }
}

/// `ExceptT.bind ma f := ma >>= ExceptT.bindCont f`.
#[lean_obj::lean_export("ExceptT.bind", erased = [0, 1, 3, 4], red_arg(x2, x5, x6))]
pub fn bind_(monad: Monad<Obj>, ma: Obj, f: Obj) -> Obj {
    let monad = monad.into_obj();
    let k = bind_cont_pap(&monad, f);
    app_bind(&bind_fn(&monad), ma, k)
}

/// `ExceptT.map f x`.
#[lean_obj::lean_export("ExceptT.map", erased = [0, 1, 3, 4], red_arg(x2, x5, x6))]
pub fn map(monad: Monad<Obj>, f: Obj, x: Obj) -> Obj {
    let monad = monad.into_obj();
    let k = pap(p_map_lam_0(), vec![pure_fn(&monad), f]);
    app_bind(&bind_fn(&monad), x, k)
}

/// `ExceptT.map`'s continuation (its `_redArg._lam_0`).
#[lean_obj::lean_export("ExceptT.map._redArg._lam_0")]
pub fn map_lam_0(pure: Obj, f: Obj, r: Obj) -> Obj {
    match ok_of(r) {
        Err(r) => app_pure(&pure, r),
        Ok(a) => app_pure(&pure, ok(app1(f, a))),
    }
}

/// `ExceptT.lift t := Except.ok <$> t`.
#[lean_obj::lean_export("ExceptT.lift", erased = [0, 1, 3], red_arg(x2, x4))]
pub fn lift(monad: Monad<Obj>, t: Obj) -> Obj {
    let monad = monad.into_obj();
    Closure::from_obj(map_of(&monad)).into_apply(vec![
        erased(),
        erased(),
        p_lift_lam_0().into_obj(),
        t,
    ])
}

/// `Except.ok` (`ExceptT.lift`'s `_redArg._lam_0`).
#[lean_obj::lean_export("ExceptT.lift._redArg._lam_0")]
pub fn lift_lam_0(a: Obj) -> Obj {
    ok(a)
}

/// `ExceptT.tryCatch ma handle`.
#[lean_obj::lean_export("ExceptT.tryCatch", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn try_catch(monad: Monad<Obj>, ma: Obj, handle: Obj) -> Obj {
    let monad = monad.into_obj();
    let k = pap(p_try_catch_lam_0(), vec![handle, pure_fn(&monad)]);
    app_bind(&bind_fn(&monad), ma, k)
}

/// `ExceptT.tryCatch`'s continuation (its `_redArg._lam_0`).
#[lean_obj::lean_export("ExceptT.tryCatch._redArg._lam_0")]
pub fn try_catch_lam_0(handle: Obj, pure: Obj, r: Obj) -> Obj {
    match error_of(r) {
        Err(e) => app1(handle, e),
        Ok(r) => app_pure(&pure, r),
    }
}

/// `ExceptT.adapt f x := Except.mapError f <$> x`.
#[lean_obj::lean_export("ExceptT.adapt", erased = [0, 1, 3, 4], red_arg(x2, x5, x6))]
pub fn adapt(monad: Monad<Obj>, f: Obj, x: Obj) -> Obj {
    let monad = monad.into_obj();
    let g = pap(p_except_map_error(), vec![erased(), erased(), erased(), f]);
    Closure::from_obj(map_of(&monad)).into_apply(vec![erased(), erased(), g, x])
}

/// `instance : Monad (ExceptT ε m)` (`pure`, `bind`, `map`; the rest derived).
#[lean_obj::lean_export("ExceptT.instMonad", erased = [0, 1], red_arg(x2))]
pub fn inst_monad(monad: Monad<Obj>) -> Monad<Obj> {
    let monad = monad.into_obj();
    Monad::from_obj({
        let m = || monad.clone();
        let functor = Obj::new_ctor(
            0,
            [
                pap(p_map(), vec![erased(), erased(), m()]),
                pap(p_monad_lam_1(), vec![m()]),
            ],
            0,
        )
        .finish();
        let app = Obj::new_ctor(
            0,
            [
                functor,
                pap(p_pure(), vec![erased(), erased(), m()]),
                pap(p_monad_lam_4(), vec![m()]),
                pap(p_monad_lam_7(), vec![m()]),
                pap(p_monad_lam_9(), vec![m()]),
            ],
            0,
        )
        .finish();
        Obj::new_ctor(0, [app, pap(p_bind(), vec![erased(), erased(), m()])], 0).finish()
    })
}

/// `mapConst`'s continuation (`_lam_0`).
#[lean_obj::lean_export("ExceptT.instMonad._redArg._lam_0")]
pub fn inst_monad_lam_0(pure: Obj, a: Obj, r: Obj) -> Obj {
    match ok_of(r) {
        Err(r) => app_pure(&pure, r),
        Ok(_) => app_pure(&pure, ok(a)),
    }
}

/// `mapConst a x` (`_lam_1`).
#[lean_obj::lean_export("ExceptT.instMonad._redArg._lam_1", erased = [1, 2])]
pub fn inst_monad_lam_1(monad: Obj, a: Obj, x: Obj) -> Obj {
    let k = pap(p_monad_lam_0(), vec![pure_fn(&monad), a]);
    app_bind(&bind_fn(&monad), x, k)
}

/// `seq`'s inner continuation (`_lam_2`): applies the function to the argument's value.
#[lean_obj::lean_export("ExceptT.instMonad._redArg._lam_2")]
pub fn inst_monad_lam_2(pure: Obj, f: Obj, r: Obj) -> Obj {
    match ok_of(r) {
        Err(r) => app_pure(&pure, r),
        Ok(v) => app_pure(&pure, ok(app1(f, v))),
    }
}

/// `seq`'s continuation on the function (`_lam_3`): runs the argument's thunk.
#[lean_obj::lean_export("ExceptT.instMonad._redArg._lam_3")]
pub fn inst_monad_lam_3(applicative: Obj, thunk: Obj, bind: Obj, f: Obj) -> Obj {
    let k = pap(p_monad_lam_2(), vec![proj(&applicative, 1), f]);
    app_bind(&bind, app1(thunk, unit()), k)
}

/// `seq mf thunk` (`_lam_4`).
#[lean_obj::lean_export("ExceptT.instMonad._redArg._lam_4", erased = [1, 2])]
pub fn inst_monad_lam_4(monad: Obj, mf: Obj, thunk: Obj) -> Obj {
    let bind = bind_fn(&monad);
    let k = pap(p_monad_lam_3(), vec![proj(&monad, 0), thunk, bind.clone()]);
    app_bind(&bind, mf, bind_cont_pap(&monad, k))
}

/// `seqLeft`'s inner continuation (`_lam_5`): `pure (.ok a)`.
#[lean_obj::lean_export("ExceptT.instMonad._redArg._lam_5", boxed)]
pub fn inst_monad_lam_5(applicative: Obj, a: Obj, _b: &Obj) -> Obj {
    app_pure(&proj(&applicative, 1), ok(a))
}

/// `seqLeft`'s continuation on the first value (`_lam_6`).
#[lean_obj::lean_export("ExceptT.instMonad._redArg._lam_6")]
pub fn inst_monad_lam_6(applicative: Obj, thunk: Obj, monad: Obj, bind: Obj, a: Obj) -> Obj {
    let k = pap(p_monad_lam_5_boxed(), vec![applicative, a]);
    app_bind(&bind, app1(thunk, unit()), bind_cont_pap(&monad, k))
}

/// `seqLeft ma thunk` (`_lam_7`).
#[lean_obj::lean_export("ExceptT.instMonad._redArg._lam_7", erased = [1, 2])]
pub fn inst_monad_lam_7(monad: Obj, ma: Obj, thunk: Obj) -> Obj {
    let bind = bind_fn(&monad);
    let k = pap(
        p_monad_lam_6(),
        vec![proj(&monad, 0), thunk, monad.clone(), bind.clone()],
    );
    app_bind(&bind, ma, bind_cont_pap(&monad, k))
}

/// `seqRight`'s continuation (`_lam_8`): the second action.
#[lean_obj::lean_export("ExceptT.instMonad._redArg._lam_8", boxed)]
pub fn inst_monad_lam_8(thunk: Obj, _a: &Obj) -> Obj {
    app1(thunk, unit())
}

/// `seqRight ma thunk` (`_lam_9`).
#[lean_obj::lean_export("ExceptT.instMonad._redArg._lam_9", erased = [1, 2])]
pub fn inst_monad_lam_9(monad: Obj, ma: Obj, thunk: Obj) -> Obj {
    let k = pap(p_monad_lam_8_boxed(), vec![thunk]);
    app_bind(&bind_fn(&monad), ma, bind_cont_pap(&monad, k))
}

/// `instance : MonadFunctor m (ExceptT ε m) := ⟨fun f x => f x⟩`.
#[lean_obj::lean_export("ExceptT.instMonadFunctor", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn inst_monad_functor() -> MonadFunctor<Obj> {
    MonadFunctor::from_obj({ p_monad_functor_lam_0().into_obj() })
}

/// `fun f x => f x` (its `_redArg._lam_0`).
#[lean_obj::lean_export("ExceptT.instMonadFunctor._redArg._lam_0", erased = [0])]
pub fn inst_monad_functor_lam_0(f: Obj, x: Obj) -> Obj {
    app_e1(&f, x)
}

/// `instance : MonadLift m (ExceptT ε m) := ⟨ExceptT.lift⟩`.
#[lean_obj::lean_export("ExceptT.instMonadLift", erased = [0, 1], red_arg(x2))]
pub fn inst_monad_lift(monad: Monad<Obj>) -> MonadLift<Obj> {
    let monad = monad.into_obj();
    MonadLift::from_obj({ pap(p_lift(), vec![erased(), erased(), monad]) })
}

/// `instance : MonadLift (Except ε) (ExceptT ε m) := ⟨fun e => ExceptT.mk <| pure e⟩`.
#[lean_obj::lean_export("ExceptT.instMonadLiftExcept", erased = [0, 1], red_arg(x2))]
pub fn inst_monad_lift_except(monad: Monad<Obj>) -> MonadLift<Obj> {
    let monad = monad.into_obj();
    MonadLift::from_obj({ pap(p_lift_except_lam_0(), vec![pure_fn(&monad)]) })
}

/// `fun e => pure e` (its `_redArg._lam_0`).
#[lean_obj::lean_export("ExceptT.instMonadLiftExcept._redArg._lam_0", erased = [1])]
pub fn inst_monad_lift_except_lam_0(pure: Obj, e: Obj) -> Obj {
    app_pure(&pure, e)
}

/// `instance (m ε₁ ε₂) [MonadExceptOf ε₁ m] : MonadExceptOf ε₁ (ExceptT ε₂ m)`.
#[lean_obj::lean_export("instMonadExceptOfExceptT", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_monad_except_of_except_t(base: MonadExceptOf<Obj>) -> MonadExceptOf<Obj> {
    let base = base.into_obj();
    MonadExceptOf::from_obj({
        Obj::new_ctor(
            0,
            [
                pap(p_except_of_t_lam_0(), vec![base.clone()]),
                pap(p_except_of_t_lam_1(), vec![base]),
            ],
            0,
        )
        .finish()
    })
}

/// `throw e := ExceptT.mk <| throwThe ε₁ e` (its `_redArg._lam_0`).
#[lean_obj::lean_export("instMonadExceptOfExceptT._redArg._lam_0", erased = [1])]
pub fn inst_monad_except_of_except_t_lam_0(base: Obj, e: Obj) -> Obj {
    app_e1(&proj(&base, 0), e)
}

/// `tryCatch x handle := ExceptT.mk <| tryCatchThe ε₁ x handle` (its `_redArg._lam_1`).
#[lean_obj::lean_export("instMonadExceptOfExceptT._redArg._lam_1", erased = [1])]
pub fn inst_monad_except_of_except_t_lam_1(base: Obj, x: Obj, handle: Obj) -> Obj {
    Closure::from_obj(proj(&base, 1)).into_apply(vec![erased(), x, handle])
}

/// `instance (m ε) [Monad m] : MonadExceptOf ε (ExceptT ε m)` (`throw e := pure (.error e)`,
/// `tryCatch := ExceptT.tryCatch`).
#[lean_obj::lean_export("instMonadExceptOfExceptTOfMonad", erased = [0, 1], red_arg(x2))]
pub fn inst_monad_except_of_except_t_of_monad(monad: Monad<Obj>) -> MonadExceptOf<Obj> {
    let monad = monad.into_obj();
    MonadExceptOf::from_obj({
        Obj::new_ctor(
            0,
            [
                pap(p_except_of_t_of_monad_lam_0(), vec![pure_fn(&monad)]),
                pap(p_try_catch(), vec![erased(), erased(), monad]),
            ],
            0,
        )
        .finish()
    })
}

/// `throw e := ExceptT.mk <| pure (.error e)` (its `_redArg._lam_0`).
#[lean_obj::lean_export("instMonadExceptOfExceptTOfMonad._redArg._lam_0", erased = [1])]
pub fn inst_monad_except_of_except_t_of_monad_lam_0(pure: Obj, e: Obj) -> Obj {
    app_pure(&pure, error(e))
}

/// `instance [Monad m] [Inhabited ε] : Inhabited (ExceptT ε m α)`: `throw default`.
#[lean_obj::lean_export("instInhabitedExceptTOfMonad", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn inst_inhabited_except_t_of_monad(
    monad: Monad<Obj>,
    default: Inhabited<Obj>,
) -> Inhabited<Obj> {
    let monad = monad.into_obj();
    let default = default.into_obj();
    Inhabited::from_obj({ app_pure(&pure_fn(&monad), error(default)) })
}

/// `instance (ε) : MonadExceptOf ε (Except ε)` (`throw := Except.error`, `tryCatch :=
/// Except.tryCatch`).
#[lean_obj::lean_export("instMonadExceptOfExcept", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_monad_except_of_except() -> MonadExceptOf<Except<Obj, Obj>> {
    MonadExceptOf::from_obj({
        Obj::new_ctor(
            0,
            [
                p_except_of_except_lam_0().into_obj(),
                pap(p_except_try_catch(), vec![erased()]),
            ],
            0,
        )
        .finish()
    })
}

/// `Except.error` (its `_redArg._lam_0`).
#[lean_obj::lean_export("instMonadExceptOfExcept._redArg._lam_0", erased = [0])]
pub fn inst_monad_except_of_except_lam_0(e: Obj) -> Obj {
    error(e)
}

/// `MonadExcept.orelse' t₁ t₂ useFirstEx`: `tryCatch t₁ fun e₁ => tryCatch t₂ fun e₂ => throw (if
/// useFirstEx then e₁ else e₂)`.
#[lean_obj::lean_export("MonadExcept.orelse'", erased = [0, 1, 3], boxed, red_arg(x2, x4, x5, x6), red_arg_boxed)]
pub fn monad_except_orelse(dict: MonadExcept<Obj>, t1: Obj, t2: Obj, use_first_ex: bool) -> Obj {
    let dict = dict.into_obj();
    let throw = proj(&dict, 0);
    let try_catch = proj(&dict, 1);
    let k = pap(
        p_orelse_lam_1_boxed(),
        vec![
            Obj::boxed(use_first_ex as usize),
            throw,
            try_catch.clone(),
            t2,
        ],
    );
    Closure::from_obj(try_catch).into_apply(vec![erased(), t1, k])
}

/// `fun e₂ => throw (if useFirstEx then e₁ else e₂)` (its `_redArg._lam_0`).
#[lean_obj::lean_export("MonadExcept.orelse'._redArg._lam_0", boxed)]
pub fn monad_except_orelse_lam_0(use_first_ex: u8, throw: Obj, e1: Obj, e2: Obj) -> Obj {
    app_e1(&throw, if use_first_ex != 0 { e1 } else { e2 })
}

/// `fun e₁ => tryCatch t₂ ...` (its `_redArg._lam_1`).
#[lean_obj::lean_export("MonadExcept.orelse'._redArg._lam_1", boxed)]
pub fn monad_except_orelse_lam_1(
    use_first_ex: u8,
    throw: Obj,
    try_catch: Obj,
    t2: Obj,
    e1: Obj,
) -> Obj {
    let k = pap(
        p_orelse_lam_0_boxed(),
        vec![Obj::boxed(use_first_ex as usize), throw, e1],
    );
    Closure::from_obj(try_catch).into_apply(vec![erased(), t2, k])
}

/// `observing x := tryCatch (do let a ← x; pure (.ok a)) (fun ex => pure (.error ex))`.
#[lean_obj::lean_export("observing", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn observing(monad: Monad<Obj>, except: MonadExcept<Obj>, x: Obj) -> Obj {
    let monad = monad.into_obj();
    let except = except.into_obj();
    let pure = pure_fn(&monad);
    let t = app_bind(
        &bind_fn(&monad),
        x,
        pap(p_observing_lam_0(), vec![pure.clone()]),
    );
    let k = pap(p_observing_lam_1(), vec![pure]);
    Closure::from_obj(proj(&except, 1)).into_apply(vec![erased(), t, k])
}

/// `fun a => pure (.ok a)` (its `_redArg._lam_0`).
#[lean_obj::lean_export("observing._redArg._lam_0")]
pub fn observing_lam_0(pure: Obj, a: Obj) -> Obj {
    app_pure(&pure, ok(a))
}

/// `fun ex => pure (.error ex)` (its `_redArg._lam_1`).
#[lean_obj::lean_export("observing._redArg._lam_1")]
pub fn observing_lam_1(pure: Obj, e: Obj) -> Obj {
    app_pure(&pure, error(e))
}

/// `liftExcept`: `.ok a ↦ pure a`, `.error e ↦ throw e`.
#[lean_obj::lean_export("liftExcept", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn lift_except(except: MonadExceptOf<Obj>, pure: Pure<Obj>, x: Except<Obj, Obj>) -> Obj {
    let except = except.into_obj();
    let pure = pure.into_obj();
    let x = x.into_obj();
    match own(x) {
        Err(e) => app_e1(&proj(&except, 0), e),
        Ok(a) => app_e1(&pure, a),
    }
}

/// `instance [Monad m] : MonadControl m (ExceptT ε m)` (`liftWith f := liftM <| f fun x => x.run`,
/// `restoreM x := x`).
#[lean_obj::lean_export("instMonadControlExceptTOfMonad", erased = [0, 1], red_arg(x2))]
pub fn inst_monad_control_except_t_of_monad(monad: Monad<Obj>) -> MonadControl<Obj> {
    let monad = monad.into_obj();
    MonadControl::from_obj({
        let lift_with = pap(
            p_control_lam_2(),
            vec![
                monad,
                p_control_lam_0_boxed().into_obj(),
                p_lift_lam_0().into_obj(),
            ],
        );
        Obj::new_ctor(0, [lift_with, p_control_lam_1_boxed().into_obj()], 0).finish()
    })
}

/// `fun x => x.run` (its `_redArg._lam_0`).
#[lean_obj::lean_export("instMonadControlExceptTOfMonad._redArg._lam_0", erased = [0], boxed)]
pub fn inst_monad_control_lam_0(x: &Obj) -> Obj {
    x.clone()
}

/// `restoreM x := x` (its `_redArg._lam_1`).
#[lean_obj::lean_export("instMonadControlExceptTOfMonad._redArg._lam_1", erased = [0], boxed)]
pub fn inst_monad_control_lam_1(x: &Obj) -> Obj {
    x.clone()
}

/// `liftWith f` (its `_redArg._lam_2`): `Except.ok <$> f run`.
#[lean_obj::lean_export("instMonadControlExceptTOfMonad._redArg._lam_2", erased = [3])]
pub fn inst_monad_control_lam_2(monad: Obj, run: Obj, ok_fn: Obj, f: Obj) -> Obj {
    let x = app1(f, run);
    Closure::from_obj(map_of(&monad)).into_apply(vec![erased(), erased(), ok_fn, x])
}

/// `tryFinally x finalizer := (·.1) <$> tryFinally' x (fun _ => finalizer)`.
#[lean_obj::lean_export("tryFinally", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn try_finally(
    finally: MonadFinally<Obj>,
    functor: Functor<Obj>,
    x: Obj,
    finalizer: Obj,
) -> Obj {
    let finally = finally.into_obj();
    let functor = functor.into_obj();
    let k = pap(p_try_finally_lam_0_boxed(), vec![finalizer]);
    let y = Closure::from_obj(finally).into_apply(vec![erased(), erased(), x, k]);
    Closure::from_obj(proj(&functor, 0)).into_apply(vec![
        erased(),
        erased(),
        p_try_finally_lam_1_boxed().into_obj(),
        y,
    ])
}

/// `fun _ => finalizer` (its `_redArg._lam_0`).
#[lean_obj::lean_export("tryFinally._redArg._lam_0", boxed)]
pub fn try_finally_lam_0(finalizer: &Obj, _a: &Obj) -> Obj {
    finalizer.clone()
}

/// `(·.1)` (its `_redArg._lam_1`).
#[lean_obj::lean_export("tryFinally._redArg._lam_1", boxed)]
pub fn try_finally_lam_1(p: &Obj) -> Obj {
    proj(p, 0)
}

/// `Id.finally`'s `tryFinally' x h := let a := x; let b := h (some x); pure (a, b)` (its `_lam_0`).
#[lean_obj::lean_export("Id.finally._lam_0", erased = [0, 1])]
pub fn id_finally_lam_0(x: Obj, h: Obj) -> Obj {
    let b = app1(h, some(x.clone()));
    pair(x, b)
}

/// `instance ExceptT.finally [MonadFinally m] [Monad m] : MonadFinally (ExceptT ε m)`.
#[lean_obj::lean_export("ExceptT.finally", erased = [0, 1], red_arg(x2, x3))]
pub fn finally(finally: MonadFinally<Obj>, monad: Monad<Obj>) -> MonadFinally<Obj> {
    let finally = finally.into_obj();
    let monad = monad.into_obj();
    MonadFinally::from_obj({
        let k0 = pap(p_finally_lam_0(), vec![pure_fn(&monad)]);
        pap(p_finally_lam_2(), vec![finally, bind_fn(&monad), k0])
    })
}

/// `ExceptT.finally`'s result (its `_redArg._lam_0`): `(.ok a, .ok b) ↦ .ok (a, b)`, the second
/// error first, then the first.
#[lean_obj::lean_export("ExceptT.finally._redArg._lam_0")]
pub fn finally_lam_0(pure: Obj, p: Obj) -> Obj {
    let (r1, r2) = (view(&proj(&p, 0)), view(&proj(&p, 1)));
    drop(p);
    let r = match (r1, r2) {
        (_, Err(e)) => error(e),
        (Err(e), Ok(_)) => error(e),
        (Ok(a), Ok(b)) => ok(pair(a, b)),
    };
    app_pure(&pure, r)
}

/// `ExceptT.finally`'s handler (its `_redArg._lam_1`): `some (.ok a) ↦ h (some a)`, else `h
/// none`.
#[lean_obj::lean_export("ExceptT.finally._redArg._lam_1")]
pub fn finally_lam_1(h: Obj, e: Obj) -> Obj {
    let arg = match e.ctor() {
        Some(c) => match view(c.field(0)) {
            Ok(a) => some(a),
            Err(_) => none(),
        },
        None => none(),
    };
    drop(e);
    app1(h, arg)
}

/// `ExceptT.finally`'s `tryFinally' x h` (its `_redArg._lam_2`).
#[lean_obj::lean_export("ExceptT.finally._redArg._lam_2", erased = [3, 4])]
pub fn finally_lam_2(finally: Obj, bind: Obj, k: Obj, x: Obj, h: Obj) -> Obj {
    let handler = pap(p_finally_lam_1(), vec![h]);
    let r = Closure::from_obj(finally).into_apply(vec![erased(), erased(), x, handler]);
    app_bind(&bind, r, k)
}

lean_obj::import! {
    pap fn p_attach_except_lam_0() -> Closure = "l_instMonadAttachExcept___redArg___lam__0" / 2;
}

/// `instance : MonadAttach (Except ε)`: `attach x` is `x` (the proofs are erased; added in
/// v4.35, spec 036 FR4).
#[lean_obj::lean_export("instMonadAttachExcept", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_monad_attach_except() -> MonadAttach<Except<Obj, Obj>> {
    MonadAttach::from_obj({ p_attach_except_lam_0().into_obj() })
}

/// `attach x` (its `_redArg._lam_0`).
#[lean_obj::lean_export("instMonadAttachExcept._redArg._lam_0", erased = [0])]
pub fn inst_monad_attach_except_lam_0(x: Obj) -> Obj {
    x
}

/// `instance [Monad m] [MonadAttach m] : MonadAttach (ExceptT ε m)`.
#[lean_obj::lean_export("instMonadAttachExceptTOfMonad", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_attach_except_t_of_monad(
    monad: Monad<Obj>,
    attach: MonadAttach<Obj>,
) -> MonadAttach<Obj> {
    let monad = monad.into_obj();
    let attach = attach.into_obj();
    MonadAttach::from_obj({
        let functor = proj(&proj(&monad, 0), 0);
        pap(
            p_attach_lam_1(),
            vec![functor, attach, p_attach_lam_0().into_obj()],
        )
    })
}

/// The value map of `attach` (its `_redArg._lam_0`; the proofs are erased).
#[lean_obj::lean_export("instMonadAttachExceptTOfMonad._redArg._lam_0")]
pub fn inst_monad_attach_lam_0(x: Obj) -> Obj {
    x
}

/// `attach x` (its `_redArg._lam_1`).
#[lean_obj::lean_export("instMonadAttachExceptTOfMonad._redArg._lam_1", erased = [3])]
pub fn inst_monad_attach_lam_1(functor: Obj, attach: Obj, f: Obj, x: Obj) -> Obj {
    let attached = app_e1(&attach, x);
    Closure::from_obj(proj(&functor, 0)).into_apply(vec![erased(), erased(), f, attached])
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_id_finally_lam_0_0() -> lean_obj::closure::Closure = "l_Id_finally___lam__0" / 4;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Id.finally", module = "Init.Control.Except")] pub c_l_id_finally "Id.finally" = { obj(p_l_id_finally_lam_0_0()) } }
}
