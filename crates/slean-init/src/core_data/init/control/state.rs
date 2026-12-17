//! `Init.Control.State` (`src/Init/Control/State.lean`): the `StateT` monad transformer, its
//! instances (`Monad`, `Alternative`, `MonadLift`, `MonadFunctor`, `MonadExceptOf`, `MonadStateOf`,
//! `MonadControl`, `MonadFinally`, `MonadAttach`) and `ForM.forIn` (core_data lane, ported by
//! perf-meta as agreed with frontend; spec 002 FR29). The lambdas follow the module's compiled
//! code: each instance is built from partial applications of them over the base monad's dictionary.

use super::dict::{
    app_bind, app_e1, app_pure, app1, bind_fn, erased, pap, proj, pure_fn, some, unit,
};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::init::control::basic::{Alternative, ForM, MonadControl};
use lean_types::init::control::except::MonadFinally;
use lean_types::init::control::monad_attach::MonadAttach;
use lean_types::init::prelude::{Monad, MonadExceptOf, MonadFunctor, MonadLift};

lean_obj::import! {
    pap fn p_for_in_lam_0() -> Closure = "l_ForM_forIn___redArg___lam__0" / 2;
    pap fn p_for_in_lam_1() -> Closure = "l_ForM_forIn___redArg___lam__1" / 5;
    pap fn p_for_in_lam_2() -> Closure = "l_ForM_forIn___redArg___lam__2" / 2;
    pap fn p_bind() -> Closure = "l_StateT_bind" / 8;
    pap fn p_bind_lam_0() -> Closure = "l_StateT_bind___redArg___lam__0" / 2;
    pap fn p_map() -> Closure = "l_StateT_map" / 8;
    pap fn p_map_lam_0() -> Closure = "l_StateT_map___redArg___lam__0" / 3;
    pap fn p_pure() -> Closure = "l_StateT_pure" / 6;
    pap fn p_failure_boxed() -> Closure = "l_StateT_failure___boxed" / 5;
    pap fn p_or_else() -> Closure = "l_StateT_orElse" / 7;
    pap fn p_or_else_lam_0() -> Closure = "l_StateT_orElse___redArg___lam__0" / 3;
    pap fn p_lift() -> Closure = "l_StateT_lift" / 6;
    pap fn p_lift_lam_0() -> Closure = "l_StateT_lift___redArg___lam__0" / 3;
    pap fn p_get() -> Closure = "l_StateT_get" / 4;
    pap fn p_set_boxed() -> Closure = "l_StateT_set___boxed" / 5;
    pap fn p_modify_get() -> Closure = "l_StateT_modifyGet" / 6;
    pap fn p_monad_lam_0() -> Closure = "l_StateT_instMonad___redArg___lam__0" / 3;
    pap fn p_monad_lam_1() -> Closure = "l_StateT_instMonad___redArg___lam__1" / 6;
    pap fn p_monad_lam_2() -> Closure = "l_StateT_instMonad___redArg___lam__2" / 3;
    pap fn p_monad_lam_3() -> Closure = "l_StateT_instMonad___redArg___lam__3" / 4;
    pap fn p_monad_lam_4() -> Closure = "l_StateT_instMonad___redArg___lam__4" / 6;
    pap fn p_monad_lam_5() -> Closure = "l_StateT_instMonad___redArg___lam__5" / 3;
    pap fn p_monad_lam_6() -> Closure = "l_StateT_instMonad___redArg___lam__6" / 4;
    pap fn p_monad_lam_7() -> Closure = "l_StateT_instMonad___redArg___lam__7" / 6;
    pap fn p_monad_lam_8() -> Closure = "l_StateT_instMonad___redArg___lam__8" / 2;
    pap fn p_monad_lam_9() -> Closure = "l_StateT_instMonad___redArg___lam__9" / 6;
    pap fn p_except_of_lam_0() -> Closure = "l_StateT_instMonadExceptOf___redArg___lam__0" / 3;
    pap fn p_except_of_lam_1() -> Closure = "l_StateT_instMonadExceptOf___redArg___lam__1" / 5;
    pap fn p_except_of_lam_2() -> Closure = "l_StateT_instMonadExceptOf___redArg___lam__2" / 3;
    pap fn p_except_of_lam_3() -> Closure = "l_StateT_instMonadExceptOf___redArg___lam__3" / 5;
    pap fn p_monad_functor_lam_0() -> Closure = "l_StateT_instMonadFunctor___redArg___lam__0" / 4;
    pap fn p_control_lam_0() -> Closure = "l_StateT_monadControl___redArg___lam__0" / 3;
    pap fn p_control_lam_1() -> Closure = "l_StateT_monadControl___redArg___lam__1" / 3;
    pap fn p_control_lam_2() -> Closure = "l_StateT_monadControl___redArg___lam__2" / 4;
    pap fn p_control_lam_3() -> Closure = "l_StateT_monadControl___redArg___lam__3" / 4;
    pap fn p_control_lam_4() -> Closure = "l_StateT_monadControl___redArg___lam__4" / 3;
    pap fn p_control_lam_5() -> Closure = "l_StateT_monadControl___redArg___lam__5" / 2;
    pap fn p_control_lam_6() -> Closure = "l_StateT_monadControl___redArg___lam__6" / 3;
    pap fn p_control_lam_7() -> Closure = "l_StateT_monadControl___redArg___lam__7" / 5;
    pap fn p_run2_lam_0_boxed() -> Closure = "l_StateT_run_x27___redArg___lam__0___boxed" / 1;
    pap fn p_try_finally_lam_0() -> Closure = "l_StateT_tryFinally___redArg___lam__0" / 2;
    pap fn p_try_finally_lam_1() -> Closure = "l_StateT_tryFinally___redArg___lam__1" / 3;
    pap fn p_try_finally_lam_2() -> Closure = "l_StateT_tryFinally___redArg___lam__2" / 8;
    pap fn p_attach_lam_0() -> Closure = "l_instMonadAttachStateTOfMonad___redArg___lam__0" / 1;
    pap fn p_attach_lam_1() -> Closure = "l_instMonadAttachStateTOfMonad___redArg___lam__1" / 6;
}

/// `(a, b)`.
fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}

/// The components of the pair `p`.
fn unpair(p: &Obj) -> (Obj, Obj) {
    (proj(p, 0), proj(p, 1))
}

/// `f a b`.
fn app2(f: &Obj, a: Obj, b: Obj) -> Obj {
    Closure::cast_ref(f).apply2(a, b)
}

/// The base monad's `Applicative` (its first field).
fn applicative_of(monad: &Obj) -> Obj {
    proj(monad, 0)
}

/// `StateT.mk x := x`, eta-expanded by the compiler: `x s`.
#[lean_obj::lean_export("StateT.mk", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn mk(x: Obj, s: Obj) -> Obj {
    app1(&x, s)
}

/// `(·.1)` of `StateT.run'` (its `_redArg._lam_0`).
#[lean_obj::lean_export("StateT.run'._redArg._lam_0", boxed)]
pub fn run2_lam_0(p: &Obj) -> Obj {
    proj(p, 0)
}

/// `StateT.bind`'s continuation (its `_redArg._lam_0`): `f a s`.
#[lean_obj::lean_export("StateT.bind._redArg._lam_0")]
pub fn bind_lam_0(f: Obj, p: Obj) -> Obj {
    let (a, s) = unpair(&p);
    app2(&f, a, s)
}

/// `StateT.map`'s continuation (its `_redArg._lam_0`): `pure (f a, s)`.
#[lean_obj::lean_export("StateT.map._redArg._lam_0")]
pub fn map_lam_0(f: Obj, pure: Obj, p: Obj) -> Obj {
    let (a, s) = unpair(&p);
    app_pure(&pure, pair(app1(&f, a), s))
}

/// The `Applicative (StateT σ m)` the `Monad` and `Alternative` instances share.
fn applicative(monad: &Obj) -> Obj {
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
    Obj::new_ctor(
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
    .finish()
}

/// `instance : Monad (StateT σ m)` (`pure`, `bind`, `map`; the rest derived).
#[lean_obj::lean_export("StateT.instMonad", erased = [0, 1], red_arg(x2))]
pub fn inst_monad(monad: Monad<Obj>) -> Monad<Obj> {
    let monad = monad.into_obj();
    let app = applicative(&monad);
    let bind = pap(p_bind(), vec![erased(), erased(), monad]);
    Monad::from_obj(Obj::new_ctor(0, [app, bind], 0).finish())
}

/// `StateT.orElse x₁ x₂ := fun s => x₁ s <|> x₂ () s`.
#[lean_obj::lean_export("StateT.orElse", erased = [0, 1, 3], red_arg(x2, x4, x5, x6))]
pub fn or_else(alternative: Alternative<Obj>, x1: Obj, x2: Obj, s: Obj) -> Obj {
    let or_else = proj(&alternative.into_obj(), 2);
    let k = pap(p_or_else_lam_0(), vec![x2, s.clone()]);
    Closure::from_obj(or_else).apply(vec![erased(), app1(&x1, s), k])
}

/// `StateT.orElse`'s second branch (its `_redArg._lam_0`): `x₂ () s`.
#[lean_obj::lean_export("StateT.orElse._redArg._lam_0")]
pub fn or_else_lam_0(x2: Obj, s: Obj, _u: Obj) -> Obj {
    app2(&x2, unit(), s)
}

/// `StateT.failure := fun _ => failure`.
#[lean_obj::lean_export("StateT.failure", erased = [0, 1, 3], boxed, red_arg(x2))]
pub fn failure(alternative: Alternative<Obj>, _s: &Obj) -> Obj {
    let failure = proj(&alternative.into_obj(), 1);
    Closure::from_obj(failure).apply1(erased())
}

/// `instance [Alternative m] : Alternative (StateT σ m)`.
#[lean_obj::lean_export("StateT.instAlternative", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_alternative(monad: Monad<Obj>, alternative: Alternative<Obj>) -> Alternative<Obj> {
    let app = applicative(&monad.into_obj());
    let alt = alternative.into_obj();
    Alternative::from_obj(
        Obj::new_ctor(
            0,
            [
                app,
                pap(p_failure_boxed(), vec![erased(), erased(), alt.clone()]),
                pap(p_or_else(), vec![erased(), erased(), alt]),
            ],
            0,
        )
        .finish(),
    )
}

/// `StateT.lift`'s continuation (its `_redArg._lam_0`): `pure (a, s)`.
#[lean_obj::lean_export("StateT.lift._redArg._lam_0")]
pub fn lift_lam_0(s: Obj, pure: Obj, a: Obj) -> Obj {
    app_pure(&pure, pair(a, s))
}

/// `instance : MonadLift m (StateT σ m) := ⟨StateT.lift⟩`.
#[lean_obj::lean_export("StateT.instMonadLift", erased = [0, 1], red_arg(x2))]
pub fn inst_monad_lift(monad: Monad<Obj>) -> MonadLift<Obj> {
    MonadLift::from_obj(pap(p_lift(), vec![erased(), erased(), monad.into_obj()]))
}

/// `instance : MonadFunctor m (StateT σ m) := ⟨fun f x s => f (x s)⟩`.
#[lean_obj::lean_export("StateT.instMonadFunctor", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn inst_monad_functor() -> MonadFunctor<Obj> {
    MonadFunctor::from_obj(p_monad_functor_lam_0().into_obj())
}

/// `fun f x s => f (x s)` (its `_redArg._lam_0`).
#[lean_obj::lean_export("StateT.instMonadFunctor._redArg._lam_0", erased = [0])]
pub fn inst_monad_functor_lam_0(f: Obj, x: Obj, s: Obj) -> Obj {
    app_e1(&f, app1(&x, s))
}

/// `instance [MonadExceptOf ε m] : MonadExceptOf ε (StateT σ m)` (`throw := StateT.lift ∘
/// throwThe ε`, `tryCatch x c s := tryCatchThe ε (x s) (fun e => c e s)`).
#[lean_obj::lean_export("StateT.instMonadExceptOf", erased = [0, 1, 3], red_arg(x2, x4))]
pub fn inst_monad_except_of(monad: Monad<Obj>, base: MonadExceptOf<Obj>) -> MonadExceptOf<Obj> {
    let base = base.into_obj();
    MonadExceptOf::from_obj(
        Obj::new_ctor(
            0,
            [
                pap(p_except_of_lam_1(), vec![base.clone(), monad.into_obj()]),
                pap(p_except_of_lam_3(), vec![base]),
            ],
            0,
        )
        .finish(),
    )
}

/// `ForM.forIn x b f` (State.lean:166): `forM` in `StateT β (ExceptT β m)`, a `done` step ending the
/// loop through the exception.
#[lean_obj::lean_export("ForM.forIn", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7, x8))]
pub fn for_m_for_in(monad: Monad<Obj>, for_m: ForM<Obj, Obj>, x: Obj, b: Obj, f: Obj) -> Obj {
    let monad = monad.into_obj();
    let bind = bind_fn(&monad);
    let pure = pure_fn(&monad);
    let k0 = pap(p_for_in_lam_0(), vec![pure.clone()]);
    let g = pap(p_for_in_lam_1(), vec![f, bind.clone(), k0]);
    let k2 = pap(p_for_in_lam_2(), vec![pure]);
    let r = Closure::from_obj(for_m.into_obj()).apply(vec![x, g, b]);
    app_bind(&bind, r, k2)
}

/// `ForM.forIn`'s step result (its `_redArg._lam_0`): `.yield b'` continues with `.ok (⟨⟩, b')`,
/// `.done b'` stops with `.error b'`.
#[lean_obj::lean_export("ForM.forIn._redArg._lam_0")]
pub fn for_m_for_in_lam_0(pure: Obj, step: Obj) -> Obj {
    let c = step.ctor().expect("a ForInStep");
    let b = c.field(0).clone();
    let r = if c.tag() == 0 {
        Obj::new_ctor(0, [b], 0).finish()
    } else {
        Obj::new_ctor(1, [pair(unit(), b)], 0).finish()
    };
    app_pure(&pure, r)
}

/// `g a b := .mk do match ← f a b with ...` (its `_redArg._lam_1`).
#[lean_obj::lean_export("ForM.forIn._redArg._lam_1")]
pub fn for_m_for_in_lam_1(f: Obj, bind: Obj, k: Obj, a: Obj, b: Obj) -> Obj {
    app_bind(&bind, app2(&f, a, b), k)
}

/// `ForM.forIn`'s result (its `_redArg._lam_2`): `.ok a ↦ a.2`, `.error a ↦ a`.
#[lean_obj::lean_export("ForM.forIn._redArg._lam_2")]
pub fn for_m_for_in_lam_2(pure: Obj, r: Obj) -> Obj {
    let c = r.ctor().expect("an Except");
    let v = c.field(0).clone();
    let out = if c.tag() == 0 { v } else { proj(&v, 1) };
    app_pure(&pure, out)
}

/// `instance StateT.monadControl σ m [Monad m] : MonadControl m (StateT σ m)` (`liftWith f := do let
/// s ← get; liftM (f (fun x => x.run s))`, `restoreM x := do let (a, s) ← liftM x; set s; pure a`).
#[lean_obj::lean_export("StateT.monadControl", erased = [0, 1], red_arg(x2))]
pub fn monad_control(monad: Monad<Obj>) -> MonadControl<Obj> {
    let m = monad.into_obj();
    let lam_5 = pap(p_control_lam_5(), vec![m.clone()]);
    MonadControl::from_obj(
        Obj::new_ctor(
            0,
            [
                pap(p_control_lam_3(), vec![m.clone()]),
                pap(p_control_lam_7(), vec![m, lam_5]),
            ],
            0,
        )
        .finish(),
    )
}

/// `fun x => x.run s` (its `_redArg._lam_0`).
#[lean_obj::lean_export("StateT.monadControl._redArg._lam_0", erased = [1])]
pub fn monad_control_lam_0(s: Obj, x: Obj) -> Obj {
    app1(&x, s)
}

/// `liftM`'s continuation (its `_redArg._lam_1`): `pure (a, s)`.
#[lean_obj::lean_export("StateT.monadControl._redArg._lam_1")]
pub fn monad_control_lam_1(s: Obj, pure: Obj, a: Obj) -> Obj {
    app_pure(&pure, pair(a, s))
}

/// `liftWith`'s continuation after `get` (its `_redArg._lam_2`).
#[lean_obj::lean_export("StateT.monadControl._redArg._lam_2")]
pub fn monad_control_lam_2(f: Obj, pure: Obj, bind: Obj, p: Obj) -> Obj {
    let (s, s2) = unpair(&p);
    let r = app1(&f, pap(p_control_lam_0(), vec![s]));
    app_bind(&bind, r, pap(p_control_lam_1(), vec![s2, pure]))
}

/// `liftWith f s` (its `_redArg._lam_3`).
#[lean_obj::lean_export("StateT.monadControl._redArg._lam_3", erased = [1])]
pub fn monad_control_lam_3(monad: Obj, f: Obj, s: Obj) -> Obj {
    let bind = bind_fn(&monad);
    let pure = pure_fn(&monad);
    let k = pap(p_control_lam_2(), vec![f, pure.clone(), bind.clone()]);
    app_bind(&bind, app_pure(&pure, pair(s.clone(), s)), k)
}

/// `restoreM`'s final `pure a` (its `_redArg._lam_4`).
#[lean_obj::lean_export("StateT.monadControl._redArg._lam_4")]
pub fn monad_control_lam_4(a: Obj, pure: Obj, p: Obj) -> Obj {
    app_pure(&pure, pair(a, proj(&p, 1)))
}

/// `restoreM`'s `set s; pure a` (its `_redArg._lam_5`), over `((a, s), _)`.
#[lean_obj::lean_export("StateT.monadControl._redArg._lam_5")]
pub fn monad_control_lam_5(monad: Obj, p: Obj) -> Obj {
    let (a, s) = unpair(&proj(&p, 0));
    let bind = bind_fn(&monad);
    let pure = pure_fn(&monad);
    let k = pap(p_control_lam_4(), vec![a, pure.clone()]);
    app_bind(&bind, app_pure(&pure, pair(unit(), s)), k)
}

/// `liftM x`'s continuation in `restoreM` (its `_redArg._lam_6`): `pure (a, s)`.
#[lean_obj::lean_export("StateT.monadControl._redArg._lam_6")]
pub fn monad_control_lam_6(s: Obj, pure: Obj, a: Obj) -> Obj {
    app_pure(&pure, pair(a, s))
}

/// `restoreM x s` (its `_redArg._lam_7`).
#[lean_obj::lean_export("StateT.monadControl._redArg._lam_7", erased = [2])]
pub fn monad_control_lam_7(monad: Obj, lam_5: Obj, x: Obj, s: Obj) -> Obj {
    let bind = bind_fn(&monad);
    let k = pap(p_control_lam_6(), vec![s, pure_fn(&monad)]);
    let lifted = app_bind(&bind, x, k);
    app_bind(&bind, lifted, lam_5)
}

/// `instance StateT.tryFinally [MonadFinally m] [Monad m] : MonadFinally (StateT σ m)`.
#[lean_obj::lean_export("StateT.tryFinally", erased = [0, 1], red_arg(x2, x3))]
pub fn try_finally(finally: MonadFinally<Obj>, monad: Monad<Obj>) -> MonadFinally<Obj> {
    let m = monad.into_obj();
    let k0 = pap(p_try_finally_lam_0(), vec![pure_fn(&m)]);
    MonadFinally::from_obj(pap(
        p_try_finally_lam_2(),
        vec![finally.into_obj(), bind_fn(&m), k0],
    ))
}

/// `tryFinally'`'s final `pure ((a, b), s'')` (its `_redArg._lam_0`).
#[lean_obj::lean_export("StateT.tryFinally._redArg._lam_0")]
pub fn try_finally_lam_0(pure: Obj, p: Obj) -> Obj {
    let (a_s, b_s) = unpair(&p);
    let a = proj(&a_s, 0);
    let (b, s) = unpair(&b_s);
    app_pure(&pure, pair(pair(a, b), s))
}

/// `tryFinally'`'s handler (its `_redArg._lam_1`): `some (a, s') ↦ h (some a) s'`, `none ↦ h none
/// s`.
#[lean_obj::lean_export("StateT.tryFinally._redArg._lam_1")]
pub fn try_finally_lam_1(h: Obj, s: Obj, r: Obj) -> Obj {
    match r.ctor() {
        None => app2(&h, Obj::boxed(0), s),
        Some(c) => {
            let (a, s2) = unpair(c.field(0));
            app2(&h, some(a), s2)
        }
    }
}

/// `tryFinally' x h s` (its `_redArg._lam_2`).
#[lean_obj::lean_export("StateT.tryFinally._redArg._lam_2", erased = [3, 4])]
pub fn try_finally_lam_2(finally: Obj, bind: Obj, k: Obj, x: Obj, h: Obj, s: Obj) -> Obj {
    let handler = pap(p_try_finally_lam_1(), vec![h, s.clone()]);
    let r = Closure::from_obj(finally).apply(vec![erased(), erased(), app1(&x, s), handler]);
    app_bind(&bind, r, k)
}

/// `instance [Monad m] [MonadAttach m] : MonadAttach (StateT σ m)`: `attach x := fun s => (...) <$>
/// MonadAttach.attach (x.run s)`.
#[lean_obj::lean_export("instMonadAttachStateTOfMonad", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_attach_state_t_of_monad(
    monad: Monad<Obj>,
    attach: MonadAttach<Obj>,
) -> MonadAttach<Obj> {
    let functor = proj(&applicative_of(&monad.into_obj()), 0);
    MonadAttach::from_obj(pap(
        p_attach_lam_1(),
        vec![functor, attach.into_obj(), p_attach_lam_0().into_obj()],
    ))
}

/// `fun ⟨⟨a, s'⟩, h⟩ => ⟨⟨a, s, s', h⟩, s'⟩` (its `_redArg._lam_0`; the proofs are erased).
#[lean_obj::lean_export("instMonadAttachStateTOfMonad._redArg._lam_0")]
pub fn inst_monad_attach_lam_0(p: Obj) -> Obj {
    let (a, s) = unpair(&p);
    pair(a, s)
}

/// `attach x s` (its `_redArg._lam_1`).
#[lean_obj::lean_export("instMonadAttachStateTOfMonad._redArg._lam_1", erased = [3])]
pub fn inst_monad_attach_lam_1(functor: Obj, attach: Obj, f: Obj, x: Obj, s: Obj) -> Obj {
    let attached = app_e1(&attach, app1(&x, s));
    Closure::from_obj(proj(&functor, 0)).apply(vec![erased(), erased(), f, attached])
}

/// `instance [Monad m] : MonadStateOf σ (StateT σ m) := ⟨StateT.get, StateT.set, StateT.modifyGet⟩`
/// (each a partial application over the base monad's dictionary, as compiled).
#[lean_obj::lean_export("instMonadStateOfStateTOfMonad", erased = [0, 1], red_arg(x2))]
pub fn inst_monad_state_of_state_t_of_monad(
    monad: Monad<Obj>,
) -> lean_types::init::prelude::MonadStateOf<Obj> {
    let m = monad.into_obj();
    let get = pap(p_get(), vec![erased(), erased(), m.clone()]);
    let set = pap(p_set_boxed(), vec![erased(), erased(), m.clone()]);
    let modify_get = pap(p_modify_get(), vec![erased(), erased(), m]);
    lean_types::init::prelude::MonadStateOf::from_obj(
        Obj::new_ctor(0, [get, set, modify_get], 0).finish(),
    )
}

// ---- `StateT.instMonad`'s derived operations and `StateT.instMonadExceptOf`
// (Init/Control/State.lean), the lambdas their compiled dictionaries close over (spec 002 FR28):
// `mapConst`, `seq`, `seqLeft` and `seqRight` from `bind`, `map` and `pure`; `throw` lifted and
// `tryCatch` threading the state. ----

use super::plumbing::{ap1, ap2, ap3, ap4, e, field};

/// The base monad's `pure` and `bind` (`Monad` is `⟨toApplicative, toBind⟩`, `Applicative`'s
/// field 1 its `toPure`).
fn pure_bind(inst: &Obj) -> (Obj, Obj) {
    (field(&field(inst, 0), 1), field(inst, 1))
}

/// `mapConst`'s continuation (`_redArg._lam_0`): `pure (a, s)` of the result `(_, s)`.
#[lean_obj::lean_export("StateT.instMonad._redArg._lam_0")]
pub fn state_monad_lam_0(a: Obj, pure: Obj, p: Obj) -> Obj {
    let (_, s) = unpair(&p);
    ap2(&pure, e(), pair(a, s))
}

/// `mapConst a x s` (`_redArg._lam_1`): `x s >>= fun (_, s) => pure (a, s)`.
#[lean_obj::lean_export("StateT.instMonad._redArg._lam_1", erased = [1, 2])]
pub fn state_monad_lam_1(inst: Obj, a: Obj, x: Obj, s: Obj) -> Obj {
    let (pure, bind) = pure_bind(&inst);
    let k = super::plumbing::pap(vec![a, pure], 1, |c, mut a| {
        state_monad_lam_0(c[0].clone(), c[1].clone(), a.pop().expect("p"))
    });
    ap4(&bind, e(), e(), ap1(&x, s), k)
}

/// `seq`'s inner continuation (`_redArg._lam_2`): `pure (g a, s)` of the result `(a, s)`.
#[lean_obj::lean_export("StateT.instMonad._redArg._lam_2")]
pub fn state_monad_lam_2(g: Obj, pure: Obj, q: Obj) -> Obj {
    let (a, s) = unpair(&q);
    ap2(&pure, e(), pair(ap1(&g, a), s))
}

/// `seq`'s outer continuation (`_redArg._lam_3`): `x () s >>= lam_2 g` of the result `(g, s)`.
#[lean_obj::lean_export("StateT.instMonad._redArg._lam_3")]
pub fn state_monad_lam_3(app: Obj, x: Obj, bind: Obj, p: Obj) -> Obj {
    let (g, s) = unpair(&p);
    let pure = field(&app, 1);
    let k = super::plumbing::pap(vec![g, pure], 1, |c, mut a| {
        state_monad_lam_2(c[0].clone(), c[1].clone(), a.pop().expect("q"))
    });
    ap4(&bind, e(), e(), ap2(&x, e(), s), k)
}

/// `seq f x s` (`_redArg._lam_4`): `f s >>= lam_3`.
#[lean_obj::lean_export("StateT.instMonad._redArg._lam_4", erased = [1, 2])]
pub fn state_monad_lam_4(inst: Obj, f: Obj, x: Obj, s: Obj) -> Obj {
    let (app, bind) = (field(&inst, 0), field(&inst, 1));
    let k = super::plumbing::pap(vec![app, x, bind.clone()], 1, |c, mut a| {
        state_monad_lam_3(
            c[0].clone(),
            c[1].clone(),
            c[2].clone(),
            a.pop().expect("p"),
        )
    });
    ap4(&bind, e(), e(), ap1(&f, s), k)
}

/// `seqLeft`'s inner continuation (`_redArg._lam_5`): `pure (a, s)` of the result `(_, s)`.
#[lean_obj::lean_export("StateT.instMonad._redArg._lam_5")]
pub fn state_monad_lam_5(app: Obj, a: Obj, q: Obj) -> Obj {
    let (_, s) = unpair(&q);
    ap2(&field(&app, 1), e(), pair(a, s))
}

/// `seqLeft`'s outer continuation (`_redArg._lam_6`): `y () s >>= lam_5 a` of the result
/// `(a, s)`.
#[lean_obj::lean_export("StateT.instMonad._redArg._lam_6")]
pub fn state_monad_lam_6(app: Obj, y: Obj, bind: Obj, p: Obj) -> Obj {
    let (a, s) = unpair(&p);
    let k = super::plumbing::pap(vec![app, a], 1, |c, mut v| {
        state_monad_lam_5(c[0].clone(), c[1].clone(), v.pop().expect("q"))
    });
    ap4(&bind, e(), e(), ap2(&y, e(), s), k)
}

/// `seqLeft x y s` (`_redArg._lam_7`): `x s >>= lam_6`.
#[lean_obj::lean_export("StateT.instMonad._redArg._lam_7", erased = [1, 2])]
pub fn state_monad_lam_7(inst: Obj, x: Obj, y: Obj, s: Obj) -> Obj {
    let (app, bind) = (field(&inst, 0), field(&inst, 1));
    let k = super::plumbing::pap(vec![app, y, bind.clone()], 1, |c, mut a| {
        state_monad_lam_6(
            c[0].clone(),
            c[1].clone(),
            c[2].clone(),
            a.pop().expect("p"),
        )
    });
    ap4(&bind, e(), e(), ap1(&x, s), k)
}

/// `seqRight`'s continuation (`_redArg._lam_8`): `y () s` of the result `(_, s)`.
#[lean_obj::lean_export("StateT.instMonad._redArg._lam_8")]
pub fn state_monad_lam_8(y: Obj, p: Obj) -> Obj {
    let (_, s) = unpair(&p);
    ap2(&y, e(), s)
}

/// `seqRight x y s` (`_redArg._lam_9`): `x s >>= lam_8 y`.
#[lean_obj::lean_export("StateT.instMonad._redArg._lam_9", erased = [1, 2])]
pub fn state_monad_lam_9(inst: Obj, x: Obj, y: Obj, s: Obj) -> Obj {
    let bind = field(&inst, 1);
    let k = super::plumbing::pap(vec![y], 1, |c, mut a| {
        state_monad_lam_8(c[0].clone(), a.pop().expect("p"))
    });
    ap4(&bind, e(), e(), ap1(&x, s), k)
}

/// `throw`'s continuation (`StateT.instMonadExceptOf._redArg._lam_0`): `pure (a, s)`.
#[lean_obj::lean_export("StateT.instMonadExceptOf._redArg._lam_0")]
pub fn state_except_lam_0(s: Obj, pure: Obj, a: Obj) -> Obj {
    ap2(&pure, e(), pair(a, s))
}

/// `throw e s` (`_redArg._lam_1`): `StateT.lift (throwThe ε e) s`.
#[lean_obj::lean_export("StateT.instMonadExceptOf._redArg._lam_1", erased = [2])]
pub fn state_except_lam_1(exc: Obj, inst: Obj, err: Obj, s: Obj) -> Obj {
    let (pure, bind) = pure_bind(&inst);
    let thrown = ap2(&field(&exc, 0), e(), err);
    let k = super::plumbing::pap(vec![s, pure], 1, |c, mut a| {
        state_except_lam_0(c[0].clone(), c[1].clone(), a.pop().expect("a"))
    });
    ap4(&bind, e(), e(), thrown, k)
}

/// `tryCatch`'s handler (`_redArg._lam_2`): `c e s`.
#[lean_obj::lean_export("StateT.instMonadExceptOf._redArg._lam_2")]
pub fn state_except_lam_2(c: Obj, s: Obj, err: Obj) -> Obj {
    ap2(&c, err, s)
}

/// `tryCatch x c s` (`_redArg._lam_3`): `tryCatchThe ε (x s) (fun e => c e s)`.
#[lean_obj::lean_export("StateT.instMonadExceptOf._redArg._lam_3", erased = [1])]
pub fn state_except_lam_3(exc: Obj, x: Obj, c: Obj, s: Obj) -> Obj {
    let h = super::plumbing::pap(vec![c, s.clone()], 1, |cs, mut a| {
        state_except_lam_2(cs[0].clone(), cs[1].clone(), a.pop().expect("e"))
    });
    ap3(&field(&exc, 1), e(), ap1(&x, s), h)
}
