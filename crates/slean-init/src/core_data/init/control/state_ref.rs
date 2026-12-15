//! `Init.Control.StateRef` (`src/Init/Control/StateRef.lean`): `StateRefT'`, the state monad over
//! an `ST.Ref` (a `ReaderT` of the reference), and its instances (`Monad`, `Alternative`,
//! `MonadLift`, `MonadFunctor`, `MonadAttach`, `MonadStateOf`, `MonadExceptOf`, `MonadControl`,
//! `MonadFinally`) (core_data lane, ported by perf-meta as agreed with frontend; spec 002 FR29).
//! The lambdas and the compiler's `_aux_N` functions follow the module's compiled code.

use super::dict::{app_bind, app_e1, app_pure, app1, bind_fn, erased, pap, proj, pure_fn, unit};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::init::control::basic::{Alternative, MonadControl};
use lean_types::init::control::except::MonadFinally;
use lean_types::init::control::monad_attach::MonadAttach;
use lean_types::init::prelude::{
    Monad, MonadExceptOf, MonadFunctor, MonadLift, MonadLiftT, MonadStateOf,
};
use lean_types::init::system::st::Ref;

lean_obj::import! {
    pap fn p_ref_get_boxed() -> Closure = "l_ST_Prim_Ref_get___boxed" / 4;
    pap fn p_ref_set_boxed() -> Closure = "l_ST_Prim_Ref_set___boxed" / 5;
    pap fn p_ref_modify_get_unsafe_boxed() -> Closure = "l_ST_Prim_Ref_modifyGetUnsafe___boxed" / 6;
    pap fn p_mk_ref_boxed() -> Closure = "l_ST_Prim_mkRef___boxed" / 4;
    pap fn p_reader_pure_boxed() -> Closure = "l_ReaderT_pure___boxed" / 6;
    pap fn p_reader_bind_boxed() -> Closure = "l_ReaderT_bind___boxed" / 8;
    pap fn p_lift_boxed() -> Closure = "l_StateRefT_x27_lift___boxed" / 6;
    pap fn p_get_boxed() -> Closure = "l_StateRefT_x27_get___boxed" / 5;
    pap fn p_set_boxed() -> Closure = "l_StateRefT_x27_set___boxed" / 6;
    pap fn p_run_lam_0() -> Closure = "l_StateRefT_x27_run___redArg___lam__0" / 3;
    pap fn p_run_lam_1() -> Closure = "l_StateRefT_x27_run___redArg___lam__1" / 5;
    pap fn p_run_lam_2() -> Closure = "l_StateRefT_x27_run___redArg___lam__2" / 5;
    pap fn p_run2_lam_0() -> Closure = "l_StateRefT_x27_run_x27___redArg___lam__0" / 2;
    pap fn p_monad_aux_1_boxed() -> Closure = "l_StateRefT_x27_instMonad___aux__1___boxed" / 9;
    pap fn p_monad_aux_3_boxed() -> Closure = "l_StateRefT_x27_instMonad___aux__3___boxed" / 9;
    pap fn p_monad_aux_5_boxed() -> Closure = "l_StateRefT_x27_instMonad___aux__5___boxed" / 9;
    pap fn p_monad_aux_7_boxed() -> Closure = "l_StateRefT_x27_instMonad___aux__7___boxed" / 9;
    pap fn p_monad_aux_9_boxed() -> Closure = "l_StateRefT_x27_instMonad___aux__9___boxed" / 9;
    pap fn p_monad_aux_5_lam_0_boxed() -> Closure = "l_StateRefT_x27_instMonad___aux__5___redArg___lam__0___boxed" / 3;
    pap fn p_monad_aux_7_lam_0_boxed() -> Closure = "l_StateRefT_x27_instMonad___aux__7___redArg___lam__0___boxed" / 3;
    pap fn p_alt_lam_0_boxed() -> Closure = "l_StateRefT_x27_instAlternativeOfMonad___redArg___lam__0___boxed" / 3;
    pap fn p_alt_lam_1_boxed() -> Closure = "l_StateRefT_x27_instAlternativeOfMonad___redArg___lam__1___boxed" / 3;
    pap fn p_alt_lam_2_boxed() -> Closure = "l_StateRefT_x27_instAlternativeOfMonad___redArg___lam__2___boxed" / 5;
    pap fn p_attach_aux_1_boxed() -> Closure = "l_StateRefT_x27_instMonadAttachOfMonad___aux__1___boxed" / 8;
    pap fn p_attach_aux_1_lam_0_boxed() -> Closure = "l_StateRefT_x27_instMonadAttachOfMonad___aux__1___redArg___lam__0___boxed" / 1;
    pap fn p_except_lam_0_boxed() -> Closure = "l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed" / 4;
    pap fn p_except_lam_1() -> Closure = "l_StateRefT_x27_instMonadExceptOf___redArg___lam__1" / 3;
    pap fn p_except_lam_2() -> Closure = "l_StateRefT_x27_instMonadExceptOf___redArg___lam__2" / 5;
    pap fn p_functor_aux_1_boxed() -> Closure = "l_StateRefT_x27_instMonadFunctor___aux__1___boxed" / 7;
    pap fn p_state_of_lam_0_boxed() -> Closure = "l_StateRefT_x27_instMonadStateOfOfMonadLiftTST___redArg___lam__0___boxed" / 4;
    pap fn p_control_aux_1_boxed() -> Closure = "l_instMonadControlStateRefT_x27___aux__1___boxed" / 6;
    pap fn p_control_aux_1_lam_0_boxed() -> Closure = "l_instMonadControlStateRefT_x27___aux__1___redArg___lam__0___boxed" / 3;
    pap fn p_control_aux_3_boxed() -> Closure = "l_instMonadControlStateRefT_x27___aux__3___boxed" / 6;
    pap fn p_finally_aux_1_boxed() -> Closure = "l_instMonadFinallyStateRefT_x27___aux__1___boxed" / 9;
    pap fn p_finally_aux_1_lam_0_boxed() -> Closure = "l_instMonadFinallyStateRefT_x27___aux__1___redArg___lam__0___boxed" / 3;
}

/// `f a b`.
fn app2(f: &Obj, a: Obj, b: Obj) -> Obj {
    Closure::cast_ref(f).apply2(a, b)
}

/// `(a, b)`.
fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}

/// The `ST` action `ref.get`, lifted into `m` by `MonadLiftT (ST ω) m`.
fn lift_get(lift: &Obj, r: &Obj) -> Obj {
    let action = pap(p_ref_get_boxed(), vec![erased(), erased(), r.clone()]);
    app_e1(lift, action)
}

/// `StateRefT'.get := fun ref => ref.get`.
pub fn get(lift: MonadLiftT<Obj, Obj>, r: &Ref<Obj, Obj>) -> Obj {
    let r = r.obj();
    lift_get(&lift.into_obj(), r)
}

/// `StateRefT'.set s := fun ref => ref.set s`.
pub fn set(lift: MonadLiftT<Obj, Obj>, s: Obj, r: &Ref<Obj, Obj>) -> Obj {
    let r = r.obj();
    let action = pap(p_ref_set_boxed(), vec![erased(), erased(), r.clone(), s]);
    app_e1(&lift.into_obj(), action)
}

/// `StateRefT'.modifyGet f := fun ref => ref.modifyGet f`.
pub fn modify_get(lift: MonadLiftT<Obj, Obj>, f: Obj, r: &Ref<Obj, Obj>) -> Obj {
    let r = r.obj();
    let action = pap(
        p_ref_modify_get_unsafe_boxed(),
        vec![erased(), erased(), erased(), r.clone(), f],
    );
    app_e1(&lift.into_obj(), action)
}

/// `StateRefT'.lift x := fun _ => x`.
pub fn lift(x: &Obj, _r: &Ref<Obj, Obj>) -> Obj {
    x.clone()
}

/// `StateRefT'.run x s`: `let ref ← ST.mkRef s; let a ← x ref; let s ← ref.get; pure (a, s)`.
pub fn run(monad: Monad<Obj>, lift: MonadLiftT<Obj, Obj>, x: Obj, s: Obj) -> Obj {
    let (monad, lift) = (monad.into_obj(), lift.into_obj());
    let bind = bind_fn(&monad);
    let mk = app_e1(&lift, pap(p_mk_ref_boxed(), vec![erased(), erased(), s]));
    let k = pap(p_run_lam_2(), vec![pure_fn(&monad), lift, bind.clone(), x]);
    app_bind(&bind, mk, k)
}

/// `StateRefT'.run'`: `run`, then the value.
pub fn run2(monad: Monad<Obj>, lift: MonadLiftT<Obj, Obj>, x: Obj, s: Obj) -> Obj {
    let (monad, lift) = (monad.into_obj(), lift.into_obj());
    let bind = bind_fn(&monad);
    let pure = pure_fn(&monad);
    let mk = app_e1(&lift, pap(p_mk_ref_boxed(), vec![erased(), erased(), s]));
    let k = pap(p_run_lam_2(), vec![pure.clone(), lift, bind.clone(), x]);
    let r = app_bind(&bind, mk, k);
    app_bind(&bind, r, pap(p_run2_lam_0(), vec![pure]))
}

/// `run`'s final `pure (a, s)` (its `_redArg._lam_0`).
pub fn run_lam_0(a: Obj, pure: Obj, s: Obj) -> Obj {
    app_pure(&pure, pair(a, s))
}

/// `run`'s `let s ← ref.get` (its `_redArg._lam_1`).
pub fn run_lam_1(pure: Obj, r: Obj, lift: Obj, bind: Obj, a: Obj) -> Obj {
    let k = pap(p_run_lam_0(), vec![a, pure]);
    app_bind(&bind, lift_get(&lift, &r), k)
}

/// `run`'s `let a ← x ref` (its `_redArg._lam_2`).
pub fn run_lam_2(pure: Obj, lift: Obj, bind: Obj, x: Obj, r: Obj) -> Obj {
    let k = pap(p_run_lam_1(), vec![pure, r.clone(), lift, bind.clone()]);
    app_bind(&bind, app1(&x, r), k)
}

/// `run'`'s `pure a` (its `_redArg._lam_0`).
pub fn run2_lam_0(pure: Obj, p: Obj) -> Obj {
    app_pure(&pure, proj(&p, 0))
}

/// `instance [Monad m] : Monad (StateRefT' ω σ m) := inferInstanceAs (Monad (ReaderT _ _))`.
pub fn inst_monad(monad: Monad<Obj>) -> Monad<Obj> {
    Monad::from_obj(monad_dict(&monad.into_obj()))
}

/// `ReaderT`'s `Monad` over the base monad's dictionary, as `StateRefT'.instMonad` builds it.
fn monad_dict(m: &Obj) -> Obj {
    let e3 = || vec![erased(), erased(), erased(), m.clone()];
    let functor = Obj::new_ctor(
        0,
        [
            pap(p_monad_aux_1_boxed(), e3()),
            pap(p_monad_aux_3_boxed(), e3()),
        ],
        0,
    )
    .finish();
    let app = Obj::new_ctor(
        0,
        [
            functor,
            pap(p_reader_pure_boxed(), vec![erased(), erased(), m.clone()]),
            pap(p_monad_aux_5_boxed(), e3()),
            pap(p_monad_aux_7_boxed(), e3()),
            pap(p_monad_aux_9_boxed(), e3()),
        ],
        0,
    )
    .finish();
    let bind = pap(p_reader_bind_boxed(), vec![erased(), erased(), m.clone()]);
    Obj::new_ctor(0, [app, bind], 0).finish()
}

/// The base monad's `Applicative`.
fn base_applicative(monad: &Obj) -> Obj {
    proj(monad, 0)
}

/// `map f x r` (`_aux_1`): the base `map` over `x r`.
pub fn inst_monad_aux_1(monad: Monad<Obj>, f: Obj, x: Obj, r: &Ref<Obj, Obj>) -> Obj {
    let r = r.obj();
    let map = proj(&proj(&base_applicative(&monad.into_obj()), 0), 0);
    Closure::from_obj(map).apply(vec![erased(), erased(), f, app1(&x, r.clone())])
}

/// `mapConst a x r` (`_aux_3`): the base `mapConst` over `x r`.
pub fn inst_monad_aux_3(monad: Monad<Obj>, a: Obj, x: Obj, r: &Ref<Obj, Obj>) -> Obj {
    let r = r.obj();
    let map_const = proj(&proj(&base_applicative(&monad.into_obj()), 0), 1);
    Closure::from_obj(map_const).apply(vec![erased(), erased(), a, app1(&x, r.clone())])
}

/// `seq`, `seqLeft` or `seqRight` (field `i` of the base `Applicative`) of `x r` and the thunk run
/// at `r`.
fn seq_like(monad: Obj, i: usize, k: Closure, x: Obj, thunk: Obj, r: &Obj) -> Obj {
    let op = proj(&base_applicative(&monad), i);
    let k = pap(k, vec![thunk, r.clone()]);
    Closure::from_obj(op).apply(vec![erased(), erased(), app1(&x, r.clone()), k])
}

/// `seq mf thunk r` (`_aux_5`).
pub fn inst_monad_aux_5(monad: Monad<Obj>, mf: Obj, thunk: Obj, r: &Ref<Obj, Obj>) -> Obj {
    let r = r.obj();
    seq_like(
        monad.into_obj(),
        2,
        p_monad_aux_5_lam_0_boxed(),
        mf,
        thunk,
        r,
    )
}

/// `fun _ => thunk () r` (`_aux_5._redArg._lam_0`).
pub fn inst_monad_aux_5_lam_0(thunk: Obj, r: &Obj, _u: Obj) -> Obj {
    app2(&thunk, unit(), r.clone())
}

/// `seqLeft ma thunk r` (`_aux_7`).
pub fn inst_monad_aux_7(monad: Monad<Obj>, ma: Obj, thunk: Obj, r: &Ref<Obj, Obj>) -> Obj {
    let r = r.obj();
    seq_like(
        monad.into_obj(),
        3,
        p_monad_aux_7_lam_0_boxed(),
        ma,
        thunk,
        r,
    )
}

/// `fun _ => thunk () r` (`_aux_7._redArg._lam_0`, which `seqRight` shares).
pub fn inst_monad_aux_7_lam_0(thunk: Obj, r: &Obj, _u: Obj) -> Obj {
    app2(&thunk, unit(), r.clone())
}

/// `seqRight ma thunk r` (`_aux_9`).
pub fn inst_monad_aux_9(monad: Monad<Obj>, ma: Obj, thunk: Obj, r: &Ref<Obj, Obj>) -> Obj {
    let r = r.obj();
    seq_like(
        monad.into_obj(),
        4,
        p_monad_aux_7_lam_0_boxed(),
        ma,
        thunk,
        r,
    )
}

/// `instance [Alternative m] [Monad m] : Alternative (StateRefT' ω σ m)`.
pub fn inst_alternative_of_monad(
    alternative: Alternative<Obj>,
    monad: Monad<Obj>,
) -> Alternative<Obj> {
    let alt = alternative.into_obj();
    let app = proj(&monad_dict(&monad.into_obj()), 0);
    Alternative::from_obj(
        Obj::new_ctor(
            0,
            [
                app,
                pap(p_alt_lam_0_boxed(), vec![alt.clone()]),
                pap(p_alt_lam_2_boxed(), vec![alt]),
            ],
            0,
        )
        .finish(),
    )
}

/// `failure` (its `_redArg._lam_0`): the base `failure`.
pub fn inst_alternative_lam_0(alt: Obj, _r: &Obj) -> Obj {
    Closure::from_obj(proj(&alt, 1)).apply1(erased())
}

/// `orElse`'s second branch (its `_redArg._lam_1`): `x₂ () r`.
pub fn inst_alternative_lam_1(x2: Obj, r: &Obj, _u: Obj) -> Obj {
    app2(&x2, unit(), r.clone())
}

/// `orElse x₁ x₂ r` (its `_redArg._lam_2`): the base `orElse`.
pub fn inst_alternative_lam_2(alt: Obj, x1: Obj, x2: Obj, r: &Obj) -> Obj {
    let k = pap(p_alt_lam_1_boxed(), vec![x2, r.clone()]);
    Closure::from_obj(proj(&alt, 2)).apply(vec![erased(), app1(&x1, r.clone()), k])
}

/// `instance [Monad m] [MonadAttach m] : MonadAttach (StateRefT' ω σ m)`.
pub fn inst_monad_attach_of_monad(monad: Monad<Obj>, attach: MonadAttach<Obj>) -> MonadAttach<Obj> {
    MonadAttach::from_obj(pap(
        p_attach_aux_1_boxed(),
        vec![
            erased(),
            erased(),
            erased(),
            monad.into_obj(),
            attach.into_obj(),
        ],
    ))
}

/// `attach x r` (`_aux_1`): the base `attach` of `x r`, mapped by the identity on its values.
pub fn inst_monad_attach_aux_1(
    monad: Monad<Obj>,
    attach: MonadAttach<Obj>,
    x: Obj,
    r: &Ref<Obj, Obj>,
) -> Obj {
    let r = r.obj();
    let attach = attach.into_obj();
    let map = proj(&proj(&base_applicative(&monad.into_obj()), 0), 0);
    let attached = app_e1(&attach, app1(&x, r.clone()));
    Closure::from_obj(map).apply(vec![
        erased(),
        erased(),
        p_attach_aux_1_lam_0_boxed().into_obj(),
        attached,
    ])
}

/// The identity on `attach`'s values (`_aux_1._redArg._lam_0`; the proofs are erased).
pub fn inst_monad_attach_aux_1_lam_0(p: &Obj) -> Obj {
    p.clone()
}

/// `instance (ε) [MonadExceptOf ε m] : MonadExceptOf ε (StateRefT' ω σ m)`.
pub fn inst_monad_except_of(base: MonadExceptOf<Obj>) -> MonadExceptOf<Obj> {
    let base = base.into_obj();
    MonadExceptOf::from_obj(
        Obj::new_ctor(
            0,
            [
                pap(p_except_lam_0_boxed(), vec![base.clone()]),
                pap(p_except_lam_2(), vec![base]),
            ],
            0,
        )
        .finish(),
    )
}

/// `throw := StateRefT'.lift ∘ throwThe ε` (its `_redArg._lam_0`).
pub fn inst_monad_except_of_lam_0(base: Obj, e: Obj, _r: &Obj) -> Obj {
    app_e1(&proj(&base, 0), e)
}

/// `fun e => c e s` (its `_redArg._lam_1`).
pub fn inst_monad_except_of_lam_1(c: Obj, r: Obj, e: Obj) -> Obj {
    app2(&c, e, r)
}

/// `tryCatch x c s := tryCatchThe ε (x s) (fun e => c e s)` (its `_redArg._lam_2`).
pub fn inst_monad_except_of_lam_2(base: Obj, x: Obj, c: Obj, r: Obj) -> Obj {
    let k = pap(p_except_lam_1(), vec![c, r.clone()]);
    Closure::from_obj(proj(&base, 1)).apply(vec![erased(), app1(&x, r), k])
}

/// `instance (σ m) : MonadFunctor m (StateRefT' ω σ m)` (`ReaderT`'s).
pub fn inst_monad_functor() -> MonadFunctor<Obj> {
    MonadFunctor::from_obj(pap(
        p_functor_aux_1_boxed(),
        vec![erased(), erased(), erased()],
    ))
}

/// `monadMap f x r := f (x r)` (`_aux_1`).
pub fn inst_monad_functor_aux_1(f: Obj, x: Obj, r: &Ref<Obj, Obj>) -> Obj {
    let r = r.obj();
    app_e1(&f, app1(&x, r.clone()))
}

/// `instance : MonadLift m (StateRefT' ω σ m) := ⟨StateRefT'.lift⟩`.
pub fn inst_monad_lift() -> MonadLift<Obj> {
    MonadLift::from_obj(pap(p_lift_boxed(), vec![erased(), erased(), erased()]))
}

/// `instance [MonadLiftT (ST ω) m] : MonadStateOf σ (StateRefT' ω σ m)` (`get`, `set`,
/// `modifyGet`).
pub fn inst_monad_state_of_of_monad_lift_t_st(lift: MonadLiftT<Obj, Obj>) -> MonadStateOf<Obj> {
    let lift = lift.into_obj();
    let e3 = |l: Obj| vec![erased(), erased(), erased(), l];
    MonadStateOf::from_obj(
        Obj::new_ctor(
            0,
            [
                pap(p_get_boxed(), e3(lift.clone())),
                pap(p_set_boxed(), e3(lift.clone())),
                pap(p_state_of_lam_0_boxed(), vec![lift]),
            ],
            0,
        )
        .finish(),
    )
}

/// `modifyGet f` (its `_redArg._lam_0`).
pub fn inst_monad_state_of_lam_0(lift: Obj, f: Obj, r: &Obj) -> Obj {
    let action = pap(
        p_ref_modify_get_unsafe_boxed(),
        vec![erased(), erased(), erased(), r.clone(), f],
    );
    app_e1(&lift, action)
}

/// `instance (ω σ m) : MonadControl m (StateRefT' ω σ m)` (`ReaderT`'s).
pub fn inst_monad_control_state_ref_t() -> MonadControl<Obj> {
    let e3 = || vec![erased(), erased(), erased()];
    MonadControl::from_obj(
        Obj::new_ctor(
            0,
            [
                pap(p_control_aux_1_boxed(), e3()),
                pap(p_control_aux_3_boxed(), e3()),
            ],
            0,
        )
        .finish(),
    )
}

/// `liftWith f r := f (fun x => x r)` (`_aux_1`).
pub fn inst_monad_control_aux_1(f: Obj, r: &Ref<Obj, Obj>) -> Obj {
    let r = r.obj();
    app1(&f, pap(p_control_aux_1_lam_0_boxed(), vec![r.clone()]))
}

/// `fun x => x r` (`_aux_1._redArg._lam_0`).
pub fn inst_monad_control_aux_1_lam_0(r: &Obj, x: Obj) -> Obj {
    app1(&x, r.clone())
}

/// `restoreM x _ := x` (`_aux_3`).
pub fn inst_monad_control_aux_3(x: &Obj, _r: &Ref<Obj, Obj>) -> Obj {
    x.clone()
}

/// `instance [MonadFinally m] : MonadFinally (StateRefT' ω σ m)` (`ReaderT`'s).
pub fn inst_monad_finally_state_ref_t(finally: MonadFinally<Obj>) -> MonadFinally<Obj> {
    MonadFinally::from_obj(pap(
        p_finally_aux_1_boxed(),
        vec![erased(), erased(), erased(), finally.into_obj()],
    ))
}

/// `tryFinally' x h r := tryFinally' (x r) (fun a? => h a? r)` (`_aux_1`).
pub fn inst_monad_finally_aux_1(
    finally: MonadFinally<Obj>,
    x: Obj,
    h: Obj,
    r: &Ref<Obj, Obj>,
) -> Obj {
    let r = r.obj();
    let finally = finally.into_obj();
    let k = pap(p_finally_aux_1_lam_0_boxed(), vec![h, r.clone()]);
    Closure::from_obj(finally).apply(vec![erased(), erased(), app1(&x, r.clone()), k])
}

/// `fun a? => h a? r` (`_aux_1._redArg._lam_0`).
pub fn inst_monad_finally_aux_1_lam_0(h: Obj, r: &Obj, a: Obj) -> Obj {
    app2(&h, a, r.clone())
}
