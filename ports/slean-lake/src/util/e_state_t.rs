//! Port of Lake's `Lake.Util.EStateT` (`src/lake/Lake/Util/EStateT.lean`): `EResult` and the
//! combined error and state monad transformer `EStateT ε σ m α := σ → m (EResult ε σ α)`.
//!
//! Layouts: `EResult.ok a s` (tag 0) and `EResult.error e s` (tag 1), the same as
//! `EStateM.Result`'s. The transformer's operations are generic in the base monad: they take its
//! instance (fields are closures over the erased type arguments first) and the state last, and
//! hand the base `bind`/`map` the paps of the exported lambdas, as compiled code does.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Functor, Inhabited, Monad, Pure, Result as EStateMResult};

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a structure").field(i).clone()
}

/// `f` applied, its reference and the arguments' handed on, as in compiled code.
fn app(f: Obj, args: Vec<Obj>) -> Obj {
    Closure::from_obj(f).into_apply(args)
}

fn erased() -> Obj {
    Obj::boxed(0)
}

fn ok(a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(0, [a, s], 0).finish()
}

fn error(e: Obj, s: Obj) -> Obj {
    Obj::new_ctor(1, [e, s], 0).finish()
}

fn some(a: Obj) -> Obj {
    Obj::new_ctor(1, [a], 0).finish()
}

fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}

fn is_ok(r: &Obj) -> bool {
    r.ctor().expect("an EResult").tag() == 0
}

/// The tag, value or error, and state of an `EResult` let go of: what runs next holds them alone, as
/// in compiled code, and updates them in place when nothing else does.
fn parts(r: Obj) -> (u8, Obj, Obj) {
    let c = r.ctor().expect("an EResult");
    (c.tag(), c.field(0).clone(), c.field(1).clone())
}

/// The components of a pair let go of, as [`parts`].
fn unpair(p: Obj) -> (Obj, Obj) {
    (field(&p, 0), field(&p, 1))
}

/// A `Monad` instance's `bind` and its applicative's `pure`.
fn bind_pure(monad: &Obj) -> (Obj, Obj) {
    (field(monad, 1), field(&field(monad, 0), 1))
}

lean_obj::import! {
    pap fn to_prod_pap(e1: Obj, e2: Obj, e3: Obj) -> Closure = "l_Lake_EResult_toProd" / 4;
    pap fn to_prod_q_pap(e1: Obj, e2: Obj, e3: Obj) -> Closure = "l_Lake_EResult_toProd_x3f" / 4;
    pap fn result_q_pap(e1: Obj, e2: Obj, e3: Obj) -> Closure = "l_Lake_EResult_result_x3f___boxed" / 4;
    pap fn to_except_pap(e1: Obj, e2: Obj, e3: Obj) -> Closure = "l_Lake_EResult_toExcept___boxed" / 4;
    pap fn catch_k_pap(pure: Obj, h: Obj) -> Closure = "l_Lake_EStateT_catchExceptions___redArg___lam__0" / 3;
    pap fn lift_k_pap(s: Obj, pure: Obj) -> Closure = "l_Lake_EStateT_lift___redArg___lam__0" / 3;
    pap fn map_k_pap(f: Obj) -> Closure = "l_Lake_EStateT_map___redArg___lam__0" / 2;
    pap fn bind_k_pap(f: Obj, pure: Obj) -> Closure = "l_Lake_EStateT_bind___redArg___lam__0" / 3;
    pap fn seq_right_k_pap(y: Obj, pure: Obj) -> Closure = "l_Lake_EStateT_seqRight___redArg___lam__0" / 3;
    pap fn try_catch_k_pap(pure: Obj, h: Obj) -> Closure = "l_Lake_EStateT_tryCatch___redArg___lam__0" / 3;
    pap fn or_else_k_pap(pure: Obj, x2: Obj) -> Closure = "l_Lake_EStateT_orElse___redArg___lam__0" / 3;
    pap fn adapt_k_pap(f: Obj) -> Closure = "l_Lake_EStateT_adaptExcept___redArg___lam__0" / 2;
    pap fn finally_k0_pap(a: Obj, pure: Obj) -> Closure = "l_Lake_EStateT_tryFinally_x27___redArg___lam__0" / 3;
    pap fn finally_k1_pap(e: Obj, pure: Obj) -> Closure = "l_Lake_EStateT_tryFinally_x27___redArg___lam__1" / 3;
    pap fn finally_k2_pap(pure: Obj, f: Obj, bind: Obj) -> Closure = "l_Lake_EStateT_tryFinally_x27___redArg___lam__2" / 4;
}

// ----- `EResult`

/// `Lake.EResult.state`.
#[lean_obj::lean_export("Lake.EResult.state", erased = [0, 1, 2], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn state(r: &Obj) -> Obj {
    field(r, 1)
}

/// `Lake.EResult.modifyState f r`.
#[lean_obj::lean_export("Lake.EResult.modifyState", erased = [0, 1, 2, 3], red_arg(x4, x5))]
pub fn modify_state(f: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(r);
    let s = app(f, vec![s]);
    if tag == 0 { ok(x, s) } else { error(x, s) }
}

/// `Lake.EResult.setState s r`.
#[lean_obj::lean_export("Lake.EResult.setState", erased = [0, 1, 2, 3], red_arg(x4, x5))]
pub fn set_state(s: Obj, r: Obj) -> Obj {
    let (tag, x, _) = parts(r);
    if tag == 0 { ok(x, s) } else { error(x, s) }
}

/// `Lake.EResult.toProd`: `(.ok a, s)` or `(.error e, s)`.
#[lean_obj::lean_export("Lake.EResult.toProd", erased = [0, 1, 2], red_arg(x3))]
pub fn to_prod(r: Obj) -> Obj {
    let (tag, x, s) = parts(r);
    let ex = if tag == 0 {
        some(x)
    } else {
        Obj::new_ctor(0, [x], 0).finish()
    };
    pair(ex, s)
}

/// `Lake.EResult.toProd?`: `(some a, s)` or `(none, s)`.
#[lean_obj::lean_export("Lake.EResult.toProd?", erased = [0, 1, 2], red_arg(x3))]
pub fn to_prod_q(r: Obj) -> Obj {
    let (tag, x, s) = parts(r);
    pair(if tag == 0 { some(x) } else { Obj::boxed(0) }, s)
}

/// `Lake.EResult.result?`.
#[lean_obj::lean_export("Lake.EResult.result?", erased = [0, 1, 2], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn result_q(r: &Obj) -> Obj {
    if is_ok(r) {
        some(field(r, 0))
    } else {
        Obj::boxed(0)
    }
}

/// `Lake.EResult.error?`.
#[lean_obj::lean_export("Lake.EResult.error?", erased = [0, 1, 2], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn error_q(r: &Obj) -> Obj {
    if is_ok(r) {
        Obj::boxed(0)
    } else {
        some(field(r, 0))
    }
}

/// `Lake.EResult.toExcept`.
#[lean_obj::lean_export("Lake.EResult.toExcept", erased = [0, 1, 2], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn to_except(r: &Obj) -> Obj {
    // `Except.error` is tag 0, `Except.ok` tag 1
    Obj::new_ctor(if is_ok(r) { 1 } else { 0 }, [field(r, 0)], 0).finish()
}

/// `Lake.EResult.map f r`.
#[lean_obj::lean_export("Lake.EResult.map", erased = [0, 1, 2, 3], red_arg(x4, x5))]
pub fn map(f: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(r);
    if tag == 0 {
        ok(app(f, vec![x]), s)
    } else {
        error(x, s)
    }
}

/// `Lake.EResult.toEStateMResult` (the same layout).
#[lean_obj::lean_export("Lake.EResult.toEStateMResult", erased = [0, 1, 2], red_arg(x3))]
pub fn to_e_state_m_result(r: Obj) -> EStateMResult<Obj, Obj, Obj> {
    let (tag, x, s) = parts(r);
    EStateMResult::from_obj(if tag == 0 { ok(x, s) } else { error(x, s) })
}

/// `Lake.EResult.ofEStateMResult` (the same layout).
#[lean_obj::lean_export("Lake.EResult.ofEStateMResult", erased = [0, 1, 2], red_arg(x3))]
pub fn of_e_state_m_result(r: EStateMResult<Obj, Obj, Obj>) -> Obj {
    let (tag, x, s) = parts(r.into_obj());
    if tag == 0 { ok(x, s) } else { error(x, s) }
}

/// `Lake.EResult.instInhabited`: `⟨.ok default default⟩`.
#[lean_obj::lean_export("Lake.EResult.instInhabited", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn inst_inhabited(a: Inhabited<Obj>, s: Inhabited<Obj>) -> Inhabited<Obj> {
    Inhabited::from_obj(ok(a.into_obj(), s.into_obj()))
}

/// `Lake.EResult.instInhabited_1`: `⟨.error default default⟩`.
#[lean_obj::lean_export("Lake.EResult.instInhabited_1", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn inst_inhabited_1(e: Inhabited<Obj>, s: Inhabited<Obj>) -> Inhabited<Obj> {
    Inhabited::from_obj(error(e.into_obj(), s.into_obj()))
}

// ----- `EStateT`'s operations

/// `Lake.EStateT.mk x`: `x` (applied to the state).
#[lean_obj::lean_export("Lake.EStateT.mk", erased = [0, 1, 2, 3], red_arg(x4, x5))]
pub fn mk(x: Obj, s: Obj) -> Obj {
    app(x, vec![s])
}

/// `Lake.EStateT.run init self`: `self init`.
#[lean_obj::lean_export("Lake.EStateT.run", erased = [0, 1, 2, 3], red_arg(x4, x5))]
pub fn run(init: Obj, x: Obj) -> Obj {
    app(x, vec![init])
}

/// `fn <$> m` with the `Functor` instance's `map`.
fn fmap(functor: &Obj, f: Obj, m: Obj) -> Obj {
    app(field(functor, 0), vec![erased(), erased(), f, m])
}

/// `Lake.EStateT.run' init x`: `EResult.toExcept <$> x init`.
#[lean_obj::lean_export("Lake.EStateT.run'", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn run_prime(functor: Functor<Obj>, init: Obj, x: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(x, vec![init]);
    fmap(
        &functor,
        to_except_pap(erased(), erased(), erased()).into_obj(),
        r,
    )
}

/// `Lake.EStateT.toStateT x`: `fun s => EResult.toProd <$> x s`.
#[lean_obj::lean_export("Lake.EStateT.toStateT", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn to_state_t(functor: Functor<Obj>, x: Obj, s: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(x, vec![s]);
    fmap(
        &functor,
        to_prod_pap(erased(), erased(), erased()).into_obj(),
        r,
    )
}

/// `Lake.EStateT.toStateT? x`: `fun s => EResult.toProd? <$> x s`.
#[lean_obj::lean_export("Lake.EStateT.toStateT?", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn to_state_t_q(functor: Functor<Obj>, x: Obj, s: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(x, vec![s]);
    fmap(
        &functor,
        to_prod_q_pap(erased(), erased(), erased()).into_obj(),
        r,
    )
}

/// `Lake.EStateT.run? init x`: `EResult.toProd? <$> x init`.
#[lean_obj::lean_export("Lake.EStateT.run?", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn run_q(functor: Functor<Obj>, init: Obj, x: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(x, vec![init]);
    fmap(
        &functor,
        to_prod_q_pap(erased(), erased(), erased()).into_obj(),
        r,
    )
}

/// `Lake.EStateT.run?' init x`: `EResult.result? <$> x init`.
#[lean_obj::lean_export("Lake.EStateT.run?'", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn run_q_prime(functor: Functor<Obj>, init: Obj, x: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(x, vec![init]);
    fmap(
        &functor,
        result_q_pap(erased(), erased(), erased()).into_obj(),
        r,
    )
}

/// `Lake.EStateT.catchExceptions x h`: `fun s => do match ← x s with | .ok a s => return (a,
/// s) | .error e s => h e s`.
#[lean_obj::lean_export("Lake.EStateT.catchExceptions", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn catch_exceptions(monad: Monad<Obj>, x: Obj, h: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    let r = app(x, vec![s]);
    app(
        bind,
        vec![erased(), erased(), r, catch_k_pap(pure, h).into_obj()],
    )
}

/// `Lake.EStateT.catchExceptions._redArg._lam_0`.
#[lean_obj::lean_export("Lake.EStateT.catchExceptions._redArg._lam_0")]
pub fn catch_exceptions_lam_0(pure: Obj, h: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(r);
    if tag == 0 {
        app(pure, vec![erased(), pair(x, s)])
    } else {
        app(h, vec![x, s])
    }
}

/// `Lake.EStateT.lift x`: `fun s => do let a ← x; pure (.ok a s)`.
#[lean_obj::lean_export("Lake.EStateT.lift", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn lift(monad: Monad<Obj>, x: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    app(
        bind,
        vec![erased(), erased(), x, lift_k_pap(s, pure).into_obj()],
    )
}

/// `Lake.EStateT.lift._redArg._lam_0`: `fun a => pure (.ok a s)`.
#[lean_obj::lean_export("Lake.EStateT.lift._redArg._lam_0")]
pub fn lift_lam_0(s: Obj, pure: Obj, a: Obj) -> Obj {
    app(pure, vec![erased(), ok(a, s)])
}

/// `Lake.EStateT.pure a`: `fun s => pure (.ok a s)`.
#[lean_obj::lean_export("Lake.EStateT.pure", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn pure(pure: Pure<Obj>, a: Obj, s: Obj) -> Obj {
    let pure = pure.into_obj();
    app(pure, vec![erased(), ok(a, s)])
}

/// `Lake.EStateT.map f x`: `fun s => EResult.map f <$> x s`.
#[lean_obj::lean_export("Lake.EStateT.map", erased = [0, 1, 2, 3, 4], red_arg(x5, x6, x7, x8))]
pub fn e_state_t_map(functor: Functor<Obj>, f: Obj, x: Obj, s: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(x, vec![s]);
    fmap(&functor, map_k_pap(f).into_obj(), r)
}

/// `Lake.EStateT.map._redArg._lam_0`: `EResult.map f`.
#[lean_obj::lean_export("Lake.EStateT.map._redArg._lam_0")]
pub fn map_lam_0(f: Obj, r: Obj) -> Obj {
    map(f, r)
}

/// `Lake.EStateT.bind x f`: `fun s => do match ← x s with | .ok a s => f a s | .error e s =>
/// pure (.error e s)`.
#[lean_obj::lean_export("Lake.EStateT.bind", erased = [0, 1, 2, 3, 4], red_arg(x5, x6, x7, x8))]
pub fn bind(monad: Monad<Obj>, x: Obj, f: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    let r = app(x, vec![s]);
    app(
        bind,
        vec![erased(), erased(), r, bind_k_pap(f, pure).into_obj()],
    )
}

/// `Lake.EStateT.bind._redArg._lam_0`.
#[lean_obj::lean_export("Lake.EStateT.bind._redArg._lam_0")]
pub fn bind_lam_0(f: Obj, pure: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(r);
    if tag == 0 {
        app(f, vec![x, s])
    } else {
        app(pure, vec![erased(), error(x, s)])
    }
}

/// `Lake.EStateT.seqRight x y`: `fun s => do match ← x s with | .ok _ s => y () s | .error e
/// s => pure (.error e s)`.
#[lean_obj::lean_export("Lake.EStateT.seqRight", erased = [0, 1, 2, 3, 4], red_arg(x5, x6, x7, x8))]
pub fn seq_right(monad: Monad<Obj>, x: Obj, y: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    let r = app(x, vec![s]);
    app(
        bind,
        vec![erased(), erased(), r, seq_right_k_pap(y, pure).into_obj()],
    )
}

/// `Lake.EStateT.seqRight._redArg._lam_0`.
#[lean_obj::lean_export("Lake.EStateT.seqRight._redArg._lam_0")]
pub fn seq_right_lam_0(y: Obj, pure: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(r);
    if tag == 0 {
        app(y, vec![Obj::boxed(0), s])
    } else {
        app(pure, vec![erased(), error(x, s)])
    }
}

/// `Lake.EStateT.set s`: `fun _ => pure (.ok () s)`.
#[lean_obj::lean_export("Lake.EStateT.set", erased = [0, 1, 2], boxed, red_arg(x3, x4))]
pub fn set(pure: Pure<Obj>, s: Obj, _old: &Obj) -> Obj {
    let pure = pure.into_obj();
    app(pure, vec![erased(), ok(Obj::boxed(0), s)])
}

/// `Lake.EStateT.get`: `fun s => pure (.ok s s)`.
#[lean_obj::lean_export("Lake.EStateT.get", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn get(pure: Pure<Obj>, s: Obj) -> Obj {
    let pure = pure.into_obj();
    app(pure, vec![erased(), ok(s.clone(), s)])
}

/// `Lake.EStateT.modifyGet f`: `fun s => match f s with | (a, s) => pure (.ok a s)`.
#[lean_obj::lean_export("Lake.EStateT.modifyGet", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn modify_get(pure: Pure<Obj>, f: Obj, s: Obj) -> Obj {
    let pure = pure.into_obj();
    let (a, s) = unpair(app(f, vec![s]));
    app(pure, vec![erased(), ok(a, s)])
}

/// `Lake.EStateT.throw e`: `fun s => pure (.error e s)`.
#[lean_obj::lean_export("Lake.EStateT.throw", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn throw(pure: Pure<Obj>, e: Obj, s: Obj) -> Obj {
    let pure = pure.into_obj();
    app(pure, vec![erased(), error(e, s)])
}

/// `Lake.EStateT.tryCatch x handle`: `handle e s` on an error, else the result.
#[lean_obj::lean_export("Lake.EStateT.tryCatch", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn try_catch(monad: Monad<Obj>, x: Obj, h: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    let r = app(x, vec![s]);
    app(
        bind,
        vec![erased(), erased(), r, try_catch_k_pap(pure, h).into_obj()],
    )
}

/// `Lake.EStateT.tryCatch._redArg._lam_0`.
#[lean_obj::lean_export("Lake.EStateT.tryCatch._redArg._lam_0")]
pub fn try_catch_lam_0(pure: Obj, h: Obj, r: Obj) -> Obj {
    if is_ok(&r) {
        return app(pure, vec![erased(), r]);
    }
    let (_, x, s) = parts(r);
    app(h, vec![x, s])
}

/// `Lake.EStateT.orElse x₁ x₂`: `x₂ () s` on an error, else the result.
#[lean_obj::lean_export("Lake.EStateT.orElse", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn or_else(monad: Monad<Obj>, x1: Obj, x2: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    let r = app(x1, vec![s]);
    app(
        bind,
        vec![erased(), erased(), r, or_else_k_pap(pure, x2).into_obj()],
    )
}

/// `Lake.EStateT.orElse._redArg._lam_0`.
#[lean_obj::lean_export("Lake.EStateT.orElse._redArg._lam_0")]
pub fn or_else_lam_0(pure: Obj, x2: Obj, r: Obj) -> Obj {
    if is_ok(&r) {
        return app(pure, vec![erased(), r]);
    }
    let (_, _, s) = parts(r);
    app(x2, vec![Obj::boxed(0), s])
}

/// `Lake.EStateT.adaptExcept f x`: the error mapped by `f`.
#[lean_obj::lean_export("Lake.EStateT.adaptExcept", erased = [0, 1, 2, 3, 4], red_arg(x5, x6, x7, x8))]
pub fn adapt_except(functor: Functor<Obj>, f: Obj, x: Obj, s: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(x, vec![s]);
    fmap(&functor, adapt_k_pap(f).into_obj(), r)
}

/// `Lake.EStateT.adaptExcept._redArg._lam_0`.
#[lean_obj::lean_export("Lake.EStateT.adaptExcept._redArg._lam_0")]
pub fn adapt_except_lam_0(f: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(r);
    if tag == 0 {
        ok(x, s)
    } else {
        error(app(f, vec![x]), s)
    }
}

/// `Lake.EStateT.tryFinally' x f`: `x s`, then `f (some a)` or `f none` on its state; the pair
/// of results, or the first error (the finalizer's wins).
#[lean_obj::lean_export("Lake.EStateT.tryFinally'", erased = [0, 1, 2, 3, 4], red_arg(x5, x6, x7, x8))]
pub fn try_finally_prime(monad: Monad<Obj>, x: Obj, f: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    let r = app(x, vec![s]);
    let k = finally_k2_pap(pure, f, bind.clone()).into_obj();
    app(bind, vec![erased(), erased(), r, k])
}

/// `Lake.EStateT.tryFinally'._redArg._lam_2`: the finalizer on the action's result.
#[lean_obj::lean_export("Lake.EStateT.tryFinally'._redArg._lam_2")]
pub fn try_finally_prime_lam_2(pure: Obj, f: Obj, bind: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(r);
    if tag == 0 {
        let fr = app(f, vec![some(x.clone()), s]);
        app(
            bind,
            vec![erased(), erased(), fr, finally_k0_pap(x, pure).into_obj()],
        )
    } else {
        let fr = app(f, vec![Obj::boxed(0), s]);
        app(
            bind,
            vec![erased(), erased(), fr, finally_k1_pap(x, pure).into_obj()],
        )
    }
}

/// `Lake.EStateT.tryFinally'._redArg._lam_0`: after a success, `(a, b)` or the finalizer's
/// error.
#[lean_obj::lean_export("Lake.EStateT.tryFinally'._redArg._lam_0")]
pub fn try_finally_prime_lam_0(a: Obj, pure: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(r);
    let out = if tag == 0 {
        ok(pair(a, x), s)
    } else {
        error(x, s)
    };
    app(pure, vec![erased(), out])
}

/// `Lake.EStateT.tryFinally'._redArg._lam_1`: after an error `e`, `e` or the finalizer's error.
#[lean_obj::lean_export("Lake.EStateT.tryFinally'._redArg._lam_1")]
pub fn try_finally_prime_lam_1(e: Obj, pure: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(r);
    let out = if tag == 0 { error(e, s) } else { error(x, s) };
    app(pure, vec![erased(), out])
}

/// `Lake.EStateT.toEStateM x`: `fun s => (x s).toEStateMResult`.
#[lean_obj::lean_export("Lake.EStateT.toEStateM", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn to_e_state_m(x: Obj, s: Obj) -> EStateMResult<Obj, Obj, Obj> {
    to_e_state_m_result(app(x, vec![s]))
}

/// `Lake.EStateT.ofEStateM x`: `fun s => .ofEStateMResult (x s)`.
#[lean_obj::lean_export("Lake.EStateT.ofEStateM", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn of_e_state_m(x: Obj, s: Obj) -> Obj {
    of_e_state_m_result(EStateMResult::from_obj(app(x, vec![s])))
}

// ----- The instances (built like the compiled ones: paps of the exported lambdas)

lean_obj::import! {
    pap fn est_bind_pap(pure: Obj, bind: Obj) -> Closure = "l_Lake_EStateT_instMonad___redArg___lam__1" / 7;
    pap fn est_bind_k_pap(f: Obj, pure: Obj) -> Closure = "l_Lake_EStateT_instMonad___redArg___lam__0" / 3;
    pap fn est_seq_right_pap(pure: Obj, bind: Obj) -> Closure = "l_Lake_EStateT_instMonad___redArg___lam__3" / 7;
    pap fn est_seq_right_k_pap(y: Obj, pure: Obj) -> Closure = "l_Lake_EStateT_instMonad___redArg___lam__2" / 3;
    pap fn est_seq_left_pap(pure: Obj, bind: Obj) -> Closure = "l_Lake_EStateT_instMonad___redArg___lam__5" / 7;
    pap fn est_seq_left_k_pap(pure: Obj, y: Obj, bind: Obj) -> Closure = "l_Lake_EStateT_instMonad___redArg___lam__4" / 5;
    pap fn est_const_k_pap(a: Obj, pure: Obj) -> Closure = "l_Lake_EStateT_instMonad___redArg___lam__6___boxed" / 4;
    pap fn est_seq_pap(functor: Obj, pure: Obj, bind: Obj) -> Closure = "l_Lake_EStateT_instMonad___redArg___lam__9" / 8;
    pap fn est_seq_k_pap(functor: Obj, y: Obj, pure: Obj) -> Closure = "l_Lake_EStateT_instMonad___redArg___lam__8" / 4;
    pap fn est_map_k_pap(f: Obj) -> Closure = "l_Lake_EStateT_instMonad___redArg___lam__7" / 2;
    pap fn est_functor_map_pap(functor: Obj) -> Closure = "l_Lake_EStateT_instFunctor___redArg___lam__1" / 6;
    pap fn est_functor_map_const_pap(map: Obj) -> Closure = "l_Lake_EStateT_instFunctor___redArg___lam__2" / 6;
    pap fn est_functor_k_pap(f: Obj) -> Closure = "l_Lake_EStateT_instFunctor___redArg___lam__0" / 2;
    pap fn est_pure_pap(pure: Obj) -> Closure = "l_Lake_EStateT_instPure___redArg___lam__0" / 4;
    pap fn const_a_pap(e1: Obj, e2: Obj, a: Obj) -> Closure = "l_Function_const___boxed" / 4;
    pap fn get_pap(e1: Obj, e2: Obj, e3: Obj, pure: Obj) -> Closure = "l_Lake_EStateT_get" / 5;
    pap fn set_pap(e1: Obj, e2: Obj, e3: Obj, pure: Obj) -> Closure = "l_Lake_EStateT_set___boxed" / 6;
    pap fn modify_get_pap(pure: Obj) -> Closure = "l_Lake_EStateT_instMonadStateOfOfPure___redArg___lam__0" / 4;
    pap fn exc_throw_pap(pure: Obj) -> Closure = "l_Lake_EStateT_instMonadExceptOfOfMonad___redArg___lam__2" / 4;
    pap fn exc_try_catch_pap(pure: Obj, bind: Obj) -> Closure = "l_Lake_EStateT_instMonadExceptOfOfMonad___redArg___lam__1" / 6;
    pap fn exc_k_pap(pure: Obj, h: Obj) -> Closure = "l_Lake_EStateT_instMonadExceptOfOfMonad___redArg___lam__0" / 3;
    pap fn or_else_inst_pap(e1: Obj, e2: Obj, e3: Obj, e4: Obj, monad: Obj) -> Closure = "l_Lake_EStateT_orElse" / 8;
    pap fn lift_inst_pap(monad: Obj) -> Closure = "l_Lake_EStateT_instMonadLiftOfMonad___redArg___lam__1" / 4;
    pap fn lift_inst_k_pap(s: Obj, pure: Obj) -> Closure = "l_Lake_EStateT_instMonadLiftOfMonad___redArg___lam__0" / 3;
    pap fn finally_inst_pap(monad: Obj) -> Closure = "l_Lake_EStateT_instMonadFinallyOfMonad___redArg___lam__0" / 6;
    pap fn finally_inst_k_pap(pure: Obj, f: Obj, bind: Obj) -> Closure = "l_Lake_EStateT_instMonadFinallyOfMonad___redArg___lam__2" / 4;
    pap fn inhabited_k_pap(e: Obj, pure: Obj) -> Closure = "l___private_Lake_Util_EStateT_0__Lake_EStateT_instInhabitedOfPure___redArg___lam__0" / 3;
    pap fn result_map_pap() -> Closure = "l_Lake_EResult_instFunctor___redArg___lam__0" / 4;
    pap fn result_map_const_pap(map: Obj) -> Closure = "l_Lake_EResult_instFunctor___redArg___lam__1" / 5;
}

/// `Lake.EStateT.instMonad._redArg._lam_0`: `bind`'s continuation.
#[lean_obj::lean_export("Lake.EStateT.instMonad._redArg._lam_0")]
pub fn inst_monad_lam_0(f: Obj, pure: Obj, r: Obj) -> Obj {
    bind_lam_0(f, pure, r)
}

/// `Lake.EStateT.instMonad._redArg._lam_1` (`bind`).
#[lean_obj::lean_export("Lake.EStateT.instMonad._redArg._lam_1", erased = [2, 3])]
pub fn inst_monad_lam_1(pure: Obj, bind: Obj, x: Obj, f: Obj, s: Obj) -> Obj {
    let r = app(x, vec![s]);
    app(
        bind,
        vec![erased(), erased(), r, est_bind_k_pap(f, pure).into_obj()],
    )
}

/// `Lake.EStateT.instMonad._redArg._lam_2`: `seqRight`'s continuation.
#[lean_obj::lean_export("Lake.EStateT.instMonad._redArg._lam_2")]
pub fn inst_monad_lam_2(y: Obj, pure: Obj, r: Obj) -> Obj {
    seq_right_lam_0(y, pure, r)
}

/// `Lake.EStateT.instMonad._redArg._lam_3` (`seqRight`).
#[lean_obj::lean_export("Lake.EStateT.instMonad._redArg._lam_3", erased = [2, 3])]
pub fn inst_monad_lam_3(pure: Obj, bind: Obj, x: Obj, y: Obj, s: Obj) -> Obj {
    let r = app(x, vec![s]);
    app(
        bind,
        vec![
            erased(),
            erased(),
            r,
            est_seq_right_k_pap(y, pure).into_obj(),
        ],
    )
}

/// `Lake.EStateT.instMonad._redArg._lam_4`: `seqLeft`'s continuation (`y ()`, then `a`).
#[lean_obj::lean_export("Lake.EStateT.instMonad._redArg._lam_4")]
pub fn inst_monad_lam_4(pure: Obj, y: Obj, bind: Obj, a: Obj, s: Obj) -> Obj {
    let k = est_const_k_pap(a, pure).into_obj();
    let yu = app(y, vec![Obj::boxed(0)]);
    app(bind, vec![erased(), erased(), yu, k, s])
}

/// `Lake.EStateT.instMonad._redArg._lam_5` (`seqLeft` through the transformer's `bind`).
#[lean_obj::lean_export("Lake.EStateT.instMonad._redArg._lam_5", erased = [2, 3])]
pub fn inst_monad_lam_5(pure: Obj, bind: Obj, x: Obj, y: Obj, s: Obj) -> Obj {
    let k = est_seq_left_k_pap(pure, y, bind.clone()).into_obj();
    app(bind, vec![erased(), erased(), x, k, s])
}

/// `Lake.EStateT.instMonad._redArg._lam_6`: `fun _ s => pure (.ok a s)`.
#[lean_obj::lean_export("Lake.EStateT.instMonad._redArg._lam_6", boxed)]
pub fn inst_monad_lam_6(a: Obj, pure: Obj, _b: &Obj, s: Obj) -> Obj {
    app(pure, vec![erased(), ok(a, s)])
}

/// `Lake.EStateT.instMonad._redArg._lam_7`: `EResult.map f`.
#[lean_obj::lean_export("Lake.EStateT.instMonad._redArg._lam_7")]
pub fn inst_monad_lam_7(f: Obj, r: Obj) -> Obj {
    map(f, r)
}

/// `Lake.EStateT.instMonad._redArg._lam_8`: `seq`'s continuation.
#[lean_obj::lean_export("Lake.EStateT.instMonad._redArg._lam_8")]
pub fn inst_monad_lam_8(functor: Obj, y: Obj, pure: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(r);
    if tag == 0 {
        let ys = app(y, vec![Obj::boxed(0), s]);
        fmap(&functor, est_map_k_pap(x).into_obj(), ys)
    } else {
        app(pure, vec![erased(), error(x, s)])
    }
}

/// `Lake.EStateT.instMonad._redArg._lam_9` (`seq`).
#[lean_obj::lean_export("Lake.EStateT.instMonad._redArg._lam_9", erased = [3, 4])]
pub fn inst_monad_lam_9(functor: Obj, pure: Obj, bind: Obj, x: Obj, y: Obj, s: Obj) -> Obj {
    let r = app(x, vec![s]);
    app(
        bind,
        vec![
            erased(),
            erased(),
            r,
            est_seq_k_pap(functor, y, pure).into_obj(),
        ],
    )
}

fn functor_of(functor: Obj) -> Obj {
    let map = est_functor_map_pap(functor).into_obj();
    let map_const = est_functor_map_const_pap(map.clone()).into_obj();
    Obj::new_ctor(0, [map, map_const], 0).finish()
}

/// `Lake.EStateT.instMonad`: over the base monad's.
#[lean_obj::lean_export("Lake.EStateT.instMonad", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_monad(monad: Monad<Obj>) -> Monad<Obj> {
    let monad = monad.into_obj();
    let applicative = field(&monad, 0);
    let bind = field(&monad, 1);
    let functor = field(&applicative, 0);
    let pure = field(&applicative, 1);
    let bind2 = est_bind_pap(pure.clone(), bind.clone()).into_obj();
    let app2 = Obj::new_ctor(
        0,
        [
            functor_of(functor.clone()),
            est_pure_pap(pure.clone()).into_obj(),
            est_seq_pap(functor, pure.clone(), bind.clone()).into_obj(),
            est_seq_left_pap(pure.clone(), bind2.clone()).into_obj(),
            est_seq_right_pap(pure, bind).into_obj(),
        ],
        0,
    )
    .finish();
    Monad::from_obj(Obj::new_ctor(0, [app2, bind2], 0).finish())
}

/// `Lake.EStateT.instFunctor`: `⟨EStateT.map⟩` and its `mapConst`.
#[lean_obj::lean_export("Lake.EStateT.instFunctor", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_functor(functor: Functor<Obj>) -> Functor<Obj> {
    Functor::from_obj(functor_of(functor.into_obj()))
}

/// `Lake.EStateT.instFunctor._redArg._lam_0`: `EResult.map f`.
#[lean_obj::lean_export("Lake.EStateT.instFunctor._redArg._lam_0")]
pub fn inst_functor_lam_0(f: Obj, r: Obj) -> Obj {
    map(f, r)
}

/// `Lake.EStateT.instFunctor._redArg._lam_1`: `EStateT.map`.
#[lean_obj::lean_export("Lake.EStateT.instFunctor._redArg._lam_1", erased = [1, 2])]
pub fn inst_functor_lam_1(functor: Obj, f: Obj, x: Obj, s: Obj) -> Obj {
    let r = app(x, vec![s]);
    fmap(&functor, est_functor_k_pap(f).into_obj(), r)
}

/// `Lake.EStateT.instFunctor._redArg._lam_2`: `mapConst a := map (Function.const _ a)`.
#[lean_obj::lean_export("Lake.EStateT.instFunctor._redArg._lam_2", erased = [1, 2])]
pub fn inst_functor_lam_2(map: Obj, a: Obj, x: Obj, s: Obj) -> Obj {
    let k = const_a_pap(erased(), erased(), a).into_obj();
    app(map, vec![erased(), erased(), k, x, s])
}

/// `Lake.EStateT.instPure`: `⟨EStateT.pure⟩`.
#[lean_obj::lean_export("Lake.EStateT.instPure", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_pure(pure: Pure<Obj>) -> Pure<Obj> {
    Pure::from_obj(est_pure_pap(pure.into_obj()).into_obj())
}

/// `Lake.EStateT.instPure._redArg._lam_0`: `EStateT.pure`.
#[lean_obj::lean_export("Lake.EStateT.instPure._redArg._lam_0", erased = [1])]
pub fn inst_pure_lam_0(pure: Obj, a: Obj, s: Obj) -> Obj {
    app(pure, vec![erased(), ok(a, s)])
}

/// `Lake.EStateT.instMonadStateOfOfPure`: `⟨EStateT.set, EStateT.get, EStateT.modifyGet⟩`.
#[lean_obj::lean_export("Lake.EStateT.instMonadStateOfOfPure", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_monad_state_of_of_pure(pure: Pure<Obj>) -> Obj {
    let pure = pure.into_obj();
    let get = get_pap(erased(), erased(), erased(), pure.clone()).into_obj();
    let set = set_pap(erased(), erased(), erased(), pure.clone()).into_obj();
    Obj::new_ctor(0, [get, set, modify_get_pap(pure).into_obj()], 0).finish()
}

/// `Lake.EStateT.instMonadStateOfOfPure._redArg._lam_0`: `EStateT.modifyGet`.
#[lean_obj::lean_export("Lake.EStateT.instMonadStateOfOfPure._redArg._lam_0", erased = [1])]
pub fn inst_monad_state_of_of_pure_lam_0(pure: Obj, f: Obj, s: Obj) -> Obj {
    let (a, s) = unpair(app(f, vec![s]));
    app(pure, vec![erased(), ok(a, s)])
}

/// `Lake.EStateT.instMonadExceptOfOfMonad`: `⟨EStateT.throw, EStateT.tryCatch⟩`.
#[lean_obj::lean_export("Lake.EStateT.instMonadExceptOfOfMonad", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_monad_except_of_of_monad(monad: Monad<Obj>) -> Obj {
    let (bind, pure) = bind_pure(monad.as_obj());
    let throw = exc_throw_pap(pure.clone()).into_obj();
    let try_catch = exc_try_catch_pap(pure, bind).into_obj();
    Obj::new_ctor(0, [throw, try_catch], 0).finish()
}

/// `Lake.EStateT.instMonadExceptOfOfMonad._redArg._lam_2`: `EStateT.throw`.
#[lean_obj::lean_export("Lake.EStateT.instMonadExceptOfOfMonad._redArg._lam_2", erased = [1])]
pub fn inst_monad_except_of_of_monad_lam_2(pure: Obj, e: Obj, s: Obj) -> Obj {
    app(pure, vec![erased(), error(e, s)])
}

/// `Lake.EStateT.instMonadExceptOfOfMonad._redArg._lam_1`: `EStateT.tryCatch`.
#[lean_obj::lean_export("Lake.EStateT.instMonadExceptOfOfMonad._redArg._lam_1", erased = [2])]
pub fn inst_monad_except_of_of_monad_lam_1(pure: Obj, bind: Obj, x: Obj, h: Obj, s: Obj) -> Obj {
    let r = app(x, vec![s]);
    app(
        bind,
        vec![erased(), erased(), r, exc_k_pap(pure, h).into_obj()],
    )
}

/// `Lake.EStateT.instMonadExceptOfOfMonad._redArg._lam_0`: `tryCatch`'s continuation.
#[lean_obj::lean_export("Lake.EStateT.instMonadExceptOfOfMonad._redArg._lam_0")]
pub fn inst_monad_except_of_of_monad_lam_0(pure: Obj, h: Obj, r: Obj) -> Obj {
    try_catch_lam_0(pure, h, r)
}

/// `Lake.EStateT.instOrElseOfMonad`: `⟨EStateT.orElse⟩`.
#[lean_obj::lean_export("Lake.EStateT.instOrElseOfMonad", erased = [0, 1, 2, 3], red_arg(x4))]
pub fn inst_or_else_of_monad(monad: Monad<Obj>) -> Obj {
    or_else_inst_pap(erased(), erased(), erased(), erased(), monad.into_obj()).into_obj()
}

/// `Lake.EStateT.instMonadLiftOfMonad`: `⟨EStateT.lift⟩`.
#[lean_obj::lean_export("Lake.EStateT.instMonadLiftOfMonad", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_monad_lift_of_monad(monad: Monad<Obj>) -> Obj {
    lift_inst_pap(monad.into_obj()).into_obj()
}

/// `Lake.EStateT.instMonadLiftOfMonad._redArg._lam_1`: `EStateT.lift`.
#[lean_obj::lean_export("Lake.EStateT.instMonadLiftOfMonad._redArg._lam_1", erased = [1])]
pub fn inst_monad_lift_of_monad_lam_1(monad: Obj, x: Obj, s: Obj) -> Obj {
    let (bind, pure) = bind_pure(&monad);
    app(
        bind,
        vec![erased(), erased(), x, lift_inst_k_pap(s, pure).into_obj()],
    )
}

/// `Lake.EStateT.instMonadLiftOfMonad._redArg._lam_0`: `fun a => pure (.ok a s)`.
#[lean_obj::lean_export("Lake.EStateT.instMonadLiftOfMonad._redArg._lam_0")]
pub fn inst_monad_lift_of_monad_lam_0(s: Obj, pure: Obj, a: Obj) -> Obj {
    app(pure, vec![erased(), ok(a, s)])
}

/// `Lake.EStateT.instMonadFinallyOfMonad`: `⟨EStateT.tryFinally'⟩`.
#[lean_obj::lean_export("Lake.EStateT.instMonadFinallyOfMonad", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_monad_finally_of_monad(monad: Monad<Obj>) -> Obj {
    finally_inst_pap(monad.into_obj()).into_obj()
}

/// `Lake.EStateT.instMonadFinallyOfMonad._redArg._lam_0`: `EStateT.tryFinally'`.
#[lean_obj::lean_export("Lake.EStateT.instMonadFinallyOfMonad._redArg._lam_0", erased = [1, 2])]
pub fn inst_monad_finally_of_monad_lam_0(monad: Obj, x: Obj, f: Obj, s: Obj) -> Obj {
    let (bind, pure) = bind_pure(&monad);
    let r = app(x, vec![s]);
    let k = finally_inst_k_pap(pure, f, bind.clone()).into_obj();
    app(bind, vec![erased(), erased(), r, k])
}

/// `Lake.EStateT.instMonadFinallyOfMonad._redArg._lam_2`: the finalizer on the action's result.
#[lean_obj::lean_export("Lake.EStateT.instMonadFinallyOfMonad._redArg._lam_2")]
pub fn inst_monad_finally_of_monad_lam_2(pure: Obj, f: Obj, bind: Obj, r: Obj) -> Obj {
    try_finally_prime_lam_2(pure, f, bind, r)
}

/// `Lake.EStateT.instInhabitedOfPure` (private): `fun s => pure (.error default s)`.
#[lean_obj::lean_export("_private.Lake.Util.EStateT.0.Lake.EStateT.instInhabitedOfPure", erased = [0, 1, 2, 3], red_arg(x4, x5))]
pub fn inst_inhabited_of_pure(e: Inhabited<Obj>, pure: Pure<Obj>) -> Inhabited<Obj> {
    Inhabited::from_obj(inhabited_k_pap(e.into_obj(), pure.into_obj()).into_obj())
}

/// `Lake.EStateT.instInhabitedOfPure._redArg._lam_0`.
#[lean_obj::lean_export(
    "_private.Lake.Util.EStateT.0.Lake.EStateT.instInhabitedOfPure._redArg._lam_0"
)]
pub fn inst_inhabited_of_pure_lam_0(e: Obj, pure: Obj, s: Obj) -> Obj {
    app(pure, vec![erased(), error(e, s)])
}

/// `Lake.EResult.instFunctor`: `⟨EResult.map⟩` and its `mapConst`.
#[lean_obj::lean_export("Lake.EResult.instFunctor", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn result_inst_functor() -> Obj {
    let map = result_map_pap().into_obj();
    let map_const = result_map_const_pap(map.clone()).into_obj();
    Obj::new_ctor(0, [map, map_const], 0).finish()
}

/// `Lake.EResult.instFunctor._redArg._lam_0`: `EResult.map`.
#[lean_obj::lean_export("Lake.EResult.instFunctor._redArg._lam_0", erased = [0, 1])]
pub fn result_inst_functor_lam_0(f: Obj, r: Obj) -> Obj {
    map(f, r)
}

/// `Lake.EResult.instFunctor._redArg._lam_1`: `mapConst a := map (Function.const _ a)`.
#[lean_obj::lean_export("Lake.EResult.instFunctor._redArg._lam_1", erased = [1, 2])]
pub fn result_inst_functor_lam_1(map: Obj, a: Obj, r: Obj) -> Obj {
    let k = const_a_pap(erased(), erased(), a).into_obj();
    app(map, vec![erased(), erased(), k, r])
}
