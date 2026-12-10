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

fn app(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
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

/// An `EResult`'s tag and fields.
fn parts(r: &Obj) -> (u8, Obj, Obj) {
    let c = r.ctor().expect("an EResult");
    (c.tag(), c.field(0).clone(), c.field(1).clone())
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
pub fn state(r: &Obj) -> Obj {
    field(r, 1)
}

/// `Lake.EResult.modifyState f r`.
pub fn modify_state(f: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(&r);
    let s = app(&f, vec![s]);
    if tag == 0 { ok(x, s) } else { error(x, s) }
}

/// `Lake.EResult.setState s r`.
pub fn set_state(s: Obj, r: Obj) -> Obj {
    let (tag, x, _) = parts(&r);
    if tag == 0 { ok(x, s) } else { error(x, s) }
}

/// `Lake.EResult.toProd`: `(.ok a, s)` or `(.error e, s)`.
pub fn to_prod(r: Obj) -> Obj {
    let (tag, x, s) = parts(&r);
    let ex = if tag == 0 {
        some(x)
    } else {
        Obj::new_ctor(0, [x], 0).finish()
    };
    pair(ex, s)
}

/// `Lake.EResult.toProd?`: `(some a, s)` or `(none, s)`.
pub fn to_prod_q(r: Obj) -> Obj {
    let (tag, x, s) = parts(&r);
    pair(if tag == 0 { some(x) } else { Obj::boxed(0) }, s)
}

/// `Lake.EResult.result?`.
pub fn result_q(r: &Obj) -> Obj {
    let (tag, x, _) = parts(r);
    if tag == 0 { some(x) } else { Obj::boxed(0) }
}

/// `Lake.EResult.error?`.
pub fn error_q(r: &Obj) -> Obj {
    let (tag, x, _) = parts(r);
    if tag == 1 { some(x) } else { Obj::boxed(0) }
}

/// `Lake.EResult.toExcept`.
pub fn to_except(r: &Obj) -> Obj {
    let (tag, x, _) = parts(r);
    // `Except.error` is tag 0, `Except.ok` tag 1
    Obj::new_ctor(if tag == 0 { 1 } else { 0 }, [x], 0).finish()
}

/// `Lake.EResult.map f r`.
pub fn map(f: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(&r);
    if tag == 0 {
        ok(app(&f, vec![x]), s)
    } else {
        error(x, s)
    }
}

/// `Lake.EResult.toEStateMResult` (the same layout).
pub fn to_e_state_m_result(r: Obj) -> EStateMResult<Obj, Obj, Obj> {
    let (tag, x, s) = parts(&r);
    EStateMResult::from_obj(if tag == 0 { ok(x, s) } else { error(x, s) })
}

/// `Lake.EResult.ofEStateMResult` (the same layout).
pub fn of_e_state_m_result(r: EStateMResult<Obj, Obj, Obj>) -> Obj {
    let (tag, x, s) = parts(r.as_obj());
    if tag == 0 { ok(x, s) } else { error(x, s) }
}

/// `Lake.EResult.instInhabited`: `⟨.ok default default⟩`.
pub fn inst_inhabited(a: Inhabited<Obj>, s: Inhabited<Obj>) -> Inhabited<Obj> {
    Inhabited::from_obj(ok(a.into_obj(), s.into_obj()))
}

/// `Lake.EResult.instInhabited_1`: `⟨.error default default⟩`.
pub fn inst_inhabited_1(e: Inhabited<Obj>, s: Inhabited<Obj>) -> Inhabited<Obj> {
    Inhabited::from_obj(error(e.into_obj(), s.into_obj()))
}

// ----- `EStateT`'s operations

/// `Lake.EStateT.mk x`: `x` (applied to the state).
pub fn mk(x: Obj, s: Obj) -> Obj {
    app(&x, vec![s])
}

/// `Lake.EStateT.run init self`: `self init`.
pub fn run(init: Obj, x: Obj) -> Obj {
    app(&x, vec![init])
}

/// `fn <$> m` with the `Functor` instance's `map`.
fn fmap(functor: &Obj, f: Obj, m: Obj) -> Obj {
    app(&field(functor, 0), vec![erased(), erased(), f, m])
}

/// `Lake.EStateT.run' init x`: `EResult.toExcept <$> x init`.
pub fn run_prime(functor: Functor<Obj>, init: Obj, x: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(&x, vec![init]);
    fmap(
        &functor,
        to_except_pap(erased(), erased(), erased()).into_obj(),
        r,
    )
}

/// `Lake.EStateT.toStateT x`: `fun s => EResult.toProd <$> x s`.
pub fn to_state_t(functor: Functor<Obj>, x: Obj, s: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(&x, vec![s]);
    fmap(
        &functor,
        to_prod_pap(erased(), erased(), erased()).into_obj(),
        r,
    )
}

/// `Lake.EStateT.toStateT? x`: `fun s => EResult.toProd? <$> x s`.
pub fn to_state_t_q(functor: Functor<Obj>, x: Obj, s: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(&x, vec![s]);
    fmap(
        &functor,
        to_prod_q_pap(erased(), erased(), erased()).into_obj(),
        r,
    )
}

/// `Lake.EStateT.run? init x`: `EResult.toProd? <$> x init`.
pub fn run_q(functor: Functor<Obj>, init: Obj, x: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(&x, vec![init]);
    fmap(
        &functor,
        to_prod_q_pap(erased(), erased(), erased()).into_obj(),
        r,
    )
}

/// `Lake.EStateT.run?' init x`: `EResult.result? <$> x init`.
pub fn run_q_prime(functor: Functor<Obj>, init: Obj, x: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(&x, vec![init]);
    fmap(
        &functor,
        result_q_pap(erased(), erased(), erased()).into_obj(),
        r,
    )
}

/// `Lake.EStateT.catchExceptions x h`: `fun s => do match ← x s with | .ok a s => return (a,
/// s) | .error e s => h e s`.
pub fn catch_exceptions(monad: Monad<Obj>, x: Obj, h: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    let r = app(&x, vec![s]);
    app(
        &bind,
        vec![erased(), erased(), r, catch_k_pap(pure, h).into_obj()],
    )
}

/// `Lake.EStateT.catchExceptions._redArg._lam_0`.
pub fn catch_exceptions_lam_0(pure: Obj, h: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(&r);
    if tag == 0 {
        app(&pure, vec![erased(), pair(x, s)])
    } else {
        app(&h, vec![x, s])
    }
}

/// `Lake.EStateT.lift x`: `fun s => do let a ← x; pure (.ok a s)`.
pub fn lift(monad: Monad<Obj>, x: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    app(
        &bind,
        vec![erased(), erased(), x, lift_k_pap(s, pure).into_obj()],
    )
}

/// `Lake.EStateT.lift._redArg._lam_0`: `fun a => pure (.ok a s)`.
pub fn lift_lam_0(s: Obj, pure: Obj, a: Obj) -> Obj {
    app(&pure, vec![erased(), ok(a, s)])
}

/// `Lake.EStateT.pure a`: `fun s => pure (.ok a s)`.
pub fn pure(pure: Pure<Obj>, a: Obj, s: Obj) -> Obj {
    let pure = pure.into_obj();
    app(&pure, vec![erased(), ok(a, s)])
}

/// `Lake.EStateT.map f x`: `fun s => EResult.map f <$> x s`.
pub fn e_state_t_map(functor: Functor<Obj>, f: Obj, x: Obj, s: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(&x, vec![s]);
    fmap(&functor, map_k_pap(f).into_obj(), r)
}

/// `Lake.EStateT.map._redArg._lam_0`: `EResult.map f`.
pub fn map_lam_0(f: Obj, r: Obj) -> Obj {
    map(f, r)
}

/// `Lake.EStateT.bind x f`: `fun s => do match ← x s with | .ok a s => f a s | .error e s =>
/// pure (.error e s)`.
pub fn bind(monad: Monad<Obj>, x: Obj, f: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    let r = app(&x, vec![s]);
    app(
        &bind,
        vec![erased(), erased(), r, bind_k_pap(f, pure).into_obj()],
    )
}

/// `Lake.EStateT.bind._redArg._lam_0`.
pub fn bind_lam_0(f: Obj, pure: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(&r);
    if tag == 0 {
        app(&f, vec![x, s])
    } else {
        app(&pure, vec![erased(), error(x, s)])
    }
}

/// `Lake.EStateT.seqRight x y`: `fun s => do match ← x s with | .ok _ s => y () s | .error e
/// s => pure (.error e s)`.
pub fn seq_right(monad: Monad<Obj>, x: Obj, y: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    let r = app(&x, vec![s]);
    app(
        &bind,
        vec![erased(), erased(), r, seq_right_k_pap(y, pure).into_obj()],
    )
}

/// `Lake.EStateT.seqRight._redArg._lam_0`.
pub fn seq_right_lam_0(y: Obj, pure: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(&r);
    if tag == 0 {
        app(&y, vec![Obj::boxed(0), s])
    } else {
        app(&pure, vec![erased(), error(x, s)])
    }
}

/// `Lake.EStateT.set s`: `fun _ => pure (.ok () s)`.
pub fn set(pure: Pure<Obj>, s: Obj, _old: &Obj) -> Obj {
    let pure = pure.into_obj();
    app(&pure, vec![erased(), ok(Obj::boxed(0), s)])
}

/// `Lake.EStateT.get`: `fun s => pure (.ok s s)`.
pub fn get(pure: Pure<Obj>, s: Obj) -> Obj {
    let pure = pure.into_obj();
    app(&pure, vec![erased(), ok(s.clone(), s)])
}

/// `Lake.EStateT.modifyGet f`: `fun s => match f s with | (a, s) => pure (.ok a s)`.
pub fn modify_get(pure: Pure<Obj>, f: Obj, s: Obj) -> Obj {
    let pure = pure.into_obj();
    let p = app(&f, vec![s]);
    app(&pure, vec![erased(), ok(field(&p, 0), field(&p, 1))])
}

/// `Lake.EStateT.throw e`: `fun s => pure (.error e s)`.
pub fn throw(pure: Pure<Obj>, e: Obj, s: Obj) -> Obj {
    let pure = pure.into_obj();
    app(&pure, vec![erased(), error(e, s)])
}

/// `Lake.EStateT.tryCatch x handle`: `handle e s` on an error, else the result.
pub fn try_catch(monad: Monad<Obj>, x: Obj, h: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    let r = app(&x, vec![s]);
    app(
        &bind,
        vec![erased(), erased(), r, try_catch_k_pap(pure, h).into_obj()],
    )
}

/// `Lake.EStateT.tryCatch._redArg._lam_0`.
pub fn try_catch_lam_0(pure: Obj, h: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(&r);
    if tag == 0 {
        app(&pure, vec![erased(), r])
    } else {
        app(&h, vec![x, s])
    }
}

/// `Lake.EStateT.orElse x₁ x₂`: `x₂ () s` on an error, else the result.
pub fn or_else(monad: Monad<Obj>, x1: Obj, x2: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    let r = app(&x1, vec![s]);
    app(
        &bind,
        vec![erased(), erased(), r, or_else_k_pap(pure, x2).into_obj()],
    )
}

/// `Lake.EStateT.orElse._redArg._lam_0`.
pub fn or_else_lam_0(pure: Obj, x2: Obj, r: Obj) -> Obj {
    let (tag, _, s) = parts(&r);
    if tag == 0 {
        app(&pure, vec![erased(), r])
    } else {
        app(&x2, vec![Obj::boxed(0), s])
    }
}

/// `Lake.EStateT.adaptExcept f x`: the error mapped by `f`.
pub fn adapt_except(functor: Functor<Obj>, f: Obj, x: Obj, s: Obj) -> Obj {
    let functor = functor.into_obj();
    let r = app(&x, vec![s]);
    fmap(&functor, adapt_k_pap(f).into_obj(), r)
}

/// `Lake.EStateT.adaptExcept._redArg._lam_0`.
pub fn adapt_except_lam_0(f: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(&r);
    if tag == 0 {
        ok(x, s)
    } else {
        error(app(&f, vec![x]), s)
    }
}

/// `Lake.EStateT.tryFinally' x f`: `x s`, then `f (some a)` or `f none` on its state; the pair
/// of results, or the first error (the finalizer's wins).
pub fn try_finally_prime(monad: Monad<Obj>, x: Obj, f: Obj, s: Obj) -> Obj {
    let monad = monad.into_obj();
    let (bind, pure) = bind_pure(&monad);
    let r = app(&x, vec![s]);
    let k = finally_k2_pap(pure, f, bind.clone()).into_obj();
    app(&bind, vec![erased(), erased(), r, k])
}

/// `Lake.EStateT.tryFinally'._redArg._lam_2`: the finalizer on the action's result.
pub fn try_finally_prime_lam_2(pure: Obj, f: Obj, bind: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(&r);
    if tag == 0 {
        let fr = app(&f, vec![some(x.clone()), s]);
        app(
            &bind,
            vec![erased(), erased(), fr, finally_k0_pap(x, pure).into_obj()],
        )
    } else {
        let fr = app(&f, vec![Obj::boxed(0), s]);
        app(
            &bind,
            vec![erased(), erased(), fr, finally_k1_pap(x, pure).into_obj()],
        )
    }
}

/// `Lake.EStateT.tryFinally'._redArg._lam_0`: after a success, `(a, b)` or the finalizer's
/// error.
pub fn try_finally_prime_lam_0(a: Obj, pure: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(&r);
    let out = if tag == 0 {
        ok(pair(a, x), s)
    } else {
        error(x, s)
    };
    app(&pure, vec![erased(), out])
}

/// `Lake.EStateT.tryFinally'._redArg._lam_1`: after an error `e`, `e` or the finalizer's error.
pub fn try_finally_prime_lam_1(e: Obj, pure: Obj, r: Obj) -> Obj {
    let (tag, x, s) = parts(&r);
    let out = if tag == 0 { error(e, s) } else { error(x, s) };
    app(&pure, vec![erased(), out])
}

/// `Lake.EStateT.toEStateM x`: `fun s => (x s).toEStateMResult`.
pub fn to_e_state_m(x: Obj, s: Obj) -> EStateMResult<Obj, Obj, Obj> {
    to_e_state_m_result(app(&x, vec![s]))
}

/// `Lake.EStateT.ofEStateM x`: `fun s => .ofEStateMResult (x s)`.
pub fn of_e_state_m(x: Obj, s: Obj) -> Obj {
    of_e_state_m_result(EStateMResult::from_obj(app(&x, vec![s])))
}
