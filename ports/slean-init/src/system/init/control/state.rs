//! `Init.Control.State` (src/Init/Control/State.lean): `StateT`'s operations, over the inner
//! monad's dictionary.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{
    ApplicativeApi as _, BindApi as _, Functor, FunctorApi as _, Monad, MonadApi as _, PureApi as _,
};
use lean_types::{Prod, ProdApi as _};

/// `pure a` in the inner monad (its erased type argument first).
fn pure(inst: &Monad<Obj>, a: Obj) -> Obj {
    Closure::cast_ref(inst.to_applicative().to_pure().pure()).apply2(Obj::boxed(0), a)
}

/// `StateT.get s`: `pure (s, s)`.
#[lean_obj::lean_export("StateT.get", erased = [0, 1], red_arg(x2, x3))]
pub fn get(inst: Monad<Obj>, s: Obj) -> Obj {
    pure(&inst, Prod::<Obj, Obj>::new(s.clone(), s).into_obj())
}

/// `StateT.modifyGet f s`: `pure (f s)`.
#[lean_obj::lean_export("StateT.modifyGet", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn modify_get(inst: Monad<Obj>, f: Obj, s: Obj) -> Obj {
    let r = Closure::cast_ref(&f).apply1(s);
    pure(&inst, r)
}

/// `StateT.run' x s`: `(·.1) <$> x s`, the value without the final state.
#[lean_obj::lean_export("StateT.run'", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn run_prime(inst: Functor<Obj>, x: Obj, s: Obj) -> Obj {
    let fst = Closure::from_fn_with(vec![], 1, |_, args| {
        Prod::<Obj, Obj>::cast_ref(&args[0]).fst().clone()
    });
    let xs = Closure::cast_ref(&x).apply1(s);
    Closure::cast_ref(inst.map()).apply4(Obj::boxed(0), Obj::boxed(0), fst.into_obj(), xs)
}

/// `x >>= k` in the inner monad (its erased type arguments first).
fn bind(inst: &Monad<Obj>, x: Obj, k: Closure) -> Obj {
    Closure::cast_ref(inst.to_bind().bind()).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
}

/// `StateT.pure a s`: `pure (a, s)`.
#[lean_obj::lean_export("StateT.pure", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn state_pure(inst: Monad<Obj>, a: Obj, s: Obj) -> Obj {
    pure(&inst, Prod::<Obj, Obj>::new(a, s).into_obj())
}

/// `StateT.bind x f s`: `do let (a, s) ← x s; f a s`.
#[lean_obj::lean_export("StateT.bind", erased = [0, 1, 3, 4], red_arg(x2, x5, x6, x7))]
pub fn state_bind(inst: Monad<Obj>, x: Obj, f: Obj, s: Obj) -> Obj {
    let xs = Closure::cast_ref(&x).apply1(s);
    let k = Closure::from_fn_with(vec![f], 1, |caps, args| {
        let p = Prod::<Obj, Obj>::cast_ref(&args[0]);
        Closure::cast_ref(&caps[0]).apply2(p.fst().clone(), p.snd().clone())
    });
    bind(&inst, xs, k)
}

/// `StateT.map f x s`: `do let (a, s) ← x s; pure (f a, s)`.
#[lean_obj::lean_export("StateT.map", erased = [0, 1, 3, 4], red_arg(x2, x5, x6, x7))]
pub fn state_map(inst: Monad<Obj>, f: Obj, x: Obj, s: Obj) -> Obj {
    let xs = Closure::cast_ref(&x).apply1(s);
    let k = Closure::from_fn_with(vec![inst.as_obj().clone(), f], 1, |caps, args| {
        let p = Prod::<Obj, Obj>::cast_ref(&args[0]);
        let b = Closure::cast_ref(&caps[1]).apply1(p.fst().clone());
        pure(
            Monad::<Obj>::cast_ref(&caps[0]),
            Prod::<Obj, Obj>::new(b, p.snd().clone()).into_obj(),
        )
    });
    bind(&inst, xs, k)
}

/// `StateT.set s' _`: `pure (⟨⟩, s')`.
#[lean_obj::lean_export("StateT.set", erased = [0, 1], boxed, red_arg(x2, x3))]
pub fn set(inst: Monad<Obj>, s_new: Obj, _s: &Obj) -> Obj {
    pure(
        &inst,
        Prod::<Obj, Obj>::new(Obj::boxed(0), s_new).into_obj(),
    )
}

/// `StateT.lift t s`: `do let a ← t; pure (a, s)`.
#[lean_obj::lean_export("StateT.lift", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn lift(inst: Monad<Obj>, t: Obj, s: Obj) -> Obj {
    let k = Closure::from_fn_with(vec![inst.as_obj().clone(), s], 1, |caps, args| {
        pure(
            Monad::<Obj>::cast_ref(&caps[0]),
            Prod::<Obj, Obj>::new(args[0].clone(), caps[1].clone()).into_obj(),
        )
    });
    bind(&inst, t, k)
}

/// `StateT.run x s`: `x s`.
#[lean_obj::lean_export("StateT.run", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn run(x: Obj, s: Obj) -> Obj {
    Closure::cast_ref(&x).apply1(s)
}
