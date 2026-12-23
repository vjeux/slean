//! `Init.Control.State` (src/Init/Control/State.lean): `StateT`'s operations, over the inner
//! monad's dictionary.

use crate::core_data::init::control::dict::{app1, pure_fn};
use crate::core_data::init::control::state;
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
    pure(&inst, app1(f, s))
}

/// `StateT.run' x s`: `(·.1) <$> x s`, the value without the final state.
#[lean_obj::lean_export("StateT.run'", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn run_prime(inst: Functor<Obj>, x: Obj, s: Obj) -> Obj {
    let fst = Closure::from_fn_with(vec![], 1, |_, args| {
        Prod::<Obj, Obj>::cast_ref(&args[0]).fst().clone()
    });
    Closure::cast_ref(inst.map()).apply4(Obj::boxed(0), Obj::boxed(0), fst.into_obj(), app1(x, s))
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
    let k = Closure::from_fn_with([f], 1, |caps, mut args| {
        state::bind_lam_0(caps[0].take(), args.remove(0))
    });
    bind(&inst, app1(x, s), k)
}

/// `StateT.map f x s`: `do let (a, s) ← x s; pure (f a, s)`.
#[lean_obj::lean_export("StateT.map", erased = [0, 1, 3, 4], red_arg(x2, x5, x6, x7))]
pub fn state_map(inst: Monad<Obj>, f: Obj, x: Obj, s: Obj) -> Obj {
    let k = Closure::from_fn_with([f, pure_fn(inst.as_obj())], 1, |caps, mut args| {
        state::map_lam_0(caps[0].take(), caps[1].take(), args.remove(0))
    });
    bind(&inst, app1(x, s), k)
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
    let k = Closure::from_fn_with([s, pure_fn(inst.as_obj())], 1, |caps, mut args| {
        state::lift_lam_0(caps[0].take(), caps[1].take(), args.remove(0))
    });
    bind(&inst, t, k)
}

/// `StateT.run x s`: `x s`.
#[lean_obj::lean_export("StateT.run", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn run(x: Obj, s: Obj) -> Obj {
    app1(x, s)
}
