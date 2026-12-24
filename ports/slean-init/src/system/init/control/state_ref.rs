//! `Init.Control.StateRef` (src/Init/Control/StateRef.lean): `StateRefT'`'s operations, the state
//! in an `ST.Ref` lifted into the inner monad (`MonadLiftT (ST ω) m`).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Monad, MonadLiftT, MonadLiftTApi as _};
use lean_types::init::system::st::Ref;
use lean_types::{Prod, ProdApi as _};

/// `liftM act`: an `ST` action (a closure of the world, returning its value) lifted.
fn lift_st(l: &MonadLiftT<Obj, Obj>, act: Closure) -> Obj {
    Closure::cast_ref(l.monad_lift()).apply2(Obj::boxed(0), act.into_obj())
}

/// `ST.Prim.Ref.get r`, as an `ST` action.
fn ref_get(r: Obj) -> Closure {
    Closure::from_fn_with(vec![r], 1, |caps, _| {
        lean_types::externs::init::system::st::r_ref_get_(Ref::<Obj, Obj>::cast_ref(&caps[0]))
    })
}

/// `StateRefT'.get ref`: `ref.get`, lifted.
#[lean_obj::lean_export("StateRefT'.get", erased = [0, 1, 2], boxed, red_arg(x3, x4 borrowed), red_arg_boxed)]
pub fn get(l: MonadLiftT<Obj, Obj>, r: &Ref<Obj, Obj>) -> Obj {
    lift_st(&l, ref_get(r.as_obj().clone()))
}

/// `StateRefT'.modifyGet f ref`: `ref.modifyGet f`, lifted: the state taken out, `f` applied, the
/// new state put back and the value returned.
#[lean_obj::lean_export("StateRefT'.modifyGet", erased = [0, 1, 2, 3], boxed, red_arg(x4, x5, x6 borrowed), red_arg_boxed)]
pub fn modify_get(l: MonadLiftT<Obj, Obj>, f: Obj, r: &Ref<Obj, Obj>) -> Obj {
    let act = Closure::from_fn_with(vec![r.as_obj().clone(), f], 1, |caps, _| {
        let f = Closure::from_obj(caps[1].take());
        let r = Ref::<Obj, Obj>::cast_ref(&caps[0]);
        let v = lean_types::externs::init::system::st::r_ref_take(r);
        let (a, s) = Prod::<Obj, Obj>::from_obj(f.into_apply1(v)).into_pair();
        drop(lean_types::externs::init::system::st::r_ref_put_(r, s));
        a
    });
    lift_st(&l, act)
}

/// `StateRefT'.instMonad`: `inferInstanceAs (Monad (ReaderT _ _))`, the reader monad's dictionary
/// over the reference.
#[lean_obj::lean_export("StateRefT'.instMonad", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_monad(inst: Monad<Obj>) -> Monad<Obj> {
    crate::core_data::init::prelude::reader_t_inst_monad(inst)
}

/// `StateRefT'.instMonadFunctor`: `inferInstanceAs (MonadFunctor m (ReaderT _ _))`.
#[lean_obj::lean_export("StateRefT'.instMonadFunctor", erased = [0, 1, 2], red_arg(void), red_arg_boxed)]
pub fn inst_monad_functor() -> lean_types::init::prelude::MonadFunctor<Obj> {
    crate::core_data::init::prelude::reader_t_inst_monad_functor()
}

/// `StateRefT'.lift x _`: `x`, whatever the reference.
#[lean_obj::lean_export("StateRefT'.lift", erased = [0, 1, 2, 3], boxed, red_arg(x4 borrowed), red_arg_boxed)]
pub fn lift(x: &Obj, _r: &Ref<Obj, Obj>) -> Obj {
    x.clone()
}
