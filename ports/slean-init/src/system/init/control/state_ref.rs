//! `Init.Control.StateRef` (src/Init/Control/StateRef.lean): `StateRefT'`'s operations, the state
//! in an `ST.Ref` lifted into the inner monad (`MonadLiftT (ST ω) m`).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{
    ApplicativeApi as _, BindApi as _, Monad, MonadApi as _, MonadLiftT, MonadLiftTApi as _,
    PureApi as _,
};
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
        let r = Ref::<Obj, Obj>::cast_ref(&caps[0]);
        let v = lean_types::externs::init::system::st::r_ref_take(r);
        let p = Closure::cast_ref(&caps[1]).apply1(v);
        let p = Prod::<Obj, Obj>::cast_ref(&p);
        drop(lean_types::externs::init::system::st::r_ref_put_(
            r,
            p.snd().clone(),
        ));
        p.fst().clone()
    });
    lift_st(&l, act)
}

/// `StateRefT'.run' x s`: `do let (a, _) ← x.run s; pure a`, where `x.run s` makes a reference
/// holding `s`, runs `x` on it and reads the final state back.
#[lean_obj::lean_export("StateRefT'.run'", erased = [0, 1, 2, 5], red_arg(x3, x4, x6, x7))]
pub fn run_prime(inst: Monad<Obj>, l: MonadLiftT<Obj, Obj>, x: Obj, s: Obj) -> Obj {
    let mk = Closure::from_fn_with(vec![s], 1, |caps, _| {
        lean_types::externs::init::system::st::prim_mk_ref::<Obj, Obj>(caps[0].clone()).into_obj()
    });
    let bind = Closure::cast_ref(inst.to_bind().bind()).clone();
    let lifted_mk = lift_st(&l, mk);
    // fun ref => x ref >>= fun a => ref.get >>= fun _ => pure a
    let k = Closure::from_fn_with(vec![inst.into_obj(), l.into_obj(), x], 1, |caps, args| {
        let r = args[0].clone();
        let inst = Monad::<Obj>::cast_ref(&caps[0]);
        let xa = Closure::cast_ref(&caps[2]).apply1(r.clone());
        let then = Closure::from_fn_with(
            vec![caps[0].clone(), caps[1].clone(), r],
            1,
            |caps, args| {
                let inst = Monad::<Obj>::cast_ref(&caps[0]);
                let l = MonadLiftT::<Obj, Obj>::cast_ref(&caps[1]);
                let a = args[0].clone();
                let read = lift_st(l, ref_get(caps[2].clone()));
                let pure_a = Closure::from_fn_with(vec![caps[0].clone(), a], 1, |caps, _| {
                    let inst = Monad::<Obj>::cast_ref(&caps[0]);
                    Closure::cast_ref(inst.to_applicative().to_pure().pure())
                        .apply2(Obj::boxed(0), caps[1].clone())
                });
                Closure::cast_ref(inst.to_bind().bind()).apply4(
                    Obj::boxed(0),
                    Obj::boxed(0),
                    read,
                    pure_a.into_obj(),
                )
            },
        );
        Closure::cast_ref(inst.to_bind().bind()).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            xa,
            then.into_obj(),
        )
    });
    bind.apply4(Obj::boxed(0), Obj::boxed(0), lifted_mk, k.into_obj())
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
