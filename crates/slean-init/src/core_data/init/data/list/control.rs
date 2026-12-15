//! Init/Data/List/Control.lean (Lean 4, Apache 2.0): `List.forM`, `List.anyM` and
//! `List.mapM.loop` (spec 002 FR29), through the monad's `pure` and `bind`.

use crate::core_data::init::prelude::{monad_bind, monad_pure};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::containers::ListView;
use lean_types::init::prelude::Monad;
use lean_types::{List, ListApi};

/// `forM f l` from `l` on: `f a` then the rest, `pure ()` at the end.
fn for_m_from(inst: Obj, l: List<Obj>, f: Obj) -> Obj {
    let m = Monad::<Obj>::from_obj(inst.clone());
    let ListView::Cons { head, tail } = l.view() else {
        return monad_pure(&m, Obj::boxed(0));
    };
    let x = Closure::cast_ref(&f).apply1(head.clone());
    let k = Closure::from_fn_with(vec![inst, tail.clone().into_obj(), f], 1, |caps, _| {
        for_m_from(
            caps[0].clone(),
            List::from_obj(caps[1].clone()),
            caps[2].clone(),
        )
    });
    monad_bind(&m, x, k)
}

/// `List.forM l f`.
pub fn list_for_m(inst: Monad<Obj>, l: List<Obj>, f: Obj) -> Obj {
    for_m_from(inst.into_obj(), l, f)
}

/// `List.anyM p l`: `p a` for each element until one is `true`; `pure false` at the end.
pub fn list_any_m(inst: Monad<Obj>, p: Obj, l: List<Obj>) -> Obj {
    let inst = inst.into_obj();
    let m = Monad::<Obj>::from_obj(inst.clone());
    let ListView::Cons { head, tail } = l.view() else {
        return monad_pure(&m, Obj::boxed(0));
    };
    let x = Closure::cast_ref(&p).apply1(head.clone());
    let k = Closure::from_fn_with(
        vec![inst, p, tail.clone().into_obj()],
        1,
        |caps, mut args| {
            let b = args.remove(0);
            if b.unbox() == Some(1) {
                monad_pure(&Monad::from_obj(caps[0].clone()), b)
            } else {
                list_any_m(
                    Monad::from_obj(caps[0].clone()),
                    caps[1].clone(),
                    List::from_obj(caps[2].clone()),
                )
            }
        },
    );
    monad_bind(&m, x, k)
}

/// `List.mapM.loop f l acc`: `f a` for each element, consed onto `acc`; `pure acc.reverse` at
/// the end.
pub fn list_map_m_loop(inst: Monad<Obj>, f: Obj, l: List<Obj>, acc: List<Obj>) -> Obj {
    let inst = inst.into_obj();
    let m = Monad::<Obj>::from_obj(inst.clone());
    let ListView::Cons { head, tail } = l.view() else {
        let rev = List::from_vec(
            acc.iter()
                .cloned()
                .collect::<Vec<_>>()
                .into_iter()
                .rev()
                .collect(),
        );
        return monad_pure(&m, rev.into_obj());
    };
    let x = Closure::cast_ref(&f).apply1(head.clone());
    let k = Closure::from_fn_with(
        vec![inst, f, tail.clone().into_obj(), acc.into_obj()],
        1,
        |caps, mut args| {
            let b = args.remove(0);
            let acc = List::cons(b, List::<Obj>::from_obj(caps[3].clone()));
            list_map_m_loop(
                Monad::from_obj(caps[0].clone()),
                caps[1].clone(),
                List::from_obj(caps[2].clone()),
                acc,
            )
        },
    );
    monad_bind(&m, x, k)
}
