//! Init/Data/List/Control.lean (Lean 4, Apache 2.0): `List.forM`, `List.anyM` and
//! `List.mapM.loop` (spec 002 FR29), through the monad's `pure` and `bind`.

use crate::core_data::init::prelude::{monad_bind, monad_pure};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::containers::ListView;
use lean_types::init::prelude::Monad;
use lean_types::{List, ListApi};

/// The head and the tail of a list let go of: as in compiled code, what runs next holds the element
/// alone when nothing else holds the list.
fn uncons(l: List<Obj>) -> Option<(Obj, List<Obj>)> {
    match l.view() {
        ListView::Cons { head, tail } => Some((head.clone(), tail.clone())),
        _ => None,
    }
}

/// `forM f l` from `l` on: `f a` then the rest, `pure ()` at the end.
fn for_m_from(inst: Obj, l: List<Obj>, f: Obj) -> Obj {
    let m = Monad::<Obj>::from_obj(inst.clone());
    let Some((head, tail)) = uncons(l) else {
        return monad_pure(&m, Obj::boxed(0));
    };
    let x = Closure::cast_ref(&f).apply1(head);
    let k = Closure::from_fn_with(vec![inst, tail.into_obj(), f], 1, |caps, _| {
        for_m_from(
            caps[0].take(),
            List::from_obj(caps[1].take()),
            caps[2].take(),
        )
    });
    monad_bind(&m, x, k)
}

/// `List.forM l f`.
#[lean_obj::lean_export("List.forM", erased = [0, 2], red_arg(x1, x3, x4))]
pub fn list_for_m(inst: Monad<Obj>, l: List<Obj>, f: Obj) -> Obj {
    for_m_from(inst.into_obj(), l, f)
}

/// `List.anyM p l`: `p a` for each element until one is `true`; `pure false` at the end.
#[lean_obj::lean_export("List.anyM", erased = [0, 2], red_arg(x1, x3, x4))]
pub fn list_any_m(inst: Monad<Obj>, p: Obj, l: List<Obj>) -> Obj {
    let inst = inst.into_obj();
    let m = Monad::<Obj>::from_obj(inst.clone());
    let Some((head, tail)) = uncons(l) else {
        return monad_pure(&m, Obj::boxed(0));
    };
    let x = Closure::cast_ref(&p).apply1(head);
    let k = Closure::from_fn_with(vec![inst, p, tail.into_obj()], 1, |caps, mut args| {
        let b = args.remove(0);
        if b.unbox() == Some(1) {
            monad_pure(&Monad::from_obj(caps[0].clone()), b)
        } else {
            list_any_m(
                Monad::from_obj(caps[0].take()),
                caps[1].take(),
                List::from_obj(caps[2].take()),
            )
        }
    });
    monad_bind(&m, x, k)
}

/// `List.mapM.loop f l acc`: `f a` for each element, consed onto `acc`; `pure acc.reverse` at
/// the end.
#[lean_obj::lean_export("List.mapM.loop", erased = [0, 2, 3], red_arg(x1, x4, x5, x6))]
pub fn list_map_m_loop(inst: Monad<Obj>, f: Obj, l: List<Obj>, acc: List<Obj>) -> Obj {
    let inst = inst.into_obj();
    let m = Monad::<Obj>::from_obj(inst.clone());
    let Some((head, tail)) = uncons(l) else {
        let rev = List::from_vec(
            acc.iter()
                .cloned()
                .collect::<Vec<_>>()
                .into_iter()
                .rev()
                .collect(),
        );
        drop(acc);
        return monad_pure(&m, rev.into_obj());
    };
    let x = Closure::cast_ref(&f).apply1(head);
    let k = Closure::from_fn_with(
        vec![inst, f, tail.into_obj(), acc.into_obj()],
        1,
        |caps, mut args| {
            let b = args.remove(0);
            let acc = List::cons(b, List::<Obj>::from_obj(caps[3].take()));
            list_map_m_loop(
                Monad::from_obj(caps[0].take()),
                caps[1].take(),
                List::from_obj(caps[2].take()),
                acc,
            )
        },
    );
    monad_bind(&m, x, k)
}

/// Whether a `ForInStep` is `done b` (tag 0; `yield b` is tag 1), and its `b`, the step let go of (a
/// `b` held by nothing else is updated in place by the loop's next step).
pub(crate) fn for_in_step(step: Obj) -> (bool, Obj) {
    let c = step.ctor().expect("ForInStep");
    (c.tag() == 0, c.field(0).clone())
}

/// `List.forIn'.loop as f as' b`: `f a _ b` for each element of `as'` (a suffix of `as`), stopping
/// at `done`.
#[lean_obj::lean_export("List.forIn'.loop", erased = [0, 1, 2, 8], boxed, red_arg(x3, x5, x6 borrowed, x7), red_arg_boxed)]
pub fn list_for_in_prime_loop(
    inst: Monad<Obj>,
    _as: &List<Obj>,
    f: Obj,
    rest: &List<Obj>,
    b: Obj,
) -> Obj {
    for_in_loop(inst, f, rest, b)
}

/// `forIn'.loop` on the rest of the list.
fn for_in_loop(inst: Monad<Obj>, f: Obj, rest: &List<Obj>, b: Obj) -> Obj {
    let inst = inst.into_obj();
    let m = Monad::<Obj>::from_obj(inst.clone());
    let ListView::Cons { head, tail } = rest.view() else {
        return monad_pure(&m, b);
    };
    let x = Closure::cast_ref(&f).apply3(head.clone(), Obj::boxed(0), b);
    let k = Closure::from_fn_with(
        vec![inst, f, tail.clone().into_obj()],
        1,
        |caps, mut args| {
            let step = args.remove(0);
            for_in_step_continue(
                caps[0].take(),
                caps[1].take(),
                List::cast_ref(&caps[2]),
                step,
            )
        },
    );
    monad_bind(&m, x, k)
}

/// What `forIn'.loop` does with a step: `done b` ends with `b`, `yield b` goes on.
fn for_in_step_continue(inst: Obj, f: Obj, rest: &List<Obj>, step: Obj) -> Obj {
    let m = Monad::<Obj>::from_obj(inst.clone());
    match for_in_step(step) {
        (true, b) => monad_pure(&m, b),
        (false, b) => for_in_loop(m, f, rest, b),
    }
}

/// `List.forIn'.loop`'s continuation (`_redArg._lam_0 pure inst f rest step`, untyped): `pure b`
/// on `done b`, the loop on the rest on `yield b`.
#[lean_obj::lean_export("List.forIn'.loop._redArg._lam_0", boxed)]
pub fn list_for_in_prime_loop_lam(pure: Obj, inst: Obj, f: Obj, rest: &Obj, step: Obj) -> Obj {
    match for_in_step(step) {
        (true, b) => Closure::from_obj(pure).into_apply2(Obj::boxed(0), b),
        (false, b) => for_in_loop(Monad::from_obj(inst), f, List::cast_ref(rest), b),
    }
}

/// `List.instFunctor`'s `mapConst a l` (`_lam_0`): `l.map (Function.const _ a)`, `a` once per
/// element.
#[lean_obj::lean_export("List.instFunctor._lam_0", erased = [0, 1])]
pub fn list_inst_functor_map_const_lam(a: Obj, l: Obj) -> Obj {
    let n = List::<Obj>::cast_ref(&l).len();
    List::from_vec(vec![a; n]).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_list_instfunctor_lam_0_0() -> lean_obj::closure::Closure = "l_List_instFunctor___lam__0" / 4;
        pap fn p_l_list_maptr_0() -> lean_obj::closure::Closure = "l_List_mapTR" / 4;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("List.instFunctor", module = "Init.Data.List.Control")] pub c_l_list_instfunctor "List.instFunctor" = {
        let v5289_x_1 = obj(p_l_list_instfunctor_lam_0_0());
        let v5289_x_2 = obj(p_l_list_maptr_0());
        ctor(0, [v5289_x_2.clone(), v5289_x_1.clone()], 0).finish()
    } }
}
