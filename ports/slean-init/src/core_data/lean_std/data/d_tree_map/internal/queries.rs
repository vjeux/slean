//! Std/Data/DTreeMap/Internal/Queries.lean (Lean 4, Apache 2.0): `Impl`'s generic `contains`,
//! `get?`, `Const.get?` and `forInStep` (spec 002 FR29), over lean-containers' weight-balanced
//! trees, ordered by the `Ord` instance they receive (the `compare` closure itself).

use crate::core_data::init::prelude::{monad_bind, monad_pure};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::data::ord::basic::Ord;
use lean_types::init::prelude::Monad;
use lean_types::lean_std::data::d_tree_map::internal::def::Impl;
use lean_types::prelude::*;
use slean_rt::containers::tree_map::raw;
use std::cmp::Ordering;

/// `compare a b` through an `Ord` instance: `Ordering.lt`, `eq` and `gt` are the scalars 0, 1
/// and 2.
pub(super) fn compare(ord: &Obj) -> impl Fn(&Obj, &Obj) -> Ordering + '_ {
    move |a, b| match Closure::cast_ref(ord).apply2(a.clone(), b.clone()).unbox() {
        Some(0) => Ordering::Less,
        Some(1) => Ordering::Equal,
        Some(2) => Ordering::Greater,
        r => panic!("Ordering: not a constructor: {r:?}"),
    }
}

/// `Impl.contains k t`.
#[lean_obj::lean_export("Std.DTreeMap.Internal.Impl.contains", erased = [0, 1], boxed, red_arg(x2, x3, x4), red_arg_boxed)]
pub fn impl_contains(ord: Ord<Obj>, k: Obj, t: Impl<Obj, Obj>) -> bool {
    raw::get_entry(&compare(ord.obj()), t.obj(), &k).is_some()
}

/// `Impl.get? t k` (`LawfulEqOrd`'s cast is the identity).
#[lean_obj::lean_export("Std.DTreeMap.Internal.Impl.get?", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn impl_get_q(ord: Ord<Obj>, t: Impl<Obj, Obj>, k: Obj) -> lean_types::Option<Obj> {
    match raw::get_entry(&compare(ord.obj()), t.obj(), &k) {
        Some((_, v)) => lean_types::Option::some(v.clone()),
        None => lean_types::Option::none(),
    }
}

/// `Impl.Const.get? t k`.
#[lean_obj::lean_export("Std.DTreeMap.Internal.Impl.Const.get?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn impl_const_get_q(ord: Ord<Obj>, t: Impl<Obj, Obj>, k: Obj) -> lean_types::Option<Obj> {
    impl_get_q(ord, t, k)
}

/// `ForInStep.done d` and `ForInStep.yield d`: constructors 0 and 1, one object field.
fn step(tag: u8, d: Obj) -> Obj {
    Obj::new_ctor(tag, [d], 0).finish()
}

/// A `ForInStep`'s constructor index and its value.
fn step_parts(s: Obj) -> (u8, Obj) {
    let c = s.ctor().expect("a ForInStep");
    (c.tag(), c.field(0).clone())
}

/// `forInStep f init t`: the bindings of `t` in key order, `f k v d` on each until one is
/// `done`, through the monad.
fn for_in_step(inst: Obj, f: Obj, init: Obj, t: Obj) -> Obj {
    slean_rt::containers::walked::looked_into(&t);
    let m = Monad::<Obj>::from_obj(inst.clone());
    let Some(c) = t.ctor() else {
        // `leaf`: `pure (.yield init)`.
        return monad_pure(&m, step(1, init));
    };
    let (k, v, l, r) = (
        c.field(1).clone(),
        c.field(2).clone(),
        c.field(3).clone(),
        c.field(4).clone(),
    );
    // The node is let go of before `f` runs, as in compiled code: `f` holds the entry alone when
    // nothing else holds the map.
    drop(t);
    let left = for_in_step(inst.clone(), f.clone(), init, l);
    let after_left = Closure::from_fn_with(vec![inst, f, k, v, r], 1, |caps, mut args| {
        let s = args.remove(0);
        let m = Monad::<Obj>::from_obj(caps[0].clone());
        let (tag, d) = step_parts(s);
        if tag == 0 {
            return monad_pure(&m, step(0, d));
        }
        let (k, v) = (caps[2].take(), caps[3].take());
        let x = Closure::cast_ref(&caps[1]).apply3(k, v, d);
        let after_node = Closure::from_fn_with(
            vec![caps[0].take(), caps[1].take(), caps[4].take()],
            1,
            |caps, mut args| {
                let s = args.remove(0);
                let (tag, d) = step_parts(s);
                if tag == 0 {
                    let m = Monad::<Obj>::from_obj(caps[0].clone());
                    return monad_pure(&m, step(0, d));
                }
                for_in_step(caps[0].take(), caps[1].take(), d, caps[2].take())
            },
        );
        monad_bind(&m, x, after_node)
    });
    monad_bind(&m, left, after_left)
}

/// `Impl.forInStep f init t`.
#[lean_obj::lean_export("Std.DTreeMap.Internal.Impl.forInStep", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn impl_for_in_step(inst: Monad<Obj>, f: Obj, init: Obj, t: Impl<Obj, Obj>) -> Obj {
    for_in_step(inst.into_obj(), f, init, t.into_obj())
}
