//! `Std.DTreeMap.Internal.Impl`'s generic operations and `Std.DHashMap.Internal.AssocList.getD`
//! (slean-init's core_data lane): run on trees and buckets built through them, with the order
//! and equality closures compiled generic code passes.

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value as _};
use lean_types::init::data::ord::basic::Ord;
use lean_types::init::prelude::{
    Applicative, ApplicativeApi as _, BEq, Bind, BindApi as _, Functor, FunctorApi as _, Monad,
    MonadApi as _, Pure, PureApi as _, Seq, SeqApi as _, SeqLeft, SeqLeftApi as _, SeqRight,
    SeqRightApi as _,
};
use lean_types::lean_std::data::d_hash_map::internal::assoc_list::basic::{
    AssocList, AssocListApi as _,
};
use lean_types::lean_std::data::d_tree_map::internal::def::Impl;
use lean_types::lean_std::data::d_tree_map::internal::operations::RawViewApi as _;
use lean_types::prelude::*;
use slean_init::core_data::lean_std::data::d_hash_map::internal::assoc_list::basic::assoc_list_get_d;
use slean_init::core_data::lean_std::data::d_tree_map::internal::{operations, queries};

fn nat(n: u64) -> Obj {
    Nat::from_u64(n).into_obj()
}

fn as_u64(o: &Obj) -> u64 {
    Nat::cast_ref(o).to_u64().expect("a small Nat")
}

/// `instOrdNat`: `compare` on `Nat`s (`Ordering.lt`, `eq`, `gt` are 0, 1, 2), a one-field class,
/// so the closure itself.
fn ord_nat() -> Ord<Obj> {
    Ord::from_obj(
        Closure::from_fn(2, |a| {
            Obj::boxed(match as_u64(&a[0]).cmp(&as_u64(&a[1])) {
                std::cmp::Ordering::Less => 0,
                std::cmp::Ordering::Equal => 1,
                std::cmp::Ordering::Greater => 2,
            })
        })
        .into_obj(),
    )
}

/// `keys` inserted in order, each with ten times itself.
fn tree(keys: &[u64]) -> Impl<Obj, Obj> {
    let mut t = Impl::from_obj(Obj::boxed(1));
    for &k in keys {
        t = Impl::from_obj(operations::impl_insert(ord_nat(), nat(k), nat(10 * k), t).into_obj());
    }
    t
}

fn get(t: &Impl<Obj, Obj>, k: u64) -> Option<u64> {
    let o = queries::impl_get_q(ord_nat(), t.clone(), nat(k));
    o.get().map(as_u64)
}

/// The keys of `t` in order (an in-order walk of `inner size k v l r`).
fn keys(t: &Obj, out: &mut Vec<u64>) {
    if let Some(c) = t.ctor() {
        keys(c.field(3), out);
        out.push(as_u64(c.field(1)));
        keys(c.field(4), out);
    }
}

/// spec 002 FR29: `Impl.insert` keeps the keys ordered by the `Ord` closure it receives and gives
/// an equal key its new value; `get?`, `Const.get?` and `contains` find what was inserted and
/// nothing else.
#[test]
fn queries_follow_the_ord_closure() {
    let t = tree(&[5, 3, 8, 1, 4, 9, 2]);
    let mut ks = Vec::new();
    keys(t.obj(), &mut ks);
    assert_eq!(ks, [1, 2, 3, 4, 5, 8, 9]);
    assert_eq!(get(&t, 4), Some(40));
    assert_eq!(get(&t, 7), None);
    let c = queries::impl_const_get_q(ord_nat(), t.clone(), nat(9));
    assert_eq!(c.get().map(as_u64), Some(90));
    assert!(queries::impl_contains(ord_nat(), nat(2), t.clone()));
    assert!(!queries::impl_contains(ord_nat(), nat(6), t.clone()));
    let t2 = Impl::from_obj(operations::impl_insert(ord_nat(), nat(3), nat(33), t).into_obj());
    assert_eq!(get(&t2, 3), Some(33));
}

/// spec 002 FR29: `minView!` and `maxView!` of a tree's root take out its smallest and largest
/// bindings and leave the others, in order.
#[test]
fn min_and_max_views_take_out_the_extremes() {
    let t = tree(&[5, 3, 8, 1, 4, 9, 2]);
    let c = t.obj().ctor().expect("an inner node");
    let (k, v, l, r) = (
        c.field(1).clone(),
        c.field(2).clone(),
        Impl::from_obj(c.field(3).clone()),
        Impl::from_obj(c.field(4).clone()),
    );
    let min = operations::impl_min_view_bang(k.clone(), v.clone(), l.clone(), r.clone());
    assert_eq!((as_u64(min.k()), as_u64(min.v())), (1, 10));
    let mut ks = Vec::new();
    keys(min.tree().obj(), &mut ks);
    assert_eq!(ks, [2, 3, 4, 5, 8, 9]);
    let max = operations::impl_max_view_bang(k, v, l, r);
    assert_eq!((as_u64(max.k()), as_u64(max.v())), (9, 90));
    let mut ks = Vec::new();
    keys(max.tree().obj(), &mut ks);
    assert_eq!(ks, [1, 2, 3, 4, 5, 8]);
}

/// The identity monad's dictionary: `pure x := x`, `bind x f := f x` (its other methods are not
/// called here).
fn id_monad() -> Monad<Obj> {
    let m = |arity: usize, f: fn(&[Obj]) -> Obj| {
        Closure::from_fn_with(vec![], arity, move |_, a| f(&a)).into_obj()
    };
    let map = m(4, |a| Closure::cast_ref(&a[2]).apply1(a[3].clone()));
    let pure = m(2, |a| a[1].clone());
    let bind = m(4, |a| Closure::cast_ref(&a[3]).apply1(a[2].clone()));
    let unused = m(4, |_| unreachable!("not used by these tests"));
    Monad::mk(
        Applicative::mk(
            Functor::mk(map, unused.clone()),
            Pure::mk(pure),
            Seq::mk(unused.clone()),
            SeqLeft::mk(unused.clone()),
            SeqRight::mk(unused),
        ),
        Bind::mk(bind),
    )
}

/// spec 002 FR29: `Impl.forInStep` visits the bindings in key order through the monad and stops
/// at the first `done`: summing values until key 4 gives `done (10 + 20 + 30 + 40)`; never
/// stopping gives `yield` of the whole sum.
#[test]
fn for_in_step_visits_in_order_until_done() {
    let t = tree(&[5, 3, 8, 1, 4, 9, 2]);
    let f = |stop: u64| {
        Closure::from_fn_with(vec![nat(stop)], 3, |c, a| {
            let d = as_u64(&a[2]) + as_u64(&a[1]);
            let tag = if as_u64(&a[0]) == as_u64(&c[0]) { 0 } else { 1 };
            Obj::new_ctor(tag, [nat(d)], 0).finish()
        })
        .into_obj()
    };
    let r = queries::impl_for_in_step(id_monad(), f(4), nat(0), t.clone());
    let c = r.ctor().expect("a ForInStep");
    assert_eq!((c.tag(), as_u64(c.field(0))), (0, 100));
    let r = queries::impl_for_in_step(id_monad(), f(100), nat(0), t);
    let c = r.ctor().expect("a ForInStep");
    assert_eq!((c.tag(), as_u64(c.field(0))), (1, 320));
}

/// spec 002 FR29: `AssocList.getD a fallback l` is the value of the first entry whose key equals
/// `a` by the `BEq` closure, else the fallback.
#[test]
fn assoc_list_get_d_falls_back() {
    let beq = BEq::from_obj(
        Closure::from_fn(2, |a| Obj::boxed((as_u64(&a[0]) == as_u64(&a[1])) as usize)).into_obj(),
    );
    let l = AssocList::cons(
        nat(1),
        nat(10),
        AssocList::cons(
            nat(2),
            nat(20),
            AssocList::cons(nat(1), nat(99), AssocList::nil()),
        ),
    );
    let fallback = nat(7);
    assert_eq!(
        as_u64(&assoc_list_get_d(beq.clone(), nat(1), &fallback, l.clone())),
        10
    );
    assert_eq!(
        as_u64(&assoc_list_get_d(beq.clone(), nat(2), &fallback, l.clone())),
        20
    );
    assert_eq!(as_u64(&assoc_list_get_d(beq, nat(3), &fallback, l)), 7);
}
