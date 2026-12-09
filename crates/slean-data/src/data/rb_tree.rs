//! Lean/Data/RBTree.lean: an `RBTree α cmp` is an `RBMap α Unit cmp`.

use super::rb_map::{
    all_obj, any_obj, depth_obj, erase_obj, find_obj, in_order, insert_obj, pairs, truthy,
};
use crate::monad::Dict;
use lean_containers::rbmap::raw;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj};
use lean_types::List;
use lean_types::init::prelude::Monad;
use lean_types::prelude::*;
use std::rc::Rc;

type LOption<T> = lean_types::Option<T>;

fn unit() -> Obj {
    Obj::boxed(0)
}

fn keys(t: &Obj) -> Vec<Obj> {
    pairs(t).into_iter().map(|(k, _)| k).collect()
}

/// `mkRBTree α cmp`.
pub fn mk_rb_tree(_cmp: &Closure) -> Obj {
    raw::leaf()
}
/// `RBTree.empty`.
pub fn empty(_cmp: &Closure) -> Obj {
    raw::leaf()
}
/// `RBTree.depth f t`.
pub fn depth(_cmp: &Closure, f: Closure, t: &Obj) -> Nat {
    depth_obj(&f, t)
}
/// `RBTree.fold f init t`.
pub fn fold(_cmp: &Closure, f: Closure, init: Obj, t: Obj) -> Obj {
    keys(&t).into_iter().fold(init, |acc, a| f.apply2(acc, a))
}
/// `RBTree.revFold f init t`.
pub fn rev_fold(_cmp: &Closure, f: Closure, init: Obj, t: Obj) -> Obj {
    keys(&t)
        .into_iter()
        .rev()
        .fold(init, |acc, a| f.apply2(acc, a))
}
/// `RBTree.foldM f init t`.
pub fn fold_m(_cmp: &Closure, inst: Monad<Obj>, f: Closure, init: Obj, t: Obj) -> Obj {
    let step: Rc<dyn Fn(&Rc<Dict>, Obj, &Obj) -> Obj> =
        Rc::new(move |_, acc, a| f.apply2(acc, a.clone()));
    Rc::new(Dict::new(&inst)).fold(Rc::new(keys(&t)), 0, init, step)
}
/// `RBTree.forM f t`.
pub fn for_m(_cmp: &Closure, inst: Monad<Obj>, f: Closure, t: Obj) -> Obj {
    let step: Rc<dyn Fn(&Rc<Dict>, Obj, &Obj) -> Obj> = Rc::new(move |_, _, a| f.apply1(a.clone()));
    Rc::new(Dict::new(&inst)).fold(Rc::new(keys(&t)), 0, unit(), step)
}
/// `RBTree.isEmpty t`.
pub fn is_empty(_cmp: &Closure, t: &Obj) -> bool {
    raw::is_leaf(t)
}
/// `RBTree.toList t`: in order.
pub fn to_list(_cmp: &Closure, t: Obj) -> List<Obj> {
    List::from_vec(keys(&t))
}
/// `RBTree.toArray t`.
pub fn to_array(_cmp: &Closure, t: Obj) -> LArray<Obj> {
    LArray::from_vec(keys(&t))
}
/// `RBTree.min t`.
pub fn min(_cmp: &Closure, t: &Obj) -> LOption<Obj> {
    let mut k = None;
    in_order(t, &mut |a, _| {
        if k.is_none() {
            k = Some(a.clone())
        }
    });
    LOption::from_option(k)
}
/// `RBTree.max t`.
pub fn max(_cmp: &Closure, t: &Obj) -> LOption<Obj> {
    let mut k = None;
    in_order(t, &mut |a, _| k = Some(a.clone()));
    LOption::from_option(k)
}
/// `RBTree.insert t a`.
pub fn insert(cmp: Closure, t: Obj, a: Obj) -> Obj {
    insert_obj(&cmp, t, a, unit())
}
/// `RBTree.erase t a`.
pub fn erase(cmp: Closure, t: Obj, a: Obj) -> Obj {
    erase_obj(&cmp, &a, t)
}
/// `RBTree.ofList l`: the last element inserted first.
pub fn of_list(cmp: Closure, l: List<Obj>) -> Obj {
    let items: Vec<&Obj> = l.iter().collect();
    items
        .into_iter()
        .rev()
        .fold(raw::leaf(), |t, a| insert_obj(&cmp, t, a.clone(), unit()))
}
/// `RBTree.find? t a`: the stored element equal to `a`.
pub fn find_q(cmp: Closure, t: Obj, a: Obj) -> LOption<Obj> {
    LOption::from_option(find_obj(&cmp, &t, &a).map(|(k, _)| k.clone()))
}
/// `RBTree.contains t a`.
pub fn contains(cmp: Closure, t: Obj, a: Obj) -> bool {
    find_obj(&cmp, &t, &a).is_some()
}
/// `RBTree.fromList l cmp`.
pub fn from_list(l: List<Obj>, cmp: Closure) -> Obj {
    l.iter()
        .fold(raw::leaf(), |t, a| insert_obj(&cmp, t, a.clone(), unit()))
}
/// `RBTree.fromArray l cmp`.
pub fn from_array(l: &LArray<Obj>, cmp: Closure) -> Obj {
    l.iter()
        .fold(raw::leaf(), |t, a| insert_obj(&cmp, t, a.clone(), unit()))
}
/// `rbtreeOf l cmp`.
pub fn rbtree_of(l: List<Obj>, cmp: Closure) -> Obj {
    from_list(l, cmp)
}
/// `RBTree.all t p`.
pub fn all(_cmp: &Closure, t: Obj, p: Closure) -> bool {
    let q = Closure::from_fn(2, move |mut args| {
        args.pop();
        p.apply1(args.pop().unwrap())
    });
    all_obj(&q, &t)
}
/// `RBTree.any t p`.
pub fn any(_cmp: &Closure, t: Obj, p: Closure) -> bool {
    let q = Closure::from_fn(2, move |mut args| {
        args.pop();
        p.apply1(args.pop().unwrap())
    });
    any_obj(&q, &t)
}
fn subset_obj(cmp: &Closure, t1: &Obj, t2: &Obj) -> bool {
    // `t₁.all`: the node, then the left, then the right subtree.
    fn go(cmp: &Closure, t: &Obj, t2: &Obj) -> bool {
        if raw::is_leaf(t) {
            return true;
        }
        let (_, l, k, _, r) = raw::node_ref(t);
        find_obj(cmp, t2, k).is_some() && go(cmp, l, t2) && go(cmp, r, t2)
    }
    go(cmp, t1, t2)
}
/// `RBTree.subset t₁ t₂`.
pub fn subset(cmp: Closure, t1: Obj, t2: Obj) -> bool {
    subset_obj(&cmp, &t1, &t2)
}
/// `RBTree.seteq t₁ t₂`.
pub fn seteq(cmp: Closure, t1: Obj, t2: Obj) -> bool {
    subset_obj(&cmp, &t1, &t2) && subset_obj(&cmp, &t2, &t1)
}
/// `RBTree.union t₁ t₂`.
pub fn union(cmp: Closure, t1: Obj, t2: Obj) -> Obj {
    if raw::is_leaf(&t1) {
        return t2;
    }
    keys(&t2)
        .into_iter()
        .fold(t1, |t, a| insert_obj(&cmp, t, a, unit()))
}
/// `RBTree.diff t₁ t₂`.
pub fn diff(cmp: Closure, t1: Obj, t2: Obj) -> Obj {
    keys(&t2)
        .into_iter()
        .fold(t1, |t, a| erase_obj(&cmp, &a, t))
}
/// `RBTree.filter f m`.
pub fn filter(cmp: Closure, f: Closure, m: Obj) -> Obj {
    keys(&m).into_iter().fold(raw::leaf(), |r, a| {
        if truthy(f.apply1(a.clone())) {
            insert_obj(&cmp, r, a, unit())
        } else {
            r
        }
    })
}
