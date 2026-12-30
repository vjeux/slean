//! Lean/Data/RBMap.lean: Okasaki red-black trees (lean-containers' `rbmap::raw`), ordered by the
//! comparison closure each generic declaration receives. An `RBMap` is its `RBNode` (the
//! well-formedness proof is erased).

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Inhabited, Monad};
use lean_types::lean::data::rb_map::RBNode;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_rt::containers::rbmap::raw;
use std::cmp::Ordering;

type LOption<T> = lean_types::Option<T>;
type Node = RBNode<Obj, Obj>;
type Sigma = lean_types::init::core::Sigma<Obj, Obj>;

/// `cmp a b` as an `Ordering` (`lt`, `eq`, `gt` are 0, 1, 2).
pub(crate) fn ordering(cmp: &Closure) -> impl Fn(&Obj, &Obj) -> Ordering + '_ {
    move |a, b| match (cmp.for_a_lookup().apply2(a.clone(), b.clone())).unbox() {
        Some(0) => Ordering::Less,
        Some(1) => Ordering::Equal,
        _ => Ordering::Greater,
    }
}

pub(crate) fn truthy(o: Obj) -> bool {
    o.unbox() == Some(1)
}

fn sigma(k: &Obj, v: &Obj) -> Sigma {
    Sigma::from_obj(Obj::new_ctor(0, [k.clone(), v.clone()], 0).finish())
}

fn pair(k: &Obj, v: &Obj) -> Prod<Obj, Obj> {
    Prod::new(k.clone(), v.clone())
}

fn some<T: Value>(v: T) -> LOption<T> {
    LOption::from_option(Some(v))
}

fn none<T: Value>() -> LOption<T> {
    LOption::from_option(None)
}

/// The pairs in key order.
pub(crate) fn in_order(t: &Obj, f: &mut impl FnMut(&Obj, &Obj)) {
    if raw::is_leaf(t) {
        return;
    }
    let (_, l, k, v, r) = raw::node_ref(t);
    in_order(l, f);
    f(k, v);
    in_order(r, f);
}

pub(crate) fn pairs(t: &Obj) -> Vec<(Obj, Obj)> {
    let mut v = Vec::new();
    in_order(t, &mut |k, x| v.push((k.clone(), x.clone())));
    v
}

// ----- RBNode -----

pub(crate) fn depth_obj(f: &Closure, t: &Obj) -> Nat {
    if raw::is_leaf(t) {
        return Nat::from_u64(0);
    }
    let (_, l, _, _, r) = raw::node_ref(t);
    let d = Nat::from_obj(f.apply2(depth_obj(f, l).into_obj(), depth_obj(f, r).into_obj()));
    d.add(&Nat::from_u64(1))
}
/// `RBNode.depth f t`.
#[lean_obj::lean_export("Lean.RBNode.depth", erased = [0, 1], boxed, red_arg(x2, x3 borrowed), red_arg_boxed)]
pub fn depth(f: Obj, t: &Node) -> Nat {
    let f = Closure::from_obj(f);
    depth_obj(&f, t.as_obj())
}
/// `RBNode.min t`.
#[lean_obj::lean_export("Lean.RBNode.min", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn min(t: &Node) -> LOption<Sigma> {
    let mut t = t.as_obj();
    if raw::is_leaf(t) {
        return none();
    }
    loop {
        let (_, l, k, v, _) = raw::node_ref(t);
        if raw::is_leaf(l) {
            return some(sigma(k, v));
        }
        t = l;
    }
}
/// `RBNode.max t`.
#[lean_obj::lean_export("Lean.RBNode.max", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn max(t: &Node) -> LOption<Sigma> {
    let mut t = t.as_obj();
    if raw::is_leaf(t) {
        return none();
    }
    loop {
        let (_, _, k, v, r) = raw::node_ref(t);
        if raw::is_leaf(r) {
            return some(sigma(k, v));
        }
        t = r;
    }
}
/// `RBNode.fold f init t`.
#[lean_obj::lean_export("Lean.RBNode.fold", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn fold(f: Obj, init: Obj, t: Node) -> Obj {
    let f = Closure::from_obj(f);
    let mut acc = Some(init);
    in_order(t.as_obj(), &mut |k, v| {
        acc = Some(
            f.clone()
                .into_apply3(acc.take().unwrap(), k.clone(), v.clone()),
        )
    });
    acc.unwrap()
}
/// `RBNode.revFold f init t`.
#[lean_obj::lean_export("Lean.RBNode.revFold", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn rev_fold(f: Obj, init: Obj, t: Node) -> Obj {
    let f = Closure::from_obj(f);
    pairs(t.as_obj())
        .into_iter()
        .rev()
        .fold(init, |acc, (k, v)| f.apply3(acc, k, v))
}
pub(crate) fn all_obj(p: &Closure, t: &Obj) -> bool {
    if raw::is_leaf(t) {
        return true;
    }
    let (_, l, k, v, r) = raw::node_ref(t);
    truthy(p.apply2(k.clone(), v.clone())) && all_obj(p, l) && all_obj(p, r)
}
/// `RBNode.all p t`: the node, then the left, then the right subtree.
#[lean_obj::lean_export("Lean.RBNode.all", erased = [0, 1], boxed, red_arg(x2, x3), red_arg_boxed)]
pub fn all(p: Obj, t: Node) -> bool {
    let p = Closure::from_obj(p);
    all_obj(&p, t.as_obj())
}
pub(crate) fn any_obj(p: &Closure, t: &Obj) -> bool {
    if raw::is_leaf(t) {
        return false;
    }
    let (_, l, k, v, r) = raw::node_ref(t);
    truthy(p.apply2(k.clone(), v.clone())) || any_obj(p, l) || any_obj(p, r)
}
/// `RBNode.any p t`.
#[lean_obj::lean_export("Lean.RBNode.any", erased = [0, 1], boxed, red_arg(x2, x3), red_arg_boxed)]
pub fn any(p: Obj, t: Node) -> bool {
    let p = Closure::from_obj(p);
    any_obj(&p, t.as_obj())
}
/// `RBNode.singleton k v`.
#[lean_obj::lean_export("Lean.RBNode.singleton", erased = [0, 1], red_arg(x2, x3))]
pub fn singleton(k: Obj, v: Obj) -> Node {
    Node::from_obj(raw::node(raw::RED, raw::leaf(), k, v, raw::leaf()))
}
/// `RBNode.isSingleton t`.
#[lean_obj::lean_export("Lean.RBNode.isSingleton", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn is_singleton(t: &Node) -> bool {
    let t = t.as_obj();
    !raw::is_leaf(t) && {
        let (_, l, _, _, r) = raw::node_ref(t);
        raw::is_leaf(l) && raw::is_leaf(r)
    }
}
/// `RBNode.size t`.
#[lean_obj::lean_export("Lean.RBNode.size", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn size(t: &Node) -> Nat {
    let mut n = 0u64;
    in_order(t.as_obj(), &mut |_, _| n += 1);
    Nat::from_u64(n)
}
/// `RBNode.balance1 l k v r`.
#[lean_obj::lean_export("Lean.RBNode.balance1", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn balance1(l: Node, k: Obj, v: Obj, r: Node) -> Node {
    Node::from_obj(raw::balance1(l.into_obj(), k, v, r.into_obj()))
}
/// `RBNode.balance2 l k v r`.
#[lean_obj::lean_export("Lean.RBNode.balance2", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn balance2(l: Node, k: Obj, v: Obj, r: Node) -> Node {
    Node::from_obj(raw::balance2(l.into_obj(), k, v, r.into_obj()))
}
/// `RBNode.isRed t`.
#[lean_obj::lean_export("Lean.RBNode.isRed", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn is_red(t: &Node) -> bool {
    raw::is_red(t.as_obj())
}
/// `RBNode.isBlack t`.
#[lean_obj::lean_export("Lean.RBNode.isBlack", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn is_black(t: &Node) -> bool {
    raw::is_black(t.as_obj())
}
/// `RBNode.ins t k v`.
#[lean_obj::lean_export("Lean.RBNode.ins", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn ins(cmp: Obj, t: Node, k: Obj, v: Obj) -> Node {
    let cmp = Closure::from_obj(cmp);
    Node::from_obj(raw::ins(&ordering(&cmp), t.into_obj(), k, v))
}
/// `RBNode.setBlack t`.
#[lean_obj::lean_export("Lean.RBNode.setBlack", erased = [0, 1], red_arg(x2))]
pub fn set_black(t: Node) -> Node {
    Node::from_obj(raw::set_black(t.into_obj()))
}
/// `RBNode.setRed t`.
#[lean_obj::lean_export("Lean.RBNode.setRed", erased = [0, 1], red_arg(x2))]
pub fn set_red(t: Node) -> Node {
    Node::from_obj(raw::set_red(t.into_obj()))
}
pub(crate) fn insert_obj(cmp: &Closure, t: Obj, k: Obj, v: Obj) -> Obj {
    let red = raw::is_red(&t);
    let t = raw::ins(&ordering(cmp), t, k, v);
    if red { raw::set_black(t) } else { t }
}
/// `RBNode.insert t k v`.
#[lean_obj::lean_export("Lean.RBNode.insert", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn insert_node(cmp: Obj, t: Node, k: Obj, v: Obj) -> Node {
    let cmp = Closure::from_obj(cmp);
    Node::from_obj(insert_obj(&cmp, t.into_obj(), k, v))
}
/// `RBNode.balLeft l k v r`.
#[lean_obj::lean_export("Lean.RBNode.balLeft", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn bal_left(l: Node, k: Obj, v: Obj, r: Node) -> Node {
    Node::from_obj(raw::bal_left(l.into_obj(), k, v, r.into_obj()))
}
/// `RBNode.balRight l k v r`.
#[lean_obj::lean_export("Lean.RBNode.balRight", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn bal_right(l: Node, k: Obj, v: Obj, r: Node) -> Node {
    Node::from_obj(raw::bal_right(l.into_obj(), k, v, r.into_obj()))
}
/// `RBNode.appendTrees l r`.
#[lean_obj::lean_export("Lean.RBNode.appendTrees", erased = [0, 1], red_arg(x2, x3))]
pub fn append_trees(l: Node, r: Node) -> Node {
    Node::from_obj(raw::append_trees(l.into_obj(), r.into_obj()))
}
/// `RBNode.del x t`.
#[lean_obj::lean_export("Lean.RBNode.del", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn del(cmp: Obj, x: Obj, t: Node) -> Node {
    let cmp = Closure::from_obj(cmp);
    Node::from_obj(raw::del(&ordering(&cmp), &x, t.into_obj()))
}
pub(crate) fn erase_obj(cmp: &Closure, x: &Obj, t: Obj) -> Obj {
    raw::set_black(raw::del(&ordering(cmp), x, t))
}
/// `RBNode.erase x t`.
#[lean_obj::lean_export("Lean.RBNode.erase", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn erase_node(cmp: Obj, x: Obj, t: Node) -> Node {
    let cmp = Closure::from_obj(cmp);
    Node::from_obj(erase_obj(&cmp, &x, t.into_obj()))
}
/// The node of `x`, by `cmp`.
pub(crate) fn find_obj<'a>(cmp: &Closure, mut t: &'a Obj, x: &Obj) -> Option<(&'a Obj, &'a Obj)> {
    let ord = ordering(cmp);
    while !raw::is_leaf(t) {
        let (_, l, k, v, r) = raw::node_ref(t);
        t = match ord(x, k) {
            Ordering::Less => l,
            Ordering::Greater => r,
            Ordering::Equal => return Some((k, v)),
        };
    }
    None
}
/// `RBNode.findCore t k`.
#[lean_obj::lean_export("Lean.RBNode.findCore", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn find_core(cmp: Obj, t: Node, k: Obj) -> LOption<Sigma> {
    let cmp = Closure::from_obj(cmp);
    match find_obj(&cmp, t.as_obj(), &k) {
        Some((k, v)) => some(sigma(k, v)),
        None => none(),
    }
}
/// `RBNode.find t x`.
#[lean_obj::lean_export("Lean.RBNode.find", erased = [0, 2], red_arg(x1, x3, x4))]
pub fn find(cmp: Obj, t: Node, x: Obj) -> LOption<Obj> {
    let cmp = Closure::from_obj(cmp);
    match find_obj(&cmp, t.as_obj(), &x) {
        Some((_, v)) => some(v.clone()),
        None => none(),
    }
}
fn lower_bound_obj(cmp: &Closure, mut t: &Obj, x: &Obj, mut lb: LOption<Sigma>) -> LOption<Sigma> {
    let ord = ordering(cmp);
    while !raw::is_leaf(t) {
        let (_, l, k, v, r) = raw::node_ref(t);
        match ord(x, k) {
            Ordering::Less => t = l,
            Ordering::Greater => {
                lb = some(sigma(k, v));
                t = r;
            }
            Ordering::Equal => return some(sigma(k, v)),
        }
    }
    lb
}
/// `RBNode.lowerBound t x lb`.
#[lean_obj::lean_export("Lean.RBNode.lowerBound", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn lower_bound(cmp: Obj, t: Node, x: Obj, lb: LOption<Sigma>) -> LOption<Sigma> {
    let cmp = Closure::from_obj(cmp);
    lower_bound_obj(&cmp, t.as_obj(), &x, lb)
}
fn map_obj(f: &Closure, t: &Obj) -> Obj {
    if raw::is_leaf(t) {
        return raw::leaf();
    }
    let (c, l, k, v, r) = raw::node_ref(t);
    let l = map_obj(f, l);
    let v = f.apply2(k.clone(), v.clone());
    let r = map_obj(f, r);
    raw::node(c, l, k.clone(), v, r)
}
/// `RBNode.map f t`.
#[lean_obj::lean_export("Lean.RBNode.map", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn map(f: Obj, t: Node) -> Node {
    let f = Closure::from_obj(f);
    Node::from_obj(map_obj(&f, t.as_obj()))
}
/// `RBNode.toArray n`.
#[lean_obj::lean_export("Lean.RBNode.toArray", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn node_to_array(n: &Node) -> LArray<Sigma> {
    let mut a = LArray::new();
    in_order(n.as_obj(), &mut |k, v| {
        a = std::mem::take(&mut a).push(sigma(k, v))
    });
    a
}
/// `RBNode.foldM f b t`: the left subtree, the node's own pair, the right subtree.
fn fold_entries(d: &Dict, f: &Obj, b: Obj, t: &Obj) -> Obj {
    if raw::is_leaf(t) {
        return d.pure(b);
    }
    let (_, l, k, v, r) = raw::node_ref(t);
    let caps = vec![d.inst(), f.clone(), k.clone(), v.clone(), r.clone()];
    d.bind_with(fold_entries(d, f, b, l), caps, |c, b| {
        let (k, v) = (c[2].take(), c[3].take());
        let x = Closure::cast_ref(&c[1]).apply3(b, k, v);
        let caps = vec![c[0].clone(), c[1].clone(), c[4].take()];
        Dict::of(&c[0]).bind_with(x, caps, |c, b| {
            fold_entries(&Dict::of(&c[0]), &c[1], b, &c[2])
        })
    })
}
/// `RBNode.foldM f init t`.
#[lean_obj::lean_export("Lean.RBNode.foldM", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn fold_m(inst: Monad<Obj>, f: Obj, init: Obj, t: Node) -> Obj {
    fold_entries(&Dict::new(&inst), &f, init, t.as_obj())
}
/// `RBNode.forM f t`: `foldM`'s walk over nothing.
#[lean_obj::lean_export("Lean.RBNode.forM", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn for_m(inst: Monad<Obj>, f: Obj, t: Node) -> Obj {
    let f = Closure::from_fn_with([f], 3, |c, mut a| {
        Closure::from_obj(c[0].take()).into_apply2(a[1].take(), a[2].take())
    });
    fold_m(inst, f.into_obj(), Obj::boxed(0), t)
}

/// `ForInStep.yield b`.
fn yield_step(b: Obj) -> Obj {
    Obj::new_ctor(1, [b], 0).finish()
}

/// The value of a `ForInStep.yield` (`None` for `done`).
fn yield_value(step: &Obj) -> Option<Obj> {
    let c = step.ctor().expect("a ForInStep");
    (c.tag() == 1).then(|| c.field(0).clone())
}

/// `RBNode.forIn.visit f t b` (`let rec visit`): `f k v b` over the pairs in key order until a step
/// is `done`.
#[lean_obj::lean_export("_private.Lean.Data.RBMap.0.Lean.RBNode.forIn.visit", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn visit(inst: Monad<Obj>, f: Obj, t: Node, b: Obj) -> Obj {
    visit_in(&Dict::new(&inst), f, t.as_obj(), b)
}

fn visit_in(d: &Dict, f: Obj, t: &Obj, b: Obj) -> Obj {
    if raw::is_leaf(t) {
        return d.pure(yield_step(b));
    }
    let (_, l, k, v, r) = raw::node_ref(t);
    let left = visit_in(d, f.clone(), l, b);
    d.bind_with(
        left,
        vec![d.inst(), f, k.clone(), v.clone(), r.clone()],
        |c, step| {
            let (k, v) = (c[2].take(), c[3].take());
            let d = Dict::of(&c[0]);
            let Some(b) = yield_value(&step) else {
                return d.pure(step);
            };
            let x = Closure::cast_ref(&c[1]).apply3(k, v, b);
            d.bind_with(
                x,
                vec![c[0].clone(), c[1].clone(), c[4].take()],
                |c, step| {
                    let d = Dict::of(&c[0]);
                    match yield_value(&step) {
                        None => d.pure(step),
                        Some(b) => visit_in(&d, c[1].take(), &c[2], b),
                    }
                },
            )
        },
    )
}

/// `visit f t init`'s final state, done or not.
fn for_in_value(d: &Dict, f: Obj, t: &Obj, init: Obj) -> Obj {
    let x = visit_in(d, f, t, init);
    d.bind_with(x, vec![d.inst()], |c, step| {
        Dict::of(&c[0]).pure(step.ctor().expect("a ForInStep").field(0).clone())
    })
}

/// `RBNode.forIn as init f`: `f k v` over the pairs in key order from `init` until a step is
/// `done`.
#[lean_obj::lean_export("Lean.RBNode.forIn", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn rb_node_for_in(inst: Monad<Obj>, r#as: Node, init: Obj, f: Obj) -> Obj {
    for_in_value(&Dict::new(&inst), f, r#as.as_obj(), init)
}

/// `fun a b acc => f (a, b) acc`: an `RBMap` step as an `RBNode` one.
fn pair_step(f: Obj) -> Obj {
    Closure::from_fn_with(vec![f], 3, |c, mut args| {
        let p = Prod::<Obj, Obj>::new(args[0].take(), args[1].take());
        Closure::from_obj(c[0].take()).into_apply2(p.into_obj(), args[2].take())
    })
    .into_obj()
}

/// `RBNode.mapM f t`: `f k v` on each value, left subtree, value and right subtree in that order
/// (`pure (node color · key · ·) <*> l.mapM f <*> f _ val <*> r.mapM f`).
#[lean_obj::lean_export("Lean.RBNode.mapM", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn map_m(inst: lean_types::init::prelude::Applicative<Obj>, f: Obj, t: Node) -> Obj {
    map_m_in(inst.as_obj(), &f, t.as_obj())
}

fn map_m_in(inst: &Obj, f: &Obj, t: &Obj) -> Obj {
    let app = inst.ctor().expect("an Applicative");
    let pure = Closure::cast_ref(app.field(1));
    if raw::is_leaf(t) {
        return pure.apply2(Obj::boxed(0), raw::leaf());
    }
    let seq = Closure::cast_ref(app.field(2));
    let (color, l, k, v, r) = raw::node_ref(t);
    let mk = Closure::from_fn_with(
        vec![Obj::boxed(color as usize), k.clone()],
        3,
        |c, mut args| {
            let color = c[0].unbox().unwrap_or(0) as u8;
            raw::node(
                color,
                args[0].take(),
                c[1].take(),
                args[1].take(),
                args[2].take(),
            )
        },
    );
    let sub = |n: &Obj| {
        Closure::from_fn_with(vec![inst.clone(), f.clone(), n.clone()], 1, |c, _| {
            map_m_in(&c[0], &c[1], &c[2])
        })
        .into_obj()
    };
    let value = Closure::from_fn_with(vec![f.clone(), k.clone(), v.clone()], 1, |c, _| {
        Closure::from_obj(c[0].take()).into_apply2(c[1].take(), c[2].take())
    });
    let x = pure.apply2(Obj::boxed(0), mk.into_obj());
    let x = seq.apply4(Obj::boxed(0), Obj::boxed(0), x, sub(l));
    let x = seq.apply4(Obj::boxed(0), Obj::boxed(0), x, value.into_obj());
    seq.apply4(Obj::boxed(0), Obj::boxed(0), x, sub(r))
}

/// `instance : EmptyCollection (RBNode α β)`: `leaf`.
#[lean_obj::lean_export("Lean.RBNode.instEmptyCollection", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn inst_empty_collection() -> Obj {
    raw::leaf()
}

// ----- RBMap -----

/// `mkRBMap α β cmp`.
#[lean_obj::lean_export("Lean.mkRBMap", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn mk_rb_map(_cmp: &Obj) -> Obj {
    let _cmp = Closure::cast_ref(_cmp);
    raw::leaf()
}
/// `RBMap.empty`.
#[lean_obj::lean_export("Lean.RBMap.empty", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn empty(_cmp: &Obj) -> Obj {
    let _cmp = Closure::cast_ref(_cmp);
    raw::leaf()
}
/// `instance : EmptyCollection (RBMap α β cmp)`: `RBMap.empty`.
#[lean_obj::lean_export("Lean.instEmptyCollectionRBMap", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn inst_empty_collection_rb_map(_cmp: &Obj) -> Obj {
    raw::leaf()
}
/// `instance : Inhabited (RBMap α β cmp)`: `∅`.
#[lean_obj::lean_export("Lean.instInhabitedRBMap", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn inst_inhabited_rb_map(_cmp: &Obj) -> Obj {
    raw::leaf()
}
/// `RBMap.forIn t init f`: `t.val.forIn init (fun a b acc => f (a, b) acc)`.
#[lean_obj::lean_export("Lean.RBMap.forIn", erased = [0, 1, 2, 4], boxed, red_arg(x5, x6, x7, x8))]
pub fn rb_map_for_in(_cmp: &Obj, inst: Monad<Obj>, t: Obj, init: Obj, f: Obj) -> Obj {
    for_in_value(&Dict::new(&inst), pair_step(f), &t, init)
}
/// `instance [Monad m] : ForIn m (RBMap α β cmp) (α × β)`: `RBMap.forIn`.
#[lean_obj::lean_export("Lean.RBMap.instForInProdOfMonad", erased = [0, 1, 3], boxed, red_arg(x4))]
pub fn inst_for_in_prod_of_monad(_cmp: &Obj, inst: Monad<Obj>) -> Obj {
    Closure::from_fn_with(vec![inst.into_obj()], 4, |c, mut args| {
        let init = args[2].take();
        for_in_value(&Dict::of(&c[0]), pair_step(args[3].take()), &args[1], init)
    })
    .into_obj()
}
lean_obj::import! {
    pap fn prod_repr_pap(alpha: Obj, beta: Obj, inst_a: Obj, inst_b: Obj) -> Closure = "l_Prod_repr___boxed" / 6;
    pap fn inst_repr_tuple_of_repr_pap(inst: Obj) -> Closure = "l_instReprTupleOfRepr___redArg___lam__0" / 3;
    fn list_repr(inst: Obj, l: Obj) -> Obj = "l_List_repr___redArg";
    fn repr_add_app_paren(f: Obj, prec: &Obj) -> Obj = "l_Repr_addAppParen";
}
/// `instance [Repr α] [Repr β] : Repr (RBMap α β cmp)`: `Repr.addAppParen ("Lean.rbmapOf " ++
/// repr m.toList) prec`, the pairs' instance `Prod.repr` over `instReprTupleOfRepr` as compiled
/// code builds it.
#[lean_obj::lean_export("Lean.RBMap.instRepr", erased = [0, 1], boxed, red_arg(x3, x4))]
pub fn inst_repr(
    cmp: &Obj,
    inst_a: lean_types::init::data::repr::Repr<Obj>,
    inst_b: lean_types::init::data::repr::Repr<Obj>,
) -> Obj {
    let inst_b = inst_repr_tuple_of_repr_pap(inst_b.into_obj()).into_obj();
    let pair = prod_repr_pap(Obj::boxed(0), Obj::boxed(0), inst_a.into_obj(), inst_b);
    Closure::from_fn_with(vec![pair.into_obj(), cmp.clone()], 2, |c, mut args| {
        let list = map_to_list(&c[1], args[0].take());
        let fmt = lean_types::init::data::format::basic::Format::append(
            lean_types::init::data::format::basic::Format::text(LString::new("Lean.rbmapOf ")),
            lean_types::init::data::format::basic::Format::from_obj(list_repr(
                c[0].take(),
                list.into_obj(),
            )),
        );
        repr_add_app_paren(fmt.into_obj(), &args[1])
    })
    .into_obj()
}
/// `RBMap.depth f t`.
#[lean_obj::lean_export("Lean.RBMap.depth", erased = [0, 1], boxed, red_arg(x3, x4 borrowed), red_arg_boxed)]
pub fn map_depth(_cmp: &Obj, f: Obj, t: &Obj) -> Nat {
    let _cmp = Closure::cast_ref(_cmp);
    let f = Closure::from_obj(f);
    depth_obj(&f, t)
}
/// `RBMap.isSingleton t`.
#[lean_obj::lean_export("Lean.RBMap.isSingleton", erased = [0, 1], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn map_is_singleton(_cmp: &Obj, t: &Obj) -> bool {
    let _cmp = Closure::cast_ref(_cmp);
    is_singleton(Node::cast_ref(t))
}
/// `RBMap.fold f init t`.
#[lean_obj::lean_export("Lean.RBMap.fold", erased = [0, 1, 2], boxed, red_arg(x4, x5, x6))]
pub fn map_fold(_cmp: &Obj, f: Obj, init: Obj, t: Obj) -> Obj {
    let _cmp = Closure::cast_ref(_cmp);
    let f = Closure::from_obj(f);
    fold(f.into_obj(), init, Node::from_obj(t))
}
/// `RBMap.revFold f init t`.
#[lean_obj::lean_export("Lean.RBMap.revFold", erased = [0, 1, 2], boxed, red_arg(x4, x5, x6))]
pub fn map_rev_fold(_cmp: &Obj, f: Obj, init: Obj, t: Obj) -> Obj {
    let _cmp = Closure::cast_ref(_cmp);
    let f = Closure::from_obj(f);
    rev_fold(f.into_obj(), init, Node::from_obj(t))
}
/// `RBMap.foldM f init t`.
#[lean_obj::lean_export("Lean.RBMap.foldM", erased = [0, 1, 2, 4], boxed, red_arg(x5, x6, x7, x8))]
pub fn map_fold_m(_cmp: &Obj, inst: Monad<Obj>, f: Obj, init: Obj, t: Obj) -> Obj {
    fold_m(inst, f, init, Node::from_obj(t))
}
/// `RBMap.forM f t`: `t.foldM (fun _ k v => f k v) ⟨⟩`.
#[lean_obj::lean_export("Lean.RBMap.forM", erased = [0, 1, 3], boxed, red_arg(x4, x5, x6))]
pub fn map_for_m(_cmp: &Obj, inst: Monad<Obj>, f: Obj, t: Obj) -> Obj {
    for_m(inst, f, Node::from_obj(t))
}
/// `RBMap.isEmpty t`.
#[lean_obj::lean_export("Lean.RBMap.isEmpty", erased = [0, 1], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn map_is_empty(_cmp: &Obj, t: &Obj) -> bool {
    let _cmp = Closure::cast_ref(_cmp);
    raw::is_leaf(t)
}
/// `RBMap.toList t`: the pairs in key order.
#[lean_obj::lean_export("Lean.RBMap.toList", erased = [0, 1], boxed, red_arg(x3))]
pub fn map_to_list(_cmp: &Obj, t: Obj) -> List<Prod<Obj, Obj>> {
    let _cmp = Closure::cast_ref(_cmp);
    List::from_vec(pairs(&t).iter().map(|(k, v)| pair(k, v)).collect())
}
/// `RBMap.toArray t`.
#[lean_obj::lean_export("Lean.RBMap.toArray", erased = [0, 1], boxed, red_arg(x3))]
pub fn map_to_array(_cmp: &Obj, t: Obj) -> LArray<Prod<Obj, Obj>> {
    let _cmp = Closure::cast_ref(_cmp);
    LArray::from_vec(pairs(&t).iter().map(|(k, v)| pair(k, v)).collect())
}
/// `RBMap.min t`.
#[lean_obj::lean_export("Lean.RBMap.min", erased = [0, 1], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn map_min(_cmp: &Obj, t: &Obj) -> LOption<Prod<Obj, Obj>> {
    let _cmp = Closure::cast_ref(_cmp);
    match min(Node::cast_ref(t)).get() {
        Some(s) => {
            let c = s.as_obj().ctor().unwrap();
            some(pair(c.field(0), c.field(1)))
        }
        None => none(),
    }
}
/// `RBMap.max t`.
#[lean_obj::lean_export("Lean.RBMap.max", erased = [0, 1], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn map_max(_cmp: &Obj, t: &Obj) -> LOption<Prod<Obj, Obj>> {
    let _cmp = Closure::cast_ref(_cmp);
    match max(Node::cast_ref(t)).get() {
        Some(s) => {
            let c = s.as_obj().ctor().unwrap();
            some(pair(c.field(0), c.field(1)))
        }
        None => none(),
    }
}
/// `RBMap.insert t k v`.
#[lean_obj::lean_export("Lean.RBMap.insert", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn map_insert(cmp: Obj, t: Obj, k: Obj, v: Obj) -> Obj {
    let cmp = Closure::from_obj(cmp);
    insert_obj(&cmp, t, k, v)
}
/// `RBMap.erase t k`.
#[lean_obj::lean_export("Lean.RBMap.erase", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn map_erase(cmp: Obj, t: Obj, k: Obj) -> Obj {
    let cmp = Closure::from_obj(cmp);
    erase_obj(&cmp, &k, t)
}
/// `RBMap.ofList l`: the last pair inserted first.
#[lean_obj::lean_export("Lean.RBMap.ofList", erased = [0, 1], red_arg(x2, x3))]
pub fn of_list(cmp: Obj, l: List<Prod<Obj, Obj>>) -> Obj {
    let cmp = Closure::from_obj(cmp);
    let items: Vec<&Prod<Obj, Obj>> = l.iter().collect();
    items.into_iter().rev().fold(raw::leaf(), |t, p| {
        insert_obj(&cmp, t, p.fst().clone(), p.snd().clone())
    })
}
/// `RBMap.findCore? t x`.
#[lean_obj::lean_export("Lean.RBMap.findCore?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn map_find_core_q(cmp: Obj, t: Obj, x: Obj) -> LOption<Sigma> {
    let cmp = Closure::from_obj(cmp);
    find_core(cmp.into_obj(), Node::from_obj(t), x)
}
/// `RBMap.find? t x`.
#[lean_obj::lean_export("Lean.RBMap.find?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn map_find_q(cmp: Obj, t: Obj, x: Obj) -> LOption<Obj> {
    let cmp = Closure::from_obj(cmp);
    find(cmp.into_obj(), Node::from_obj(t), x)
}
/// `RBMap.findD t k v₀`.
#[lean_obj::lean_export("Lean.RBMap.findD", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5 borrowed), red_arg_boxed)]
pub fn map_find_d(cmp: Obj, t: Obj, k: Obj, v0: &Obj) -> Obj {
    let cmp = Closure::from_obj(cmp);
    match find_obj(&cmp, &t, &k) {
        Some((_, v)) => v.clone(),
        None => v0.clone(),
    }
}
/// `RBMap.lowerBound t x`.
#[lean_obj::lean_export("Lean.RBMap.lowerBound", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn map_lower_bound(cmp: Obj, t: Obj, x: Obj) -> LOption<Sigma> {
    let cmp = Closure::from_obj(cmp);
    lower_bound_obj(&cmp, &t, &x, none())
}
/// `RBMap.contains t a`.
#[lean_obj::lean_export("Lean.RBMap.contains", erased = [0, 1], boxed, red_arg(x2, x3, x4), red_arg_boxed)]
pub fn map_contains(cmp: Obj, t: Obj, a: Obj) -> bool {
    let cmp = Closure::from_obj(cmp);
    find_obj(&cmp, &t, &a).is_some()
}
/// `RBMap.fromList l cmp`.
#[lean_obj::lean_export("Lean.RBMap.fromList", erased = [0, 1], red_arg(x2, x3))]
pub fn from_list(l: List<Prod<Obj, Obj>>, cmp: Obj) -> Obj {
    let cmp = Closure::from_obj(cmp);
    l.iter().fold(raw::leaf(), |t, p| {
        insert_obj(&cmp, t, p.fst().clone(), p.snd().clone())
    })
}
/// `RBMap.fromArray l cmp`.
#[lean_obj::lean_export("Lean.RBMap.fromArray", erased = [0, 1], red_arg(x2, x3))]
pub fn from_array(l: LArray<Prod<Obj, Obj>>, cmp: Obj) -> Obj {
    let cmp = Closure::from_obj(cmp);
    l.iter().fold(raw::leaf(), |t, p| {
        insert_obj(&cmp, t, p.fst().clone(), p.snd().clone())
    })
}
/// `rbmapOf l cmp`.
#[lean_obj::lean_export("Lean.rbmapOf", erased = [0, 1], red_arg(x2, x3))]
pub fn rbmap_of(l: List<Prod<Obj, Obj>>, cmp: Obj) -> Obj {
    let cmp = Closure::from_obj(cmp);
    from_list(l, cmp.into_obj())
}
/// `RBMap.all t p`.
#[lean_obj::lean_export("Lean.RBMap.all", erased = [0, 1], boxed, red_arg(x3, x4), red_arg_boxed)]
pub fn map_all(_cmp: &Obj, t: Obj, p: Obj) -> bool {
    let _cmp = Closure::cast_ref(_cmp);
    let p = Closure::from_obj(p);
    all_obj(&p, &t)
}
/// `RBMap.any t p`.
#[lean_obj::lean_export("Lean.RBMap.any", erased = [0, 1], boxed, red_arg(x3, x4), red_arg_boxed)]
pub fn map_any(_cmp: &Obj, t: Obj, p: Obj) -> bool {
    let _cmp = Closure::cast_ref(_cmp);
    let p = Closure::from_obj(p);
    any_obj(&p, &t)
}
/// `RBMap.size m`.
#[lean_obj::lean_export("Lean.RBMap.size", erased = [0, 1], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn map_size(_cmp: &Obj, m: &Obj) -> Nat {
    let _cmp = Closure::cast_ref(_cmp);
    size(Node::cast_ref(m))
}
/// `RBMap.maxDepth t`: `t.val.depth Nat.max`.
#[lean_obj::lean_export("Lean.RBMap.maxDepth", erased = [0, 1], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn max_depth(_cmp: &Obj, t: &Obj) -> Nat {
    let _cmp = Closure::cast_ref(_cmp);
    fn go(t: &Obj) -> Nat {
        if raw::is_leaf(t) {
            return Nat::from_u64(0);
        }
        let (_, l, _, _, r) = raw::node_ref(t);
        let (a, b) = (go(l), go(r));
        (if a >= b { a } else { b }).add(&Nat::from_u64(1))
    }
    go(t)
}
/// `default` of `α × β` from the components' instances.
fn default_pair(ia: &Inhabited<Obj>, ib: &Inhabited<Obj>) -> Inhabited<Prod<Obj, Obj>> {
    Inhabited::mk(Prod::new(ia.default().clone(), ib.default().clone()))
}
/// `RBMap.min! t`.
#[lean_obj::lean_export("Lean.RBMap.min!", erased = [0, 1], boxed, red_arg(x3, x4, x5 borrowed), red_arg_boxed)]
pub fn min_bang(_cmp: &Obj, ia: Inhabited<Obj>, ib: Inhabited<Obj>, t: &Obj) -> Prod<Obj, Obj> {
    let _cmp = Closure::cast_ref(_cmp);
    match map_min(_cmp.as_obj(), t).get() {
        Some(p) => p.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            &default_pair(&ia, &ib),
            LString::new("PANIC at Lean.RBMap.min! Lean.Data.RBMap:386:14: map is empty"),
        ),
    }
}
/// `RBMap.max! t`.
#[lean_obj::lean_export("Lean.RBMap.max!", erased = [0, 1], boxed, red_arg(x3, x4, x5 borrowed), red_arg_boxed)]
pub fn max_bang(_cmp: &Obj, ia: Inhabited<Obj>, ib: Inhabited<Obj>, t: &Obj) -> Prod<Obj, Obj> {
    let _cmp = Closure::cast_ref(_cmp);
    match map_max(_cmp.as_obj(), t).get() {
        Some(p) => p.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            &default_pair(&ia, &ib),
            LString::new("PANIC at Lean.RBMap.max! Lean.Data.RBMap:391:14: map is empty"),
        ),
    }
}
/// `RBMap.find! t k`.
#[lean_obj::lean_export("Lean.RBMap.find!", erased = [0, 1], boxed, red_arg(x2, x3 borrowed, x4, x5), red_arg_boxed)]
pub fn find_bang(cmp: Obj, inst: &Inhabited<Obj>, t: Obj, k: Obj) -> Obj {
    let cmp = Closure::from_obj(cmp);
    match find_obj(&cmp, &t, &k) {
        Some((_, v)) => v.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            inst,
            LString::new("PANIC at Lean.RBMap.find! Lean.Data.RBMap:397:14: key is not in the map"),
        ),
    }
}
/// `RBMap.mergeBy mergeFn t₁ t₂`.
#[lean_obj::lean_export("Lean.RBMap.mergeBy", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn merge_by(cmp: Obj, merge_fn: Obj, t1: Obj, t2: Obj) -> Obj {
    let cmp = Closure::from_obj(cmp);
    let merge_fn = Closure::from_obj(merge_fn);
    pairs(&t2).into_iter().fold(t1, |t1, (a, b2)| {
        let v = match find_obj(&cmp, &t1, &a) {
            Some((_, b1)) => merge_fn.clone().into_apply3(a.clone(), b1.clone(), b2),
            None => b2,
        };
        insert_obj(&cmp, t1, a, v)
    })
}
/// `RBMap.intersectBy mergeFn t₁ t₂`.
#[lean_obj::lean_export("Lean.RBMap.intersectBy", erased = [0, 1, 3, 4], red_arg(x2, x5, x6, x7))]
pub fn intersect_by(cmp: Obj, merge_fn: Obj, t1: Obj, t2: Obj) -> Obj {
    let cmp = Closure::from_obj(cmp);
    let merge_fn = Closure::from_obj(merge_fn);
    pairs(&t1)
        .into_iter()
        .fold(raw::leaf(), |acc, (a, b1)| match find_obj(&cmp, &t2, &a) {
            Some((_, b2)) => {
                let v = merge_fn.clone().into_apply3(a.clone(), b1, b2.clone());
                insert_obj(&cmp, acc, a, v)
            }
            None => acc,
        })
}
/// `RBMap.filter f m`.
#[lean_obj::lean_export("Lean.RBMap.filter", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn filter(cmp: Obj, f: Obj, m: Obj) -> Obj {
    let cmp = Closure::from_obj(cmp);
    let f = Closure::from_obj(f);
    pairs(&m).into_iter().fold(raw::leaf(), |r, (k, v)| {
        if truthy(f.clone().into_apply2(k.clone(), v.clone())) {
            insert_obj(&cmp, r, k, v)
        } else {
            r
        }
    })
}
/// `RBMap.filterMap f m`.
#[lean_obj::lean_export("Lean.RBMap.filterMap", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn filter_map(cmp: Obj, f: Obj, m: Obj) -> Obj {
    let cmp = Closure::from_obj(cmp);
    let f = Closure::from_obj(f);
    pairs(&m).into_iter().fold(raw::leaf(), |r, (k, v)| {
        match LOption::<Obj>::from_obj(f.clone().into_apply2(k.clone(), v)).get() {
            Some(b) => insert_obj(&cmp, r, k, b.clone()),
            None => r,
        }
    })
}
