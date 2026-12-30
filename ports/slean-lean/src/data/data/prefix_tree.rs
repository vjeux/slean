//! Lean/Data/PrefixTree.lean: a trie keyed by lists, each node a value and a `Std.TreeMap.Raw`
//! of children (lean-containers' `tree_map::raw`) ordered by the comparison it receives.
//! `PrefixTreeNode.Node v m` is constructor 0 with the fields `v`, `m`; a `PrefixTree` is its
//! root node (the well-formedness proof is erased).

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Monad;
use lean_types::lean::data::prefix_tree::PrefixTreeNode;
use lean_types::prelude::*;
use slean_rt::containers::tree_map::raw as tmap;
use std::cmp::Ordering;
use std::rc::Rc;

type LOption<T> = lean_types::Option<T>;
type PNode = PrefixTreeNode<Obj, Obj>;
/// A comparison on keys.
pub(crate) type Cmp = Rc<dyn Fn(&Obj, &Obj) -> Ordering>;

/// `cmp a b` as an `Ordering` (`lt`, `eq`, `gt` are 0, 1, 2).
pub(crate) fn closure_cmp(cmp: Closure) -> Cmp {
    Rc::new(
        move |a, b| match (cmp.for_a_lookup().apply2(a.clone(), b.clone())).unbox() {
            Some(0) => Ordering::Less,
            Some(1) => Ordering::Equal,
            _ => Ordering::Greater,
        },
    )
}

fn node(v: Obj, m: Obj) -> Obj {
    Obj::new_ctor(0, [v, m], 0).finish()
}

/// A node's value and children, borrowed.
fn fields(t: &Obj) -> (&Obj, &Obj) {
    let c = t.ctor().expect("a prefix tree node");
    (c.field(0), c.field(1))
}

fn some(v: Obj) -> Obj {
    LOption::<Obj>::from_option(Some(v)).into_obj()
}

fn none() -> Obj {
    Obj::boxed(0)
}

fn is_some(o: &Obj) -> bool {
    o.unbox().is_none()
}

/// `empty`.
#[lean_obj::lean_export("Lean.NameTrie.empty", erased = [0], red_arg(void), red_arg_boxed)]
pub fn empty_obj() -> Obj {
    node(none(), tmap::empty())
}

fn insert_empty(ks: &[Obj], val: &Obj) -> Obj {
    match ks.split_first() {
        None => node(some(val.clone()), tmap::empty()),
        Some((k, rest)) => {
            let t = insert_empty(rest, val);
            // `{(k, t)}`: `∅.insert k t`.
            node(
                none(),
                tmap::insert(
                    &|_: &Obj, _: &Obj| Ordering::Equal,
                    tmap::empty(),
                    k.clone(),
                    t,
                ),
            )
        }
    }
}

fn insert_loop(cmp: &Cmp, t: Obj, ks: &[Obj], val: &Obj) -> Obj {
    let (v, m) = {
        let (v, m) = fields(&t);
        (v.clone(), m.clone())
    };
    drop(t);
    match ks.split_first() {
        None => node(some(val.clone()), m),
        Some((k, rest)) => {
            let child = match tmap::get_entry(&&**cmp, &m, k) {
                None => insert_empty(rest, val),
                Some((_, c)) => insert_loop(cmp, c.clone(), rest, val),
            };
            node(v, tmap::insert(&&**cmp, m, k.clone(), child))
        }
    }
}
/// `insert cmp t k val`.
pub(crate) fn insert_obj(cmp: &Cmp, t: Obj, k: &List<Obj>, val: Obj) -> Obj {
    let ks: Vec<Obj> = k.iter().cloned().collect();
    insert_loop(cmp, t, &ks, &val)
}
/// `find? cmp t k`.
pub(crate) fn find_obj(cmp: &Cmp, t: &Obj, ks: &[Obj]) -> Obj {
    let mut t = t;
    for k in ks {
        match tmap::get_entry(&&**cmp, fields(t).1, k) {
            None => return none(),
            Some((_, c)) => t = c,
        }
    }
    fields(t).0.clone()
}
/// `findLongestPrefix? cmp t k`.
pub(crate) fn find_longest_prefix_obj(cmp: &Cmp, t: &Obj, ks: &[Obj]) -> Obj {
    let mut acc = none();
    let mut t = t;
    for k in ks {
        let (v, m) = fields(t);
        match tmap::get_entry(&&**cmp, m, k) {
            // The missing child's case returns the node's own value only.
            None => return v.clone(),
            Some((_, c)) => {
                if is_some(v) {
                    acc = v.clone();
                }
                t = c;
            }
        }
    }
    let v = fields(t).0;
    if is_some(v) { v.clone() } else { acc }
}

/// `findLongestPrefix? t k` with the key's parts read in place: `parts` yields them root first
/// as objects `cmp(part, storedKey)` orders against the stored keys, so no key list is built.
/// Same walk as [`find_longest_prefix_obj`].
pub(crate) fn find_longest_prefix_by<'t, 'k>(
    cmp: &impl Fn(&Obj, &Obj) -> std::cmp::Ordering,
    t: &'t Obj,
    parts: impl Iterator<Item = &'k Obj>,
) -> Obj {
    let mut acc: Option<&'t Obj> = None;
    let mut t = t;
    for k in parts {
        let (v, m) = fields(t);
        match tmap::get_entry(cmp, m, k) {
            // The missing child's case returns the node's own value only.
            None => return v.clone(),
            Some((_, c)) => {
                if is_some(v) {
                    acc = Some(v);
                }
                t = c;
            }
        }
    }
    let v = fields(t).0;
    if is_some(v) {
        v.clone()
    } else {
        acc.map_or_else(none, Obj::clone)
    }
}

/// `foldMatchingM.fold t d`: the node's value, then the children in key order.
fn fold_node(d: &Dict, f: &Obj, t: &Obj, acc: Obj) -> Obj {
    let (v, m) = fields(t);
    let x = match v.ctor() {
        Some(v) => Closure::cast_ref(f).apply2(v.field(0).clone(), acc),
        None => d.pure(acc),
    };
    d.bind_with(x, vec![d.inst(), f.clone(), m.clone()], |c, acc| {
        fold_children(&Dict::of(&c[0]), &c[1], &c[2], acc)
    })
}
/// `m.foldlM (init := acc) fun d _ t => fold t d` (`Impl.foldlM`): the left subtree, the node's own child, the right subtree.
fn fold_children(d: &Dict, f: &Obj, m: &Obj, acc: Obj) -> Obj {
    let Some((_, child, l, r)) = tmap::node_ref(m) else {
        return d.pure(acc);
    };
    let caps = vec![d.inst(), f.clone(), child.clone(), r.clone()];
    d.bind_with(fold_children(d, f, l, acc), caps, |c, acc| {
        let d = Dict::of(&c[0]);
        let caps = vec![c[0].clone(), c[1].clone(), c[3].take()];
        d.bind_with(fold_node(&d, &c[1], &c[2], acc), caps, |c, acc| {
            fold_children(&Dict::of(&c[0]), &c[1], &c[2], acc)
        })
    })
}
/// `foldMatchingM cmp t k init f`: the values under the node of `k`, or `pure init` when it is
/// missing.
pub(crate) fn fold_matching_obj(
    inst: &Monad<Obj>,
    cmp: &Cmp,
    t: &Obj,
    ks: &[Obj],
    init: Obj,
    f: &Closure,
) -> Obj {
    let d = Dict::new(inst);
    let mut t = t;
    for k in ks {
        match tmap::get_entry(&&**cmp, fields(t).1, k) {
            None => return d.pure(init),
            Some((_, c)) => t = c,
        }
    }
    fold_node(&d, f.as_obj(), t, init)
}
fn keys(k: &List<Obj>) -> Vec<Obj> {
    k.iter().cloned().collect()
}
/// `f` as `fun b _ => f b` (`forMatchingM`).
pub(crate) fn ignore_acc(f: Closure) -> Closure {
    Closure::from_fn_with(vec![f.into_obj()], 2, |c, mut args| {
        args.pop();
        Closure::from_obj(c[0].take()).into_apply1(args.pop().unwrap())
    })
}

// ----- PrefixTreeNode -----

/// `PrefixTreeNode.empty`.
#[lean_obj::lean_export("Lean.PrefixTreeNode.empty", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn node_empty(_cmp: &Obj) -> PNode {
    let _cmp = Closure::cast_ref(_cmp);
    PNode::from_obj(empty_obj())
}
/// `PrefixTreeNode.insert cmp t k val`.
#[lean_obj::lean_export("Lean.PrefixTreeNode.insert", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn node_insert(cmp: Obj, t: PNode, k: List<Obj>, val: Obj) -> PNode {
    let cmp = Closure::from_obj(cmp);
    PNode::from_obj(insert_obj(&closure_cmp(cmp), t.into_obj(), &k, val))
}
/// `PrefixTreeNode.find? cmp t k`.
#[lean_obj::lean_export("Lean.PrefixTreeNode.find?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn node_find_q(cmp: Obj, t: PNode, k: List<Obj>) -> LOption<Obj> {
    let cmp = Closure::from_obj(cmp);
    LOption::from_obj(find_obj(&closure_cmp(cmp), t.as_obj(), &keys(&k)))
}
/// `PrefixTreeNode.findLongestPrefix? cmp t k`.
#[lean_obj::lean_export("Lean.PrefixTreeNode.findLongestPrefix?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn node_find_longest_prefix_q(cmp: Obj, t: PNode, k: List<Obj>) -> LOption<Obj> {
    let cmp = Closure::from_obj(cmp);
    LOption::from_obj(find_longest_prefix_obj(
        &closure_cmp(cmp),
        t.as_obj(),
        &keys(&k),
    ))
}
/// `PrefixTreeNode.foldMatchingM cmp t k init f`.
#[lean_obj::lean_export("Lean.PrefixTreeNode.foldMatchingM", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7, x8, x9))]
pub fn node_fold_matching_m(
    inst: Monad<Obj>,
    cmp: Obj,
    t: PNode,
    k: List<Obj>,
    init: Obj,
    f: Obj,
) -> Obj {
    let cmp = Closure::from_obj(cmp);
    let f = Closure::from_obj(f);
    fold_matching_obj(&inst, &closure_cmp(cmp), t.as_obj(), &keys(&k), init, &f)
}

// ----- PrefixTree -----

/// `PrefixTree.empty`.
#[lean_obj::lean_export("Lean.PrefixTree.empty", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn empty(_p: &Obj) -> Obj {
    let _p = Closure::cast_ref(_p);
    empty_obj()
}
/// `PrefixTree.insert t k v`.
#[lean_obj::lean_export("Lean.PrefixTree.insert", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn insert(p: Obj, t: Obj, k: List<Obj>, v: Obj) -> Obj {
    let p = Closure::from_obj(p);
    insert_obj(&closure_cmp(p), t, &k, v)
}
/// `PrefixTree.find? t k`.
#[lean_obj::lean_export("Lean.PrefixTree.find?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn find_q(p: Obj, t: Obj, k: List<Obj>) -> LOption<Obj> {
    let p = Closure::from_obj(p);
    LOption::from_obj(find_obj(&closure_cmp(p), &t, &keys(&k)))
}
/// `PrefixTree.findLongestPrefix? t k`.
#[lean_obj::lean_export("Lean.PrefixTree.findLongestPrefix?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn find_longest_prefix_q(p: Obj, t: Obj, k: List<Obj>) -> LOption<Obj> {
    let p = Closure::from_obj(p);
    LOption::from_obj(find_longest_prefix_obj(&closure_cmp(p), &t, &keys(&k)))
}
/// `PrefixTree.foldMatchingM t k init f`.
#[lean_obj::lean_export("Lean.PrefixTree.foldMatchingM", erased = [0, 1, 2, 4], red_arg(x3, x5, x6, x7, x8, x9))]
pub fn fold_matching_m(p: Obj, inst: Monad<Obj>, t: Obj, k: List<Obj>, init: Obj, f: Obj) -> Obj {
    let p = Closure::from_obj(p);
    let f = Closure::from_obj(f);
    fold_matching_obj(&inst, &closure_cmp(p), &t, &keys(&k), init, &f)
}
/// `PrefixTree.foldM t init f`.
#[lean_obj::lean_export("Lean.PrefixTree.foldM", erased = [0, 1, 2, 4], red_arg(x3, x5, x6, x7, x8))]
pub fn fold_m(p: Obj, inst: Monad<Obj>, t: Obj, init: Obj, f: Obj) -> Obj {
    let p = Closure::from_obj(p);
    let f = Closure::from_obj(f);
    fold_matching_obj(&inst, &closure_cmp(p), &t, &[], init, &f)
}
/// `PrefixTree.forMatchingM t k f`.
#[lean_obj::lean_export("Lean.PrefixTree.forMatchingM", erased = [0, 1, 2], red_arg(x3, x4, x5, x6, x7))]
pub fn for_matching_m(p: Obj, inst: Monad<Obj>, t: Obj, k: List<Obj>, f: Obj) -> Obj {
    let p = Closure::from_obj(p);
    let f = Closure::from_obj(f);
    fold_matching_obj(
        &inst,
        &closure_cmp(p),
        &t,
        &keys(&k),
        Obj::boxed(0),
        &ignore_acc(f),
    )
}
/// `PrefixTree.forM t f`.
#[lean_obj::lean_export("Lean.PrefixTree.forM", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn for_m(p: Obj, inst: Monad<Obj>, t: Obj, f: Obj) -> Obj {
    let p = Closure::from_obj(p);
    let f = Closure::from_obj(f);
    fold_matching_obj(
        &inst,
        &closure_cmp(p),
        &t,
        &[],
        Obj::boxed(0),
        &ignore_acc(f),
    )
}

/// `findLongestPrefix?.loop cmp acc? t k` (the `let rec` of `PrefixTreeNode.findLongestPrefix?`,
/// which compiled code calls directly): at the end of the keys the node's value or `acc?`; a
/// missing child gives the node's own value only; otherwise the child with `val <|> acc?`.
#[lean_obj::lean_export("_private.Lean.Data.PrefixTree.0.Lean.PrefixTreeNode.findLongestPrefix?.loop", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn node_find_longest_prefix_loop(
    cmp: Obj,
    acc: lean_types::Option<Obj>,
    t: PNode,
    k: List<Obj>,
) -> lean_types::Option<Obj> {
    let cmp = closure_cmp(Closure::from_obj(cmp));
    let mut acc = acc.into_obj();
    let ks = keys(&k);
    let mut t = t.as_obj();
    for k in &ks {
        let (v, m) = fields(t);
        match tmap::get_entry(&&*cmp, m, k) {
            None => return lean_types::Option::from_obj(v.clone()),
            Some((_, c)) => {
                if is_some(v) {
                    acc = v.clone();
                }
                t = c;
            }
        }
    }
    let v = fields(t).0;
    lean_types::Option::from_obj(if is_some(v) { v.clone() } else { acc })
}

/// `foldMatchingM.find k t d` (the `let rec` of `PrefixTreeNode.foldMatchingM`, closing over
/// the monad, `cmp`, `init` and `f`): `fold` of the node the keys reach, from `d`; `pure init` (the
/// fold's initial value, not `d`) when a key has no child.
#[lean_obj::lean_export("_private.Lean.Data.PrefixTree.0.Lean.PrefixTreeNode.foldMatchingM.find", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7, x8, x9, x10))]
pub fn node_fold_matching_find(
    inst: Monad<Obj>,
    cmp: Obj,
    init: Obj,
    f: Obj,
    k: List<Obj>,
    t: PNode,
    d: Obj,
) -> Obj {
    let cmp = closure_cmp(Closure::from_obj(cmp));
    let dict = Dict::new(&inst);
    let ks = keys(&k);
    let mut t = t.as_obj();
    for k in &ks {
        match tmap::get_entry(&&*cmp, fields(t).1, k) {
            None => return dict.pure(init),
            Some((_, c)) => t = c,
        }
    }
    fold_node(&dict, &f, t, d)
}
