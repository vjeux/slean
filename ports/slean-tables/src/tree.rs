//! `DiscrTree`'s insertion (Lean v4.34.1's `src/Lean/Meta/DiscrTree/Basic.lean`, Copyright Amazon.com, Inc. or its affiliates, Apache 2.0) on
//! SAFETY.md's safe API: the order of keys (`Key.lt`), `empty`, and `insertKeyValue` with its `createNodes`, `insertAux` and `insertVal`.
//! Exclusive nodes, child arrays and pairs are updated in place, as Lean's compiled code reuses them.

use lean_obj::{LArray, Obj, Value};
use lean_types::lean::expr::Literal;
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Key, KeyView, Trie};
use lean_types::prelude::*;
use std::cmp::Ordering;

type Child = lean_types::Prod<Key, Trie<Obj>>;

/// The array without elements, one for all nodes: a constant in Lean's compiled code (`createNodes`' closed term), which costs neither memory nor a
/// heartbeat there. (An array of its own for each key was a quarter of what the trees take up to Lean 4.35, whose nodes have two arrays each.)
static NO_ELEMENTS: lean_obj::LeanLazy<LArray<Obj>> = lean_obj::LeanLazy::new(LArray::new);

pub(crate) fn no_elements<T: Value>() -> LArray<T> {
    LArray::from_obj(NO_ELEMENTS.get().as_obj().clone())
}

/// The constructor index of a key (`Key.ctorIdx`).
fn key_ctor_idx(k: &Key) -> u8 {
    match k.view() {
        KeyView::Star => 0,
        KeyView::Other => 1,
        KeyView::Lit { .. } => 2,
        KeyView::Fvar { .. } => 3,
        KeyView::Const { .. } => 4,
        KeyView::Arrow => 5,
        KeyView::Proj { .. } => 6,
        _ => unreachable!("Key: a constructor"),
    }
}

/// `Key.lt`: the order of a node's children.
pub fn key_lt(a: &Key, b: &Key) -> bool {
    match (a.view(), b.view()) {
        (KeyView::Lit { a0: v1 }, KeyView::Lit { a0: v2 }) => lit_lt(v1, v2),
        (KeyView::Fvar { a0: n1, a1: x1 }, KeyView::Fvar { a0: n2, a1: x2 }) => {
            name_quick_lt(n1.name(), n2.name()) || (n1 == n2 && x1 < x2)
        }
        (KeyView::Const { a0: n1, a1: x1 }, KeyView::Const { a0: n2, a1: x2 }) => {
            name_quick_lt(n1, n2) || (n1 == n2 && x1 < x2)
        }
        (
            KeyView::Proj {
                a0: s1,
                a1: i1,
                a2: x1,
            },
            KeyView::Proj {
                a0: s2,
                a1: i2,
                a2: x2,
            },
        ) => name_quick_lt(s1, s2) || (s1 == s2 && i1 < i2) || (s1 == s2 && i1 == i2 && x1 < x2),
        _ => key_ctor_idx(a) < key_ctor_idx(b),
    }
}

/// `v₁ < v₂` on literals (`Literal.lt`).
fn lit_lt(a: &Literal, b: &Literal) -> bool {
    slean_leanobj::form::literal_lt(a, b)
}

/// `k₁ == k₂` for keys (the derived `BEq Key`).
fn key_beq(a: &Key, b: &Key) -> bool {
    use slean_rt::containers::Key as _;
    a.key_eq(b)
}

/// `createNodes keys v i`: the chain of `keys[i:]` ending in the node holding `v`.
pub fn path(keys: &LArray<Key>, v: &Obj, i: usize) -> Trie<Obj> {
    // v4.37: `.suffix keys i v`, one node for the whole tail. `getMatch` takes the subterm at a
    // star key of a suffix without computing the subterm's key (`matchesSuffix`), so the trie's
    // shape decides which keys a lookup computes, as well as what it finds.
    {
        let mut t =
            lean_types::compat::discr_trie_node(LArray::from_vec(vec![v.clone()]), no_elements());
        for j in (i..keys.len()).rev() {
            let k = keys.get(j).cloned().unwrap_or_else(|| unreachable!());
            t = lean_types::compat::discr_trie_chain(k, t, no_elements());
        }
        t
    }
}

/// `Name.quickLt a b`: lean-containers' `quickCmp` directly (the same function slean-data's
/// export wraps), without an export crossing per key comparison.
fn name_quick_lt(a: &lean_types::init::prelude::Name, b: &lean_types::init::prelude::Name) -> bool {
    // order: a key's place among a node's, which is found by halves; who goes through them says it
    slean_rt::containers::walked::compared_in_any_order(a.as_obj(), b.as_obj());
    slean_rt::containers::name::quick_cmp(a, b) == std::cmp::Ordering::Less
}

/// The values' `BEq`: Lean's instance (the closure `BEq.beq`, a trivial structure) or a Rust
/// equality with the same meaning.
pub type Beq<'a> = &'a dyn Fn(&Obj, &Obj) -> bool;

/// `insertVal vs v`: `v` replaces the first element `v == vs[i]`, or is pushed.
fn insert_val(beq: Beq<'_>, vs: LArray<Obj>, v: Obj) -> LArray<Obj> {
    for i in 0..vs.len() {
        let e = vs.get(i).unwrap_or_else(|| unreachable!());
        if beq(&v, e) {
            return vs.set(i, v);
        }
    }
    vs.push(v)
}

/// `as.insertIdx i v` (push, then swap down to `i`).
fn insert_idx(arr: LArray<Child>, i: usize, v: Child) -> LArray<Child> {
    let mut arr = arr;
    arr.make_mut().insert(i, v);
    arr
}

/// `as.modifyM i f`: the element taken out (exclusive while `f` runs), then put back.
fn modify(arr: LArray<Child>, i: usize, f: impl FnOnce(Child) -> Child) -> LArray<Child> {
    let mut arr = arr;
    {
        let mut m = arr.make_mut();
        let e = m.take(i);
        m.set(i, f(e));
    }
    arr
}

/// `Array.binInsertM (fun a b => a.1 < b.1) merge add as (k, _)`, at `Id`. The search compares
/// borrowed keys (no reference-count traffic on the children it reads), then updates the array.
fn bin_insert_m(
    arr: LArray<Child>,
    k: &Key,
    merge: impl FnOnce(Child) -> Child,
    add: impl FnOnce() -> Child,
) -> LArray<Child> {
    enum Act {
        Push,
        Insert(usize),
        Modify(usize),
    }
    let act = {
        use lean_types::ProdApi as _;
        let key_at = |i: usize| -> &Key {
            arr.get(i)
                .map(|p| p.fst())
                .unwrap_or_else(|| unreachable!())
        };
        let n = arr.len();
        if n == 0 {
            Act::Push
        } else if key_lt(k, key_at(0)) {
            Act::Insert(0)
        } else if !key_lt(key_at(0), k) {
            Act::Modify(0)
        } else if key_lt(key_at(n - 1), k) {
            Act::Push
        } else if !key_lt(k, key_at(n - 1)) {
            Act::Modify(n - 1)
        } else {
            // `binInsertAux`: `as[lo] < k < as[hi]`.
            let (mut lo, mut hi) = (0usize, n - 1);
            loop {
                let mid = (lo + hi) / 2;
                let mid_key = key_at(mid);
                if key_lt(mid_key, k) {
                    if mid == lo {
                        break Act::Insert(lo + 1);
                    }
                    lo = mid;
                } else if key_lt(k, mid_key) {
                    hi = mid;
                } else {
                    break Act::Modify(mid);
                }
            }
        }
    };
    match act {
        Act::Push => arr.push(add()),
        Act::Insert(i) => insert_idx(arr, i, add()),
        Act::Modify(i) => modify(arr, i, merge),
    }
}

/// The two object fields of an exclusive (or freshly copied) constructor, moved out.
fn take2(o: Obj) -> (Obj, Obj) {
    let mut o = o;
    let mut c = o.make_mut().unwrap_or_else(|| unreachable!());
    (c.take(0), c.take(1))
}

/// `insertAux keys v i t`. An exclusive node is updated in place (its fields moved out and
/// back), as compiled code reuses the matched constructor's memory (`reset`/`reuse`); a shared one
/// is copied first (`make_mut`).
pub fn insert_into(beq: Beq<'_>, keys: &LArray<Key>, v: &Obj, i: usize, t: Trie<Obj>) -> Trie<Obj> {
    use lean_types::compat::{
        CompatTrieView as TrieView, discr_trie_force, discr_trie_node, discr_trie_view,
    };
    // v4.37's lazily merged module roots (`Trie.lazy`) are forced first; an expanded trie is
    // already a chain or a node and stays as it is.
    let forced = match discr_trie_force(&t) {
        std::borrow::Cow::Borrowed(_) => None,
        std::borrow::Cow::Owned(forced) => Some(forced),
    };
    let t = forced.unwrap_or(t);
    let chain_key_matches = match discr_trie_view(&t) {
        TrieView::Chain { key: k, .. } => Some(
            i < keys.len() && {
                let ki = keys.get(i).unwrap_or_else(|| unreachable!());
                key_beq(ki, k)
            },
        ),
        _ => None,
    };
    match chain_key_matches {
        Some(true) => {
            // `.chain k c` with `keys[i] == k`: `.chain k (insertAux keys v (i+1) c)`.
            let mut o = t.into_obj();
            {
                let mut c = o.make_mut().unwrap_or_else(|| unreachable!());
                let child = Trie::<Obj>::from_obj(c.take(1));
                c.set(1, insert_into(beq, keys, v, i + 1, child).into_obj());
            }
            Trie::from_obj(o)
        }
        Some(false) => {
            let (k, c) = take2(t.into_obj());
            let (k, c) = (Key::from_obj(k), Trie::<Obj>::from_obj(c));
            if i < keys.len() {
                let ki = keys.get(i).cloned().unwrap_or_else(|| unreachable!());
                let x = || Child::new(ki.clone(), path(keys, v, i + 1));
                let arr = bin_insert_m(LArray::from_vec(vec![Child::new(k, c)]), &ki, |_| x(), x);
                discr_trie_node(no_elements(), arr)
            } else {
                discr_trie_node(
                    LArray::from_vec(vec![v.clone()]),
                    LArray::from_vec(vec![Child::new(k, c)]),
                )
            }
        }
        None => {
            // `.node vs cs`: the child for `keys[i]` merged or added, or `v` inserted at the end.
            let mut o = t.into_obj();
            {
                let mut c = o.make_mut().unwrap_or_else(|| unreachable!());
                if i < keys.len() {
                    let k = keys.get(i).cloned().unwrap_or_else(|| unreachable!());
                    let k2 = k.clone();
                    let cs = LArray::<Child>::from_obj(c.take(1));
                    let cs = bin_insert_m(
                        cs,
                        &k,
                        |p| {
                            // `(k, insertAux keys v (i+1) s)`, the pair updated in place. It gets
                            // `k`, the inserted path's own key object, as in Lean (equal to the
                            // old key, but another object).
                            let mut p = p.into_obj();
                            {
                                let mut pc = p.make_mut().unwrap_or_else(|| unreachable!());
                                let s = Trie::<Obj>::from_obj(pc.take(1));
                                pc.set(0, k2.into_obj());
                                pc.set(1, insert_into(beq, keys, v, i + 1, s).into_obj());
                            }
                            Child::from_obj(p)
                        },
                        || Child::new(k.clone(), path(keys, v, i + 1)),
                    );
                    c.set(1, cs.into_obj());
                } else {
                    let vs = LArray::<Obj>::from_obj(c.take(0));
                    c.set(0, insert_val(beq, vs, v.clone()).into_obj());
                }
            }
            Trie::from_obj(o)
        }
    }
}

/// What becomes of the entries of a tree whose keys are exactly these ([`exchanged`]): the values that are there then, in the order in which
/// Lean's inserts leave them; none if there are no such entries any more.
pub struct Leaf<'a> {
    pub keys: &'a LArray<Key>,
    pub values: Vec<Obj>,
}

/// The values that inserting `all` leaves, one after the other.
pub fn values_of(beq: Beq<'_>, all: impl Iterator<Item = Obj>) -> Vec<Obj> {
    let vs = all.fold(LArray::new(), |vs, v| insert_val(beq, vs, v));
    vs.iter().cloned().collect()
}

/// `Key.lt` as a Rust order, that of a node's children.
fn key_cmp(a: &Key, b: &Key) -> Ordering {
    match (key_lt(a, b), key_lt(b, a)) {
        (true, _) => Ordering::Less,
        (_, true) => Ordering::Greater,
        _ => Ordering::Equal,
    }
}

/// spec 012 FR5: the tree `old`, below `d` keys that all of `leaves` begin with, with these leaves as they're said to be: the one that Lean's
/// inserts of all that's there then make, or none if nothing is.
///
/// A node is what the entries below it say, whenever each of them came: its values are those of the entries that end there, its children
/// are sorted, and one child without values is a chain. So every node that no leaf of these is below is `old`'s own.
pub fn exchanged(
    old: Option<&Trie<Obj>>,
    leaves: &mut [Leaf<'_>],
    mut d: usize,
) -> Option<Trie<Obj>> {
    use lean_types::ProdApi as _;
    use lean_types::compat::{CompatTrieView as View, discr_trie_force, discr_trie_view};
    let mut old = old.map(|t| discr_trie_force(t).into_owned());
    // (a stretch that all of them go along: it may have fifty thousand keys)
    let mut above: Vec<Key> = Vec::new();
    loop {
        let Some(k) = leaves.first().and_then(|l| l.keys.get(d)) else {
            break;
        };
        let child = match old.as_ref().map(discr_trie_view) {
            None => None,
            Some(View::Chain { key, child }) if key_beq(key, k) => Some(child.clone()),
            // (up to Lean 4.35 a chain is kept like this)
            Some(View::Node { vs, children }) if vs.is_empty() && children.len() == 1 => {
                match children.get(0).filter(|c| key_beq(c.fst(), k)) {
                    Some(c) => Some(c.snd().clone()),
                    None => break,
                }
            }
            Some(_) => break,
        };
        if !leaves
            .iter()
            .all(|l| l.keys.get(d).is_some_and(|x| key_beq(x, k)))
        {
            break;
        }
        above.push(k.clone());
        (old, d) = (child.map(|t| discr_trie_force(&t).into_owned()), d + 1);
    }
    let made = node_exchanged(old.as_ref(), leaves, d)?;
    let chain = |k, t| lean_types::compat::discr_trie_chain(k, t, no_elements());
    Some(above.into_iter().rev().fold(made, |t, k| chain(k, t)))
}

/// The same of a node by itself.
fn node_exchanged(old: Option<&Trie<Obj>>, leaves: &mut [Leaf<'_>], d: usize) -> Option<Trie<Obj>> {
    use lean_types::ProdApi as _;
    use lean_types::compat::{CompatTrieView as View, discr_trie_view};
    let (mut vs, mut children): (Vec<Obj>, Vec<Child>) = match old.map(discr_trie_view) {
        None => (Vec::new(), Vec::new()),
        Some(View::Chain { key, child }) => {
            (Vec::new(), vec![Child::new(key.clone(), child.clone())])
        }
        Some(View::Node { vs, children }) => (
            vs.iter().cloned().collect(),
            children.iter().cloned().collect(),
        ),
    };
    // order: those that end here first; no two of `leaves` have the same keys
    leaves.sort_unstable_by(|a, b| match (a.keys.get(d), b.keys.get(d)) {
        (Some(a), Some(b)) => key_cmp(a, b),
        (a, b) => a.is_some().cmp(&b.is_some()),
    });
    let mut rest = leaves;
    if let Some(here) = rest.first_mut().filter(|l| l.keys.len() == d) {
        vs = std::mem::take(&mut here.values);
        rest = rest.split_first_mut().map_or(&mut [], |(_, others)| others);
    }
    while let Some(k) = rest.first().and_then(|l| l.keys.get(d)).cloned() {
        let same = |l: &&Leaf<'_>| l.keys.get(d).is_some_and(|x| key_beq(x, &k));
        let n = rest.iter().take_while(same).count();
        let (its, others) = rest.split_at_mut(n);
        rest = others;
        let at = children.binary_search_by(|c| key_cmp(c.fst(), &k));
        let child = at.ok().map(|i| children[i].snd().clone());
        match (at, exchanged(child.as_ref(), its, d + 1)) {
            (Ok(i), Some(t)) => children[i] = Child::new(k, t),
            (Ok(i), None) => drop(children.remove(i)),
            (Err(i), Some(t)) => children.insert(i, Child::new(k, t)),
            (Err(_), None) => {}
        }
    }
    let array = |vs: Vec<Obj>| match vs.is_empty() {
        true => no_elements(),
        false => LArray::from_vec(vs),
    };
    match (vs.is_empty(), children.len()) {
        (true, 0) => None,
        (true, 1) => {
            let only = children.pop()?;
            let (k, t) = (only.fst().clone(), only.snd().clone());
            let chain = lean_types::compat::discr_trie_chain(k, t, no_elements());
            Some(chain)
        }
        (_, n) => {
            let children = match n {
                0 => no_elements(),
                _ => LArray::from_vec(children),
            };
            Some(lean_types::compat::discr_trie_node(array(vs), children))
        }
    }
}

/// `DiscrTree.empty`: `{ root := {} }`.
pub fn no_entries() -> DiscrTree<Obj> {
    use slean_rt::containers::PersistentHashMapExt as _;
    DiscrTree::mk(lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty())
}

/// `d.insertKeyValue keys v` with `[BEq α]` given as `beq`: the root's entry for `keys[0]`
/// created, or the rest of the keys inserted below it. An empty key sequence panics with Lean's
/// message and gives the empty tree (`default`).
pub fn insert_key_value(beq: Obj, d: DiscrTree<Obj>, keys: &LArray<Key>, v: Obj) -> DiscrTree<Obj> {
    let beq = lean_obj::closure::Closure::from_obj(beq);
    let eq = |a: &Obj, b: &Obj| beq.apply2(a.clone(), b.clone()).unbox() == Some(1);
    insert_key_value_with(&eq, d, keys, v)
}

/// `d.insertKeyValue keys v` with a Rust equality for the values (`BEq.beq` of the caller's
/// instance, which compiled callers specialize).
pub fn insert_key_value_with(
    beq: Beq<'_>,
    d: DiscrTree<Obj>,
    keys: &LArray<Key>,
    v: Obj,
) -> DiscrTree<Obj> {
    use slean_rt::containers::PersistentHashMapExt as _;
    if keys.is_empty() {
        let _: lean_obj::Nat = lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(lean_obj::Nat::small(0)),
            lean_obj::LString::new(
                "PANIC at Lean.Meta.DiscrTree.insertKeyValue Lean.Meta.DiscrTree.Basic:166:23: invalid key sequence",
            ),
        );
        return no_entries();
    }
    let k = keys.get(0).cloned().unwrap_or_else(|| unreachable!());
    let root =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Key, Trie<Obj>>::from_obj(
            d.into_obj(),
        );
    let root = root.alter(k, |tree| {
        Some(match tree {
            None => path(keys, &v, 1),
            Some(tree) => insert_into(beq, keys, &v, 1, tree),
        })
    });
    DiscrTree::mk(root)
}
