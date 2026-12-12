//! The per-node maps of the order solver's tables (`Struct.sources[u]`, `targets[u]` and
//! `proofs[u]`, Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Order/Types.lean`, Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0). v4.36.0 declares them as `AssocList NodeId α`, whose lookups
//! and inserts walk the list; upstream's lean4#16983 (after v4.36.0) made them `PHashMap`s, which
//! also changes the order the solver visits paths in, so the propagations and proofs it builds.
//! Here they are persistent hash maps whose entries carry the sequence number of the key's first
//! insertion: lookups and inserts take lean4#16983's time, and [`entries`] lists the keys in the
//! `AssocList`'s order (`insert` replaces a present key in place and conses a new one, so the list
//! is the keys by first insertion, newest first). Only slean-grind's order solver reads these
//! fields (setDist, setProof, getDist?, getProof?, forEachSourceOf, forEachTargetOf, mkNode).
//!
//! `mkNode` creates the maps only when the ports of `Order.Assert` and `Order.OrderM` (the
//! functions above) are both in use; otherwise (a `SLEAN_RUST` switch running either compiled) it
//! pushes v4.36.0's empty `AssocList`, and every function here also takes an `AssocList`, told
//! apart by its tag (`nil` is boxed, `cons` is tag 1; the map is a pair, tag 0).

use lean_containers::PersistentHashMapExt as _;
use lean_obj::{Nat, Obj, Value};
use lean_types::lean::data::assoc_list::{AssocList, AssocListApi as _};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::{Prod, ProdApi as _};

/// An entry's value and the sequence number of its key's first insertion.
type Entry<V> = Prod<V, Nat>;
/// The map and the next sequence number.
type Map<V> = PersistentHashMap<Nat, Entry<V>>;

/// Whether `o` is v4.36.0's `AssocList` (`nil`, boxed, or `cons`, tag 1) rather than a map.
fn is_list(o: &Obj) -> bool {
    o.is_scalar() || o.tag() == Some(1)
}

fn parts<V: Value>(o: &Obj) -> (&Map<V>, &Nat) {
    let p = Prod::<Map<V>, Nat>::cast_ref(o);
    (p.fst(), p.snd())
}

/// Whether the node ids `a` and `b` are equal: the same boxed scalar, or equal big numbers.
#[inline]
fn node_eq(a: &Obj, b: &Obj) -> bool {
    a.ptr_eq(b) || (!a.is_scalar() && !b.is_scalar() && Nat::cast_ref(a) == Nat::cast_ref(b))
}

/// Whether the maps are in use: the ports reading them (`Order.Assert`, `Order.OrderM`) both are.
pub fn maps_in_use() -> bool {
    slean_leanobj::port::enabled("Lean.Meta.Tactic.Grind.Order.Assert")
        && slean_leanobj::port::enabled("Lean.Meta.Tactic.Grind.Order.OrderM")
}

/// The empty table entry (`{}`): a map when [`maps_in_use`], else `AssocList.nil`.
pub fn empty<V: Value>() -> Obj {
    if maps_in_use() {
        Prod::<Map<V>, Nat>::new(Map::<V>::empty(), Nat::small(0)).into_obj()
    } else {
        AssocList::<Nat, V>::nil().into_obj()
    }
}

/// `find? k`.
pub fn find<V: Value + Clone>(o: &Obj, k: &Nat) -> Option<V> {
    if is_list(o) {
        let mut l = o;
        while let Some(c) = l.ctor() {
            if node_eq(c.field(0), k.as_obj()) {
                return Some(V::cast_ref(c.field(1)).clone());
            }
            l = c.field(2);
        }
        return None;
    }
    parts::<V>(o).0.find(k).map(|e| e.fst().clone())
}

/// `insert k v`: a present key keeps its place in the order (`AssocList.replace`, the replaced
/// cell keyed by `k`), a new one comes first (`cons`).
pub fn insert<V: Value + Clone>(o: Obj, k: Nat, v: V) -> Obj {
    if is_list(&o) {
        let mut prefix: Vec<(&Obj, &Obj)> = Vec::new();
        let mut cur = &o;
        while let Some(c) = cur.ctor() {
            if node_eq(c.field(0), k.as_obj()) {
                let mut out =
                    AssocList::cons(k.clone(), v, AssocList::from_obj(c.field(2).clone()));
                for (key, value) in prefix.into_iter().rev() {
                    out = AssocList::cons(
                        Nat::cast_ref(key).clone(),
                        V::cast_ref(value).clone(),
                        out,
                    );
                }
                return out.into_obj();
            }
            prefix.push((c.field(0), c.field(1)));
            cur = c.field(2);
        }
        drop(prefix);
        return AssocList::cons(k, v, AssocList::<Nat, V>::from_obj(o)).into_obj();
    }
    let p = Prod::<Map<V>, Nat>::from_obj(o);
    let (map, next) = (p.fst().clone(), p.snd().clone());
    drop(p);
    match map.find(&k).map(|e| e.snd().clone()) {
        Some(seq) => Prod::new(map.insert(k, Prod::new(v, seq)), next).into_obj(),
        None => {
            let next2 = next.add(&Nat::small(1));
            Prod::new(map.insert(k, Prod::new(v, next)), next2).into_obj()
        }
    }
}

/// The entries in the `AssocList`'s order: by first insertion, newest first.
pub fn entries<V: Value + Clone>(o: &Obj) -> Vec<(Nat, V)> {
    if is_list(o) {
        let mut out = Vec::new();
        let mut cur = o;
        while let Some(c) = cur.ctor() {
            out.push((
                Nat::cast_ref(c.field(0)).clone(),
                V::cast_ref(c.field(1)).clone(),
            ));
            cur = c.field(2);
        }
        return out;
    }
    let (map, _) = parts::<V>(o);
    let mut v: Vec<(Nat, Nat, V)> = map.foldl(Vec::new(), |mut acc, k, e| {
        acc.push((e.snd().clone(), k.clone(), e.fst().clone()));
        acc
    });
    v.sort_by(|a, b| b.0.cmp(&a.0));
    v.into_iter().map(|(_, k, x)| (k, x)).collect()
}
