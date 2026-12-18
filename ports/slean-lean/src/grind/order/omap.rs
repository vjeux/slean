//! The per-node maps of the order solver's tables (`Struct.sources[u]`, `targets[u]` and
//! `proofs[u]`, Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Order/Types.lean`, Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0). v4.37.0 declares them as `AssocList NodeId α`, whose lookups
//! and inserts walk the list; upstream's lean4#16983 (after v4.37.0) made them `PHashMap`s, which
//! also changes the order the solver visits paths in, so the propagations and proofs it builds.
//! Here each is a persistent hash map from key to value with the list of its keys: lookups and
//! inserts take lean4#16983's time, and [`entries`] walks the keys in the `AssocList`'s order
//! (`insert` replaces a present key in place and conses a new one, so the list is the keys by first
//! insertion, newest first; a replaced value changes only the map). Only slean-grind's order solver reads these
//! fields (setDist, setProof, getDist?, getProof?, forEachSourceOf, forEachTargetOf, mkNode).
//!
//! `mkNode` creates the maps (the ports of `Order.Assert` and `Order.OrderM`, the functions above,
//! are always in use: the port switch went with the hybrid build, PLAN Phase 1 #4).

use lean_obj::{Nat, Obj, Value};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_rt::containers::PersistentHashMapExt as _;

/// The map from key to value.
type Map<V> = PersistentHashMap<Nat, V>;

/// The map and the keys, newest first.
fn parts<V: Value>(o: &Obj) -> (&Map<V>, &List<Nat>) {
    let p = Prod::<Map<V>, List<Nat>>::cast_ref(o);
    (p.fst(), p.snd())
}

/// The empty table entry (`{}`).
pub fn empty<V: Value>() -> Obj {
    Prod::<Map<V>, List<Nat>>::new(Map::<V>::empty(), List::nil()).into_obj()
}

/// `find? k`.
pub fn find<V: Value + Clone>(o: &Obj, k: &Nat) -> Option<V> {
    parts::<V>(o).0.find(k).cloned()
}

/// `insert k v`: a present key keeps its place in the order (as `AssocList.replace` keeps it), a
/// new one comes first (`cons`).
pub fn insert<V: Value + Clone>(o: Obj, k: Nat, v: V) -> Obj {
    let p = Prod::<Map<V>, List<Nat>>::from_obj(o);
    let (map, keys) = (p.fst().clone(), p.snd().clone());
    drop(p);
    let keys = if map.contains(&k) {
        keys
    } else {
        List::cons(k.clone(), keys)
    };
    Prod::new(map.insert(k, v), keys).into_obj()
}

/// The entries in the `AssocList`'s order: by first insertion, newest first.
pub fn entries<V: Value + Clone>(o: &Obj) -> Vec<(Nat, V)> {
    let (map, keys) = parts::<V>(o);
    let mut out = Vec::new();
    let mut cur = keys.as_obj();
    while let Some(c) = cur.ctor() {
        let k = Nat::cast_ref(c.field(0));
        let v = map
            .find(k)
            .expect("order table: a listed key is in the map")
            .clone();
        out.push((k.clone(), v));
        cur = c.field(1);
    }
    out
}
