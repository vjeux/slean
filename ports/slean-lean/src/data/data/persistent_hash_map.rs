//! Lean/Data/PersistentHashMap.lean: the generic declarations, whose keys hash and compare through
//! the `BEq` and `Hashable` instances they receive, over lean-containers' algorithms
//! (`phash_map::raw`). A map is its root node (`PersistentHashMap` has one field).

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{BEq, Hashable, Inhabited, Monad};
use lean_types::lean::data::persistent_hash_map::{Node, PersistentHashMap, Stats, StatsApi};
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_rt::containers::key::{Instances, KeyOps};
use slean_rt::containers::phash_map::raw;

type LOption<T> = lean_types::Option<T>;
pub type PMap = PersistentHashMap<Obj, Obj>;
type PNode = Node<Obj, Obj>;

/// The instances' operations.
fn ops<'a>(beq: &'a BEq<Obj>, hash: &'a Hashable<Obj>) -> Instances<'a> {
    Instances {
        beq: beq.as_obj(),
        hash: hash.as_obj(),
    }
}

/// Only `BEq`: the declarations below the root, which get the hash from their caller.
struct Beq<'a>(&'a BEq<Obj>);

impl KeyOps for Beq<'_> {
    fn hash(&self, _: &Obj) -> u64 {
        unreachable!("a lookup below the root is given its hash")
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        Closure::cast_ref(self.0.as_obj())
            .apply2(a.clone(), b.clone())
            .unbox()
            == Some(1)
    }
}

fn some<T: Value>(v: T) -> LOption<T> {
    LOption::from_option(Some(v))
}

fn none<T: Value>() -> LOption<T> {
    LOption::from_option(None)
}

fn pair(a: Obj, b: Obj) -> Prod<Obj, Obj> {
    Prod::new(a, b)
}

fn nat_index(i: &Nat) -> usize {
    i.to_u64()
        .and_then(|i| usize::try_from(i).ok())
        .unwrap_or(usize::MAX)
}

// ----- Constants and shifts -----

/// `shift`.
#[lean_obj::lean_export("Lean.PersistentHashMap.shift", module = "Lean.Data.PersistentHashMap")]
pub fn shift() -> usize {
    raw::SHIFT as usize
}
/// `branching`.
#[lean_obj::lean_export(
    "Lean.PersistentHashMap.branching",
    module = "Lean.Data.PersistentHashMap"
)]
pub fn branching() -> usize {
    raw::BRANCHING
}
/// `maxDepth`.
#[lean_obj::lean_export(
    "Lean.PersistentHashMap.maxDepth",
    module = "Lean.Data.PersistentHashMap"
)]
pub fn max_depth() -> usize {
    raw::MAX_DEPTH
}
/// `maxCollisions`.
#[lean_obj::lean_export(
    "Lean.PersistentHashMap.maxCollisions",
    module = "Lean.Data.PersistentHashMap"
)]
pub fn max_collisions() -> Nat {
    Nat::from_u64(raw::MAX_COLLISIONS as u64)
}
/// `mul2Shift i shift` (`USize.shiftLeft`: the shift taken modulo 64).
#[lean_obj::lean_export("Lean.PersistentHashMap.mul2Shift", boxed)]
pub fn mul2_shift(i: usize, shift: usize) -> usize {
    i.wrapping_shl((shift % usize::BITS as usize) as u32)
}
/// `div2Shift i shift`.
#[lean_obj::lean_export("Lean.PersistentHashMap.div2Shift", boxed)]
pub fn div2_shift(i: usize, shift: usize) -> usize {
    i.wrapping_shr((shift % usize::BITS as usize) as u32)
}
/// `mod2Shift i shift`: `i &&& ((1 <<< shift) - 1)`.
#[lean_obj::lean_export("Lean.PersistentHashMap.mod2Shift", boxed)]
pub fn mod2_shift(i: usize, shift: usize) -> usize {
    i & mul2_shift(1, shift).wrapping_sub(1)
}

// ----- Nodes -----

/// `mkEmptyEntriesArray`.
#[lean_obj::lean_export("Lean.PersistentHashMap.mkEmptyEntriesArray", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn mk_empty_entries_array() -> LArray<Obj> {
    raw::mk_empty_entries_array()
}
/// `mkEmptyEntries`.
#[lean_obj::lean_export("Lean.PersistentHashMap.mkEmptyEntries", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn mk_empty_entries() -> PNode {
    PNode::from_obj(raw::mk_empty_entries())
}
/// `empty`.
#[lean_obj::lean_export("Lean.PersistentHashMap.empty", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn empty(_beq: &BEq<Obj>, _hash: &Hashable<Obj>) -> PMap {
    PMap::from_obj(raw::mk_empty_entries())
}
/// `instance : Inhabited (PersistentHashMap α β) := ⟨{}⟩`: the empty map.
#[lean_obj::lean_export("Lean.PersistentHashMap.instInhabited", erased = [0, 1], boxed, red_arg(void), red_arg_boxed)]
pub fn inst_inhabited(beq: &BEq<Obj>, hash: &Hashable<Obj>) -> PMap {
    empty(beq, hash)
}
/// `Node.isEmpty`.
#[lean_obj::lean_export("Lean.PersistentHashMap.Node.isEmpty", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn node_is_empty(n: &PNode) -> bool {
    raw::node_is_empty(n.as_obj())
}
/// `isEmpty`.
#[lean_obj::lean_export("Lean.PersistentHashMap.isEmpty", erased = [0, 1], boxed, red_arg(x4 borrowed), red_arg_boxed)]
pub fn is_empty(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: &PMap) -> bool {
    raw::node_is_empty(m.as_obj())
}
/// `mkCollisionNode k₁ v₁ k₂ v₂`.
#[lean_obj::lean_export("Lean.PersistentHashMap.mkCollisionNode", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn mk_collision_node(k1: Obj, v1: Obj, k2: Obj, v2: Obj) -> PNode {
    PNode::from_obj(raw::mk_collision_node(k1, v1, k2, v2))
}
/// `getCollisionNodeSize n`.
#[lean_obj::lean_export("Lean.PersistentHashMap.getCollisionNodeSize", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn get_collision_node_size(n: &Obj) -> Nat {
    let c = n.ctor().expect("a collision node");
    Nat::from_u64(LArray::<Obj>::cast_ref(c.field(0)).len() as u64)
}
/// `insertAtCollisionNodeAux n i k v`: `k`'s slot from index `i` on replaced, or `k` appended.
#[lean_obj::lean_export("Lean.PersistentHashMap.insertAtCollisionNodeAux", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn insert_at_collision_node_aux(beq: BEq<Obj>, n: Obj, i: Nat, k: Obj, v: Obj) -> Obj {
    let ops = Beq(&beq);
    let mut n = n;
    {
        let mut c = n.make_mut().expect("a collision node");
        let mut ks = LArray::<Obj>::from_obj(c.take(0));
        let mut vs = LArray::<Obj>::from_obj(c.take(1));
        let found = (nat_index(&i)..ks.len()).find(|&j| ops.eq(&k, ks.get(j).unwrap()));
        match found {
            Some(j) => {
                ks = ks.set(j, k);
                vs = vs.set(j, v);
            }
            None => {
                ks = ks.push(k);
                vs = vs.push(v);
            }
        }
        c.set(0, ks.into_obj());
        c.set(1, vs.into_obj());
    }
    n
}
/// `insertAtCollisionNode n k v`.
#[lean_obj::lean_export("Lean.PersistentHashMap.insertAtCollisionNode", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn insert_at_collision_node(beq: BEq<Obj>, n: Obj, k: Obj, v: Obj) -> Obj {
    raw::insert_at_collision_node(&Beq(&beq), n, k, v)
}
/// `isUnaryEntries a i acc`.
#[lean_obj::lean_export("Lean.PersistentHashMap.isUnaryEntries", erased = [0, 1], boxed, red_arg(x2 borrowed, x3, x4), red_arg_boxed)]
pub fn is_unary_entries(
    a: &LArray<lean_types::lean::data::persistent_hash_map::Entry<Obj, Obj, PNode>>,
    i: Nat,
    acc: LOption<Prod<Obj, Obj>>,
) -> LOption<Prod<Obj, Obj>> {
    let mut acc = acc;
    for e in a.iter().skip(nat_index(&i)) {
        let e = e.as_obj();
        if e.unbox() == Some(2) {
            continue;
        }
        let c = e.ctor().expect("an entry");
        if c.tag() == 1 || acc.get().is_some() {
            return none();
        }
        acc = some(pair(c.field(0).clone(), c.field(1).clone()));
    }
    acc
}
/// `isUnaryNode n`.
#[lean_obj::lean_export("Lean.PersistentHashMap.isUnaryNode", erased = [0, 1], red_arg(x2))]
pub fn is_unary_node(n: PNode) -> LOption<Prod<Obj, Obj>> {
    match raw::is_unary_node(n.as_obj()) {
        Some((k, v)) => some(pair(k.clone(), v.clone())),
        None => none(),
    }
}

// ----- Insertion and removal -----

/// `insertAux n h depth k v`.
#[lean_obj::lean_export("Lean.PersistentHashMap.insertAux", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6, x7, x8), red_arg_boxed)]
pub fn insert_aux(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    n: PNode,
    h: usize,
    depth: usize,
    k: Obj,
    v: Obj,
) -> PNode {
    PNode::from_obj(raw::insert_aux(
        &ops(&beq, &hash),
        n.into_obj(),
        h as u64,
        depth,
        k,
        v,
    ))
}
/// `insert m k v`.
fn insert_obj(beq: BEq<Obj>, hash: Hashable<Obj>, m: PMap, k: Obj, v: Obj) -> PMap {
    let ops = ops(&beq, &hash);
    let h = ops.hash(&k);
    PMap::from_obj(raw::insert_aux(&ops, m.into_obj(), h, 1, k, v))
}
/// `eraseAux n h k`.
#[lean_obj::lean_export("Lean.PersistentHashMap.eraseAux", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5), red_arg_boxed)]
pub fn erase_aux(beq: BEq<Obj>, n: PNode, h: usize, k: Obj) -> PNode {
    PNode::from_obj(raw::erase_aux(&Beq(&beq), n.into_obj(), h as u64, &k))
}
/// `erase m k`.
#[lean_obj::lean_export("Lean.PersistentHashMap.erase", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn erase(beq: BEq<Obj>, hash: Hashable<Obj>, m: PMap, k: Obj) -> PMap {
    let ops = ops(&beq, &hash);
    let h = ops.hash(&k);
    PMap::from_obj(raw::erase_aux(&ops, m.into_obj(), h, &k))
}
/// `f` as a function on `Option β`.
fn option_fn(f: Closure) -> impl FnOnce(Option<Obj>) -> Option<Obj> {
    move |o| {
        let r = f.into_apply1(LOption::<Obj>::from_option(o).into_obj());
        LOption::<Obj>::from_obj(r).get().cloned()
    }
}
/// `alterAux f n h depth k`.
#[lean_obj::lean_export("Lean.PersistentHashMap.alterAux", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6, x7, x8), red_arg_boxed)]
pub fn alter_aux(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    f: Obj,
    n: PNode,
    h: usize,
    depth: usize,
    k: Obj,
) -> PNode {
    let f = Closure::from_obj(f);
    PNode::from_obj(raw::alter_aux(
        &ops(&beq, &hash),
        n.into_obj(),
        h as u64,
        depth,
        k,
        option_fn(f),
    ))
}
/// `alter m k f`.
#[lean_obj::lean_export("Lean.PersistentHashMap.alter", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn alter(beq: BEq<Obj>, hash: Hashable<Obj>, m: PMap, k: Obj, f: Obj) -> PMap {
    let f = Closure::from_obj(f);
    let ops = ops(&beq, &hash);
    let h = ops.hash(&k);
    PMap::from_obj(raw::alter_aux(&ops, m.into_obj(), h, 1, k, option_fn(f)))
}

// ----- Lookups -----

/// The index of `k` in `keys` from `i` on (`k == keys[j]`).
fn collision_index(ops: &impl KeyOps, keys: &LArray<Obj>, i: &Nat, k: &Obj) -> Option<usize> {
    (nat_index(i)..keys.len()).find(|&j| ops.eq(k, keys.get(j).unwrap()))
}
/// `findAtAux keys vals heq i k`.
#[lean_obj::lean_export("Lean.PersistentHashMap.findAtAux", erased = [0, 1, 5], boxed, red_arg(x2, x3 borrowed, x4 borrowed, x6, x7), red_arg_boxed)]
pub fn find_at_aux(
    beq: BEq<Obj>,
    keys: &LArray<Obj>,
    vals: &LArray<Obj>,
    i: Nat,
    k: Obj,
) -> LOption<Obj> {
    match collision_index(&Beq(&beq), keys, &i, &k) {
        Some(j) => some(vals.get(j).expect("parallel arrays").clone()),
        None => none(),
    }
}
/// `findAux n h k`.
#[lean_obj::lean_export("Lean.PersistentHashMap.findAux", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5), red_arg_boxed)]
pub fn find_aux(beq: BEq<Obj>, n: &PNode, h: usize, k: Obj) -> LOption<Obj> {
    match raw::find_entry_aux(&Beq(&beq), n.as_obj(), h as u64, &k) {
        Some((_, v)) => some(v.clone()),
        None => none(),
    }
}
/// `find? m k`.
fn find_q_obj(beq: BEq<Obj>, hash: Hashable<Obj>, m: &PMap, k: Obj) -> LOption<Obj> {
    let ops = ops(&beq, &hash);
    match raw::find_entry_aux(&ops, m.as_obj(), ops.hash(&k), &k) {
        Some((_, v)) => some(v.clone()),
        None => none(),
    }
}
/// `findD m a b₀`.
#[lean_obj::lean_export("Lean.PersistentHashMap.findD", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5, x6 borrowed), red_arg_boxed)]
pub fn find_d(beq: BEq<Obj>, hash: Hashable<Obj>, m: &PMap, a: Obj, b0: &Obj) -> Obj {
    let ops = ops(&beq, &hash);
    match raw::find_entry_aux(&ops, m.as_obj(), ops.hash(&a), &a) {
        Some((_, v)) => v.clone(),
        None => b0.clone(),
    }
}
/// `find! m a`.
#[lean_obj::lean_export("Lean.PersistentHashMap.find!", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5 borrowed, x6), red_arg_boxed)]
pub fn find_bang(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    inst: &Inhabited<Obj>,
    m: &PMap,
    a: Obj,
) -> Obj {
    let ops = ops(&beq, &hash);
    match raw::find_entry_aux(&ops, m.as_obj(), ops.hash(&a), &a) {
        Some((_, v)) => v.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            inst,
            LString::new(
                "PANIC at Lean.PersistentHashMap.find! Lean.Data.PersistentHashMap:178:14: key is not in the map",
            ),
        ),
    }
}
/// `findEntryAtAux keys vals heq i k`.
#[lean_obj::lean_export("Lean.PersistentHashMap.findEntryAtAux", erased = [0, 1, 5], boxed, red_arg(x2, x3 borrowed, x4 borrowed, x6, x7), red_arg_boxed)]
pub fn find_entry_at_aux(
    beq: BEq<Obj>,
    keys: &LArray<Obj>,
    vals: &LArray<Obj>,
    i: Nat,
    k: Obj,
) -> LOption<Prod<Obj, Obj>> {
    match collision_index(&Beq(&beq), keys, &i, &k) {
        Some(j) => some(pair(
            keys.get(j).unwrap().clone(),
            vals.get(j).expect("parallel arrays").clone(),
        )),
        None => none(),
    }
}
/// `findEntryAux n h k`.
#[lean_obj::lean_export("Lean.PersistentHashMap.findEntryAux", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5), red_arg_boxed)]
pub fn find_entry_aux(beq: BEq<Obj>, n: &PNode, h: usize, k: Obj) -> LOption<Prod<Obj, Obj>> {
    match raw::find_entry_aux(&Beq(&beq), n.as_obj(), h as u64, &k) {
        Some((k, v)) => some(pair(k.clone(), v.clone())),
        None => none(),
    }
}
/// `findEntry? m k`.
#[lean_obj::lean_export("Lean.PersistentHashMap.findEntry?", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5), red_arg_boxed)]
pub fn find_entry_q(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    m: &PMap,
    k: Obj,
) -> LOption<Prod<Obj, Obj>> {
    let ops = ops(&beq, &hash);
    match raw::find_entry_aux(&ops, m.as_obj(), ops.hash(&k), &k) {
        Some((k, v)) => some(pair(k.clone(), v.clone())),
        None => none(),
    }
}
/// `findKeyDAtAux keys vals heq i k k₀`.
#[lean_obj::lean_export("Lean.PersistentHashMap.findKeyDAtAux", erased = [0, 1, 5], boxed, red_arg(x2, x3 borrowed, x6, x7, x8 borrowed), red_arg_boxed)]
pub fn find_key_d_at_aux(
    beq: BEq<Obj>,
    keys: &LArray<Obj>,
    _vals: &LArray<Obj>,
    i: Nat,
    k: Obj,
    k0: &Obj,
) -> Obj {
    match collision_index(&Beq(&beq), keys, &i, &k) {
        Some(j) => keys.get(j).unwrap().clone(),
        None => k0.clone(),
    }
}
/// `findKeyDAux n h k k₀`.
#[lean_obj::lean_export("Lean.PersistentHashMap.findKeyDAux", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6 borrowed), red_arg_boxed)]
pub fn find_key_d_aux(beq: BEq<Obj>, n: PNode, h: usize, k: Obj, k0: &Obj) -> Obj {
    match raw::find_entry_aux(&Beq(&beq), n.as_obj(), h as u64, &k) {
        Some((k, _)) => k.clone(),
        None => k0.clone(),
    }
}
/// `findKeyD m a a₀`.
#[lean_obj::lean_export("Lean.PersistentHashMap.findKeyD", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6 borrowed), red_arg_boxed)]
pub fn find_key_d(beq: BEq<Obj>, hash: Hashable<Obj>, m: PMap, a: Obj, a0: &Obj) -> Obj {
    let ops = ops(&beq, &hash);
    match raw::find_entry_aux(&ops, m.as_obj(), ops.hash(&a), &a) {
        Some((k, _)) => k.clone(),
        None => a0.clone(),
    }
}
/// `containsAtAux keys vals heq i k`.
#[lean_obj::lean_export("Lean.PersistentHashMap.containsAtAux", erased = [0, 1, 5], boxed, red_arg(x2, x3 borrowed, x6, x7), red_arg_boxed)]
pub fn contains_at_aux(
    beq: BEq<Obj>,
    keys: &LArray<Obj>,
    _vals: &LArray<Obj>,
    i: Nat,
    k: Obj,
) -> bool {
    collision_index(&Beq(&beq), keys, &i, &k).is_some()
}
/// `containsAux n h k`.
#[lean_obj::lean_export("Lean.PersistentHashMap.containsAux", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5), red_arg_boxed)]
pub fn contains_aux(beq: BEq<Obj>, n: PNode, h: usize, k: Obj) -> bool {
    raw::find_entry_aux(&Beq(&beq), n.as_obj(), h as u64, &k).is_some()
}
/// `contains m k`.
#[lean_obj::lean_export("Lean.PersistentHashMap.contains", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5), red_arg_boxed)]
pub fn contains(beq: BEq<Obj>, hash: Hashable<Obj>, m: PMap, k: Obj) -> bool {
    let ops = ops(&beq, &hash);
    raw::find_entry_aux(&ops, m.as_obj(), ops.hash(&k), &k).is_some()
}

// ----- Folds and maps -----

/// `foldl map f init`.
#[lean_obj::lean_export("Lean.PersistentHashMap.foldl", erased = [0, 1, 2], boxed, red_arg(x5, x6, x7))]
pub fn foldl(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, map: PMap, f: Obj, init: Obj) -> Obj {
    let f = Closure::from_obj(f);
    raw::foldl(map.as_obj(), init, |acc, k, v| {
        f.clone().into_apply3(acc, k.clone(), v.clone())
    })
}
/// `toList m`: the pairs consed in `foldl`'s order (so the last visited comes first).
#[lean_obj::lean_export("Lean.PersistentHashMap.toList", erased = [0, 1], boxed, red_arg(x4))]
pub fn to_list(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: PMap) -> List<Prod<Obj, Obj>> {
    raw::foldl(m.as_obj(), List::nil(), |acc, k, v| {
        List::cons(pair(k.clone(), v.clone()), acc)
    })
}
/// `toArray m`.
fn to_array_obj(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: PMap) -> LArray<Prod<Obj, Obj>> {
    raw::foldl(
        m.as_obj(),
        LArray::new(),
        |acc: LArray<Prod<Obj, Obj>>, k, v| acc.push(pair(k.clone(), v.clone())),
    )
}
/// The entries of a node, in `foldl`'s order, one level: what `foldlMAux` visits.
enum Item {
    Pair(Obj, Obj),
    Node(Obj),
}

fn items(n: &Obj) -> Vec<Item> {
    let c = n.ctor().expect("a node");
    if c.tag() == 1 {
        let ks = LArray::<Obj>::cast_ref(c.field(0));
        let vs = LArray::<Obj>::cast_ref(c.field(1));
        return ks
            .iter()
            .zip(vs.iter())
            .map(|(k, v)| Item::Pair(k.clone(), v.clone()))
            .collect();
    }
    LArray::<Obj>::cast_ref(c.field(0))
        .iter()
        .filter_map(|e| {
            if e.unbox() == Some(2) {
                return None;
            }
            let c = e.ctor().expect("an entry");
            Some(if c.tag() == 0 {
                Item::Pair(c.field(0).clone(), c.field(1).clone())
            } else {
                Item::Node(c.field(0).clone())
            })
        })
        .collect()
}

/// A node's items as Lean values for [`Dict::fold`]: a pair as a two-field constructor of tag 0, a
/// child node as `Entry.ref` (tag 1).
fn item_objs(n: &Obj) -> LArray<Obj> {
    LArray::from_vec(
        items(n)
            .into_iter()
            .map(|i| match i {
                Item::Pair(k, v) => lean_types::Prod::<Obj, Obj>::new(k, v).into_obj(),
                Item::Node(c) => Obj::new_ctor(1, [c], 0).finish(),
            })
            .collect(),
    )
}

fn foldlm_node(d: &Dict, f: Obj, n: &Obj, acc: Obj) -> Obj {
    fn step(d: &Dict, c: &[Obj], acc: Obj, item: &Obj) -> Obj {
        let e = item.ctor().expect("an item");
        if e.tag() == 0 {
            Closure::cast_ref(&c[0]).apply3(acc, e.field(0).clone(), e.field(1).clone())
        } else {
            foldlm_node(d, c[0].clone(), e.field(0), acc)
        }
    }
    d.fold_with(item_objs(n), 0, acc, vec![f], step)
}
/// `foldlMAux f n acc`.
#[lean_obj::lean_export("Lean.PersistentHashMap.foldlMAux", erased = [0, 2, 3, 4], red_arg(x1, x5, x6, x7))]
pub fn foldl_m_aux(inst: Monad<Obj>, f: Obj, n: PNode, acc: Obj) -> Obj {
    foldlm_node(&Dict::new(&inst), f, n.as_obj(), acc)
}
/// `foldlM map f init`.
#[lean_obj::lean_export("Lean.PersistentHashMap.foldlM", erased = [0, 2, 3, 4], boxed, red_arg(x1, x7, x8, x9))]
pub fn foldl_m(
    inst: Monad<Obj>,
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    map: PMap,
    f: Obj,
    init: Obj,
) -> Obj {
    foldlm_node(&Dict::new(&inst), f, map.as_obj(), init)
}
/// `forM map f`: `map.foldlM (fun _ => f) ⟨⟩`.
#[lean_obj::lean_export("Lean.PersistentHashMap.forM", erased = [0, 2, 3], boxed, red_arg(x1, x6, x7))]
pub fn for_m(inst: Monad<Obj>, _beq: &BEq<Obj>, _hash: &Hashable<Obj>, map: PMap, f: Obj) -> Obj {
    let g = Closure::from_fn_with(vec![f], 3, |c, mut args| {
        let v = args.pop().unwrap();
        let k = args.pop().unwrap();
        Closure::from_obj(c[0].take()).into_apply2(k, v)
    });
    foldlm_node(&Dict::new(&inst), g.into_obj(), map.as_obj(), Obj::boxed(0))
}

/// `collectStats n stats depth`.
#[lean_obj::lean_export("Lean.PersistentHashMap.collectStats", erased = [0, 1], boxed, red_arg(x2 borrowed, x3, x4), red_arg_boxed)]
pub fn collect_stats(n: &PNode, stats: Stats, depth: Nat) -> Stats {
    let c = n.as_obj().ctor().expect("a node");
    let one = Nat::from_u64(1);
    let max = |a: &Nat, b: &Nat| if a >= b { a.clone() } else { b.clone() };
    if c.tag() == 1 {
        let size = Nat::from_u64(LArray::<Obj>::cast_ref(c.field(0)).len() as u64);
        let collisions = stats.num_collisions().add(&size).sub(&one);
        return Stats::mk(
            stats.num_nodes().add(&one),
            stats.num_null().clone(),
            collisions,
            max(stats.max_depth(), &depth),
        );
    }
    let mut stats = Stats::mk(
        stats.num_nodes().add(&one),
        stats.num_null().clone(),
        stats.num_collisions().clone(),
        max(stats.max_depth(), &depth),
    );
    for e in LArray::<Obj>::cast_ref(c.field(0)).iter() {
        if e.unbox() == Some(2) {
            stats = Stats::mk(
                stats.num_nodes().clone(),
                stats.num_null().add(&one),
                stats.num_collisions().clone(),
                stats.max_depth().clone(),
            );
            continue;
        }
        let ec = e.ctor().expect("an entry");
        if ec.tag() == 1 {
            stats = collect_stats(PNode::cast_ref(ec.field(0)), stats, depth.add(&one));
        }
    }
    stats
}
/// `stats m`.
#[lean_obj::lean_export("Lean.PersistentHashMap.stats", erased = [0, 1], boxed, red_arg(x4 borrowed), red_arg_boxed)]
pub fn stats(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: &PMap) -> Stats {
    let zero = || Nat::from_u64(0);
    collect_stats(
        PNode::cast_ref(m.as_obj()),
        Stats::mk(zero(), zero(), zero(), zero()),
        Nat::from_u64(1),
    )
}
/// `Stats.toString s`.
#[lean_obj::lean_export("Lean.PersistentHashMap.Stats.toString")]
pub fn stats_to_string(s: Stats) -> LString {
    LString::new(&format!(
        "{{ nodes := {}, null := {}, collisions := {}, depth := {}}}",
        s.num_nodes(),
        s.num_null(),
        s.num_collisions(),
        s.max_depth()
    ))
}

// ----- foldlNewEntries (the `implemented_by` of `foldlNewEntriesUnsafe`) -----

/// `foldlNewEntriesUnsafe f new old init`: `f` over the entries of `new` whose keys are not in
/// `old`, in `foldl`'s order, skipping the subtrees `new` shares with `old`.
#[lean_obj::lean_export("_private.Lean.Data.PersistentHashMap.0.Lean.PersistentHashMap.foldlNewEntriesUnsafe", erased = [0, 1, 2], red_arg(x3, x4, x5, x6, x7, x8))]
pub fn foldl_new_entries_unsafe(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    f: Obj,
    new: PMap,
    old: PMap,
    init: Obj,
) -> Obj {
    struct Ctx<'a> {
        ops: Instances<'a>,
        f: &'a Closure,
        old: &'a Obj,
    }
    impl Ctx<'_> {
        fn visit(&self, acc: Obj, k: &Obj, v: &Obj) -> Obj {
            if raw::find_entry_aux(&self.ops, self.old, self.ops.hash(k), k).is_some() {
                acc
            } else {
                self.f.apply3(acc, k.clone(), v.clone())
            }
        }
        fn go_all(&self, n: &Obj, acc: Obj) -> Obj {
            let c = n.ctor().expect("a PersistentHashMap node");
            if c.tag() == 1 {
                let ks = LArray::<Obj>::cast_ref(c.field(0));
                let vs = LArray::<Obj>::cast_ref(c.field(1));
                let mut acc = acc;
                for (k, v) in ks.iter().zip(vs.iter()) {
                    acc = self.visit(acc, k, v);
                }
                return acc;
            }
            let es = LArray::<Obj>::cast_ref(c.field(0));
            let mut acc = acc;
            for e in es.iter() {
                acc = self.entry(acc, e, None);
            }
            acc
        }
        /// One entry of `new`, with the entry at the same index in `old` when walking both.
        fn entry(&self, acc: Obj, ne: &Obj, oe: Option<&Obj>) -> Obj {
            let Some(c) = ne.ctor() else {
                return acc; // `.null`
            };
            match c.tag() {
                0 => self.visit(acc, c.field(0), c.field(1)),
                _ => {
                    let n = c.field(0);
                    match oe.and_then(|o| o.ctor()).filter(|o| o.tag() == 1) {
                        Some(o) => self.go(n, o.field(0), acc),
                        None => self.go_all(n, acc),
                    }
                }
            }
        }
        fn go(&self, new: &Obj, old: &Obj, acc: Obj) -> Obj {
            if new.addr() == old.addr() {
                return acc;
            }
            let (nc, oc) = (new.ctor().expect("a node"), old.ctor().expect("a node"));
            if nc.tag() != 0 || oc.tag() != 0 {
                return self.go_all(new, acc);
            }
            let nes = LArray::<Obj>::cast_ref(nc.field(0));
            let oes = LArray::<Obj>::cast_ref(oc.field(0));
            let mut acc = acc;
            for (i, ne) in nes.iter().enumerate() {
                let oe = oes.get(i);
                if oe.is_some_and(|o| o.addr() == ne.addr()) {
                    continue;
                }
                acc = self.entry(acc, ne, oe);
            }
            acc
        }
    }
    let f = Closure::from_obj(f);
    let cx = Ctx {
        ops: ops(&beq, &hash),
        f: &f,
        old: old.as_obj(),
    };
    cx.go(new.as_obj(), old.as_obj(), init)
}

/// `mapMAux (m := Id) (pure ∘ f) n` (src/Lean/Data/PersistentHashMap.lean): the node with every
/// value mapped, its shape kept (collision keys, entry keys, `null`s and child nodes in place).
fn map_node(n: &Obj, f: &mut dyn FnMut(&Obj) -> Obj) -> Obj {
    let c = n.ctor().expect("a node");
    if c.tag() == 1 {
        // `collision keys vals _`: the proof is erased
        let vs: Vec<Obj> = LArray::<Obj>::cast_ref(c.field(1))
            .iter()
            .map(&mut *f)
            .collect();
        return Obj::new_ctor(1, [c.field(0).clone(), LArray::from_vec(vs).into_obj()], 0).finish();
    }
    let es: Vec<Obj> = LArray::<Obj>::cast_ref(c.field(0))
        .iter()
        .map(|e| {
            if e.unbox() == Some(2) {
                // `Entry.null`
                return e.clone();
            }
            let ec = e.ctor().expect("an entry");
            if ec.tag() == 0 {
                let v = f(ec.field(1));
                Obj::new_ctor(0, [ec.field(0).clone(), v], 0).finish()
            } else {
                Obj::new_ctor(1, [map_node(ec.field(0), f)], 0).finish()
            }
        })
        .collect();
    Obj::new_ctor(0, [LArray::from_vec(es).into_obj()], 0).finish()
}

/// `PersistentHashMap.map pm f`: `Id.run <| pm.mapM (pure <| f ·)` (the root is the map itself,
/// a one-field structure).
#[lean_obj::lean_export("Lean.PersistentHashMap.map", erased = [0, 1, 2], boxed, red_arg(x5, x6))]
pub fn map(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, pm: PMap, f: Obj) -> PMap {
    let f = Closure::cast_ref(&f);
    PMap::from_obj(map_node(pm.as_obj(), &mut |v| f.apply1(v.clone())))
}

/// `pm.map f` for a Rust `f`: every entry stays where it is.
pub fn map_values<K: Value, V: Value, W: Value>(
    pm: &PersistentHashMap<K, V>,
    mut f: impl FnMut(&V) -> W,
) -> PersistentHashMap<K, W> {
    let root = map_node(pm.as_obj(), &mut |v| f(V::cast_ref(v)).into_obj());
    PersistentHashMap::from_obj(root)
}

/// The entries of a node in `foldl`'s order, as `(key, value)` pairs.
fn collect_pairs(n: &Obj, out: &mut Vec<Obj>) {
    for item in items(n) {
        match item {
            Item::Pair(k, v) => out.push(lean_types::Prod::<Obj, Obj>::new(k, v).into_obj()),
            Item::Node(c) => collect_pairs(&c, out),
        }
    }
}

/// `forIn map init f` from pair `i` (`ForInStep.done s` is constructor 0, `.yield s` 1): the
/// continuation's Lean values are its captures (spec 003 FR13).
fn for_in_from(d: &Dict, items: LArray<Obj>, i: usize, acc: Obj, f: Obj) -> Obj {
    let Some(kv) = items.get(i).cloned() else {
        return d.pure(acc);
    };
    let r = Closure::cast_ref(&f).apply2(kv, acc);
    d.bind_with(r, vec![d.inst(), items.into_obj(), f], move |c, step| {
        let s = step.ctor().expect("ForInStep");
        let d = Dict::of(&c[0]);
        if s.tag() == 0 {
            d.pure(s.field(0).clone())
        } else {
            for_in_from(
                &d,
                LArray::from_obj(c[1].take()),
                i + 1,
                s.field(0).clone(),
                c[2].take(),
            )
        }
    })
}

/// `PersistentHashMap.forIn map init f`: `foldlM` in `ExceptT σ m`, stopping at the first
/// `.done s` with `s`.
#[lean_obj::lean_export("Lean.PersistentHashMap.forIn", erased = [0, 1, 2, 3], boxed, red_arg(x6, x7 borrowed, x8, x9), red_arg_boxed)]
pub fn for_in(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    inst: Monad<Obj>,
    map: &PMap,
    init: Obj,
    f: Obj,
) -> Obj {
    let mut pairs = Vec::new();
    collect_pairs(map.as_obj(), &mut pairs);
    for_in_from(&Dict::new(&inst), LArray::from_vec(pairs), 0, init, f)
}

/// The values of a node in `mapMAux`'s order: a collision node's values, an entries node's
/// entries left to right (a child node's values in place of its reference).
fn collect_values(n: &Obj, out: &mut Vec<Obj>) {
    let c = n.ctor().expect("a node");
    if c.tag() == 1 {
        out.extend(LArray::<Obj>::cast_ref(c.field(1)).iter().cloned());
        return;
    }
    for e in LArray::<Obj>::cast_ref(c.field(0)).iter() {
        if e.unbox() == Some(2) {
            continue;
        }
        let ec = e.ctor().expect("an entry");
        if ec.tag() == 0 {
            out.push(ec.field(1).clone());
        } else {
            collect_values(ec.field(0), out);
        }
    }
}

/// `n` with its values replaced, in `collect_values`' order, by the next of `vals`.
fn rebuild_values(n: &Obj, vals: &mut std::slice::Iter<'_, Obj>) -> Obj {
    fn next(vals: &mut std::slice::Iter<'_, Obj>) -> Obj {
        vals.next().expect("a mapped value").clone()
    }
    let c = n.ctor().expect("a node");
    if c.tag() == 1 {
        let vs: Vec<Obj> = LArray::<Obj>::cast_ref(c.field(1))
            .iter()
            .map(|_| next(vals))
            .collect();
        return Obj::new_ctor(1, [c.field(0).clone(), LArray::from_vec(vs).into_obj()], 0).finish();
    }
    let mut es = Vec::new();
    for e in LArray::<Obj>::cast_ref(c.field(0)).iter() {
        if e.unbox() == Some(2) {
            es.push(e.clone());
            continue;
        }
        let ec = e.ctor().expect("an entry");
        if ec.tag() == 0 {
            es.push(Obj::new_ctor(0, [ec.field(0).clone(), next(vals)], 0).finish());
        } else {
            es.push(Obj::new_ctor(1, [rebuild_values(ec.field(0), vals)], 0).finish());
        }
    }
    Obj::new_ctor(0, [LArray::from_vec(es).into_obj()], 0).finish()
}

/// `f items[i]` pushed onto `acc`; past the end, the map rebuilt from `acc` in its own shape.
fn map_m_from(d: &Dict, items: LArray<Obj>, i: usize, acc: LArray<Obj>, f: Obj, pm: Obj) -> Obj {
    let Some(x) = items.get(i).cloned() else {
        let vals: Vec<Obj> = acc.iter().cloned().collect();
        return d.pure(rebuild_values(&pm, &mut vals.iter()));
    };
    let r = Closure::cast_ref(&f).apply1(x);
    d.bind_with(
        r,
        vec![d.inst(), items.into_obj(), acc.into_obj(), f, pm],
        move |c, y| {
            let d = Dict::of(&c[0]);
            let acc = LArray::<Obj>::from_obj(c[2].take()).push(y);
            map_m_from(
                &d,
                LArray::from_obj(c[1].take()),
                i + 1,
                acc,
                c[3].take(),
                c[4].take(),
            )
        },
    )
}

/// `PersistentHashMap.mapM pm f`: `{ root := ← mapMAux f pm.root }`, the values mapped in
/// order and the map's shape kept.
#[lean_obj::lean_export("Lean.PersistentHashMap.mapM", erased = [0, 1, 2, 3], boxed, red_arg(x4, x7, x8))]
pub fn map_m(inst: Monad<Obj>, _beq: &BEq<Obj>, _hash: &Hashable<Obj>, pm: PMap, f: Obj) -> Obj {
    let mut vals = Vec::new();
    collect_values(pm.as_obj(), &mut vals);
    map_m_from(
        &Dict::new(&inst),
        LArray::from_vec(vals),
        0,
        LArray::new(),
        f,
        pm.into_obj(),
    )
}

lean_obj::import! {
    pap fn inst_for_in_lam_0_pap(inst: Obj) -> Closure =
        "l_Lean_PersistentHashMap_instForInProdOfMonad___redArg___lam__0___boxed" / 5;
}

/// `mapMAux f n` (src/Lean/Data/PersistentHashMap.lean:451): `mapM`'s traversal of a node, the
/// values mapped in its order (a collision node's values, an entries node's entries and children
/// depth first) and the node's shape kept. Compiled code outside Lean core calls it by symbol
/// (the oracle's refscan with Mathlib's references, Dec 12). Ported by elaborator core.
#[lean_obj::lean_export("Lean.PersistentHashMap.mapMAux", erased = [0, 1, 2, 3], red_arg(x4, x5, x6))]
pub fn map_m_aux(
    inst: Monad<Obj>,
    f: Obj,
    n: lean_types::lean::data::persistent_hash_map::Node<Obj, Obj>,
) -> Obj {
    let n = n.into_obj();
    let mut vals = Vec::new();
    collect_values(&n, &mut vals);
    map_m_from(
        &Dict::new(&inst),
        LArray::from_vec(vals),
        0,
        LArray::new(),
        f,
        n,
    )
}

/// `instance : ForIn m (PersistentHashMap α β) (α × β) := ⟨PersistentHashMap.forIn⟩` (the
/// one-field class is the native closure of its lambda over the monad).
#[lean_obj::lean_export("Lean.PersistentHashMap.instForInProdOfMonad", erased = [0, 1, 2], boxed, red_arg(x5))]
pub fn inst_for_in_prod_of_monad(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    inst: Monad<Obj>,
) -> lean_types::init::core::ForIn<Obj, PMap> {
    lean_types::init::core::ForIn::from_obj(inst_for_in_lam_0_pap(inst.into_obj()).into_obj())
}

/// `instForInProdOfMonad`'s `forIn := fun map init f => PersistentHashMap.forIn map init f`
/// (its `BEq`/`Hashable` are not consulted).
#[lean_obj::lean_export("Lean.PersistentHashMap.instForInProdOfMonad._redArg._lam_0", erased = [1], boxed)]
pub fn inst_for_in_lam_0(inst: Obj, map: &Obj, init: Obj, f: Obj) -> Obj {
    let beq = BEq::<Obj>::from_obj(Obj::boxed(0));
    let hash = Hashable::<Obj>::from_obj(Obj::boxed(0));
    for_in(
        &beq,
        &hash,
        Monad::from_obj(inst),
        PMap::cast_ref(map),
        init,
        f,
    )
}

// spec 016: the ports over any views of the keys and values
// (`<T0: Value, T1: Value>`), so callers holding typed maps call them directly; the implementations
// above work on `Obj`, the same objects (`lean_obj::retype` is no runtime work), and the export glue
// instantiates `Obj`. `empty` keeps `PersistentHashMap<Obj, Obj>`: its value type is in its result
// only, which the glue could not infer.

/// `PersistentHashMap.insert` ([`insert_obj`]).
#[lean_obj::lean_export("Lean.PersistentHashMap.insert", erased = [0, 1], red_arg(x2, x3, x4, x5, x6), types(x2 = "lean_types::init::prelude::BEq<lean_obj::Obj>", x3 = "lean_types::init::prelude::Hashable<lean_obj::Obj>", x4 = "lean_types::lean::data::persistent_hash_map::PersistentHashMap<lean_obj::Obj, lean_obj::Obj>", x5 = "lean_obj::Obj", x6 = "lean_obj::Obj"))]
pub fn insert<K: Value, V: Value>(
    beq: BEq<K>,
    hash: Hashable<K>,
    m: PersistentHashMap<K, V>,
    k: K,
    v: V,
) -> PersistentHashMap<K, V> {
    lean_obj::retype(insert_obj(
        lean_obj::retype(beq),
        lean_obj::retype(hash),
        lean_obj::retype(m),
        k.into_obj(),
        v.into_obj(),
    ))
}

/// `PersistentHashMap.find?` ([`find_q_obj`]).
#[lean_obj::lean_export("Lean.PersistentHashMap.find?", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5), red_arg_boxed, types(x2 = "lean_types::init::prelude::BEq<lean_obj::Obj>", x3 = "lean_types::init::prelude::Hashable<lean_obj::Obj>", x4 = "&lean_types::lean::data::persistent_hash_map::PersistentHashMap<lean_obj::Obj, lean_obj::Obj>", x5 = "lean_obj::Obj"))]
pub fn find_q<K: Value, V: Value>(
    beq: BEq<K>,
    hash: Hashable<K>,
    m: &PersistentHashMap<K, V>,
    k: K,
) -> LOption<V> {
    lean_obj::retype(find_q_obj(
        lean_obj::retype(beq),
        lean_obj::retype(hash),
        lean_obj::retype_ref(m),
        k.into_obj(),
    ))
}

/// `PersistentHashMap.toArray` ([`to_array_obj`]).
#[lean_obj::lean_export("Lean.PersistentHashMap.toArray", erased = [0, 1], boxed, red_arg(x4), types(x2 = "&lean_types::init::prelude::BEq<lean_obj::Obj>", x3 = "&lean_types::init::prelude::Hashable<lean_obj::Obj>", x4 = "lean_types::lean::data::persistent_hash_map::PersistentHashMap<lean_obj::Obj, lean_obj::Obj>"))]
pub fn to_array<K: Value, V: Value>(
    beq: &BEq<K>,
    hash: &Hashable<K>,
    m: PersistentHashMap<K, V>,
) -> LArray<Prod<K, V>> {
    lean_obj::retype(to_array_obj(
        lean_obj::retype_ref(beq),
        lean_obj::retype_ref(hash),
        lean_obj::retype(m),
    ))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_persistenthashmap_stats_tostring_0() -> lean_obj::closure::Closure = "l_Lean_PersistentHashMap_Stats_toString" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.PersistentHashMap.instToStringStats", module = "Lean.Data.PersistentHashMap")] pub c_l_lean_persistenthashmap_insttostringstats "Lean.PersistentHashMap.instToStringStats" = { obj(p_l_lean_persistenthashmap_stats_tostring_0()) } }
}
