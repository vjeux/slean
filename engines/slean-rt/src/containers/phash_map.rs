//! `Lean.PersistentHashMap` (Lean/Data/PersistentHashMap.lean).
//!
//! A map is its root node (`PersistentHashMap` has one field). A node is `entries es`
//! (constructor 0: an array of 32 entries) or `collision ks vs` (constructor 1: parallel arrays of
//! keys and values; the size proof is erased). An entry is `entry k v` (constructor 0), `ref node`
//! (constructor 1) or `null` (the scalar 2). A key's slot at depth `d` (from 1) is bits
//! `5(d-1) .. 5d` of its hash; collision nodes hold keys whose hashes agree on every bit used,
//! and below depth 7 they are never split. (A map made by hand may hold any keys anywhere, in nodes
//! of any length: a slot that is not there is Lean's `es[j]!` and `es.modify j`, spec 002 FR36.)

use crate::containers::key::{Key, KeyOps, Static};
use crate::containers::walked::Walk;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;

const SHIFT: u32 = 5;
const BRANCHING: usize = 32;
const MASK: u64 = 31;
const MAX_DEPTH: usize = 7;
const MAX_COLLISIONS: usize = 4;
/// `Entry.null`.
const NULL: usize = 2;

fn null() -> Obj {
    Obj::boxed(NULL)
}

/// `Entry.entry k v`.
fn entry(k: Obj, v: Obj) -> Obj {
    Obj::new_ctor(0, [k, v], 0).finish()
}

/// `Entry.ref n`.
fn entry_ref(n: Obj) -> Obj {
    Obj::new_ctor(1, [n], 0).finish()
}

/// `mkEmptyEntries`: an entries node of 32 nulls.
pub(crate) fn empty_entries() -> Obj {
    Obj::new_ctor(0, [LArray::replicate(BRANCHING, null()).into_obj()], 0).finish()
}

/// `PersistentHashMap.empty` (and `PersistentHashSet.empty`, the same object: a set is its map):
/// a closed term in compiled Lean, so one shared object, which an insert copies (as it copies
/// Lean's); built once here instead of a 32-entry node at every call. A placeholder such as
/// `std::mem::replace(&mut s, PersistentHashSet::empty())` then allocates nothing.
pub(crate) fn shared_empty() -> Obj {
    static EMPTY: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(empty_entries);
    EMPTY.get().clone()
}

/// A node, fields borrowed.
enum NodeRef<'a> {
    Entries(&'a LArray<Obj>),
    Collision(&'a LArray<Obj>, &'a LArray<Obj>),
}

/// Always inlined into the walks, like [`entry_ref_of`]: one constructor read and one field-count
/// test per node, the panics out of line.
#[inline(always)]
fn node(n: &Obj) -> NodeRef<'_> {
    match n.ctor() {
        Some(c) => match (c.tag(), c.fields()) {
            // (more than Lean's fields: spec 016 FR18; a root's store of slean's, spec 003 FR27)
            (0, [es, ..]) => NodeRef::Entries(LArray::cast_ref(es)),
            (1, [ks, vs, ..]) => NodeRef::Collision(LArray::cast_ref(ks), LArray::cast_ref(vs)),
            _ => not_a_node(n),
        },
        None => not_a_node(n),
    }
}

#[cold]
#[inline(never)]
fn not_a_node(n: &Obj) -> ! {
    panic!("PersistentHashMap: not a node: {n:?}")
}

/// An entry, fields borrowed.
enum EntryRef<'a> {
    Null,
    Entry(&'a Obj, &'a Obj),
    Ref(&'a Obj),
}

/// Always inlined into the walks (a lookup reads one entry per level): the constructor read and
/// one field-count test, the panics out of line.
#[inline(always)]
fn entry_ref_of(e: &Obj) -> EntryRef<'_> {
    if e.unbox() == Some(NULL) {
        return EntryRef::Null;
    }
    match e.ctor() {
        Some(c) => match (c.tag(), c.fields()) {
            (0, [k, v, ..]) => EntryRef::Entry(k, v),
            (1, [n, ..]) => EntryRef::Ref(n),
            _ => not_an_entry(e),
        },
        None => not_an_entry(e),
    }
}

#[cold]
#[inline(never)]
fn not_an_entry(e: &Obj) -> ! {
    panic!("PersistentHashMap: not an entry: {e:?}")
}

/// Element `i` of an array of objects (in bounds by the node's invariants).
fn at(a: &LArray<Obj>, i: usize) -> &Obj {
    a.get(i).expect("index in bounds")
}

/// The slot of hash `h` in an entries node (`mod2Shift h shift`).
fn slot(h: u64) -> usize {
    (h & MASK) as usize
}

/// `es[j]!` for a slot `j` the node does not have: Lean's panic, and `Entry.null`.
#[cold]
fn no_slot() {
    lean_obj::lean_h::panic_fn_borrowed(&null(), LString::new("Error: index out of bounds"));
}

/// `div2Shift (hash k) (shift * (depth - 1))`, in `USize`s.
fn hash_at(ops: &impl KeyOps, k: &Obj, depth: usize) -> u64 {
    let by = (SHIFT as usize).wrapping_mul(depth.wrapping_sub(1));
    ops.hash(k).wrapping_shr(by as u32)
}

/// Whether the entries node `n` has the slot of `h`.
fn has_slot(n: &Obj, h: u64) -> bool {
    matches!(node(n), NodeRef::Entries(es) if slot(h) < es.len())
}

/// `findEntryAux`: the stored key and value of `k` under node `n`.
fn find_entry_aux<'a>(
    ops: &impl KeyOps,
    n: &'a Obj,
    h: u64,
    k: &Obj,
) -> Option<(&'a Obj, &'a Obj)> {
    find_entry_by(n, h, |stored| ops.eq(k, stored))
}

/// `findEntryAux` for the key with the hash `h` that `is` one of the stored ones.
fn find_entry_by<'a>(
    mut n: &'a Obj,
    mut h: u64,
    mut is: impl FnMut(&Obj) -> bool,
) -> Option<(&'a Obj, &'a Obj)> {
    loop {
        match node(n) {
            NodeRef::Entries(es) => {
                let Some(e) = es.get(slot(h)) else {
                    no_slot();
                    return None;
                };
                match entry_ref_of(e) {
                    EntryRef::Null => return None,
                    EntryRef::Ref(child) => {
                        n = child;
                        h >>= SHIFT;
                    }
                    EntryRef::Entry(k, v) => return is(k).then_some((k, v)),
                }
            }
            NodeRef::Collision(ks, vs) => {
                let i = (0..ks.len()).find(|&i| is(at(ks, i)))?;
                return Some((ks.get(i)?, vs.get(i)?));
            }
        }
    }
}

/// `insertAtCollisionNode n k v`: replaces the key and value of `k`, or appends them.
fn insert_at_collision(ops: &impl KeyOps, mut n: Obj, k: Obj, v: Obj) -> Obj {
    {
        let mut c = n.make_mut().expect("a collision node");
        let mut ks = LArray::<Obj>::from_obj(c.take(0));
        let mut vs = LArray::<Obj>::from_obj(c.take(1));
        match (0..ks.len()).find(|&i| ops.eq(&k, at(&ks, i))) {
            Some(i) => {
                ks = ks.set(i, k);
                vs = vs.set(i, v);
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

/// `mkCollisionNode k₁ v₁ k₂ v₂`.
fn collision(k1: Obj, v1: Obj, k2: Obj, v2: Obj) -> Obj {
    let ks = LArray::from_vec(vec![k1, k2]);
    let vs = LArray::from_vec(vec![v1, v2]);
    Obj::new_ctor(1, [ks.into_obj(), vs.into_obj()], 0).finish()
}

/// `insertAux n h depth k v`, all owned.
pub fn insert_aux(ops: &impl KeyOps, mut n: Obj, h: u64, depth: usize, k: Obj, v: Obj) -> Obj {
    if n.tag() == Some(1) {
        let n = insert_at_collision(ops, n, k, v);
        let pairs: Vec<(Obj, Obj)> = match node(&n) {
            NodeRef::Collision(ks, _) if depth >= MAX_DEPTH || ks.len() < MAX_COLLISIONS => {
                Vec::new()
            }
            NodeRef::Collision(ks, vs) => ks.iter().cloned().zip(vs.iter().cloned()).collect(),
            NodeRef::Entries(_) => unreachable!("a collision node"),
        };
        if pairs.is_empty() {
            return n;
        }
        // `traverse`: the pairs move into a fresh entries node at the same depth.
        drop(n);
        let mut entries = empty_entries();
        for (k, v) in pairs {
            let h = hash_at(ops, &k, depth);
            entries = insert_aux(ops, entries, h, depth, k, v);
        }
        return entries;
    }
    if !has_slot(&n, h) {
        return n;
    }
    {
        let mut c = n.make_mut().expect("an entries node");
        let mut es = LArray::<Obj>::from_obj(c.take(0));
        {
            let mut a = es.make_mut();
            let j = slot(h);
            let mut e = a.take(j);
            enum Kind {
                Null,
                Ref,
                Same,
                Other,
            }
            let kind = match entry_ref_of(&e) {
                EntryRef::Null => Kind::Null,
                EntryRef::Ref(_) => Kind::Ref,
                EntryRef::Entry(k2, _) if ops.eq(&k, k2) => Kind::Same,
                EntryRef::Entry(..) => Kind::Other,
            };
            let e = match kind {
                Kind::Null => entry(k, v),
                Kind::Ref => {
                    {
                        let mut r = e.make_mut().expect("a ref entry");
                        let child = r.take(0);
                        r.set(
                            0,
                            insert_aux(ops, child, h >> SHIFT, depth.wrapping_add(1), k, v),
                        );
                    }
                    e
                }
                Kind::Same => {
                    {
                        let mut r = e.make_mut().expect("an entry");
                        r.set(0, k);
                        r.set(1, v);
                    }
                    e
                }
                Kind::Other => {
                    let (k2, v2) = {
                        let mut r = e.make_mut().expect("an entry");
                        (r.take(0), r.take(1))
                    };
                    entry_ref(collision(k2, v2, k, v))
                }
            };
            a.set(j, e);
        }
        c.set(0, es.into_obj());
    }
    n
}

/// `alterAux f n h depth k`: `f` gets the value of `k` (or `none`) and gives its new value (or
/// `none` to remove it). In a collision node a found key is removed and, when `f` keeps a value,
/// appended with the new key; a matching entry gets the new key; a child left with one entry is
/// collapsed into it.
fn alter_aux(
    ops: &impl KeyOps,
    mut n: Obj,
    h: u64,
    depth: usize,
    k: Obj,
    f: impl FnOnce(Option<Obj>) -> Option<Obj>,
) -> Obj {
    if n.tag() == Some(1) {
        // `keys.finIdxOf? k`: the stored key on the left.
        let idx = match node(&n) {
            NodeRef::Collision(ks, _) => (0..ks.len()).find(|&i| ops.eq(at(ks, i), &k)),
            NodeRef::Entries(_) => unreachable!("a collision node"),
        };
        let Some(i) = idx else {
            return match f(None) {
                Some(v) => insert_aux(ops, n, h, depth, k, v),
                None => n,
            };
        };
        {
            let mut c = n.make_mut().expect("a collision node");
            let ks = LArray::<Obj>::from_obj(c.take(0));
            let mut vs = LArray::<Obj>::from_obj(c.take(1));
            let old = vs.make_mut().take(i);
            let mut ks = erase_idx(ks, i);
            let mut vs = erase_idx(vs, i);
            if let Some(v) = f(Some(old)) {
                ks = ks.push(k);
                vs = vs.push(v);
            }
            c.set(0, ks.into_obj());
            c.set(1, vs.into_obj());
        }
        return n;
    }
    if !has_slot(&n, h) {
        return n;
    }
    {
        let mut c = n.make_mut().expect("an entries node");
        let mut es = LArray::<Obj>::from_obj(c.take(0));
        {
            let mut a = es.make_mut();
            let j = slot(h);
            let mut e = a.take(j);
            enum Kind {
                Null,
                Ref,
                Same,
                Other,
            }
            let kind = match entry_ref_of(&e) {
                EntryRef::Null => Kind::Null,
                EntryRef::Ref(_) => Kind::Ref,
                EntryRef::Entry(k2, _) if ops.eq(&k, k2) => Kind::Same,
                EntryRef::Entry(..) => Kind::Other,
            };
            let e = match kind {
                Kind::Null => match f(None) {
                    Some(v) => entry(k, v),
                    None => null(),
                },
                Kind::Same => {
                    let old = {
                        let mut r = e.make_mut().expect("an entry");
                        drop(r.take(0));
                        r.take(1)
                    };
                    match f(Some(old)) {
                        Some(v) => {
                            {
                                let mut r = e.make_mut().expect("an entry");
                                r.set(0, k);
                                r.set(1, v);
                            }
                            e
                        }
                        None => null(),
                    }
                }
                Kind::Other => match f(None) {
                    Some(v) => {
                        let (k2, v2) = {
                            let mut r = e.make_mut().expect("an entry");
                            (r.take(0), r.take(1))
                        };
                        entry_ref(collision(k2, v2, k, v))
                    }
                    None => e,
                },
                Kind::Ref => {
                    let child = e.make_mut().expect("a ref entry").take(0);
                    let child = alter_aux(ops, child, h >> SHIFT, depth.wrapping_add(1), k, f);
                    let unary = is_unary(&child).map(|(k, v)| (k.clone(), v.clone()));
                    match unary {
                        Some((k, v)) => entry(k, v),
                        None => {
                            e.make_mut().expect("a ref entry").set(0, child);
                            e
                        }
                    }
                }
            };
            a.set(j, e);
        }
        c.set(0, es.into_obj());
    }
    n
}

pub(crate) fn alter_obj<K: Key>(
    root: Obj,
    k: K,
    f: impl FnOnce(Option<Obj>) -> Option<Obj>,
) -> Obj {
    let h = k.key_hash();
    alter_aux(&Static::<K>::OPS, root, h, 1, k.into_obj(), f)
}

/// `isUnaryNode n`: the only pair of a node holding exactly one entry and no child nodes.
fn is_unary(n: &Obj) -> Option<(&Obj, &Obj)> {
    match node(n) {
        NodeRef::Entries(es) => {
            let mut acc = None;
            for e in es.iter() {
                match entry_ref_of(e) {
                    EntryRef::Null => {}
                    EntryRef::Ref(_) => return None,
                    EntryRef::Entry(k, v) => {
                        if acc.is_some() {
                            return None;
                        }
                        acc = Some((k, v));
                    }
                }
            }
            acc
        }
        NodeRef::Collision(ks, vs) => (ks.len() == 1).then(|| (at(ks, 0), at(vs, 0))),
    }
}

/// `a.eraseIdx i` (in place when exclusive): the later elements move down by one.
fn erase_idx(mut a: LArray<Obj>, i: usize) -> LArray<Obj> {
    {
        let mut m = a.make_mut();
        let n = m.len();
        let removed = m.take(i);
        for p in i..n - 1 {
            let x = m.take(p + 1);
            m.set(p, x);
        }
        m.pop();
        drop(removed);
    }
    a
}

/// `eraseAux n h k`.
fn erase_aux(ops: &impl KeyOps, mut n: Obj, h: u64, k: &Obj) -> Obj {
    enum Step {
        Keep,
        Clear(usize),
        Descend(usize),
        Remove(usize),
    }
    let step = match node(&n) {
        NodeRef::Collision(ks, _) => {
            // `keys.finIdxOf? k`: the stored key on the left.
            match (0..ks.len()).find(|&i| ops.eq(at(ks, i), k)) {
                Some(i) => Step::Remove(i),
                None => Step::Keep,
            }
        }
        NodeRef::Entries(es) => {
            let j = slot(h);
            let e = es.get(j).map(entry_ref_of).unwrap_or_else(|| {
                no_slot();
                EntryRef::Null
            });
            match e {
                EntryRef::Null => Step::Keep,
                EntryRef::Entry(k2, _) => {
                    if ops.eq(k, k2) {
                        Step::Clear(j)
                    } else {
                        Step::Keep
                    }
                }
                EntryRef::Ref(_) => Step::Descend(j),
            }
        }
    };
    match step {
        Step::Keep => {}
        Step::Remove(i) => {
            let mut c = n.make_mut().expect("a collision node");
            let ks = erase_idx(LArray::from_obj(c.take(0)), i);
            let vs = erase_idx(LArray::from_obj(c.take(1)), i);
            c.set(0, ks.into_obj());
            c.set(1, vs.into_obj());
        }
        Step::Clear(j) => {
            let mut c = n.make_mut().expect("an entries node");
            let es = LArray::<Obj>::from_obj(c.take(0)).set(j, null());
            c.set(0, es.into_obj());
        }
        Step::Descend(j) => {
            let mut c = n.make_mut().expect("an entries node");
            let mut es = LArray::<Obj>::from_obj(c.take(0));
            {
                let mut a = es.make_mut();
                let mut e = a.take(j);
                let child = {
                    let mut r = e.make_mut().expect("a ref entry");
                    r.take(0)
                };
                let child = erase_aux(ops, child, h >> SHIFT, k);
                let unary = is_unary(&child).map(|(k, v)| (k.clone(), v.clone()));
                let e = match unary {
                    Some((k, v)) => entry(k, v),
                    None => {
                        e.make_mut().expect("a ref entry").set(0, child);
                        e
                    }
                };
                a.set(j, e);
            }
            c.set(0, es.into_obj());
        }
    }
    n
}

/// `foldlMAux` in `Id`: entries in slot order (children recursively), collision pairs in order.
pub(crate) fn foldl_aux<K: Value, V: Value, A>(
    n: &Obj,
    mut acc: A,
    f: &mut impl FnMut(A, &K, &V) -> A,
) -> A {
    match node(n) {
        NodeRef::Collision(ks, vs) => {
            for (k, v) in ks.iter().zip(vs.iter()) {
                acc = f(acc, K::cast_ref(k), V::cast_ref(v));
            }
        }
        NodeRef::Entries(es) => {
            for e in es.iter() {
                acc = match entry_ref_of(e) {
                    EntryRef::Null => acc,
                    EntryRef::Entry(k, v) => f(acc, K::cast_ref(k), V::cast_ref(v)),
                    EntryRef::Ref(child) => foldl_aux(child, acc, f),
                };
            }
        }
    }
    acc
}

/// `f` on the entries of `new` that aren't in `old` as they are, and maybe on some that are: where `new` was made from `old`, what the
/// two share isn't looked at.
fn added_aux<K: Value, V: Value>(old: &Obj, new: &Obj, f: &mut impl FnMut(&K, &V)) {
    if old.ptr_eq(new) {
        return;
    }
    let (NodeRef::Entries(before), NodeRef::Entries(es)) = (node(old), node(new)) else {
        return foldl_aux(new, (), &mut |(), k, v| f(k, v));
    };
    for (i, e) in es.iter().enumerate() {
        let was = before.get(i);
        if was.is_some_and(|was| was.ptr_eq(e)) {
            continue;
        }
        match (entry_ref_of(e), was.map(entry_ref_of)) {
            (EntryRef::Null, _) => {}
            (EntryRef::Entry(k, v), _) => f(K::cast_ref(k), V::cast_ref(v)),
            (EntryRef::Ref(n), Some(EntryRef::Ref(was))) => added_aux(was, n, f),
            (EntryRef::Ref(n), _) => foldl_aux(n, (), &mut |(), k, v| f(k, v)),
        }
    }
}

/// `Node.isEmpty`.
fn is_empty_node(n: &Obj) -> bool {
    match node(n) {
        NodeRef::Collision(..) => false,
        NodeRef::Entries(es) => es.iter().all(|e| match entry_ref_of(e) {
            EntryRef::Entry(..) => false,
            EntryRef::Ref(child) => is_empty_node(child),
            EntryRef::Null => true,
        }),
    }
}

pub(crate) fn find_entry_obj<'a, K: Key>(root: &'a Obj, k: &K) -> Option<(&'a Obj, &'a Obj)> {
    find_entry_aux(&Static::<K>::OPS, root, k.key_hash(), k.as_obj())
}

pub(crate) fn insert_obj<K: Key>(root: Obj, k: K, v: Obj) -> Obj {
    let h = k.key_hash();
    insert_aux(&Static::<K>::OPS, root, h, 1, k.into_obj(), v)
}

/// The keys of a map that a new one is put into: its hash says where, and it's none of the others.
struct AllOthers<K>(Static<K>);

impl<K: Key> KeyOps for AllOthers<K> {
    fn hash(&self, k: &Obj) -> u64 {
        self.0.hash(k)
    }
    fn eq(&self, _: &Obj, _: &Obj) -> bool {
        false
    }
}

/// Where a key stands among those that a map got: which insert was the one that it's there by ([`exchanged`]).
pub type Turn = (u32, u32);

/// What becomes of a key ([`exchanged`]).
pub struct Change {
    pub hash: u64,
    pub key: Obj,
    pub turn: Turn,
    /// Its value, or none if the map has no such key any more.
    pub value: Option<Obj>,
}

/// The digits of a hash, that of the first node first.
fn digits(h: u64) -> u64 {
    (0..MAX_DEPTH as u32).fold(0, |all, d| all << SHIFT | (h >> (SHIFT * d) & MASK))
}

/// spec 012 FR5: the map `old` with these `changes`: the one that Lean's inserts of the keys that are there then make, one after the other.
///
/// Where nothing is taken out, a node is what its keys say, whenever each of them came: one key is an entry; two or three are a collision
/// node, in the order of their turns; more are a node of entries, down to the depth where nodes aren't split any more. So every node that
/// no changed key goes through is `old`'s own. `known` says the hash and the turn of a key of `old`'s that isn't among the changes.
pub fn exchanged(
    old: &Obj,
    mut changes: Vec<Change>,
    eq: &dyn Fn(&Obj, &Obj) -> bool,
    known: &dyn Fn(&Obj) -> (u64, Turn),
) -> Obj {
    if changes.is_empty() {
        return old.clone();
    }
    // order: keys with the same digits are put in the order of their turns, each once
    changes.sort_unstable_by_key(|c| digits(c.hash));
    Exchange { eq, known }.entries(old, &changes, 1)
}

/// The empty map.
pub fn empty_map() -> Obj {
    shared_empty()
}

/// The value of the key with the hash `h` that `is` one of the map's.
pub fn find_by(root: &Obj, h: u64, is: impl FnMut(&Obj) -> bool) -> Option<&Obj> {
    find_entry_by(root, h, is).map(|(_, v)| v)
}

/// For each first two digits of a hash whether the keys with these stand in one list, in the first two nodes of the map. (Others that share a
/// list have three digits in common, or more.)
pub fn lists_at_the_top(root: &Obj) -> Vec<bool> {
    let mut lists = vec![false; BRANCHING * BRANCHING];
    let is_list = |e: &Obj| matches!(entry_ref_of(e), EntryRef::Ref(n) if n.tag() == Some(1));
    let NodeRef::Entries(es) = node(root) else {
        return vec![true; lists.len()];
    };
    for (first, e) in es.iter().enumerate() {
        let below = match entry_ref_of(e) {
            EntryRef::Ref(n) => match node(n) {
                NodeRef::Entries(es) => Some(es),
                NodeRef::Collision(..) => None,
            },
            _ => continue,
        };
        for second in 0..BRANCHING {
            let here = below.is_none_or(|es| is_list(at(es, second)));
            lists[second << SHIFT | first] = here;
        }
    }
    lists
}

struct Exchange<'a> {
    eq: &'a dyn Fn(&Obj, &Obj) -> bool,
    known: &'a dyn Fn(&Obj) -> (u64, Turn),
}

impl Exchange<'_> {
    /// The node of entries `old`, at `depth`, with these changes.
    fn entries(&self, old: &Obj, mut changes: &[Change], depth: usize) -> Obj {
        let NodeRef::Entries(es) = node(old) else {
            unreachable!("a node of entries");
        };
        let shift = SHIFT * (depth as u32 - 1);
        let mut slots = es.as_slice().to_vec();
        while let Some(first) = changes.first() {
            let j = slot(first.hash >> shift);
            let here = |c: &&Change| slot(c.hash >> shift) == j;
            let (its, others) = changes.split_at(changes.iter().take_while(here).count());
            slots[j] = self.slot(&slots[j], its, depth + 1);
            changes = others;
        }
        Obj::new_ctor(0, [LArray::from_vec(slots).into_obj()], 0).finish()
    }

    /// The slot `old` with these changes. A node below it is at `depth`.
    fn slot(&self, old: &Obj, changes: &[Change], depth: usize) -> Obj {
        let split = |n: usize| n >= MAX_COLLISIONS && depth < MAX_DEPTH;
        let new = |c: &Change| Change {
            hash: c.hash,
            key: c.key.clone(),
            turn: c.turn,
            value: c.value.clone(),
        };
        let mut items: Vec<Change> = Vec::new();
        let mut there = |k: &Obj, v: &Obj| {
            if let Some(c) = changes.iter().find(|c| (self.eq)(&c.key, k)) {
                return items.extend(c.value.is_some().then(|| new(c)));
            }
            let (hash, turn) = (self.known)(k);
            let (key, value) = (k.clone(), Some(v.clone()));
            items.push(Change {
                hash,
                key,
                turn,
                value,
            });
        };
        match entry_ref_of(old) {
            EntryRef::Null if split(changes.len()) && changes.iter().all(|c| c.value.is_some()) => {
                return entry_ref(self.entries(&shared_empty(), changes, depth));
            }
            EntryRef::Null => {}
            EntryRef::Entry(k, v) => there(k, v),
            EntryRef::Ref(n) if n.tag() == Some(0) => {
                let made = self.entries(n, changes, depth);
                if !has_few(&made) {
                    return entry_ref(made);
                }
                // (few are left, and those are a list)
                foldl_aux(&made, (), &mut |(), k: &Obj, v: &Obj| there(k, v));
                return self.list(items);
            }
            EntryRef::Ref(n) => foldl_aux(n, (), &mut |(), k: &Obj, v: &Obj| there(k, v)),
        }
        let is_there =
            |c: &Change, items: &[Change]| items.iter().any(|i| (self.eq)(&i.key, &c.key));
        for c in changes.iter().filter(|c| c.value.is_some()) {
            if !is_there(c, &items) {
                items.push(new(c));
            }
        }
        if split(items.len()) {
            // order: as in `exchanged`
            items.sort_unstable_by_key(|c| digits(c.hash));
            return entry_ref(self.entries(&shared_empty(), &items, depth));
        }
        self.list(items)
    }

    /// The slot with these keys alone, each with a value.
    fn list(&self, mut items: Vec<Change>) -> Obj {
        // order: no two keys have one turn
        items.sort_unstable_by_key(|c| c.turn);
        let pair = |c: Change| Some((c.key, c.value?));
        let (mut ks, mut vs): (Vec<Obj>, Vec<Obj>) = items.into_iter().filter_map(pair).unzip();
        match ks.len() {
            0 => null(),
            1 => entry(ks.swap_remove(0), vs.swap_remove(0)),
            _ => {
                let arrays = [ks, vs].map(|a| LArray::from_vec(a).into_obj());
                entry_ref(Obj::new_ctor(1, arrays, 0).finish())
            }
        }
    }
}

/// Whether the node of entries `n` has so few keys that Lean's inserts leave a list of them.
fn has_few(n: &Obj) -> bool {
    let NodeRef::Entries(es) = node(n) else {
        return true;
    };
    let keys = |e: &Obj| match entry_ref_of(e) {
        EntryRef::Null => 0,
        EntryRef::Entry(..) => 1,
        EntryRef::Ref(n) => match node(n) {
            NodeRef::Collision(ks, _) => ks.len(),
            NodeRef::Entries(_) => MAX_COLLISIONS,
        },
    };
    let add = |n: usize, e: &Obj| (n + keys(e) < MAX_COLLISIONS).then(|| n + keys(e));
    es.iter().try_fold(0, add).is_some()
}

pub(crate) fn erase_obj<K: Key>(root: Obj, k: &K) -> Obj {
    erase_aux(&Static::<K>::OPS, root, k.key_hash(), k.as_obj())
}

/// `m.foldl f init` over the map object `root`, for a key type without a [`Key`] instance here
/// (keys and values seen through [`Value`]).
pub fn foldl_obj<K: Value, V: Value, A>(root: &Obj, init: A, f: impl FnMut(A, &K, &V) -> A) -> A {
    foldl_aux(root, init, &mut Walk::begins().of(f))
}

fn added_walk<K: Value, V: Value>(old: &Obj, new: &Obj, walk: Walk, mut f: impl FnMut(&K, &V)) {
    added_aux(old, new, &mut |k: &K, v: &V| {
        walk.meets(k.as_obj());
        f(k, v)
    })
}

pub(crate) fn is_empty_obj(root: &Obj) -> bool {
    is_empty_node(root)
}

/// `Lean.PersistentHashMap K V` operations (Lean/Data/PersistentHashMap.lean).
pub trait PersistentHashMapExt<K: Key, V: Value>: Sized {
    /// `{}`: an entries root of 32 nulls.
    fn empty() -> Self;
    /// `m.isEmpty`.
    fn is_empty(&self) -> bool;
    /// `m.find? k`.
    fn find(&self, k: &K) -> Option<&V>;
    /// `m.find? k` for a `k` that nobody made: its hash is `h`, and `is` tells it from the others.
    fn find_by(&self, h: u64, is: impl FnMut(&K) -> bool) -> Option<&V>;
    /// `m.findEntry? k`: the stored key and its value.
    fn find_entry(&self, k: &K) -> Option<(&K, &V)>;
    /// `m.contains k`.
    fn contains(&self, k: &K) -> bool;
    /// `m.insert k v` (in place where `m`'s cells are exclusive).
    fn insert(self, k: K, v: V) -> Self;
    /// `m.insert k v` for a `k` that `m` doesn't have: it isn't compared with the ones that `m` has.
    fn insert_new(self, k: K, v: V) -> Self;
    /// `m.erase k` (in place where `m`'s cells are exclusive).
    fn erase(self, k: &K) -> Self;
    /// `m.foldl f init`, in Lean's order.
    fn foldl<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A;
    /// The same, where what comes of it is the same in any order: a `// order: …` comment says why (spec 043 FR38).
    fn foldl_in_any_order<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A;
    /// `f` on what `m` has and `old`, which it was made from, had not or had otherwise, in the time that it takes to walk that:
    /// each such entry, and maybe one that's the same.
    fn added_since(&self, old: &Self, f: impl FnMut(&K, &V));
    /// The same, where what comes of it is the same in any order: a `// order: …` comment says why (spec 043 FR38).
    fn added_since_in_any_order(&self, old: &Self, f: impl FnMut(&K, &V));
    /// `m.alter k f`: `f` gets the value of `k` (or `None`) and gives its new value (or `None` to
    /// remove it).
    fn alter(self, k: K, f: impl FnOnce(Option<V>) -> Option<V>) -> Self;
}

impl<K: Key, V: Value> PersistentHashMapExt<K, V> for PersistentHashMap<K, V> {
    fn empty() -> Self {
        Self::from_obj(shared_empty())
    }
    fn is_empty(&self) -> bool {
        is_empty_obj(self.obj())
    }
    fn find(&self, k: &K) -> Option<&V> {
        find_entry_obj(self.obj(), k).map(|(_, v)| V::cast_ref(v))
    }
    #[inline]
    fn find_by(&self, h: u64, mut is: impl FnMut(&K) -> bool) -> Option<&V> {
        let found = find_entry_by(self.obj(), h, |k| is(K::cast_ref(k)));
        found.map(|(_, v)| V::cast_ref(v))
    }
    fn find_entry(&self, k: &K) -> Option<(&K, &V)> {
        find_entry_obj(self.obj(), k).map(|(k, v)| (K::cast_ref(k), V::cast_ref(v)))
    }
    fn contains(&self, k: &K) -> bool {
        find_entry_obj(self.obj(), k).is_some()
    }
    fn insert(self, k: K, v: V) -> Self {
        Self::from_obj(insert_obj(self.into_obj(), k, v.into_obj()))
    }
    fn insert_new(self, k: K, v: V) -> Self {
        let (h, ops) = (k.key_hash(), AllOthers(Static::<K>::OPS));
        Self::from_obj(insert_aux(
            &ops,
            self.into_obj(),
            h,
            1,
            k.into_obj(),
            v.into_obj(),
        ))
    }
    fn erase(self, k: &K) -> Self {
        Self::from_obj(erase_obj(self.into_obj(), k))
    }
    #[inline]
    fn foldl<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A {
        foldl_obj(self.obj(), init, f)
    }
    #[inline]
    fn foldl_in_any_order<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A {
        foldl_aux(self.obj(), init, &mut Walk::begins_in_any_order().of(f))
    }
    #[inline]
    fn added_since(&self, old: &Self, f: impl FnMut(&K, &V)) {
        added_walk(old.obj(), self.obj(), Walk::begins(), f)
    }
    #[inline]
    fn added_since_in_any_order(&self, old: &Self, f: impl FnMut(&K, &V)) {
        added_walk(old.obj(), self.obj(), Walk::begins_in_any_order(), f)
    }
    #[inline]
    fn alter(self, k: K, f: impl FnOnce(Option<V>) -> Option<V>) -> Self {
        Self::from_obj(alter_obj(self.into_obj(), k, |o: Option<Obj>| {
            f(o.map(V::from_obj)).map(V::into_obj)
        }))
    }
}

/// The algorithms on raw nodes, for ports of `Lean.PersistentHashMap`'s generic declarations,
/// whose keys hash and compare through the instances they receive ([`crate::containers::key::Instances`]).
pub mod raw {
    use super::*;

    pub const SHIFT: u32 = super::SHIFT;
    pub const BRANCHING: usize = super::BRANCHING;
    pub const MAX_DEPTH: usize = super::MAX_DEPTH;
    pub const MAX_COLLISIONS: usize = super::MAX_COLLISIONS;

    /// `mkEmptyEntries`: an entries node of 32 nulls.
    pub fn mk_empty_entries() -> Obj {
        empty_entries()
    }
    /// `mkEmptyEntriesArray`: 32 nulls.
    pub fn mk_empty_entries_array() -> LArray<Obj> {
        LArray::replicate(BRANCHING, null())
    }
    /// `mkCollisionNode k₁ v₁ k₂ v₂`.
    pub fn mk_collision_node(k1: Obj, v1: Obj, k2: Obj, v2: Obj) -> Obj {
        collision(k1, v1, k2, v2)
    }
    /// `insertAux n h depth k v`.
    pub use super::insert_aux;
    /// `insertAtCollisionNode n k v`.
    pub fn insert_at_collision_node(ops: &impl KeyOps, n: Obj, k: Obj, v: Obj) -> Obj {
        insert_at_collision(ops, n, k, v)
    }
    /// `findEntryAux n h k`: the stored key and its value.
    pub fn find_entry_aux<'a>(
        ops: &impl KeyOps,
        n: &'a Obj,
        h: u64,
        k: &Obj,
    ) -> Option<(&'a Obj, &'a Obj)> {
        super::find_entry_aux(ops, n, h, k)
    }
    /// `eraseAux n h k`.
    pub fn erase_aux(ops: &impl KeyOps, n: Obj, h: u64, k: &Obj) -> Obj {
        super::erase_aux(ops, n, h, k)
    }
    /// `alterAux f n h depth k`.
    pub fn alter_aux(
        ops: &impl KeyOps,
        n: Obj,
        h: u64,
        depth: usize,
        k: Obj,
        f: impl FnOnce(Option<Obj>) -> Option<Obj>,
    ) -> Obj {
        super::alter_aux(ops, n, h, depth, k, f)
    }
    /// In which order a walk over a map meets the things that its keys stand for, each once, whatever the hashes are of the `others` keys that the map has beside
    /// `items` (spec 043 FR38). `items` are the keys whose hashes are known, each with its hash, when it came into the map, and the things that it stands for,
    /// in their order. `None` where the order depends on the others: a slot with fewer than [`MAX_COLLISIONS`] keys has them as they came, one with more by their
    /// next digits. (No key was ever taken out.)
    pub fn order_whatever_else(items: &[(u64, u64, Vec<u64>)], others: usize) -> Option<Vec<u64>> {
        type Item<'a> = &'a (u64, u64, Vec<u64>);
        fn once(all: impl Iterator<Item = u64>) -> Vec<u64> {
            let mut out = Vec::new();
            all.for_each(|x| {
                if !out.contains(&x) {
                    out.push(x);
                }
            });
            out
        }
        // (`depth`: a slot's of the root is 2)
        fn split(items: &[Item<'_>], others: usize, depth: usize) -> Option<Vec<u64>> {
            let mut all = Vec::new();
            for digit in 0..BRANCHING as u64 {
                let in_it = |x: &&Item<'_>| (x.0 >> (SHIFT as usize * (depth - 1))) & MASK == digit;
                all.extend(slot(
                    items.iter().filter(in_it).copied().collect(),
                    others,
                    depth + 1,
                )?);
            }
            Some(once(all.into_iter()))
        }
        fn slot(mut its: Vec<Item<'_>>, others: usize, depth: usize) -> Option<Vec<u64>> {
            // order: no two keys came at one time
            its.sort_unstable_by_key(|x| x.1);
            let as_they_came = once(its.iter().flat_map(|x| x.2.iter().copied()));
            if as_they_came.len() < 2 || its.len() + others < MAX_COLLISIONS || depth >= MAX_DEPTH {
                return Some(as_they_came);
            }
            let by_digits = split(&its, others, depth)?;
            let is_split = its.len() >= MAX_COLLISIONS;
            (is_split || by_digits == as_they_came).then_some(by_digits)
        }
        split(&items.iter().collect::<Vec<_>>(), others, 1)
    }
    /// `isUnaryNode n`: the pair of a node holding exactly one entry and no child.
    pub fn is_unary_node(n: &Obj) -> Option<(&Obj, &Obj)> {
        is_unary(n)
    }
    /// `Node.isEmpty`.
    pub fn node_is_empty(n: &Obj) -> bool {
        is_empty_node(n)
    }
    /// `foldlMAux` in `Id`: entries in slot order, children recursively, collision pairs in order.
    pub fn foldl<A>(n: &Obj, init: A, mut f: impl FnMut(A, &Obj, &Obj) -> A) -> A {
        super::foldl_obj::<Obj, Obj, A>(n, init, &mut f)
    }
    /// The same, where what comes of it is the same in any order: a `// order: …` comment says why (spec 043 FR38).
    pub fn foldl_in_any_order<A>(n: &Obj, init: A, f: impl FnMut(A, &Obj, &Obj) -> A) -> A {
        super::foldl_aux::<Obj, Obj, A>(n, init, &mut Walk::begins_in_any_order().of(f))
    }
}

#[cfg(test)]
mod exchange_tests {
    use super::*;
    use lean_types::init::prelude::{Name, NameApi as _};
    use slean_base::random::Random;

    fn name(n: usize) -> Name {
        Name::num(Name::anonymous(), lean_obj::Nat::small(n))
    }

    /// spec 043 FR38: where [`raw::order_whatever_else`] says an order, a map with any other keys beside has it; where it says none, two sets of others
    /// give two orders, or could.
    #[test]
    fn an_order_whatever_else_is_there_is_one() {
        /// A key is its hash here.
        struct Ops;
        impl KeyOps for Ops {
            fn hash(&self, k: &Obj) -> u64 {
                lean_obj::Nat::cast_ref(k).to_u64().unwrap()
            }
            fn eq(&self, a: &Obj, b: &Obj) -> bool {
                a.ptr_eq(b)
            }
        }
        let mut random = Random::new(5);
        let (mut said, mut two) = (0, 0);
        for round in 0..6000usize {
            let few = [1, 3, 31][round % 3];
            let hash =
                |r: &mut Random| (0..12).fold(0u64, |h, _| (h << 5) | r.below(few + 1) as u64);
            let (n, others) = (2 + random.below(14), random.below(5));
            // (each key stands for none to two of five things, and came at an even number; the others came anywhere)
            let its: Vec<(u64, u64, Vec<u64>)> = (0..n)
                .map(|i| {
                    let h = hash(&mut random);
                    let of = (0..random.below(3)).map(|_| random.below(5) as u64);
                    (h, 2 * i as u64, of.collect())
                })
                .collect();
            let expected = raw::order_whatever_else(&its, others);
            let mut seen: Vec<Vec<u64>> = Vec::new();
            for _ in 0..40 {
                let known = its.iter().enumerate().map(|(i, x)| (x.0, x.1, Some(i)));
                let mut all: Vec<(u64, u64, Option<usize>)> = known.collect();
                all.extend((0..others).map(|_| {
                    let came = 2 * random.below(n + 1) as u64 + 1;
                    (hash(&mut random), came, None)
                }));
                let mut hashes: Vec<u64> = all.iter().map(|x| x.0).collect();
                hashes.sort_unstable();
                if hashes.windows(2).any(|w| w[0] == w[1]) {
                    continue;
                }
                all.sort_by_key(|x| x.1);
                let map = all.iter().fold(empty_entries(), |m, (h, _, i)| {
                    let v = Obj::boxed(i.map_or(0, |i| i + 1));
                    insert_aux(&Ops, m, *h, 1, lean_obj::Nat::from_u64(*h).into_obj(), v)
                });
                let order = raw::foldl(&map, Vec::new(), |mut met, _, v| {
                    let of = v.unbox().unwrap().checked_sub(1).map(|i| &its[i].2);
                    of.into_iter().flatten().for_each(|x| {
                        if !met.contains(x) {
                            met.push(*x);
                        }
                    });
                    met
                });
                if !seen.contains(&order) {
                    seen.push(order);
                }
            }
            match expected {
                _ if seen.is_empty() => {}
                Some(order) => {
                    said += 1;
                    assert_eq!(seen, [order], "{its:?} and {others}");
                }
                None => two += usize::from(seen.len() > 1),
            }
        }
        assert!(said > 700 && two > 150, "{said} orders, {two} times two");
    }

    /// spec 012 FR5: whatever keys a map has, and whatever map it's made from, it's the one that Lean's inserts make one after the other, object by
    /// object. `h` leaves few digits, so that many keys go the same way, down to where nodes aren't split any more.
    #[test]
    fn an_exchanged_map_is_the_one_that_inserts_make() {
        let mut random = Random::new(3);
        for round in 0..3000 {
            let few = [1, 3, 7, u64::MAX][round % 4];
            let all: Vec<(Name, u64)> = (0..60)
                .map(|n| (name(n), name(n).key_hash() & (few << 25 | few)))
                .collect();
            let hash = |k: &Obj| all.iter().find(|(n, _)| n.as_obj().ptr_eq(k)).unwrap().1;
            struct Ops<'a>(&'a dyn Fn(&Obj) -> u64);
            impl KeyOps for Ops<'_> {
                fn hash(&self, k: &Obj) -> u64 {
                    (self.0)(k)
                }
                fn eq(&self, a: &Obj, b: &Obj) -> bool {
                    a.ptr_eq(b)
                }
            }
            let mut list = |most: usize| {
                let mut left: Vec<usize> = (0..60).collect();
                let n = random.below(most);
                (0..n)
                    .map(|_| left.swap_remove(random.below(left.len())))
                    .collect::<Vec<_>>()
            };
            let (a, b) = (list(60), list([5, 60][round % 2]));
            let value = |n: usize| Obj::boxed(n);
            let leans = |l: &[usize]| {
                l.iter().fold(empty_entries(), |m, &n| {
                    let (k, h) = &all[n];
                    insert_aux(&Ops(&hash), m, *h, 1, k.clone().into_obj(), value(n))
                })
            };
            let turn = |n: usize| b.iter().position(|&m| m == n).map(|t| (t as u32, 0));
            let number = |k: &Obj| all.iter().position(|(n, _)| n.as_obj().ptr_eq(k)).unwrap();
            let old = leans(&a);
            // those that only one of the two has, and those that aren't in one order with another key of the same list
            let lists = lists_at_the_top(&old);
            let same = |n: usize, m: usize| {
                all[n].1 & 0x7fff == all[m].1 & 0x7fff
                    || lists[all[n].1 as usize & 0x3ff] && all[n].1 & 0x1f == all[m].1 & 0x1f
            };
            let before = |l: &[usize], n: usize, m: usize| {
                Some(l.iter().position(|x| *x == n)? < l.iter().position(|x| *x == m)?)
            };
            let turned = |n: usize| {
                (0..60).any(|m| {
                    same(n, m)
                        && before(&a, n, m)
                            .zip(before(&b, n, m))
                            .is_some_and(|(x, y)| x != y)
                })
            };
            let changed = (0..60)
                .filter(|&n| a.contains(&n) != b.contains(&n) || (b.contains(&n) && turned(n)));
            let changes = changed.map(|n| Change {
                hash: all[n].1,
                key: all[n].0.clone().into_obj(),
                turn: turn(n).unwrap_or((0, 0)),
                value: b.contains(&n).then(|| value(n)),
            });
            let known = |k: &Obj| (hash(k), turn(number(k)).expect("a key that stays"));
            let made = exchanged(&old, changes.collect(), &|a, b| a.ptr_eq(b), &known);
            let fp = |o: &Obj| lean_obj::graph::Walk::new(1 << 20).fingerprint(o);
            assert!(
                fp(&made).is_some() && fp(&made) == fp(&leans(&b)),
                "round {round}: {a:?} {b:?}"
            );
        }
    }
}
