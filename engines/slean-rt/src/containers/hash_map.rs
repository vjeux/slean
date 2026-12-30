//! `Std.HashMap` (Std/Data/DHashMap/Internal/Defs.lean, Index.lean, AssocList/Basic.lean).
//!
//! A map is its `Raw` (`HashMap`, `DHashMap` and the well-formed subtype have one field each):
//! constructor 0 with `size : Nat` and `buckets : Array (AssocList α β)`. An `AssocList` is `nil`
//! (the scalar 0) or `cons k v tail` (constructor 1). A new key is consed at the head of its
//! bucket. Which bucket that is, and when there are more, slean-base's [`Buckets`] says.
//!
//! A map can be one that's made when somebody first reads it ([`later`], spec 017 FR101). Each function here makes it, but for a question about one key, which what it's made
//! of may answer by itself.

use crate::containers::key::{Key, KeyOps, Static};
use crate::containers::walked::Walk;
pub use lean_obj::later;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use slean_base::buckets::Buckets;

/// `{}` is `emptyWithCapacity 8`.
pub const DEFAULT_CAPACITY: usize = 8;

fn nil() -> Obj {
    Obj::boxed(0)
}

fn cons(k: Obj, v: Obj, tail: Obj) -> Obj {
    Obj::new_ctor(1, [k, v, tail], 0).finish()
}

/// A bucket's cell, fields borrowed: `None` for `nil`. Always inlined into the bucket walks: a
/// cell is then read with its header loads and one comparison, without a call or a returned
/// tuple in memory.
#[inline(always)]
fn cell(l: &Obj) -> Option<(&Obj, &Obj, &Obj)> {
    if l.unbox() == Some(0) {
        return None;
    }
    match l.ctor_of(1, 3, 0) {
        Some(c) => Some((c.field(0), c.field(1), c.field(2))),
        None => not_an_assoc_list(l),
    }
}

#[cold]
#[inline(never)]
fn not_an_assoc_list(l: &Obj) -> ! {
    panic!("Std.HashMap: not an AssocList: {l:?}")
}

/// The bucket of a key with the hash `hash` in `buckets`.
#[inline]
fn index_in(buckets: &LArray<Obj>, hash: u64) -> usize {
    Buckets::of(buckets.len()).index(hash)
}

/// The map's size field and buckets, borrowed. The size of a `Std.HashMap.Raw` made by hand is any
/// number (spec 002 FR36).
#[inline]
pub(crate) fn raw_parts(m: &Obj) -> (&Nat, &LArray<Obj>) {
    let (size, buckets) = map_fields(m);
    (Nat::cast_ref(size), LArray::cast_ref(buckets))
}

/// The number of a well-formed map's entries.
pub(crate) fn size_obj(m: &Obj) -> usize {
    if let Some(n) = later::size_to_be(m) {
        return n;
    }
    raw_parts(m)
        .0
        .to_small()
        .expect("a hash map's size fits a scalar")
}

/// Whether a map with the size `size` has enough buckets.
#[inline]
fn fits(size: &Nat, buckets: usize) -> bool {
    size.to_small()
        .is_some_and(|n| Buckets::of(buckets).hold(n))
}

/// The map's buckets alone, for the lookups and folds, which never read the size.
#[inline(always)]
fn buckets_of(m: &Obj) -> &LArray<Obj> {
    LArray::cast_ref(map_fields(m).1)
}

/// The `Raw` constructor's two fields (`size`, `buckets`), borrowed.
#[inline(always)]
fn map_fields(m: &Obj) -> (&Obj, &Obj) {
    match m.structure(2, 0) {
        Some(c) => (c.field(0), c.field(1)),
        None => not_a_map(m),
    }
}

#[cold]
#[inline(never)]
fn not_a_map(m: &Obj) -> ! {
    panic!("Std.HashMap: not a map: {m:?}")
}

/// `AssocList.getKey? a l` with its value: the stored key on the left of `==`.
fn find_in<'a>(
    eq: impl Fn(&Obj, &Obj) -> bool,
    mut l: &'a Obj,
    k: &Obj,
) -> Option<(&'a Obj, &'a Obj)> {
    while let Some((k2, v, tail)) = cell(l) {
        if eq(k2, k) {
            return Some((k2, v));
        }
        l = tail;
    }
    None
}

pub(crate) fn find_entry_obj<'a, K: Key>(m: &'a Obj, k: &K) -> Option<(&'a Obj, &'a Obj)> {
    find_entry_with(&Static::<K>::OPS, m, k.as_obj())
}

pub(crate) fn find_entry_with<'a>(
    ops: &impl KeyOps,
    m: &'a Obj,
    k: &Obj,
) -> Option<(&'a Obj, &'a Obj)> {
    if let Some(found) = later::of(m).and_then(|of| of.find(k)) {
        return found;
    }
    let buckets = buckets_of(m);
    let i = index_in(buckets, ops.hash(k));
    find_in(|a, b| ops.eq(a, b), buckets.get(i).expect("in bounds"), k)
}

/// Whether `m` has the key `k`.
pub(crate) fn has_key_obj<K: Key>(m: &Obj, k: &K) -> bool {
    let says = later::of(m).and_then(|of| of.has(k.as_obj()));
    says.unwrap_or_else(|| find_entry_obj(m, k).is_some())
}

/// The first cell of the bucket `l` that has the key `k`, to be written to: it and the cells before
/// it are the map's own then, as Lean makes them anew where they are others' too.
fn cell_of<'a>(ops: &impl KeyOps, l: &'a mut Obj, k: &Obj) -> Option<&'a mut Obj> {
    let mut at = l;
    loop {
        let (k2, _, _) = cell(at)?;
        if ops.eq(k2, k) {
            return Some(at);
        }
        at = at.make_mut().expect("a cons cell").field_mut(2);
    }
}

/// `AssocList.replace a b l`: the cell of `a` gets the new key and value (in place).
fn replace(ops: &impl KeyOps, mut l: Obj, k: Obj, v: Obj) -> Obj {
    if let Some(at) = cell_of(ops, &mut l, &k) {
        let mut c = at.make_mut().expect("a cons cell");
        c.set(0, k);
        c.set(1, v);
    }
    l
}

/// `AssocList.erase a l`: without the cell of `a` (the others in place).
fn erase_in(ops: &impl KeyOps, mut l: Obj, k: &Obj) -> Obj {
    if let Some(at) = cell_of(ops, &mut l, k) {
        let tail = at.make_mut().expect("a cons cell").take(2);
        *at = tail;
    }
    l
}

/// `AssocList.Const.alter a f l` of a bucket that has `a`: `f` is given the value itself, so it can
/// change it in place.
fn alter_in(
    ops: &impl KeyOps,
    mut l: Obj,
    k: &Obj,
    f: impl FnOnce(Option<Obj>) -> Option<Obj>,
) -> Obj {
    if let Some(at) = cell_of(ops, &mut l, k) {
        let mut c = at.make_mut().expect("a cons cell");
        match f(Some(c.take(1))) {
            Some(v) => {
                c.set(0, k.clone());
                c.set(1, v);
            }
            None => {
                let tail = c.take(2);
                *at = tail;
            }
        }
    }
    l
}

/// `AssocList.filter.go f acc l`: the entries of `l` that `keep` keeps, each put before those in
/// `acc` (so the last one is first), and how many.
fn filter_onto(
    mut acc: Obj,
    mut l: Obj,
    keep: &mut impl FnMut(&Obj, &Obj) -> bool,
) -> (Obj, usize) {
    let mut n = 0;
    while let Some((k, v, tail)) = cell(&l) {
        if !keep(k, v) {
            l = tail.clone();
            continue;
        }
        let next = {
            let mut c = l.make_mut().expect("a cons cell");
            let next = c.take(2);
            c.set(2, acc);
            next
        };
        acc = std::mem::replace(&mut l, next);
        n += 1;
    }
    (acc, n)
}

/// `expand`: twice the buckets.
fn expand(ops: &impl KeyOps, source: LArray<Obj>) -> LArray<Obj> {
    let n = Buckets::of(source.len()).doubled().count();
    let target = LArray::replicate(n, nil());
    reinsert(|k| ops.hash(k), 0, source, target)
}

/// `expand.go i source target`: every cell of the buckets from `i` on moved to the head of its bucket
/// in `target`, in bucket order, each bucket from its head (`reinsertAux`; the cells are reused).
fn reinsert(
    hash: impl Fn(&Obj) -> u64,
    i: usize,
    mut source: LArray<Obj>,
    mut target: LArray<Obj>,
) -> LArray<Obj> {
    for i in i..source.len() {
        let mut l = source.make_mut().take(i);
        while l.unbox() != Some(0) {
            let next = {
                let idx = {
                    let (k, _, _) = cell(&l).expect("a cons cell");
                    index_in(&target, hash(k))
                };
                let mut t = target.make_mut();
                let head = t.take(idx);
                let next = {
                    let mut c = l.make_mut().expect("a cons cell");
                    let next = c.take(2);
                    c.set(2, head);
                    next
                };
                t.set(idx, l);
                next
            };
            l = next;
        }
    }
    target
}

/// `insert`/`insertIfNew` on the owned map `m`.
pub(crate) fn insert_obj<K: Key>(m: Obj, k: K, v: Obj, replace_existing: bool) -> Obj {
    insert_with(&Static::<K>::OPS, m, k.into_obj(), v, replace_existing)
}

pub(crate) fn insert_with(
    ops: &impl KeyOps,
    m: Obj,
    k: Obj,
    v: Obj,
    replace_existing: bool,
) -> Obj {
    let mut m = later::to_change(m);
    let buckets = buckets_of(&m);
    let i = index_in(buckets, ops.hash(&k));
    let bkt = buckets.get(i).expect("in bounds");
    if find_in(|a, b| ops.eq(a, b), bkt, &k).is_none() {
        return add_new(ops, m, i, k, v);
    }
    if replace_existing {
        let mut c = m.make_mut().expect("a map");
        let mut buckets = LArray::<Obj>::from_obj(c.take(1));
        let bkt = replace(ops, buckets.make_mut().take(i), k, v);
        buckets.make_mut().set(i, bkt);
        c.set(1, buckets.into_obj());
    }
    m
}

/// `m` with a key that it has not, whose bucket is `i`: at the bucket's head, then
/// `expandIfNecessary`.
fn add_new(ops: &impl KeyOps, mut m: Obj, i: usize, k: Obj, v: Obj) -> Obj {
    let mut c = m.make_mut().expect("a map");
    let mut buckets = LArray::<Obj>::from_obj(c.take(1));
    let bkt = buckets.make_mut().take(i);
    buckets.make_mut().set(i, cons(k, v, bkt));
    let size = Nat::from_obj(c.take(0)).add(&Nat::small(1));
    if !fits(&size, buckets.len()) {
        buckets = expand(ops, buckets);
    }
    c.set(0, size.into_obj());
    c.set(1, buckets.into_obj());
    m
}

pub(crate) fn erase_obj<K: Key>(m: Obj, k: &K) -> Obj {
    erase_with(&Static::<K>::OPS, m, k.as_obj())
}

pub(crate) fn erase_with(ops: &impl KeyOps, m: Obj, k: &Obj) -> Obj {
    let mut m = later::to_change(m);
    let (size, buckets) = raw_parts(&m);
    let i = index_in(buckets, ops.hash(k));
    let bkt = buckets.get(i).expect("in bounds");
    if find_in(|a, b| ops.eq(a, b), bkt, k).is_none() {
        return m;
    }
    let size = size.clone();
    {
        let mut c = m.make_mut().expect("a map");
        let mut buckets = LArray::<Obj>::from_obj(c.take(1));
        let bkt = buckets.make_mut().take(i);
        buckets.make_mut().set(i, erase_in(ops, bkt, k));
        // `size - 1`, 0 for a size of 0 (a map made by hand)
        c.set(0, size.sub(&Nat::small(1)).into_obj());
        c.set(1, buckets.into_obj());
    }
    m
}

pub(crate) fn fold_obj<K: Value, V: Value, A>(
    m: &Obj,
    init: A,
    f: impl FnMut(A, &K, &V) -> A,
) -> A {
    fold_walk(m, Walk::begins(), init, f)
}

pub(crate) fn fold_walk<K: Value, V: Value, A>(
    m: &Obj,
    walk: Walk,
    mut acc: A,
    mut f: impl FnMut(A, &K, &V) -> A,
) -> A {
    let buckets = buckets_of(m);
    for b in buckets.iter() {
        let mut l = b;
        while let Some((k, v, tail)) = cell(l) {
            walk.meets(k);
            acc = f(acc, K::cast_ref(k), V::cast_ref(v));
            l = tail;
        }
    }
    acc
}

/// `emptyWithCapacity capacity`: more buckets than memory holds end the process, as `Array.replicate`
/// does in Lean.
pub(crate) fn empty_obj(capacity: usize) -> Obj {
    let buckets = Buckets::for_capacity(capacity)
        .unwrap_or_else(|| slean_rt_core::object::lean_internal_panic_out_of_memory());
    let buckets = LArray::replicate(buckets.count(), nil());
    Obj::new_ctor(0, [Nat::small(0).into_obj(), buckets.into_obj()], 0).finish()
}

/// `{}` (`emptyWithCapacity 8`), a closed term in compiled Lean: one shared object, which an insert
/// copies (as it copies Lean's), built once instead of a bucket array at every call. `Std.HashSet`'s
/// `{}` is the same object (a set is its map of units): a `std::mem::replace(.., HashSet::empty())`
/// placeholder then allocates nothing, so it charges no heartbeat Lean does not.
pub(crate) fn shared_empty() -> Obj {
    static EMPTY: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| empty_obj(DEFAULT_CAPACITY));
    EMPTY.get().clone()
}

/// `Std.HashMap K V` operations.
pub trait HashMapExt<K: Key, V: Value>: Sized {
    /// `{}` (`emptyWithCapacity 8`: 16 buckets).
    fn empty() -> Self;
    /// `emptyWithCapacity capacity`.
    fn with_capacity(capacity: usize) -> Self;
    /// `m.size`.
    fn size(&self) -> usize;
    /// `m.isEmpty`.
    fn is_empty(&self) -> bool {
        self.size() == 0
    }
    /// `m.get? k`.
    fn get(&self, k: &K) -> Option<&V>;
    /// `m.getKey? k`: the stored key equal to `k`.
    fn get_key(&self, k: &K) -> Option<&K>;
    /// `m.contains k`.
    fn contains(&self, k: &K) -> bool;
    /// `m.insert k v`: an existing key gets the new key and value (in place where exclusive).
    fn insert(self, k: K, v: V) -> Self;
    /// `m.insertIfNew k v`.
    fn insert_if_new(self, k: K, v: V) -> Self;
    /// `m.erase k`.
    fn erase(self, k: &K) -> Self;
    /// `m.fold f init`: buckets in order, each from its head.
    fn fold<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A;
    /// The same, where what comes of it is the same in any order: a `// order: …` comment says why (spec 043 FR38).
    fn fold_in_any_order<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A;
}

impl<K: Key, V: Value> HashMapExt<K, V> for HashMap<K, V> {
    fn empty() -> Self {
        Self::from_obj(shared_empty())
    }
    fn with_capacity(capacity: usize) -> Self {
        Self::from_obj(empty_obj(capacity))
    }
    fn size(&self) -> usize {
        size_obj(self.obj())
    }
    fn get(&self, k: &K) -> Option<&V> {
        find_entry_obj(self.obj(), k).map(|(_, v)| V::cast_ref(v))
    }
    fn get_key(&self, k: &K) -> Option<&K> {
        find_entry_obj(self.obj(), k).map(|(k, _)| K::cast_ref(k))
    }
    fn contains(&self, k: &K) -> bool {
        has_key_obj(self.obj(), k)
    }
    fn insert(self, k: K, v: V) -> Self {
        Self::from_obj(insert_obj(self.into_obj(), k, v.into_obj(), true))
    }
    fn insert_if_new(self, k: K, v: V) -> Self {
        Self::from_obj(insert_obj(self.into_obj(), k, v.into_obj(), false))
    }
    fn erase(self, k: &K) -> Self {
        Self::from_obj(erase_obj(self.into_obj(), k))
    }
    #[inline]
    fn fold<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A {
        fold_obj(self.obj(), init, f)
    }
    #[inline]
    fn fold_in_any_order<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A {
        fold_walk(self.obj(), Walk::begins_in_any_order(), init, f)
    }
}

pub(crate) mod raw_ops {
    //! The operations on the map object, for `Std.HashSet`.
    pub(crate) use super::{
        empty_obj, erase_obj, find_entry_obj, fold_obj, fold_walk, insert_obj, shared_empty,
        size_obj,
    };
}

/// The algorithms on raw maps, for ports of generic declarations over `Std.HashMap`, whose keys
/// hash and compare through the instances they receive ([`crate::containers::key::Instances`]),
/// and for `Std.HashMap.Raw`, which can have no buckets: then it has no entry and takes none.
pub mod raw {
    use super::*;

    /// Whether no bucket of `m` has an entry, whatever the map says of its size. (One that says how many it will have needn't be made for that.)
    pub fn holds_nothing(m: &Obj) -> bool {
        later::size_to_be(m).is_none() && buckets_of(m).iter().all(|b| cell(b).is_none())
    }

    /// If `m` is a map: the key of the entry that a fold visits first, if it has one. (For an object of which nobody knows what it is: each step asks. An
    /// object can have more fields than its type, spec 016 FR18.)
    pub fn first_key(m: &Obj) -> Option<Option<&Obj>> {
        let map = match later::of(m) {
            Some(_) => m.structure(2, 0)?,
            None => m.ctor_of(0, 2, 0)?,
        };
        let buckets = Some(map.field(1)).filter(|b| b.is_array())?;
        lean_obj::numbers::looks_into(m);
        let buckets = LArray::<Obj>::cast_ref(buckets).iter();
        let first = buckets.filter_map(|b| b.ctor_of(1, 3, 0)).next();
        Some(first.map(|entry| entry.field(0)))
    }

    /// The stored key equal to `k` and its value.
    pub fn find_entry<'a>(ops: &impl KeyOps, m: &'a Obj, k: &Obj) -> Option<(&'a Obj, &'a Obj)> {
        if buckets_of(m).is_empty() {
            return None;
        }
        find_entry_with(ops, m, k)
    }
    /// `insert` (`replace_existing`) or `insertIfNew`.
    pub fn insert(ops: &impl KeyOps, m: Obj, k: Obj, v: Obj, replace_existing: bool) -> Obj {
        if buckets_of(&m).is_empty() {
            return m;
        }
        insert_with(ops, m, k, v, replace_existing)
    }
    /// `erase`.
    pub fn erase(ops: &impl KeyOps, m: Obj, k: &Obj) -> Obj {
        if buckets_of(&m).is_empty() {
            return m;
        }
        erase_with(ops, m, k)
    }
    /// `fold`: bucket by bucket, each from its head.
    pub fn fold<A>(m: &Obj, init: A, f: impl FnMut(A, &Obj, &Obj) -> A) -> A {
        fold_obj::<Obj, Obj, A>(m, init, f)
    }
    /// `Const.alter m a f`: what `f` makes of the value of `a`, or of none, takes its place.
    pub fn alter(
        ops: &impl KeyOps,
        m: Obj,
        k: Obj,
        f: impl FnOnce(Option<Obj>) -> Option<Obj>,
    ) -> Obj {
        let mut m = later::to_change(m);
        let buckets = buckets_of(&m);
        if buckets.is_empty() {
            return m;
        }
        let i = index_in(buckets, ops.hash(&k));
        let bkt = buckets.get(i).expect("in bounds");
        if find_in(|a, b| ops.eq(a, b), bkt, &k).is_none() {
            return match f(None) {
                None => m,
                Some(v) => add_new(ops, m, i, k, v),
            };
        }
        let mut c = m.make_mut().expect("a map");
        let mut buckets = LArray::<Obj>::from_obj(c.take(1));
        let bkt = alter_in(ops, buckets.make_mut().take(i), &k, f);
        // `if bkt'.contains a then size else size - 1`: an equality is any function, and a bucket may
        // hold two entries of one key (spec 002 FR36).
        if find_in(|a, b| ops.eq(a, b), &bkt, &k).is_none() {
            let size = Nat::from_obj(c.take(0)).sub(&Nat::small(1));
            c.set(0, size.into_obj());
        }
        buckets.make_mut().set(i, bkt);
        c.set(1, buckets.into_obj());
        m
    }
    /// `filter f m`: the entries that `keep` keeps, each bucket's in the other order.
    pub fn filter(m: Obj, mut keep: impl FnMut(&Obj, &Obj) -> bool) -> Obj {
        let mut m = later::to_change(m);
        let mut c = m.make_mut().expect("a map");
        let mut buckets = LArray::<Obj>::from_obj(c.take(1));
        let mut size = 0;
        for i in 0..buckets.len() {
            let (l, n) = filter_onto(nil(), buckets.make_mut().take(i), &mut keep);
            size += n;
            buckets.make_mut().set(i, l);
        }
        c.set(0, Nat::small(size).into_obj());
        c.set(1, buckets.into_obj());
        m
    }
    /// `expand.go hash i source target`.
    pub fn expand_go(
        hash: impl Fn(&Obj) -> u64,
        i: usize,
        source: LArray<Obj>,
        target: LArray<Obj>,
    ) -> LArray<Obj> {
        reinsert(hash, i, source, target)
    }
    /// `emptyWithCapacity capacity`.
    pub fn empty(capacity: usize) -> Obj {
        empty_obj(capacity)
    }
    /// The number of a well-formed map's entries.
    pub fn size(m: &Obj) -> usize {
        size_obj(m)
    }
    /// The field `size`, which is any number in a `Raw` made by hand.
    pub fn size_field(m: &Obj) -> &Nat {
        match later::size_to_be(m).and(m.ctor()) {
            Some(c) => Nat::cast_ref(c.field(0)),
            None => raw_parts(m).0,
        }
    }
    /// The field `buckets`.
    pub fn bucket_array(m: &Obj) -> &LArray<Obj> {
        slean_base::step::spoils("a map's buckets");
        lean_obj::numbers::looks_into(m);
        buckets_of(m)
    }
    /// The number of buckets (`Std.HashMap.Internal.numBuckets`).
    pub fn num_buckets(m: &Obj) -> usize {
        buckets_of(m).len()
    }

    /// `AssocList`s by themselves.
    pub mod list {
        use super::*;

        /// `getEntry? a l`: the first entry whose key equals `k`.
        pub fn find_entry<'a>(
            eq: impl Fn(&Obj, &Obj) -> bool,
            l: &'a Obj,
            k: &Obj,
        ) -> Option<(&'a Obj, &'a Obj)> {
            find_in(eq, l, k)
        }
        /// `filter.go f acc l`.
        pub fn filter_go(acc: Obj, l: Obj, mut keep: impl FnMut(&Obj, &Obj) -> bool) -> Obj {
            filter_onto(acc, l, &mut keep).0
        }
        /// `length l`.
        pub fn length(mut l: &Obj) -> usize {
            let mut n = 0;
            while let Some((_, _, tail)) = cell(l) {
                n += 1;
                l = tail;
            }
            n
        }
    }
}
