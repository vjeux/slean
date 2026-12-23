//! `Std.HashMap` (Std/Data/DHashMap/Internal/Defs.lean, Index.lean, AssocList/Basic.lean).
//!
//! A map is its `Raw` (`HashMap`, `DHashMap` and the well-formed subtype have one field each):
//! constructor 0 with `size : Nat` and `buckets : Array (AssocList α β)`. An `AssocList` is `nil`
//! (the scalar 0) or `cons k v tail` (constructor 1). The bucket count is a power of two; a new key
//! is consed at the head of its bucket, and the buckets double when the size exceeds three
//! quarters of their count.

use crate::containers::key::{Key, KeyOps, Static};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean_std::data::hash_map::basic::HashMap;

/// `{}` is `emptyWithCapacity 8`.
pub const DEFAULT_CAPACITY: usize = 8;

/// The bucket count of `emptyWithCapacity capacity`: `(capacity * 4 / 3).nextPowerOfTwo`. A count
/// of 2^64 or more is no size: out of memory, as `Array.replicate` is in Lean.
pub fn bucket_count(capacity: usize) -> usize {
    let Some(n) = capacity.checked_mul(4) else {
        let n = (capacity as u128 * 4 / 3).next_power_of_two();
        return usize::try_from(n)
            .unwrap_or_else(|_| slean_rt_core::object::lean_internal_panic_out_of_memory());
    };
    (n / 3).next_power_of_two()
}

fn nil() -> Obj {
    Obj::boxed(0)
}

fn cons(k: Obj, v: Obj, tail: Obj) -> Obj {
    Obj::new_ctor(1, [k, v, tail], 0).finish()
}

/// A bucket's cell, fields borrowed: `None` for `nil`. Always inlined into the bucket walks: a
/// cell is then read with its header loads and one field-count test, without a call or a returned
/// tuple in memory.
#[inline(always)]
fn cell(l: &Obj) -> Option<(&Obj, &Obj, &Obj)> {
    if l.unbox() == Some(0) {
        return None;
    }
    match l.ctor() {
        Some(c) if c.tag() == 1 => match c.fields() {
            [k, v, tail] => Some((k, v, tail)),
            _ => not_an_assoc_list(l),
        },
        _ => not_an_assoc_list(l),
    }
}

#[cold]
#[inline(never)]
fn not_an_assoc_list(l: &Obj) -> ! {
    panic!("Std.HashMap: not an AssocList: {l:?}")
}

/// `mkIdx sz hash`: `scrambleHash hash`, then its low bits.
fn mk_idx(hash: u64, buckets: usize) -> usize {
    let h = hash ^ (hash >> 32);
    let h = h ^ (h >> 16);
    (h as usize) & buckets.wrapping_sub(1)
}

/// The map's size field and buckets, borrowed. The size of a `Std.HashMap.Raw` made by hand is any
/// number (spec 002 FR36).
#[inline]
pub(crate) fn raw(m: &Obj) -> (&Nat, &LArray<Obj>) {
    let (size, buckets) = map_fields(m);
    (Nat::cast_ref(size), LArray::cast_ref(buckets))
}

/// The number of a well-formed map's entries.
pub(crate) fn size_obj(m: &Obj) -> usize {
    raw(m)
        .0
        .to_small()
        .expect("a hash map's size fits a scalar")
}

/// `numBucketsForCapacity size ≤ buckets` (`size * 4 / 3`; no array has `usize::MAX / 4` buckets).
#[inline]
fn fits(size: &Nat, buckets: usize) -> bool {
    match size.to_small() {
        Some(n) if n <= usize::MAX / 4 => n * 4 / 3 <= buckets,
        _ => false,
    }
}

/// The map's buckets alone, for the lookups and folds, which never read the size.
#[inline(always)]
fn buckets_of(m: &Obj) -> &LArray<Obj> {
    LArray::cast_ref(map_fields(m).1)
}

/// The `Raw` constructor's two fields (`size`, `buckets`), borrowed.
#[inline(always)]
fn map_fields(m: &Obj) -> (&Obj, &Obj) {
    match m.ctor() {
        Some(c) if c.tag() == 0 => match c.fields() {
            [size, buckets] => (size, buckets),
            _ => not_a_map(m),
        },
        _ => not_a_map(m),
    }
}

#[cold]
#[inline(never)]
fn not_a_map(m: &Obj) -> ! {
    panic!("Std.HashMap: not a map: {m:?}")
}

/// `AssocList.getKey? a l` with its value: the stored key on the left of `==`.
fn find_in<'a>(ops: &impl KeyOps, mut l: &'a Obj, k: &Obj) -> Option<(&'a Obj, &'a Obj)> {
    while let Some((k2, v, tail)) = cell(l) {
        if ops.eq(k2, k) {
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
    let buckets = buckets_of(m);
    let i = mk_idx(ops.hash(k), buckets.len());
    find_in(ops, buckets.get(i).expect("in bounds"), k)
}

/// `AssocList.replace a b l`: the cell of `a` gets the new key and value (in place).
fn replace(ops: &impl KeyOps, mut l: Obj, k: Obj, v: Obj) -> Obj {
    if l.unbox() == Some(0) {
        return l;
    }
    let same = cell(&l).is_some_and(|(k2, _, _)| ops.eq(k2, &k));
    {
        let mut c = l.make_mut().expect("a cons cell");
        if same {
            c.set(0, k);
            c.set(1, v);
        } else {
            let tail = c.take(2);
            c.set(2, replace(ops, tail, k, v));
        }
    }
    l
}

/// `AssocList.erase a l`: without the cell of `a` (the others in place).
fn erase_in(ops: &impl KeyOps, mut l: Obj, k: &Obj) -> Obj {
    let Some((k2, _, _)) = cell(&l) else {
        return l;
    };
    if ops.eq(k2, k) {
        let mut c = l.make_mut().expect("a cons cell");
        return c.take(2);
    }
    {
        let mut c = l.make_mut().expect("a cons cell");
        let tail = c.take(2);
        c.set(2, erase_in(ops, tail, k));
    }
    l
}

/// `expand`: twice the buckets, every cell moved to the head of its new bucket in bucket order,
/// each bucket from its head (`reinsertAux`; the cells are reused).
fn expand(ops: &impl KeyOps, mut source: LArray<Obj>) -> LArray<Obj> {
    let n = source.len();
    let mut target = LArray::replicate(n * 2, nil());
    for i in 0..n {
        let mut l = source.make_mut().take(i);
        while l.unbox() != Some(0) {
            let next = {
                let idx = {
                    let (k, _, _) = cell(&l).expect("a cons cell");
                    mk_idx(ops.hash(k), n * 2)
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
    mut m: Obj,
    k: Obj,
    v: Obj,
    replace_existing: bool,
) -> Obj {
    let (size, buckets) = raw(&m);
    let i = mk_idx(ops.hash(&k), buckets.len());
    let present = find_in(ops, buckets.get(i).expect("in bounds"), &k).is_some();
    if present && !replace_existing {
        return m;
    }
    let size = size.clone();
    {
        let mut c = m.make_mut().expect("a map");
        let mut buckets = LArray::<Obj>::from_obj(c.take(1));
        let bkt = buckets.make_mut().take(i);
        if present {
            buckets.make_mut().set(i, replace(ops, bkt, k, v));
        } else {
            buckets.make_mut().set(i, cons(k, v, bkt));
            let size = size.add(&Nat::small(1));
            // `expandIfNecessary`
            if !fits(&size, buckets.len()) {
                buckets = expand(ops, buckets);
            }
            c.set(0, size.into_obj());
        }
        c.set(1, buckets.into_obj());
    }
    m
}

pub(crate) fn erase_obj<K: Key>(m: Obj, k: &K) -> Obj {
    erase_with(&Static::<K>::OPS, m, k.as_obj())
}

pub(crate) fn erase_with(ops: &impl KeyOps, mut m: Obj, k: &Obj) -> Obj {
    let (size, buckets) = raw(&m);
    let i = mk_idx(ops.hash(k), buckets.len());
    if find_in(ops, buckets.get(i).expect("in bounds"), k).is_none() {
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
    mut acc: A,
    mut f: impl FnMut(A, &K, &V) -> A,
) -> A {
    let buckets = buckets_of(m);
    for b in buckets.iter() {
        let mut l = b;
        while let Some((k, v, tail)) = cell(l) {
            acc = f(acc, K::cast_ref(k), V::cast_ref(v));
            l = tail;
        }
    }
    acc
}

pub(crate) fn empty_obj(capacity: usize) -> Obj {
    let buckets = LArray::replicate(bucket_count(capacity), nil());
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
        find_entry_obj(self.obj(), k).is_some()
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
    fn fold<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A {
        fold_obj(self.obj(), init, f)
    }
}

pub(crate) mod raw_ops {
    //! The operations on the map object, for `Std.HashSet`.
    pub(crate) use super::{
        empty_obj, erase_obj, find_entry_obj, fold_obj, insert_obj, shared_empty, size_obj,
    };
}

/// The algorithms on raw maps, for ports of generic declarations over `Std.HashMap`, whose keys
/// hash and compare through the instances they receive ([`crate::containers::key::Instances`]),
/// and for `Std.HashMap.Raw`, which can have no buckets: then it has no entry and takes none.
pub mod raw {
    use super::*;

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
    /// `emptyWithCapacity capacity`.
    pub fn empty(capacity: usize) -> Obj {
        empty_obj(capacity)
    }
    /// The number of a well-formed map's entries.
    pub fn size(m: &Obj) -> usize {
        size_obj(m)
    }
    /// The field `buckets`.
    pub fn bucket_array(m: &Obj) -> &LArray<Obj> {
        buckets_of(m)
    }
    /// The number of buckets (`Std.HashMap.Internal.numBuckets`).
    pub fn num_buckets(m: &Obj) -> usize {
        buckets_of(m).len()
    }
}

#[cfg(test)]
mod tests {
    /// spec 017 FR6: `{}` has 16 buckets, as Lean's `emptyWithCapacity 8` rounds `8 * 4 / 3` up
    /// to a power of two; the twin once allocated 8, which changed every later bucket index.
    #[test]
    fn empty_hash_map_has_16_buckets() {
        assert_eq!(super::bucket_count(super::DEFAULT_CAPACITY), 16);
        assert_eq!(super::bucket_count(1), 1);
        assert_eq!(super::bucket_count(64), 128);
    }
}
