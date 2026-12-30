//! `Lean.PersistentHashSet` (Lean/Data/PersistentHashSet.lean): a `PersistentHashMap α Unit`
//! (`PersistentHashSet` has one field), each key with the value `()` (the scalar 0).

use crate::containers::key::Key;
use crate::containers::phash_map::{
    erase_obj, find_entry_obj, foldl_aux, foldl_obj, insert_obj, is_empty_obj, shared_empty,
};
use crate::containers::walked::Walk;
use lean_obj::Obj;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;

/// `Lean.PersistentHashSet K` operations.
pub trait PersistentHashSetExt<K: Key>: Sized {
    /// `{}`.
    fn empty() -> Self;
    /// `s.isEmpty`.
    fn is_empty(&self) -> bool;
    /// `s.contains k`.
    fn contains(&self, k: &K) -> bool;
    /// `s.find? k`: the stored key equal to `k` (its representative).
    fn find(&self, k: &K) -> Option<&K>;
    /// `s.insert k` (in place where `s`'s cells are exclusive).
    fn insert(self, k: K) -> Self;
    /// `s.erase k` (in place where `s`'s cells are exclusive).
    fn erase(self, k: &K) -> Self;
    /// `s.fold f init`, in Lean's order.
    fn fold<A>(&self, init: A, f: impl FnMut(A, &K) -> A) -> A;
    /// The same, where what comes of it is the same in any order: a `// order: …` comment says why (spec 043 FR38).
    fn fold_in_any_order<A>(&self, init: A, f: impl FnMut(A, &K) -> A) -> A;
}

impl<K: Key> PersistentHashSetExt<K> for PersistentHashSet<K> {
    fn empty() -> Self {
        Self::from_obj(shared_empty())
    }
    fn is_empty(&self) -> bool {
        is_empty_obj(self.obj())
    }
    fn contains(&self, k: &K) -> bool {
        find_entry_obj(self.obj(), k).is_some()
    }
    fn find(&self, k: &K) -> Option<&K> {
        find_entry_obj(self.obj(), k).map(|(k, _)| K::cast_ref(k))
    }
    fn insert(self, k: K) -> Self {
        Self::from_obj(insert_obj(self.into_obj(), k, Obj::boxed(0)))
    }
    fn erase(self, k: &K) -> Self {
        Self::from_obj(erase_obj(self.into_obj(), k))
    }
    #[inline]
    fn fold<A>(&self, init: A, mut f: impl FnMut(A, &K) -> A) -> A {
        foldl_obj::<K, Obj, A>(self.obj(), init, |acc, k, _| f(acc, k))
    }
    #[inline]
    fn fold_in_any_order<A>(&self, init: A, mut f: impl FnMut(A, &K) -> A) -> A {
        let mut f = Walk::begins_in_any_order().of(|acc, k: &K, _: &Obj| f(acc, k));
        foldl_aux(self.obj(), init, &mut f)
    }
}
