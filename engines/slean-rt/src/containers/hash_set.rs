//! `Std.HashSet` (Std/Data/HashSet/Basic.lean): a `Std.HashMap α Unit` (`HashSet` has one
//! field), each key with the value `()` (the scalar 0).

use crate::containers::hash_map::raw_ops;
use crate::containers::key::Key;
use crate::containers::walked::Walk;
use lean_obj::Obj;
use lean_types::lean_std::data::hash_set::basic::HashSet;

/// `Std.HashSet K` operations.
pub trait HashSetExt<K: Key>: Sized {
    /// `{}` (`emptyWithCapacity 8`: 16 buckets).
    fn empty() -> Self;
    /// `emptyWithCapacity capacity`.
    fn with_capacity(capacity: usize) -> Self;
    /// `s.size`.
    fn size(&self) -> usize;
    /// `s.isEmpty`.
    fn is_empty(&self) -> bool {
        self.size() == 0
    }
    /// `s.contains k`.
    fn contains(&self, k: &K) -> bool;
    /// `s.get? k`: the stored key equal to `k`.
    fn get(&self, k: &K) -> Option<&K>;
    /// `s.insert k`: `insertIfNew`, so an existing equal key stays.
    fn insert(self, k: K) -> Self;
    /// `s.erase k`.
    fn erase(self, k: &K) -> Self;
    /// `s.fold f init`: buckets in order, each from its head.
    fn fold<A>(&self, init: A, f: impl FnMut(A, &K) -> A) -> A;
    /// The same, where what comes of it is the same in any order: a `// order: …` comment says why (spec 043 FR38).
    fn fold_in_any_order<A>(&self, init: A, f: impl FnMut(A, &K) -> A) -> A;
}

impl<K: Key> HashSetExt<K> for HashSet<K> {
    fn empty() -> Self {
        // `{}`: `Std.HashMap`'s shared closed term (a set is its map of units)
        Self::from_obj(raw_ops::shared_empty())
    }
    fn with_capacity(capacity: usize) -> Self {
        Self::from_obj(raw_ops::empty_obj(capacity))
    }
    fn size(&self) -> usize {
        raw_ops::size_obj(self.obj())
    }
    fn contains(&self, k: &K) -> bool {
        raw_ops::find_entry_obj(self.obj(), k).is_some()
    }
    fn get(&self, k: &K) -> Option<&K> {
        raw_ops::find_entry_obj(self.obj(), k).map(|(k, _)| K::cast_ref(k))
    }
    fn insert(self, k: K) -> Self {
        Self::from_obj(raw_ops::insert_obj(
            self.into_obj(),
            k,
            Obj::boxed(0),
            false,
        ))
    }
    fn erase(self, k: &K) -> Self {
        Self::from_obj(raw_ops::erase_obj(self.into_obj(), k))
    }
    #[inline]
    fn fold<A>(&self, init: A, mut f: impl FnMut(A, &K) -> A) -> A {
        raw_ops::fold_obj::<K, Obj, A>(self.obj(), init, |acc, k, _| f(acc, k))
    }
    #[inline]
    fn fold_in_any_order<A>(&self, init: A, mut f: impl FnMut(A, &K) -> A) -> A {
        let walk = Walk::begins_in_any_order();
        raw_ops::fold_walk::<K, Obj, A>(self.obj(), walk, init, |acc, k, _| f(acc, k))
    }
}
