//! A `Std.HashMap FVarId V` that a pass reads and extends many times before Lean ever sees it
//! (internalization's substitution, the simplifier's `FunDeclInfoMap`), kept as the Lean map it
//! started from under a Rust map of what the pass added. A persistent `Std.HashMap` insert per
//! update, hashing and comparing through the `FVarId` instances, was most of these passes' cost.
//!
//! Every addition is kept in order, so [`OverlayMap::into_lean`] replays them on the starting map
//! and builds exactly the map, bucket order included, that the same inserts make in Lean: the
//! order is observable through `fold` (a `FunDeclInfoMap`'s `format`, for instance).

use crate::compiler::lcnf::basic::FKey;
use lean_obj::Value;
use lean_types::lean::expr::FVarId;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use slean_base::hash::table::FxHashMap;
use slean_rt::containers::hash_map::HashMapExt;

/// The Lean map `base` with the inserts of `added` on top.
pub(crate) struct OverlayMap<V: Value + Clone> {
    /// The starting map; `None` is `{}` (`emptyWithCapacity 8`), built only when needed.
    base: Option<HashMap<FVarId, V>>,
    /// Each added key's latest entry in `added`.
    index: FxHashMap<FKey, usize>,
    /// The inserts, in order (a key inserted twice appears twice, as Lean inserts it twice).
    added: Vec<(FVarId, V)>,
}

impl<V: Value + Clone> OverlayMap<V> {
    /// The map `base`, nothing added yet.
    pub(crate) fn over(base: HashMap<FVarId, V>) -> Self {
        OverlayMap {
            base: Some(base),
            index: FxHashMap::default(),
            added: Vec::new(),
        }
    }

    /// `m.insert k v`, in place. The first insert reserves room for 32, so a declaration's worth of
    /// binders does not rehash the index four times on its way there.
    pub(crate) fn add(&mut self, k: FVarId, v: V) {
        if self.index.capacity() == 0 {
            self.index.reserve(32);
            self.added.reserve(32);
        }
        self.index.insert(FKey(k.clone()), self.added.len());
        self.added.push((k, v));
    }

    /// `m.get? k`.
    pub(crate) fn find(&self, k: &FVarId) -> Option<&V> {
        if !self.added.is_empty()
            && let Some(&i) = self.index.get(&FKey(k.clone()))
        {
            return Some(&self.added[i].1);
        }
        self.base.as_ref().and_then(|b| b.get(k))
    }

    /// The Lean map: the starting one with the inserts replayed in order.
    pub(crate) fn into_lean(self) -> HashMap<FVarId, V> {
        let mut m = self.base.unwrap_or_else(HashMapExt::empty);
        for (k, v) in self.added {
            m = m.insert(k, v);
        }
        m
    }

    /// [`OverlayMap::into_lean`] of a copy.
    pub(crate) fn to_lean(&self) -> HashMap<FVarId, V> {
        OverlayMap {
            base: self.base.clone(),
            index: FxHashMap::default(),
            added: self.added.clone(),
        }
        .into_lean()
    }
}

/// `Std.HashMap`'s operations, for code written against the Lean map (a pass building an
/// `Internalize` with `subst: HashMapExt::empty()`, then `insert`s).
impl<V: Value + Clone> HashMapExt<FVarId, V> for OverlayMap<V> {
    fn empty() -> Self {
        OverlayMap {
            base: None,
            index: FxHashMap::default(),
            added: Vec::new(),
        }
    }
    fn with_capacity(capacity: usize) -> Self {
        OverlayMap::over(HashMap::with_capacity(capacity))
    }
    fn size(&self) -> usize {
        let base = self.base.as_ref().map_or(0, |b| b.size());
        let new = self
            .index
            .keys()
            .filter(|k| !self.base.as_ref().is_some_and(|b| b.contains(&k.0)))
            .count();
        base + new
    }
    fn get(&self, k: &FVarId) -> Option<&V> {
        self.find(k)
    }
    fn get_key(&self, k: &FVarId) -> Option<&FVarId> {
        if let Some(&i) = self.index.get(&FKey(k.clone())) {
            return Some(&self.added[i].0);
        }
        self.base.as_ref().and_then(|b| b.get_key(k))
    }
    fn contains(&self, k: &FVarId) -> bool {
        self.find(k).is_some()
    }
    fn insert(mut self, k: FVarId, v: V) -> Self {
        self.add(k, v);
        self
    }
    fn insert_if_new(mut self, k: FVarId, v: V) -> Self {
        if !self.contains(&k) {
            self.add(k, v);
        }
        self
    }
    fn erase(self, k: &FVarId) -> Self {
        OverlayMap::over(self.into_lean().erase(k))
    }
    fn fold<A>(&self, init: A, f: impl FnMut(A, &FVarId, &V) -> A) -> A {
        self.to_lean().fold(init, f)
    }
    fn fold_in_any_order<A>(&self, init: A, f: impl FnMut(A, &FVarId, &V) -> A) -> A {
        self.to_lean().fold_in_any_order(init, f) // order: whoever calls this says why
    }
}
