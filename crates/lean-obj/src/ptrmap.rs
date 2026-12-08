//! [`PtrMap`]: a Rust map keyed by object identity that keeps its keys alive, for
//! pointer-identity caches (`ptrAddrUnsafe`-keyed in Lean).

use crate::obj::Value;
use std::collections::HashMap;

/// A map from objects (by identity: [`crate::Obj::addr`]) to values. Each entry holds a reference
/// to its key, so the address cannot be reused by another object while the entry exists.
pub struct PtrMap<K: Value, V> {
    map: HashMap<usize, (K, V)>,
}

impl<K: Value, V> PtrMap<K, V> {
    pub fn new() -> Self {
        PtrMap {
            map: HashMap::new(),
        }
    }
    pub fn get(&self, k: &K) -> Option<&V> {
        self.map.get(&k.as_obj().addr()).map(|(_, v)| v)
    }
    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.map.insert(k.as_obj().addr(), (k, v)).map(|(_, v)| v)
    }
    pub fn contains(&self, k: &K) -> bool {
        self.map.contains_key(&k.as_obj().addr())
    }
    pub fn remove(&mut self, k: &K) -> Option<V> {
        self.map.remove(&k.as_obj().addr()).map(|(_, v)| v)
    }
    pub fn len(&self) -> usize {
        self.map.len()
    }
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }
    pub fn clear(&mut self) {
        self.map.clear()
    }
}

impl<K: Value, V> Default for PtrMap<K, V> {
    fn default() -> Self {
        Self::new()
    }
}
