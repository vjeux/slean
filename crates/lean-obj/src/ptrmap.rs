//! [`PtrMap`]: a Rust map keyed by object identity that keeps its keys alive, for
//! pointer-identity caches (`ptrAddrUnsafe`-keyed in Lean).

use crate::obj::Value;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

/// The hasher of object addresses: unique, aligned words, so one multiplication mixes them, and
/// the rotation brings the mixed high bits down to the bucket index (as rustc-hash's `finish`).
#[derive(Default, Clone, Copy)]
pub struct AddrHasher(u64);

impl Hasher for AddrHasher {
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ b as u64).wrapping_mul(0xf135_7aea_2e62_a9c5);
        }
    }
    fn write_usize(&mut self, n: usize) {
        self.0 = (self.0.rotate_left(5) ^ n as u64).wrapping_mul(0xf135_7aea_2e62_a9c5);
    }
}

/// A map from objects (by identity: [`crate::Obj::addr`]) to values. Each entry holds a reference
/// to its key, so the address cannot be reused by another object while the entry exists.
pub struct PtrMap<K: Value, V> {
    map: HashMap<usize, (K, V), BuildHasherDefault<AddrHasher>>,
}

impl<K: Value, V> PtrMap<K, V> {
    pub fn new() -> Self {
        PtrMap {
            map: HashMap::default(),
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
