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

/// A set of objects by identity ([`crate::Obj::addr`]) that keeps its elements alive: each holds
/// a reference to its object, so the address cannot be reused by another object while it is in
/// the set. A visited set of bare addresses (`HashSet<usize>`) misreads a new object at a freed
/// one's address as visited when a walk frees temporaries mid-way (the address reuse of the
/// `graphplay` and `veil` corpus bugs, Dec 12).
///
/// The references are observable: they make an element shared (`is_exclusive` false) while it is
/// in the set. A port whose original's behavior reads reference counts (caches that store only
/// shared terms, `is_likely_unshared` fast paths) keeps a bare-address set over objects kept
/// alive otherwise (the walked root, or a vector of the inputs, as slean-frontend's
/// instantiate_mvars does).
pub struct PtrSet<K: Value> {
    map: HashMap<usize, K, BuildHasherDefault<AddrHasher>>,
}

impl<K: Value> PtrSet<K> {
    pub fn new() -> Self {
        PtrSet {
            map: HashMap::default(),
        }
    }
    pub fn with_capacity(n: usize) -> Self {
        PtrSet {
            map: HashMap::with_capacity_and_hasher(n, Default::default()),
        }
    }
    /// Adds `k` (taking a new reference to it); whether it was absent.
    pub fn insert(&mut self, k: &K) -> bool {
        match self.map.entry(k.as_obj().addr()) {
            std::collections::hash_map::Entry::Occupied(_) => false,
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(k.clone());
                true
            }
        }
    }
    pub fn contains(&self, k: &K) -> bool {
        self.map.contains_key(&k.as_obj().addr())
    }
    /// Removes `k` (dropping the set's reference); whether it was present.
    pub fn remove(&mut self, k: &K) -> bool {
        self.map.remove(&k.as_obj().addr()).is_some()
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

impl<K: Value> Default for PtrSet<K> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod ptr_set_tests {
    use super::PtrSet;
    use crate::{LString, Obj, Value};

    /// spec 003 FR16: a set by identity keeps its elements alive, so a freed temporary's address
    /// is never mistaken for a visited element.
    #[test]
    fn ptr_set_keeps_its_elements_alive() {
        let mut seen = PtrSet::<Obj>::new();
        let a = LString::new("a").into_obj();
        let addr = a.addr();
        assert!(seen.insert(&a));
        assert!(!seen.insert(&a), "an element is inserted once");
        assert!(!a.is_exclusive(), "the set holds a reference");
        drop(a);
        // The address stays taken while the set holds the object: a new object gets another.
        let b = LString::new("b").into_obj();
        assert_ne!(b.addr(), addr);
        assert!(!seen.contains(&b));
        assert!(seen.insert(&b));
        assert_eq!(seen.len(), 2);
        assert!(seen.remove(&b));
        assert!(b.is_exclusive(), "removal drops the set's reference");
        seen.clear();
        assert!(seen.is_empty());
        // Equal values are distinct objects: identity, not equality.
        let (c, d) = (LString::new("c").into_obj(), LString::new("c").into_obj());
        assert!(seen.insert(&c) && seen.insert(&d));
    }
}
