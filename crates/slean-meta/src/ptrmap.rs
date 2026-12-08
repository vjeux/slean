//! A map from object addresses to owned Lean objects, for the per-call caches of traversals that
//! cache shared nodes by address (as Lean's C++ `replace_fn` does with a `std::unordered_map`):
//! open addressing with linear probing, no deletion. Clearing is O(1) (a generation counter), so
//! one map per thread can serve every call without reallocating or wiping it.

/// Address-keyed map; values are opaque words (owned objects for the callers).
pub struct PtrMap {
    keys: Vec<usize>,
    vals: Vec<usize>,
    /// The generation that wrote each slot; a slot is live iff it holds the current one.
    gens: Vec<u32>,
    gen_: u32,
    /// Live slots, in insertion order (for releasing the values).
    live: Vec<u32>,
}

impl Default for PtrMap {
    fn default() -> Self {
        Self::new()
    }
}

impl PtrMap {
    pub fn new() -> PtrMap {
        PtrMap {
            keys: Vec::new(),
            vals: Vec::new(),
            gens: Vec::new(),
            gen_: 1,
            live: Vec::new(),
        }
    }

    pub fn len(&self) -> usize {
        self.live.len()
    }

    pub fn is_empty(&self) -> bool {
        self.live.is_empty()
    }

    #[inline]
    fn slot(key: usize, mask: usize) -> usize {
        // Objects are 8-byte aligned; Fibonacci hashing of the address spreads them.
        ((key >> 3).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 20) & mask
    }

    /// The value stored for `key`.
    #[inline]
    pub fn get(&self, key: usize) -> Option<usize> {
        if self.keys.is_empty() {
            return None;
        }
        let mask = self.keys.len() - 1;
        let mut i = Self::slot(key, mask);
        loop {
            if self.gens[i] != self.gen_ {
                return None;
            }
            if self.keys[i] == key {
                return Some(self.vals[i]);
            }
            i = (i + 1) & mask;
        }
    }

    /// Inserts `key -> val`; `key` must not be present (callers look it up first).
    pub fn insert(&mut self, key: usize, val: usize) {
        if (self.live.len() + 1) * 2 > self.keys.len() {
            self.grow();
        }
        let mask = self.keys.len() - 1;
        let mut i = Self::slot(key, mask);
        while self.gens[i] == self.gen_ {
            debug_assert!(self.keys[i] != key, "PtrMap::insert of a present key");
            i = (i + 1) & mask;
        }
        self.keys[i] = key;
        self.vals[i] = val;
        self.gens[i] = self.gen_;
        self.live.push(i as u32);
    }

    fn grow(&mut self) {
        let cap = (self.keys.len() * 2).max(256);
        let old: Vec<(usize, usize)> = self
            .live
            .iter()
            .map(|&i| (self.keys[i as usize], self.vals[i as usize]))
            .collect();
        self.keys = vec![0; cap];
        self.vals = vec![0; cap];
        self.gens = vec![0; cap];
        self.gen_ = 1;
        self.live.clear();
        for (k, v) in old {
            self.insert(k, v);
        }
    }

    /// The stored values, in insertion order.
    pub fn values(&self) -> impl Iterator<Item = usize> + '_ {
        self.live.iter().map(|&i| self.vals[i as usize])
    }

    /// Forgets every entry (the values are not released: callers release them first).
    pub fn clear(&mut self) {
        self.live.clear();
        if self.gen_ == u32::MAX {
            self.gens.iter_mut().for_each(|g| *g = 0);
            self.gen_ = 1;
        } else {
            self.gen_ += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn insert_get_grow_clear() {
        let mut m = PtrMap::new();
        assert_eq!(m.get(8), None);
        for round in 0..3usize {
            for i in 1..10_000usize {
                m.insert(i * 8, i + round);
            }
            assert_eq!(m.len(), 9_999);
            for i in 1..10_000usize {
                assert_eq!(m.get(i * 8), Some(i + round));
            }
            assert_eq!(m.get(10_000 * 8), None);
            assert_eq!(
                m.values().sum::<usize>(),
                (1..10_000usize).map(|i| i + round).sum()
            );
            m.clear();
            assert!(m.is_empty());
            assert_eq!(m.get(8), None);
        }
    }
}
