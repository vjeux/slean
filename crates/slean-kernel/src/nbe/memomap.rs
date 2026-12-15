//! The memo maps of a worker: results by key, for a session.

use super::value::mix2;

/// A memo map key.
pub(crate) trait Key: Copy + Eq {
    /// The key no entry has: it marks an empty slot.
    const EMPTY: Self;
    /// A 32-bit hash.
    fn hash32(&self) -> u32;
}

impl Key for (u32, u32, u32) {
    /// An expression id of `u32::MAX` is no expression (`ExprId::NONE`).
    const EMPTY: Self = (u32::MAX, u32::MAX, u32::MAX);
    #[inline(always)]
    fn hash32(&self) -> u32 {
        let h = mix2(
            u64::from(self.0) | (u64::from(self.1) << 32),
            u64::from(self.2),
        );
        (h >> 32) as u32
    }
}

impl Key for (u32, u32) {
    /// Two values of `u32::MAX` are no values (`V::NONE`).
    const EMPTY: Self = (u32::MAX, u32::MAX);
    #[inline(always)]
    fn hash32(&self) -> u32 {
        let h = mix2(u64::from(self.0), u64::from(self.1));
        (h >> 32) as u32
    }
}

/// A map from keys to small values for a session: an open-addressing table with linear
/// probing, kept at most half full, whose slots hold the key ([`Key::EMPTY`]: empty) and the
/// value. Entries are never removed one by one: a session empties the map whole.
///
/// Against hashbrown's maps (a hash of the key on every call, a group load, a tag match and a
/// loop over the matches per lookup, a second probe to insert after a lookup missed), on the
/// 200 M lookups and inserts of a Mathlib check. The slots hold no hash: a slot of the
/// expression maps is 16 bytes (4 to a cache line, none across two) where a stored hash made it
/// 20, and a probe compares the key itself.
pub(crate) struct MemoMap<K, V> {
    slots: Vec<(K, V)>,
    mask: usize,
    len: usize,
}

/// Slots for `n` entries: twice as many, a power of two.
fn size_for(n: usize) -> usize {
    (n.max(8) * 2).next_power_of_two()
}

impl<K: Key, V: Copy + Default> MemoMap<K, V> {
    /// An empty map with room for `n` entries.
    pub(crate) fn with_capacity(n: usize) -> Self {
        let size = size_for(n);
        MemoMap {
            slots: vec![(K::EMPTY, V::default()); size],
            mask: size - 1,
            len: 0,
        }
    }

    /// The slot a probe for `h` starts at.
    #[inline(always)]
    fn home(&self, h: u32) -> usize {
        ((u64::from(h).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize) & self.mask
    }

    /// The value of `k`.
    #[inline(always)]
    pub(crate) fn get(&self, k: &K) -> Option<&V> {
        debug_assert!(*k != K::EMPTY);
        let mut i = self.home(k.hash32());
        loop {
            let s = &self.slots[i];
            if s.0 == *k {
                return Some(&s.1);
            }
            if s.0 == K::EMPTY {
                return None;
            }
            i = (i + 1) & self.mask;
        }
    }

    /// Whether `k` has a value.
    #[inline(always)]
    pub(crate) fn contains_key(&self, k: &K) -> bool {
        self.get(k).is_some()
    }

    /// Sets the value of `k`.
    #[inline(always)]
    pub(crate) fn insert(&mut self, k: K, v: V) {
        debug_assert!(k != K::EMPTY);
        if (self.len + 1) * 2 > self.slots.len() {
            self.grow();
        }
        let mut i = self.home(k.hash32());
        loop {
            let s = &mut self.slots[i];
            if s.0 == k {
                s.1 = v;
                return;
            }
            if s.0 == K::EMPTY {
                *s = (k, v);
                self.len += 1;
                return;
            }
            i = (i + 1) & self.mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let old = std::mem::take(&mut self.slots);
        let size = old.len() * 2;
        self.slots = vec![(K::EMPTY, V::default()); size];
        self.mask = size - 1;
        for s in old {
            if s.0 != K::EMPTY {
                let mut i = self.home(s.0.hash32());
                while self.slots[i].0 != K::EMPTY {
                    i = (i + 1) & self.mask;
                }
                self.slots[i] = s;
            }
        }
    }

    /// Empties the map, back to room for `keep` entries if it grew past that: a probe into a
    /// sparse table of many megabytes misses the caches however few its entries.
    pub(crate) fn reset(&mut self, keep: usize) {
        let size = size_for(keep);
        if self.slots.len() > size {
            self.slots = vec![(K::EMPTY, V::default()); size];
            self.mask = size - 1;
        } else if self.len > 0 {
            self.slots.fill((K::EMPTY, V::default()));
        }
        self.len = 0;
    }

    /// The number of entries.
    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.len
    }
}

#[cfg(test)]
mod tests {
    use super::MemoMap;

    /// spec 014 FR1: a memo map gives back the last value set for every key (through growth and
    /// resets) and nothing for a key never set.
    #[test]
    fn memo_maps_give_back_what_was_set() {
        let mut m: MemoMap<(u32, u32, u32), u32> = MemoMap::with_capacity(4);
        for i in 0..2000u32 {
            assert_eq!(m.get(&(i, i % 7, 3)), None);
            m.insert((i, i % 7, 3), i);
        }
        for i in 0..2000u32 {
            m.insert((i, i % 7, 3), i + 1);
        }
        assert_eq!(m.len(), 2000);
        for i in 0..2000u32 {
            assert_eq!(m.get(&(i, i % 7, 3)), Some(&(i + 1)));
            assert!(!m.contains_key(&(i, i % 7, 4)));
        }
        m.reset(4);
        assert_eq!(m.len(), 0);
        assert_eq!(m.get(&(1, 1, 3)), None);
        let mut s: MemoMap<(u32, u32), ()> = MemoMap::with_capacity(2);
        s.insert((u32::MAX, 0), ());
        assert!(s.contains_key(&(u32::MAX, 0)));
        assert!(!s.contains_key(&(0, u32::MAX)));
        assert!(!s.contains_key(&(0, 0)));
    }
}
