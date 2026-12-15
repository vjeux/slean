//! The memo maps of a worker: results by key, for a session.

use super::value::mix2;

/// A memo map key.
pub(crate) trait Key: Copy + Eq + Default {
    /// A 32-bit hash.
    fn hash32(&self) -> u32;
}

impl Key for (u32, u32, u32) {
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
    #[inline(always)]
    fn hash32(&self) -> u32 {
        let h = mix2(u64::from(self.0), u64::from(self.1));
        (h >> 32) as u32
    }
}

/// The bits of a slot's tag that hold the session the slot was written in (its epoch); the
/// others hold its key's hash's high bits.
const EPOCH_MASK: u32 = 0xff;

/// A map from keys to small values for a session: an open-addressing table with linear
/// probing, kept at most half full, whose slots hold a tag (the key's hash with its low byte
/// replaced by the epoch, the session, it was written in), the key and the value. A slot of an
/// earlier epoch is empty, so a session empties the map by moving to the next epoch without
/// writing the table, and only every 255th reset clears it (see [`super::idtable::IdTable`]).
/// A probe compares the tag before the key, and growing rehashes nothing. Entries are never
/// removed one by one: a session empties the map whole.
///
/// Against hashbrown's maps (a hash of the key on every call, a group load, a tag match and a
/// loop over the matches per lookup, a second probe to insert after a lookup missed), on the
/// 200 M lookups and inserts of a Mathlib check.
pub(crate) struct MemoMap<K, V> {
    slots: Vec<(u32, K, V)>,
    mask: usize,
    len: usize,
    /// The current epoch, 1 to 255 (a zeroed slot is empty in every epoch).
    epoch: u32,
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
            slots: vec![(0, K::default(), V::default()); size],
            mask: size - 1,
            len: 0,
            epoch: 1,
        }
    }

    /// The slot a probe for hash `h` starts at (of its tagged bits).
    #[inline(always)]
    fn home(&self, h: u32) -> usize {
        ((u64::from(h & !EPOCH_MASK).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize)
            & self.mask
    }

    /// The value of `k`.
    #[inline(always)]
    pub(crate) fn get(&self, k: &K) -> Option<&V> {
        let h = k.hash32();
        let tag = (h & !EPOCH_MASK) | self.epoch;
        let mut i = self.home(h);
        loop {
            let s = &self.slots[i];
            if s.0 & EPOCH_MASK != self.epoch {
                return None;
            }
            if s.0 == tag && s.1 == *k {
                return Some(&s.2);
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
        if (self.len + 1) * 2 > self.slots.len() {
            self.grow();
        }
        let h = k.hash32();
        let tag = (h & !EPOCH_MASK) | self.epoch;
        let mut i = self.home(h);
        loop {
            let s = &mut self.slots[i];
            if s.0 & EPOCH_MASK != self.epoch {
                *s = (tag, k, v);
                self.len += 1;
                return;
            }
            if s.0 == tag && s.1 == k {
                s.2 = v;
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
        self.slots = vec![(0, K::default(), V::default()); size];
        self.mask = size - 1;
        for s in old {
            if s.0 & EPOCH_MASK == self.epoch {
                let mut i = self.home(s.0);
                while self.slots[i].0 & EPOCH_MASK == self.epoch {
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
            self.slots = vec![(0, K::default(), V::default()); size];
            self.mask = size - 1;
            self.epoch = 1;
        } else if self.len > 0 {
            if self.epoch == EPOCH_MASK {
                self.slots.fill((0, K::default(), V::default()));
                self.epoch = 1;
            } else {
                self.epoch += 1;
            }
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
    }
}

#[cfg(test)]
mod epoch_tests {
    use super::MemoMap;

    /// spec 014 FR1: a reset forgets every entry, also across the 255 resets after which the
    /// epochs start over (a slot of an earlier session is never read as an entry).
    #[test]
    fn a_memo_map_forgets_its_entries_at_every_reset() {
        let mut m: MemoMap<(u32, u32), u32> = MemoMap::with_capacity(64);
        for round in 0..700u32 {
            for i in 0..40u32 {
                assert_eq!(m.get(&(i, i ^ 5)), None, "round {round}, key {i}");
            }
            // Each round sets a different number of keys, values naming the round.
            for i in 0..(round % 40) {
                m.insert((i, i ^ 5), round);
            }
            for i in 0..(round % 40) {
                assert_eq!(m.get(&(i, i ^ 5)), Some(&round));
            }
            m.reset(64);
            assert_eq!(m.len(), 0);
        }
    }
}
