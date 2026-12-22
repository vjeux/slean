//! The memo maps of a worker: results by key, for a session.

use super::value::mix2;

/// A memo map key.
pub(crate) trait Key: Copy + Eq + Default {
    /// A 32-bit hash, never 0 (0 marks an empty slot).
    fn hash32(&self) -> u32;
}

impl Key for (u32, u32, u32) {
    #[inline(always)]
    fn hash32(&self) -> u32 {
        let h = mix2(
            u64::from(self.0) | (u64::from(self.1) << 32),
            u64::from(self.2),
        );
        ((h >> 32) as u32) | 1
    }
}

impl Key for u32 {
    #[inline(always)]
    fn hash32(&self) -> u32 {
        ((mix2(u64::from(*self), 0) >> 32) as u32) | 1
    }
}

impl Key for (u32, u32) {
    #[inline(always)]
    fn hash32(&self) -> u32 {
        let h = mix2(u64::from(self.0), u64::from(self.1));
        ((h >> 32) as u32) | 1
    }
}

/// A map from keys to small values for a session: an open-addressing table with linear
/// probing, kept at most half full, whose slots hold the key's hash (0: empty), the key and
/// the value. A probe compares the stored hash before the key, and growing rehashes nothing.
/// Entries are never removed one by one: a session empties the map whole.
///
/// Against hashbrown's maps (a hash of the key on every call, a group load, a tag match and a
/// loop over the matches per lookup, a second probe to insert after a lookup missed), on the
/// 200 M lookups and inserts of a Mathlib check.
pub(crate) struct MemoMap<K, V> {
    slots: Vec<(u32, K, V)>,
    mask: usize,
    len: usize,
    /// The slots filled since the map was last emptied, while `tracked` (at most an eighth of
    /// the slots): emptying a map a small session used clears those alone (spec 014 FR60).
    filled: Vec<u32>,
    tracked: bool,
    /// The most slots it grows to ([`MAX_SLOTS`]; `usize::MAX` for a map whose entries are no
    /// cache's, [`MemoMap::unbounded`]).
    most: usize,
}

/// The most slots a map grows to: one that would grow past them empties instead (its entries
/// are a cache's). One declaration of the RH export grew its worker's inference memo to 3 GiB
/// (128 M slots) over 1.3 M values, from a term inferred in many environments that agree on
/// the slots it reads (spec 014 FR17).
#[cfg(not(test))]
const MAX_SLOTS: usize = 1 << 24;
#[cfg(test)]
const MAX_SLOTS: usize = 1 << 13;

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
            filled: Vec::new(),
            tracked: true,
            most: MAX_SLOTS,
        }
    }

    /// An empty map with room for `n` entries that never forgets one: an answer that could be another
    /// one if it was looked for again (spec 014 FR85).
    pub(crate) fn unbounded(n: usize) -> Self {
        MemoMap {
            most: usize::MAX,
            ..MemoMap::with_capacity(n)
        }
    }

    /// The slot a probe for `h` starts at.
    #[inline(always)]
    fn home(&self, h: u32) -> usize {
        ((u64::from(h).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize) & self.mask
    }

    /// The value of `k`.
    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // slots are hashes masked to the table's size
    pub(crate) fn get(&self, k: &K) -> Option<&V> {
        let h = k.hash32();
        let mut i = self.home(h);
        loop {
            let s = &self.slots[i];
            if s.0 == 0 {
                return None;
            }
            if s.0 == h && s.1 == *k {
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
    #[allow(clippy::indexing_slicing)] // slots are hashes masked to the table's size
    pub(crate) fn insert(&mut self, k: K, v: V) {
        if (self.len + 1) * 2 > self.slots.len() {
            if self.slots.len() >= self.most {
                self.empty();
            } else {
                self.grow();
            }
        }
        let h = k.hash32();
        let mut i = self.home(h);
        loop {
            let s = &mut self.slots[i];
            if s.0 == 0 {
                *s = (h, k, v);
                self.len += 1;
                if self.tracked {
                    self.note_filled(i);
                }
                return;
            }
            if s.0 == h && s.1 == k {
                s.2 = v;
                return;
            }
            i = (i + 1) & self.mask;
        }
    }

    /// Removes `k`'s entry, if any (spec 014 FR30: a region's entries go when it is rolled
    /// back): the entries after it in its run move back over the hole, so that every entry
    /// stays reachable from its home slot.
    #[allow(clippy::indexing_slicing)] // slots are hashes masked to the table's size
    pub(crate) fn remove(&mut self, k: &K) {
        let h = k.hash32();
        let mut i = self.home(h);
        loop {
            let s = &self.slots[i];
            if s.0 == 0 {
                return;
            }
            if s.0 == h && s.1 == *k {
                break;
            }
            i = (i + 1) & self.mask;
        }
        let mut j = i;
        loop {
            j = (j + 1) & self.mask;
            let s = self.slots[j];
            if s.0 == 0 {
                break;
            }
            let home = self.home(s.0);
            let movable = if i <= j {
                home <= i || home > j
            } else {
                home <= i && home > j
            };
            if movable {
                self.slots[i] = s;
                i = j;
            }
        }
        self.slots[i] = (0, K::default(), V::default());
        self.len -= 1;
    }

    /// Records that slot `i` was filled, or stops recording once that is more than an eighth of
    /// the slots (emptying then fills them all).
    #[inline(always)]
    fn note_filled(&mut self, i: usize) {
        if self.filled.len() < self.slots.len() / 8 {
            self.filled.push(i as u32);
        } else {
            self.tracked = false;
        }
    }

    /// Drops every entry, keeping the slots: those filled since the last time, if known, else
    /// all of them.
    #[allow(clippy::indexing_slicing)] // the dirty list holds slots of this table
    fn clear_slots(&mut self) {
        if self.tracked {
            for &i in &self.filled {
                self.slots[i as usize] = (0, K::default(), V::default());
            }
        } else {
            self.slots.fill((0, K::default(), V::default()));
        }
        self.filled.clear();
        self.tracked = true;
        self.len = 0;
    }

    /// Drops every entry, keeping the slots: a map at its bound that would grow.
    #[cold]
    #[inline(never)]
    fn empty(&mut self) {
        self.clear_slots();
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // slots are hashes masked to the table's size
    fn grow(&mut self) {
        let old = std::mem::take(&mut self.slots);
        let size = old.len() * 2;
        self.slots = vec![(0, K::default(), V::default()); size];
        self.mask = size - 1;
        // The entries move: which slots they fill is no longer recorded.
        self.filled.clear();
        self.tracked = false;
        for s in old {
            if s.0 != 0 {
                let mut i = self.home(s.0);
                while self.slots[i].0 != 0 {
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
            self.filled.clear();
            self.tracked = true;
        } else if self.len > 0 || !self.tracked {
            self.clear_slots();
        }
        self.len = 0;
    }

    /// The number of entries.
    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// Its entries (spec 014 FR30's check after a rollback).
    #[cfg(debug_assertions)]
    pub(crate) fn entries(&self) -> impl Iterator<Item = (&K, &V)> {
        self.slots.iter().filter(|s| s.0 != 0).map(|s| (&s.1, &s.2))
    }

    /// The heap bytes of its slots.
    pub(crate) fn bytes(&self) -> usize {
        self.slots.capacity() * std::mem::size_of::<(u32, K, V)>()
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

    /// spec 014 FR60: emptying a map clears every slot its entries filled, whether it recorded
    /// them (few entries, some removed) or not (more than an eighth of its slots, or grown), and
    /// a map emptied that way keeps its slots.
    #[test]
    fn emptying_a_memo_map_clears_the_slots_it_filled() {
        let empty = |m: &MemoMap<(u32, u32), u32>| m.slots.iter().all(|s| s.0 == 0);
        let mut m: MemoMap<(u32, u32), u32> = MemoMap::with_capacity(1 << 10);
        let (size, ptr) = (m.slots.len(), m.slots.as_ptr());
        for i in 0..40u32 {
            m.insert((i, 1), i);
        }
        m.remove(&(3, 1));
        m.remove(&(17, 1));
        assert!(m.tracked && m.filled.len() == 40);
        m.reset(1 << 10);
        assert!(empty(&m) && m.len() == 0 && m.filled.is_empty());
        assert_eq!((m.slots.len(), m.slots.as_ptr()), (size, ptr));
        // Past an eighth of the slots: not recorded, every slot cleared.
        for i in 0..(size as u32 / 8 + 10) {
            m.insert((i, 2), i);
        }
        assert!(!m.tracked);
        m.reset(1 << 10);
        assert!(empty(&m) && m.tracked);
        // Grown past its slots, then reset to its size.
        for i in 0..(size as u32) {
            m.insert((i, 3), i);
        }
        assert!(m.slots.len() > size);
        m.reset(1 << 10);
        assert!(empty(&m) && m.slots.len() == size);
        for i in 0..5u32 {
            m.insert((i, 4), i);
        }
        assert_eq!(m.get(&(4, 4)), Some(&4));
        assert_eq!(m.get(&(4, 3)), None);
    }

    /// spec 014 FR30: entries removed from a memo map, in any order and across growths, are gone,
    /// and every other entry still has its value.
    #[test]
    fn a_memo_map_keeps_what_is_left_after_removals() {
        let mut m: MemoMap<(u32, u32), u32> = MemoMap::with_capacity(4);
        for i in 0..3000u32 {
            m.insert((i % 7, i), i);
        }
        let gone = |i: u32| i % 5 == 2 || (2000..2600).contains(&i);
        for i in (0..3000u32).rev().filter(|&i| gone(i) && i % 2 == 0) {
            m.remove(&(i % 7, i));
        }
        for i in (0..3000u32).filter(|&i| gone(i) && i % 2 == 1) {
            m.remove(&(i % 7, i));
        }
        // Removing what is not there changes nothing.
        m.remove(&(9, 9));
        for i in 0..3000u32 {
            assert_eq!(m.get(&(i % 7, i)).copied(), (!gone(i)).then_some(i), "{i}");
        }
        assert_eq!(m.len(), (0..3000u32).filter(|&i| !gone(i)).count());
    }

    /// spec 014 FR85: a map that must not forget grows past the bound of a cache's and keeps every entry.
    #[test]
    fn an_unbounded_map_keeps_every_entry() {
        let mut m: MemoMap<(u32, u32), u32> = MemoMap::unbounded(4);
        let n = 4 * super::MAX_SLOTS as u32;
        for i in 0..n {
            m.insert((i, i + 1), i);
        }
        assert!(m.slots.len() > super::MAX_SLOTS);
        assert!((0..n).all(|i| m.get(&(i, i + 1)) == Some(&i)));
        m.reset(4);
        assert_eq!(
            (m.len(), m.get(&(0, 1))),
            (0, None),
            "a new session's is empty"
        );
        for i in 0..n {
            m.insert((i, i + 1), i);
        }
        assert_eq!(m.len(), n as usize, "and as unbounded");
    }

    /// spec 014 FR17: a map stops growing at its bound and empties instead, its entries a cache's:
    /// what it answers is still the last value set, and its slots stay at the bound.
    #[test]
    fn a_memo_map_at_its_bound_empties_instead_of_growing() {
        let mut m: MemoMap<(u32, u32, u32), u32> = MemoMap::with_capacity(4);
        for i in 0..(4 * super::MAX_SLOTS as u32) {
            m.insert((i, 1, 2), i);
            assert!(m.slots.len() <= super::MAX_SLOTS);
        }
        assert!(m.len() <= super::MAX_SLOTS / 2);
        for i in 0..(4 * super::MAX_SLOTS as u32) {
            if let Some(&v) = m.get(&(i, 1, 2)) {
                assert_eq!(v, i);
            }
        }
        let last = 4 * super::MAX_SLOTS as u32 - 1;
        assert_eq!(m.get(&(last, 1, 2)), Some(&last));
    }
}
