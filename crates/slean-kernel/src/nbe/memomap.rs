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
}

/// Slots for `n` entries: twice as many, a power of two.
fn size_for(n: usize) -> usize {
    (n.max(8) * 2).next_power_of_two()
}

/// The room a table of `slots` slots keeps at a reset after a session of `len` entries, at most
/// `size`: the room of the session (at least [`SMALL_ENTRIES`] entries) when the table has eight
/// times that or more, else `size`. Clearing a table costs its size, not its entries: an
/// `.olean` closure's check of Init at -j1 resets its worker about 130 times, most sessions a
/// few hundred values, and clearing full-size tables took 98 ms of its 6.6 s (Dec 15). A session
/// that needs more grows the table again.
pub(crate) fn small_room(slots: usize, len: usize, size: usize) -> usize {
    let want = size_for(len.max(SMALL_ENTRIES)).min(size);
    if slots >= 8 * want { want } else { size }
}

/// The fewest entries a shrunk table has room for.
const SMALL_ENTRIES: usize = 1024;

impl<K: Key, V: Copy + Default> MemoMap<K, V> {
    /// An empty map with room for `n` entries.
    pub(crate) fn with_capacity(n: usize) -> Self {
        let size = size_for(n);
        MemoMap {
            slots: vec![(0, K::default(), V::default()); size],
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
    pub(crate) fn insert(&mut self, k: K, v: V) {
        if (self.len + 1) * 2 > self.slots.len() {
            self.grow();
        }
        let h = k.hash32();
        let mut i = self.home(h);
        loop {
            let s = &mut self.slots[i];
            if s.0 == 0 {
                *s = (h, k, v);
                self.len += 1;
                return;
            }
            if s.0 == h && s.1 == k {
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
    /// sparse table of many megabytes misses the caches however few its entries. A table at
    /// least eight times the room its session needed shrinks to that room (see [`small_room`]).
    pub(crate) fn reset(&mut self, keep: usize) {
        let size = small_room(self.slots.len(), self.len, size_for(keep));
        if self.slots.len() > size {
            self.slots = vec![(0, K::default(), V::default()); size];
            self.mask = size - 1;
        } else if self.len > 0 {
            self.slots.fill((0, K::default(), V::default()));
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
mod room_tests {
    use super::{MemoMap, size_for, small_room};

    /// spec 014 FR1: after a small session a big table shrinks to the session's room, grows
    /// back for a big session and gives back every value set, and forgets them all at a reset.
    #[test]
    fn a_memo_map_shrinks_to_a_small_sessions_room_and_grows_back() {
        let keep = 1 << 16;
        assert_eq!(
            small_room(size_for(keep), 10, size_for(keep)),
            size_for(1024)
        );
        assert_eq!(
            small_room(size_for(keep), 40_000, size_for(keep)),
            size_for(keep)
        );
        let mut m: MemoMap<(u32, u32), u32> = MemoMap::with_capacity(keep);
        for round in 0..6u32 {
            // Small and big sessions, in turn.
            let n = if round % 2 == 0 { 10 } else { 100_000 };
            for i in 0..n {
                assert_eq!(m.get(&(i, round)), None);
                assert_eq!(m.get(&(i, round.wrapping_sub(1))), None);
                m.insert((i, round), i ^ round);
            }
            for i in 0..n {
                assert_eq!(m.get(&(i, round)), Some(&(i ^ round)));
            }
            m.reset(keep as usize);
            let room = m.slots.len();
            if round % 2 == 0 {
                assert_eq!(room, size_for(1024), "round {round}");
            } else {
                assert_eq!(room, size_for(keep as usize), "round {round}");
            }
        }
    }
}
