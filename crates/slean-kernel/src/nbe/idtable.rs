//! The hash-consing indexes of a worker's values and environments.

/// The ids of a worker's values (or environments) by their 32-bit hash: an open-addressing
/// table with linear probing, sized to be half full and grown at three quarters (a session
/// overshoots its value count by up to a declaration's values). A slot holds an id plus one (0: empty)
/// and the id's hash, so a probe compares hashes before it reads a node, and growing rehashes
/// no node. Entries are never removed: a session empties the table whole ([`IdTable::reset`]).
///
/// A probe costs a load, two compares and a branch, against hashbrown's group load, tag match
/// and match loop, on 700 M lookups of a Mathlib check.
pub(crate) struct IdTable {
    slots: Vec<[u32; 2]>,
    mask: usize,
    len: usize,
}

/// Slots for `n` entries: twice as many, a power of two.
fn size_for(n: usize) -> usize {
    (n.max(8) * 2).next_power_of_two()
}

impl IdTable {
    /// An empty table with room for `n` entries.
    pub(crate) fn with_capacity(n: usize) -> Self {
        let size = size_for(n);
        IdTable {
            slots: vec![[0, 0]; size],
            mask: size - 1,
            len: 0,
        }
    }

    /// The slot a probe for `h32` starts at: the high bits of a multiplicative hash, the best
    /// mixed of its product.
    #[inline(always)]
    fn home(&self, h32: u32) -> usize {
        ((u64::from(h32).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize) & self.mask
    }

    /// The id under `h32` for which `eq` holds.
    #[inline(always)]
    pub(crate) fn find(&self, h32: u32, mut eq: impl FnMut(u32) -> bool) -> Option<u32> {
        let mut i = self.home(h32);
        loop {
            let [id1, h] = self.slots[i];
            if id1 == 0 {
                return None;
            }
            if h == h32 && eq(id1 - 1) {
                return Some(id1 - 1);
            }
            i = (i + 1) & self.mask;
        }
    }

    /// Adds `id`, which the table does not hold, under `h32`.
    #[inline(always)]
    pub(crate) fn insert(&mut self, h32: u32, id: u32) {
        if (self.len + 1) * 4 > self.slots.len() * 3 {
            self.grow();
        }
        let mut i = self.home(h32);
        while self.slots[i][0] != 0 {
            i = (i + 1) & self.mask;
        }
        self.slots[i] = [id + 1, h32];
        self.len += 1;
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let old = std::mem::take(&mut self.slots);
        let size = old.len() * 2;
        self.slots = vec![[0, 0]; size];
        self.mask = size - 1;
        for s in old {
            if s[0] != 0 {
                let mut i = self.home(s[1]);
                while self.slots[i][0] != 0 {
                    i = (i + 1) & self.mask;
                }
                self.slots[i] = s;
            }
        }
    }

    /// Empties the table, back to room for `keep` entries if it grew past that: a probe into
    /// a sparse table of many megabytes misses the caches however few its entries.
    pub(crate) fn reset(&mut self, keep: usize) {
        let size = size_for(keep);
        if self.slots.len() > size {
            self.slots = vec![[0, 0]; size];
            self.mask = size - 1;
        } else {
            self.slots.fill([0, 0]);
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
    use super::IdTable;

    /// spec 014 FR1: the hash-consing index finds every id it holds under its hash (colliding
    /// hashes included, through growth and resets) and nothing else.
    #[test]
    fn the_id_table_finds_what_it_holds() {
        let mut t = IdTable::with_capacity(4);
        // Ids 0..1000, hashes with many collisions (id % 37).
        for id in 0..1000u32 {
            assert_eq!(t.find(id % 37, |x| x == id), None);
            t.insert(id % 37, id);
        }
        assert_eq!(t.len(), 1000);
        for id in 0..1000u32 {
            assert_eq!(t.find(id % 37, |x| x == id), Some(id));
            assert_eq!(t.find(id % 37 + 1000, |x| x == id), None);
        }
        t.reset(4);
        assert_eq!(t.len(), 0);
        assert_eq!(t.find(5, |_| true), None);
        t.insert(5, 7);
        assert_eq!(t.find(5, |x| x == 7), Some(7));
    }
}
