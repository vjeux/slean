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

    /// The id under `h32` for which `eq` holds, or else the empty slot where its probe ended,
    /// where [`IdTable::insert_at`] puts a new entry under `h32` without probing again.
    #[inline(always)]
    pub(crate) fn find_or_vacant(
        &self,
        h32: u32,
        mut eq: impl FnMut(u32) -> bool,
    ) -> Result<u32, usize> {
        let mut i = self.home(h32);
        loop {
            let [id1, h] = self.slots[i];
            if id1 == 0 {
                return Err(i);
            }
            if h == h32 && eq(id1 - 1) {
                return Ok(id1 - 1);
            }
            i = (i + 1) & self.mask;
        }
    }

    /// Adds `id`, which the table does not hold, under `h32` at `slot`: the empty slot
    /// [`IdTable::find_or_vacant`] gave for `h32`, with nothing added since.
    #[inline(always)]
    pub(crate) fn insert_at(&mut self, slot: usize, h32: u32, id: u32) {
        if (self.len + 1) * 4 > self.slots.len() * 3 {
            self.grow();
            self.insert(h32, id);
            return;
        }
        debug_assert_eq!(self.slots[slot][0], 0);
        self.slots[slot] = [id + 1, h32];
        self.len += 1;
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
    /// a sparse table of many megabytes misses the caches however few its entries. A table at
    /// least eight times the room its session needed shrinks to that room
    /// ([`super::memomap::small_room`]).
    pub(crate) fn reset(&mut self, keep: usize) {
        let size = super::memomap::small_room(self.slots.len(), self.len, size_for(keep));
        if self.slots.len() > size {
            self.slots = vec![[0, 0]; size];
            self.mask = size - 1;
        } else if self.len > 0 {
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
        // Ids 0..1000, hashes with many collisions (id % 37), each added at the slot its
        // failed probe ended at (through the table's growth too).
        for id in 0..1000u32 {
            let slot = t
                .find_or_vacant(id % 37, |x| x == id)
                .expect_err("not held yet");
            t.insert_at(slot, id % 37, id);
        }
        assert_eq!(t.len(), 1000);
        for id in 0..1000u32 {
            assert_eq!(t.find_or_vacant(id % 37, |x| x == id), Ok(id));
            assert!(t.find_or_vacant(id % 37 + 1000, |x| x == id).is_err());
        }
        t.reset(4);
        assert_eq!(t.len(), 0);
        assert!(t.find_or_vacant(5, |_| true).is_err());
        t.insert(5, 7);
        assert_eq!(t.find_or_vacant(5, |x| x == 7), Ok(7));
    }
}
