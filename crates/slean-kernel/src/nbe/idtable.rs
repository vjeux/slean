//! The hash-consing indexes of a worker's values and environments.

/// The bits of a slot's tag that hold the session the slot was written in (its epoch); the
/// others hold its hash's high bits.
const EPOCH_MASK: u32 = 0xff;

/// The ids of a worker's values (or environments) by their 32-bit hash: an open-addressing
/// table with linear probing, sized to be half full and grown at three quarters (a session
/// overshoots its value count by up to a declaration's values). A slot holds an id and a tag:
/// the id's hash with its low byte replaced by the epoch (the session) it was written in. A
/// slot of an earlier epoch is empty, so a session empties the table by moving to the next
/// epoch, without writing the table (an `.olean` closure's check of Init starts ~200 sessions,
/// most of them small, Dec 15), and only every 255th reset clears it. A probe compares tags
/// before it reads a node, and growing rehashes no node. Entries are never removed: a session
/// empties the table whole ([`IdTable::reset`]).
///
/// A probe costs a load, two compares and a branch, against hashbrown's group load, tag match
/// and match loop, on 700 M lookups of a Mathlib check.
pub(crate) struct IdTable {
    slots: Vec<[u32; 2]>,
    mask: usize,
    len: usize,
    /// The current epoch, 1 to 255 (a zeroed slot is empty in every epoch).
    epoch: u32,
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
            epoch: 1,
        }
    }

    /// The slot a probe for `h32` starts at: the high bits of a multiplicative hash of its
    /// tagged bits, the best mixed of its product.
    #[inline(always)]
    fn home(&self, h32: u32) -> usize {
        ((u64::from(h32 & !EPOCH_MASK).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize)
            & self.mask
    }

    /// The tag of an entry under `h32` written now.
    #[inline(always)]
    fn tag(&self, h32: u32) -> u32 {
        (h32 & !EPOCH_MASK) | self.epoch
    }

    /// The id under `h32` for which `eq` holds, or else the empty slot where its probe ended,
    /// where [`IdTable::insert_at`] puts a new entry under `h32` without probing again.
    #[inline(always)]
    pub(crate) fn find_or_vacant(
        &self,
        h32: u32,
        mut eq: impl FnMut(u32) -> bool,
    ) -> Result<u32, usize> {
        let tag = self.tag(h32);
        let mut i = self.home(h32);
        loop {
            let [id, t] = self.slots[i];
            if t & EPOCH_MASK != self.epoch {
                return Err(i);
            }
            if t == tag && eq(id) {
                return Ok(id);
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
        debug_assert_ne!(self.slots[slot][1] & EPOCH_MASK, self.epoch);
        self.slots[slot] = [id, self.tag(h32)];
        self.len += 1;
    }

    /// Adds `id`, which the table does not hold, under `h32`.
    #[inline(always)]
    pub(crate) fn insert(&mut self, h32: u32, id: u32) {
        if (self.len + 1) * 4 > self.slots.len() * 3 {
            self.grow();
        }
        let mut i = self.home(h32);
        while self.slots[i][1] & EPOCH_MASK == self.epoch {
            i = (i + 1) & self.mask;
        }
        self.slots[i] = [id, self.tag(h32)];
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
            if s[1] & EPOCH_MASK == self.epoch {
                let mut i = self.home(s[1]);
                while self.slots[i][1] & EPOCH_MASK == self.epoch {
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
            self.epoch = 1;
        } else if self.len > 0 {
            if self.epoch == EPOCH_MASK {
                self.slots.fill([0, 0]);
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

#[cfg(test)]
mod epoch_tests {
    use super::IdTable;

    /// spec 014 FR1: a reset forgets every id, also across the 255 resets after which the
    /// epochs start over (a slot of an earlier session is never read as an entry).
    #[test]
    fn the_id_table_forgets_its_ids_at_every_reset() {
        let mut t = IdTable::with_capacity(64);
        for round in 0..700u32 {
            for id in 0..40u32 {
                assert!(t.find_or_vacant(id % 7, |_| true).is_err(), "round {round}");
            }
            for id in 0..(round % 40) {
                let slot = t.find_or_vacant(id % 7, |x| x == id).expect_err("not held");
                t.insert_at(slot, id % 7, id);
            }
            for id in 0..(round % 40) {
                assert_eq!(t.find_or_vacant(id % 7, |x| x == id), Ok(id));
            }
            t.reset(64);
            assert_eq!(t.len(), 0);
        }
    }
}
