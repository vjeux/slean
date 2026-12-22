//! [`IdTable`]: a hash-consing index of ids by 32-bit hash.

/// Ids by their 32-bit hash (an overlay's terms, a kernel worker's values and environments): an
/// open-addressing
/// table with linear probing, sized to be half full and grown at three quarters (a session
/// overshoots its value count by up to a declaration's values). A slot holds an id plus one (0: empty)
/// and the id's hash, so a probe compares hashes before it reads a node, and growing rehashes
/// no node. Entries are never removed: a session empties the table whole ([`IdTable::reset`]).
///
/// A probe costs a load, two compares and a branch, against hashbrown's group load, tag match
/// and match loop, on 700 M lookups of a Mathlib check.
pub struct IdTable {
    /// A power of two of slots: an index masked with their count less one is in bounds, which the
    /// compiler sees, so a probe makes no bounds check.
    slots: Vec<[u32; 2]>,
    len: usize,
    /// The slots written since the table was last empty, while they are few ([`IdTable::reset`]
    /// empties only them); `None` once they are many (it empties the whole table).
    written: Option<Vec<u32>>,
}

/// Slots for `n` entries: twice as many, a power of two.
fn size_for(n: usize) -> usize {
    (n.max(8) * 2).next_power_of_two()
}

impl Default for IdTable {
    fn default() -> Self {
        IdTable::with_capacity(0)
    }
}

impl IdTable {
    /// A table of no slots, left in a field moved out of a value about to be dropped
    /// ([`crate::Local::into_parts`]): it is never probed, and making it allocates nothing, where
    /// [`IdTable::default`]'s smallest table cost an allocation for each of the overlay's four
    /// indexes on every question the native checker answers (spec 027 FR39).
    pub(crate) fn spent() -> Self {
        IdTable {
            slots: Vec::new(),
            len: 0,
            written: None,
        }
    }

    /// The slots the table holds room for (the heap it took).
    #[cfg(test)]
    pub(crate) fn slot_room(&self) -> usize {
        self.slots.capacity()
    }

    /// An empty table with room for `n` entries.
    pub fn with_capacity(n: usize) -> Self {
        let size = size_for(n);
        IdTable {
            slots: vec![[0, 0]; size],
            len: 0,
            written: Some(Vec::new()),
        }
    }

    /// Writes slot `i` ([`IdTable::written`]).
    #[inline(always)]
    fn write(&mut self, i: usize, s: [u32; 2]) {
        self.slots[i] = s;
        if let Some(w) = &mut self.written {
            // Past an eighth of the table, emptying it whole is as cheap.
            if w.len() * 8 < self.slots.len() {
                w.push(i as u32);
            } else {
                self.written = None;
            }
        }
    }

    /// The slot a probe for `h32` starts at in a table of `mask + 1` slots: the high bits of a
    /// multiplicative hash, the best mixed of its product.
    #[inline(always)]
    fn home(mask: usize, h32: u32) -> usize {
        ((u64::from(h32).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize) & mask
    }

    /// The id under `h32` for which `eq` holds, or else the empty slot where its probe ended,
    /// where [`IdTable::insert_at`] puts a new entry under `h32` without probing again.
    #[inline(always)]
    pub fn find_or_vacant(&self, h32: u32, mut eq: impl FnMut(u32) -> bool) -> Result<u32, usize> {
        let slots = &self.slots[..];
        let mask = slots.len() - 1;
        let mut i = Self::home(mask, h32);
        loop {
            let [id1, h] = slots[i];
            if id1 == 0 {
                return Err(i);
            }
            if h == h32 && eq(id1 - 1) {
                return Ok(id1 - 1);
            }
            i = (i + 1) & mask;
        }
    }

    /// Adds `id`, which the table does not hold, under `h32` at `slot`: the empty slot
    /// [`IdTable::find_or_vacant`] gave for `h32`, with nothing added since.
    #[inline(always)]
    pub fn insert_at(&mut self, slot: usize, h32: u32, id: u32) {
        if (self.len + 1) * 4 > self.slots.len() * 3 {
            self.grow();
            self.insert(h32, id);
            return;
        }
        debug_assert_eq!(self.slots[slot][0], 0);
        self.write(slot, [id + 1, h32]);
        self.len += 1;
    }

    /// Adds `id`, which the table does not hold, under `h32`.
    #[inline(always)]
    pub fn insert(&mut self, h32: u32, id: u32) {
        if (self.len + 1) * 4 > self.slots.len() * 3 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut i = Self::home(mask, h32);
        while self.slots[i][0] != 0 {
            i = (i + 1) & mask;
        }
        self.write(i, [id + 1, h32]);
        self.len += 1;
    }

    /// Removes `id`, held with hash `h32` (spec 014 FR30: a region's values go when it is rolled
    /// back): the entries after it in its run move back over the hole, so that every entry
    /// stays reachable from its home slot.
    pub fn remove(&mut self, h32: u32, id: u32) {
        let mask = self.slots.len() - 1;
        let mut i = Self::home(mask, h32);
        loop {
            let [id1, _] = self.slots[i];
            if id1 == 0 {
                debug_assert!(false, "id {id} is not in the table");
                return;
            }
            if id1 == id + 1 {
                break;
            }
            i = (i + 1) & mask;
        }
        let mut j = i;
        loop {
            j = (j + 1) & mask;
            let s = self.slots[j];
            if s[0] == 0 {
                break;
            }
            let k = Self::home(mask, s[1]);
            // The entry at `j` may fill the hole at `i` when its home is not cyclically in
            // `(i, j]`.
            let movable = if i <= j {
                k <= i || k > j
            } else {
                k <= i && k > j
            };
            if movable {
                self.write(i, s);
                i = j;
            }
        }
        self.slots[i] = [0, 0];
        self.len -= 1;
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let old = std::mem::take(&mut self.slots);
        let mut slots = vec![[0, 0]; old.len() * 2];
        let mask = slots.len() - 1;
        // Most of the new table is written below: [`IdTable::reset`] empties it whole.
        self.written = None;
        for s in old {
            if s[0] != 0 {
                let mut i = Self::home(mask, s[1]);
                while slots[i][0] != 0 {
                    i = (i + 1) & mask;
                }
                slots[i] = s;
            }
        }
        self.slots = slots;
    }

    /// Empties the table, back to room for `keep` entries if it grew past that: a probe into
    /// a sparse table of many megabytes misses the caches however few its entries.
    ///
    /// Only the slots written since it was last empty are emptied while they are few: a session
    /// for a small declaration writes a few hundred slots of a table of many thousands, and a
    /// table emptied twice in a row (a check's end, then the next session's start) writes none.
    pub fn reset(&mut self, keep: usize) {
        let size = size_for(keep);
        if self.slots.len() > size {
            self.slots = vec![[0, 0]; size];
        } else {
            match self.written.take() {
                Some(w) => {
                    for &i in &w {
                        self.slots[i as usize] = [0, 0];
                    }
                    let mut w = w;
                    w.clear();
                    self.written = Some(w);
                }
                None => self.slots.fill([0, 0]),
            }
        }
        if self.written.is_none() {
            self.written = Some(Vec::new());
        }
        self.len = 0;
    }

    /// Gives back what the table grew to past room for `keep` entries. What it holds is left for
    /// the next session, which empties the table before its first insert ([`IdTable::reset`]).
    pub fn shrink_to(&mut self, keep: usize) {
        let size = size_for(keep);
        if self.slots.len() > size {
            self.slots = vec![[0, 0]; size];
            self.len = 0;
            self.written = Some(Vec::new());
        }
    }

    /// The number of entries.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether it holds no entry.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Empties the table, keeping its room.
    pub fn clear(&mut self) {
        self.reset(self.slots.len() / 2);
    }

    /// The heap bytes of its slots.
    pub fn bytes(&self) -> usize {
        self.slots.capacity() * 8
    }

    /// The ids it holds (spec 014 FR30's check after a rollback).
    pub fn ids(&self) -> impl Iterator<Item = u32> + '_ {
        self.slots.iter().filter(|s| s[0] != 0).map(|s| s[0] - 1)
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

    /// spec 014 FR1: a reset empties every slot whatever wrote it since the last one (a few
    /// inserts, an insert past an eighth of the table, the moves of a removal, a growth), so
    /// that nothing it held is found after it, and an empty table resets to empty.
    #[test]
    fn a_reset_empties_whatever_was_written() {
        let mut t = IdTable::with_capacity(64);
        let empty = |t: &IdTable| t.slots.iter().all(|s| *s == [0, 0]);
        t.reset(64);
        assert!(empty(&t));
        // A few entries, some removed (their runs' entries move back).
        for id in 0..6u32 {
            t.insert(id % 2, id);
        }
        t.remove(0, 0);
        t.remove(1, 3);
        t.reset(64);
        assert!(empty(&t) && t.len() == 0);
        assert!(t.find_or_vacant(0, |_| true).is_err());
        // More than an eighth of the table, then a growth.
        for id in 0..40u32 {
            t.insert(id, id);
        }
        t.reset(64);
        assert!(empty(&t));
        for id in 0..500u32 {
            t.insert(id % 37, id);
        }
        t.reset(500);
        assert!(empty(&t) && t.len() == 0);
        for id in 0..500u32 {
            assert!(t.find_or_vacant(id % 37, |x| x == id).is_err());
        }
        t.insert(5, 7);
        assert_eq!(t.find_or_vacant(5, |x| x == 7), Ok(7));
        // A few slots written in a big table, then the table shrunk: the next reset empties
        // the new table (the record of the old one's slots goes with it).
        let mut t = IdTable::with_capacity(4096);
        t.insert(1, 1);
        t.insert(2, 2);
        t.shrink_to(8);
        t.reset(8);
        assert!(empty(&t) && t.len() == 0);
    }

    /// spec 014 FR30: entries removed from the id table, in any order and across a growth, are
    /// gone, and every other entry is still found.
    #[test]
    fn the_id_table_finds_what_is_left_after_removals() {
        let mut t = IdTable::with_capacity(4);
        // Few distinct hashes: long runs, wrapping around the table.
        let h = |id: u32| id.wrapping_mul(2_654_435_761) % 23;
        for id in 0..3000u32 {
            t.insert(h(id), id);
        }
        let gone = |id: u32| id % 3 == 1 || (1000..1400).contains(&id);
        for id in (0..3000u32).rev().filter(|&id| gone(id) && id % 2 == 0) {
            t.remove(h(id), id);
        }
        for id in (0..3000u32).filter(|&id| gone(id) && id % 2 == 1) {
            t.remove(h(id), id);
        }
        for id in 0..3000u32 {
            let found = t.find_or_vacant(h(id), |x| x == id).is_ok();
            assert_eq!(found, !gone(id), "{id}");
        }
        assert_eq!(t.len(), (0..3000u32).filter(|&id| !gone(id)).count());
    }
}
