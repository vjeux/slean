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

/// The slots written of an empty table of `size` slots: recorded when 32 bits number them all.
fn none_written(size: usize) -> Option<Vec<u32>> {
    (size <= 1 << 32).then(Vec::new)
}

impl Default for IdTable {
    fn default() -> Self {
        IdTable::with_capacity(0)
    }
}

impl IdTable {
    /// A table of no slots, left in a field moved out of a value about to be dropped
    /// ([`crate::Local::leave`]): it is never probed, and making it allocates nothing, where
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
            written: none_written(size),
        }
    }

    /// Writes slot `i` ([`IdTable::written`]).
    #[inline(always)]
    fn write(&mut self, i: usize, s: [u32; 2]) {
        self.slots[i] = s;
        if let Some(w) = &mut self.written {
            // Past an eighth of the table, emptying it whole is as cheap.
            if w.len() * 8 < self.slots.len() {
                // (In 32 bits: `none_written`.)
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

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let old = std::mem::take(&mut self.slots);
        let mut slots = vec![[0, 0]; old.len() * 2];
        let mask = slots.len() - 1;
        // Most of the new table is written below: [`IdTable::reset`] empties it whole.
        self.written = None;
        // (From behind an empty slot on, as a run can go over the end: so those with one hash stay in the order in which they came,
        // and [`IdTable::find_or_vacant`] asks about them in that one.)
        let empty = old.iter().position(|s| s[0] == 0).unwrap_or(0);
        for &s in old[empty..].iter().chain(&old[..empty]) {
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
            self.written = none_written(self.slots.len());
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
            self.written = none_written(size);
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

    /// spec 027 FR47: several with one hash are asked about in the order in which they came, however often the table has grown since:
    /// a question that counts what a comparison takes counts the same.
    #[test]
    fn those_with_one_hash_keep_their_order() {
        let mut over_the_end = 0;
        for case in 0..2000 {
            let r = &mut slean_base::random::Random::of_case(47, case);
            let mut t = IdTable::default();
            let hashes: Vec<u32> = (0..3).map(|_| r.bits() as u32).collect();
            let mut came = [const { Vec::new() }; 3];
            for id in 0..r.below(200) as u32 {
                let last = t.slots.len() - 1;
                let nth = r.below(3) as usize;
                over_the_end += usize::from(t.slots[last][0] != 0 && t.slots[0][0] != 0);
                match r.chance(1, 3) {
                    true => {
                        t.insert(hashes[nth], id);
                        came[nth].push(id);
                    }
                    false => t.insert(r.bits() as u32, id),
                }
            }
            for (h, came) in hashes.iter().zip(&came) {
                let mut asked = Vec::new();
                let none = t.find_or_vacant(*h, |id| {
                    asked.push(id);
                    false
                });
                assert!(none.is_err());
                assert_eq!(asked, *came, "case {case}");
            }
        }
        assert!(over_the_end > 1000, "{over_the_end}");
    }

    /// spec 014 FR1: a reset empties every slot whatever wrote it since the last one (a few
    /// inserts, an insert past an eighth of the table, a growth), so that nothing it held is found
    /// after it, and an empty table resets to empty.
    #[test]
    fn a_reset_empties_whatever_was_written() {
        let mut t = IdTable::with_capacity(64);
        let empty = |t: &IdTable| t.slots.iter().all(|s| *s == [0, 0]);
        t.reset(64);
        assert!(empty(&t));
        // A few entries, in runs.
        for id in 0..6u32 {
            t.insert(id % 2, id);
        }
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
}
