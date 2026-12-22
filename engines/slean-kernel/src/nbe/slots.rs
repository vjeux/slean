//! spec 014 FR15, FR85: a worker's direct-mapped tables, which it hands to the next one with what they hold
//! cleared.

/// A direct-mapped table of `N` entries, a power of two: an entry another one took the place of is found
/// again another way.
///
/// An entry is written by [`Slots::put`], which records its slot, or by [`Slots::keep`], for one that stays
/// from check to check. [`Slots::clear`] empties what `put` wrote since the last time: no entry outlives it
/// unnoticed, and a small check pays for what it wrote, not for the table (a worker is made for each
/// declaration the elaborator adds).
pub(super) struct Slots<T, const N: usize> {
    table: Box<[T; N]>,
    empty: T,
    /// The slots `put` wrote since the last clear, up to a quarter of them.
    written: Vec<u32>,
    /// Whether it wrote more: then the whole table is cleared.
    many: bool,
}

impl<T: Copy, const N: usize> Slots<T, N> {
    /// `N - 1`: a slot is taken from a hash's last bits.
    const MASK: usize = {
        assert!(N.is_power_of_two() && N <= 1 << 32);
        N - 1
    };

    /// A table of `empty` ones, which no key asked for equals.
    pub(super) fn new(empty: T) -> Self {
        let table = vec![empty; N].into_boxed_slice().try_into();
        Slots {
            table: match table {
                Ok(t) => t,
                Err(_) => unreachable!("a vector of N elements"),
            },
            empty,
            written: Vec::new(),
            many: false,
        }
    }

    /// The entry in the slot of `hash`.
    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // masked to the table's size
    pub(super) fn get(&self, hash: usize) -> T {
        self.table[hash & Self::MASK]
    }

    /// Puts `entry` in the slot of `hash`, until the next clear.
    #[inline(always)]
    pub(super) fn put(&mut self, hash: usize, entry: T) {
        if !self.many {
            if self.written.len() < N / 4 {
                self.written.push((hash & Self::MASK) as u32);
            } else {
                self.many = true;
            }
        }
        self.keep(hash, entry);
    }

    /// Puts `entry` in the slot of `hash` for good: it holds for every check of the worker's store.
    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // masked to the table's size
    pub(super) fn keep(&mut self, hash: usize, entry: T) {
        self.table[hash & Self::MASK] = entry;
    }

    /// Empties the slots `put` wrote.
    #[allow(clippy::indexing_slicing)] // slots of this table
    pub(super) fn clear(&mut self) {
        if self.many {
            self.clear_all();
        } else {
            for s in self.written.drain(..) {
                self.table[s as usize] = self.empty;
            }
        }
    }

    /// Empties the table, what stays from check to check included.
    pub(super) fn clear_all(&mut self) {
        self.table.fill(self.empty);
        self.written.clear();
        self.many = false;
    }

    pub(super) fn bytes(&self) -> usize {
        std::mem::size_of_val(&*self.table) + self.written.capacity() * 4
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR15, FR85: a cleared table holds nothing that was put in it, whether a few slots were
    /// written, all of them, or one of them twice, and what was put to stay is there but where another
    /// entry took its place.
    #[test]
    fn a_cleared_table_holds_only_what_stays() {
        const N: usize = 64;
        const NONE: u32 = u32::MAX;
        let mut t = Slots::<u32, N>::new(NONE);
        for n in [0, 1, N / 4 - 1, N / 4, N / 4 + 1, N, 3 * N] {
            for stay in [false, true] {
                if stay {
                    t.keep(5, 500);
                    t.keep(N + 63, 6300);
                }
                for i in 0..n {
                    t.put(i * 7, i as u32);
                    assert_eq!(t.get(i * 7), i as u32);
                    assert_eq!(t.get(i * 7 + N), i as u32);
                }
                let written = |s: usize| (0..n).any(|i| i * 7 % N == s);
                t.clear();
                for s in 0..N {
                    // (Past a quarter of the slots the whole table is emptied.)
                    let kept = stay && n <= N / 4 && !written(s);
                    let entry = match s {
                        5 if kept => 500,
                        63 if kept => 6300,
                        _ => NONE,
                    };
                    assert_eq!(t.get(s), entry, "slot {s} after {n}");
                }
                t.clear_all();
                assert!((0..N).all(|s| t.get(s) == NONE));
            }
        }
    }
}
