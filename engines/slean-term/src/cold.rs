//! spec 014 DEC-20: the cold fields of a frozen store's expressions (a binder's name and info, a
//! `let`'s name and body, a projection's structure), kept apart from the nodes the kernel and the
//! elaborator's engines walk: the entries of the expressions that have them, in id order, found
//! by rank.

use crate::node::Cold;

/// The cold fields of expressions `0..n`: bit `i % 64` of `bits[i / 64]` is set when expression
/// `i` has an entry, `ranks[w]` counts the entries of the expressions before word `w`'s first,
/// and `entries` holds them in id order.
#[derive(Default)]
pub(crate) struct ColdTable {
    bits: Box<[u64]>,
    ranks: Box<[u32]>,
    entries: Box<[Cold]>,
    /// Some entry is a binder's (a bulk load keeps none, spec 014 DEC-20): when none is, a
    /// binder's cold fields are known to be none without a look at `bits`.
    pub(crate) binders: bool,
}

impl ColdTable {
    /// The table of expressions `0..n` holding the entries `(id, cold)`, given in increasing id
    /// order, each below `n`.
    pub(crate) fn from_sorted(
        n: u32,
        binders: bool,
        entries: impl IntoIterator<Item = (u32, Cold)>,
    ) -> ColdTable {
        let words = (n as usize).div_ceil(64);
        let mut bits = vec![0u64; words].into_boxed_slice();
        let mut list = Vec::new();
        let mut last = None;
        for (id, c) in entries {
            debug_assert!(id < n && last.is_none_or(|l| l < id), "entries in id order");
            last = Some(id);
            bits[(id >> 6) as usize] |= 1 << (id & 63);
            list.push(c);
        }
        let mut ranks = Vec::with_capacity(words);
        let mut r = 0u32;
        for w in &bits {
            ranks.push(r);
            r += w.count_ones();
        }
        ColdTable {
            bits,
            ranks: ranks.into_boxed_slice(),
            entries: list.into_boxed_slice(),
            binders,
        }
    }

    /// The cold fields of expression `e` (none if it has no entry).
    #[inline]
    pub(crate) fn get(&self, e: u32) -> Cold {
        let w = (e >> 6) as usize;
        let bit = 1u64 << (e & 63);
        match self.bits.get(w) {
            Some(&word) if word & bit != 0 => {
                let r = self.ranks[w] + (word & (bit - 1)).count_ones();
                self.entries[r as usize]
            }
            _ => Cold::default(),
        }
    }

    /// The entries, with their expressions, in id order.
    pub(crate) fn iter(&self) -> impl Iterator<Item = (u32, Cold)> + '_ {
        let mut entries = self.entries.iter();
        self.bits.iter().enumerate().flat_map(move |(w, &word)| {
            let mut word = word;
            let mut out = Vec::with_capacity(word.count_ones() as usize);
            while word != 0 {
                let b = word.trailing_zeros();
                word &= word - 1;
                out.push((
                    (w as u32) << 6 | b,
                    *entries.next().expect("one entry per set bit"),
                ));
            }
            out
        })
    }

    /// The number of entries.
    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 DEC-20: an expression's cold fields are found by rank whatever the gaps between
    /// the expressions that have them, and an expression without an entry has none.
    #[test]
    fn cold_fields_are_found_by_rank() {
        let ids = [0u32, 1, 63, 64, 65, 200, 1000, 1023];
        let entry = |id: u32| Cold {
            x: id * 3,
            y: id + 7,
        };
        let t = ColdTable::from_sorted(1024, true, ids.iter().map(|&i| (i, entry(i))));
        assert_eq!(t.len(), ids.len());
        for i in 0..1024 {
            let want = if ids.contains(&i) {
                entry(i)
            } else {
                Cold::default()
            };
            assert_eq!(t.get(i), want, "expression {i}");
        }
        assert_eq!(t.get(5000), Cold::default());
        let back: Vec<_> = t.iter().collect();
        assert_eq!(back, ids.iter().map(|&i| (i, entry(i))).collect::<Vec<_>>());
    }
}
