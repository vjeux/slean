//! spec 014 DEC-20: the cold fields of a frozen store's expressions (a binder's name and info, a
//! `let`'s name and body, a projection's structure), kept apart from the nodes the kernel and the
//! elaborator's engines walk: the entries of the expressions that have them, in id order, found
//! by rank.

use crate::node::Cold;
use std::cell::Cell;
use std::sync::Arc;

/// The cold fields of some expressions, each with its expression's id, in id order.
pub(crate) type ColdList = Arc<[(u32, Cold)]>;

/// Where the entry of `id` is in `all`, which is in id order, or where it would be, as [`slice::binary_search`] says it:
/// from where the last lookup ended, `at`, when it's there or just after (whoever fixes expressions up or builds them
/// asks for them in id order).
#[inline]
pub(crate) fn find(all: &[(u32, Cold)], at: &Cell<usize>, id: u32) -> Result<usize, usize> {
    let k = at.get();
    let key = |k: usize| all.get(k).map(|&(i, _)| i);
    let found = match key(k) {
        Some(i) if i == id => Ok(k),
        Some(i) if i < id => match key(k + 1) {
            Some(j) if j == id => Ok(k + 1),
            Some(j) if j > id => Err(k + 1),
            None => Err(k + 1),
            Some(_) => all.binary_search_by_key(&id, |&(i, _)| i),
        },
        _ => all.binary_search_by_key(&id, |&(i, _)| i),
    };
    let (Ok(k) | Err(k)) = found;
    at.set(k);
    found
}

/// The cold fields of a bulk load's expressions until the store is frozen: a list for each range of ids that was published
/// ([`crate::BulkExprs::publish`]) and has any, in id order. Whoever builds a range takes its list along, so that
/// nobody waits for him who publishes another one.
#[derive(Default)]
pub(crate) struct BulkColds(Vec<ColdList>);

impl BulkColds {
    /// Those of the next range.
    pub(crate) fn push(&mut self, its: ColdList) {
        let last = self.0.last().and_then(|l| l.last());
        assert!(
            its.first().is_none_or(|f| last.is_none_or(|l| l.0 < f.0)),
            "ranges in id order"
        );
        if !its.is_empty() {
            self.0.push(its);
        }
    }

    /// Those of the ids `lo..hi`, and perhaps of some beside them.
    pub(crate) fn of(&self, lo: u32, hi: u32) -> ColdList {
        let from = self.before(lo);
        let to = (self.0).partition_point(|l| l.first().is_some_and(|e| e.0 < hi));
        match self.0.get(from..to) {
            Some([one]) => one.clone(),
            some => some
                .unwrap_or_default()
                .iter()
                .flat_map(|l| &**l)
                .copied()
                .collect(),
        }
    }

    pub(crate) fn get(&self, id: u32) -> Option<Cold> {
        let its = self.0.get(self.before(id))?;
        let at = its.binary_search_by_key(&id, |e| e.0).ok()?;
        Some(its[at].1)
    }

    /// How many lists have only ids below `id`.
    fn before(&self, id: u32) -> usize {
        (self.0).partition_point(|l| l.last().is_some_and(|e| e.0 < id))
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// All of them, in id order.
    pub(crate) fn iter(&self) -> impl Iterator<Item = (u32, Cold)> + '_ {
        self.0.iter().flat_map(|l| l.iter().copied())
    }
}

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

/// So many of an overlay's expressions are one page of [`GrowingColds`].
const PAGE: usize = 8;

/// The cold fields of an overlay's expressions, which come one by one. Few expressions have any where much is worked out (GitHub #37: 4,000 of
/// a long evaluation's 328,000), and eight bytes for each were a third of what they took. So a page of expressions takes room for its fields only
/// once one of them has any. (No [`ColdTable`]: it's asked for each binder that an evaluation meets, and counting bits took more than the two loads
/// here.)
#[derive(Default)]
pub(crate) struct GrowingColds {
    /// Where in `held` the fields of each page are, and one more; 0 where none of its expressions has any.
    pages: Vec<u32>,
    held: Vec<[Cold; PAGE]>,
    /// How many expressions there are.
    len: usize,
}

impl GrowingColds {
    /// The next expression has the cold fields `cold`, or none ([`Cold::default`]).
    #[inline]
    pub(crate) fn push(&mut self, cold: Cold) {
        let i = self.len;
        self.len += 1;
        if i.is_multiple_of(PAGE) {
            self.pages.push(0);
        }
        if cold == Cold::default() {
            return;
        }
        if self.pages[i / PAGE] == 0 {
            self.held.push([Cold::default(); PAGE]);
            self.pages[i / PAGE] = self.held.len() as u32;
        }
        self.held[self.pages[i / PAGE] as usize - 1][i % PAGE] = cold;
    }

    /// The cold fields of expression `i`, which is there.
    #[inline]
    pub(crate) fn get(&self, i: usize) -> Cold {
        match self.pages[i / PAGE] {
            0 => Cold::default(),
            at => self.held[at as usize - 1][i % PAGE],
        }
    }

    pub(crate) fn clear(&mut self) {
        self.pages.clear();
        self.held.clear();
        self.len = 0;
    }

    /// Gives back what there's room for past four times what `keep` expressions take. (It's empty.)
    pub(crate) fn shrink(&mut self, keep: usize) {
        debug_assert!(self.len == 0);
        if self.held.capacity().max(self.pages.capacity()) > 4 * keep.div_ceil(PAGE) {
            *self = GrowingColds::default();
        }
    }

    /// The bytes that it holds.
    pub(crate) fn bytes(&self) -> usize {
        self.pages.capacity() * size_of::<u32>() + self.held.capacity() * size_of::<[Cold; PAGE]>()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR55: each expression of an overlay has the cold fields that it came with, whatever the others have, also once the table was emptied and
    /// filled again; and where few have any it takes little.
    #[test]
    fn an_overlays_cold_fields_are_those_that_came() {
        let of = |i: u32, one_in: u32| match i.wrapping_mul(2_654_435_761) >> 7 {
            h if h.is_multiple_of(one_in) => Cold { x: i, y: i & 1 },
            _ => Cold::default(),
        };
        let mut all = GrowingColds::default();
        for (n, one_in) in [(0, 1), (1, 1), (64, 1), (65, 1), (1_000, 2), (100_000, 80)] {
            all.clear();
            (0..n).for_each(|i| all.push(of(i, one_in)));
            assert!((0..n).all(|i| all.get(i as usize) == of(i, one_in)), "{n}");
        }
        assert!(
            all.bytes() < 250_000,
            "{} bytes, 800,000 with an entry each",
            all.bytes()
        );
    }

    /// spec 014 DEC-5: the cold fields of a bulk load are found by id, and those of any range of ids are all in the list that whoever builds it gets, however
    /// the ids were published.
    #[test]
    fn a_bulk_loads_cold_fields_are_found_by_range() {
        let entry = |id: u32| (id, Cold { x: id * 3, y: 1 });
        let ids: Vec<u32> = (0..300)
            .filter(|i| i % 7 < 3 && !(100..160).contains(i))
            .collect();
        for step in [1, 10, 64, 300] {
            let mut all = BulkColds::default();
            for lo in (0..300).step_by(step as usize) {
                let its = ids.iter().filter(|i| (lo..lo + step).contains(*i));
                all.push(its.map(|&i| entry(i)).collect());
            }
            assert!(all.iter().eq(ids.iter().map(|&i| entry(i))));
            for lo in (0..300).step_by(13) {
                for hi in (lo..=300).step_by(17) {
                    let (its, at) = (all.of(lo, hi), Cell::new(0));
                    for id in lo..hi {
                        let found = find(&its, &at, id).ok().map(|k| its[k]);
                        assert_eq!(
                            found,
                            ids.contains(&id).then(|| entry(id)),
                            "{id} of {lo}..{hi}, {step}"
                        );
                        assert_eq!(all.get(id).map(|c| (id, c)), found);
                    }
                }
            }
        }
    }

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
