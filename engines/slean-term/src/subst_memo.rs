//! [`SubstMemo`]: the substitutions a store keeps the results of.

use crate::hash::{fmix64, fold};
use crate::ids::ExprId;
use hashbrown::HashTable;

/// Substitutions done on a store's terms, the last ones asked for: a term's
/// universe parameters replaced by levels (`instantiate_lparams`, under one of the rules levels
/// are rebuilt by) and its loose bound variables by terms (`instantiate_rev`). A constant's type
/// or value is instantiated at the same levels again and again (three calls in four in Mathlib's
/// `Module.FinitePresentation`), and the same body at the same arguments (three calls in four
/// too), each time rebuilding and interning every node that mentions what is replaced.
///
/// spec 014 FR46: those that come again come again soon, and one that is gone is done again. So the memo holds the last
/// [`MOST`] to twice as many, however many terms an evaluation makes: a `by decide` goes through half a million, and each
/// thread kept the 100,000 substitutions of its own (GitHub #37).
#[derive(Default)]
pub struct SubstMemo {
    /// Those asked for since there were [`MOST`].
    last: Results,
    /// The [`MOST`] before them.
    before: Results,
}

/// The most results, and the most words of their keys, that are kept together.
const MOST: usize = 1 << 12;
const MOST_WORDS: usize = 1 << 16;

#[derive(Default)]
struct Results {
    table: HashTable<Entry>,
    /// Every entry's key, one after the other: the term, the substitution's tag, the length of
    /// `a`, `a` and `b` (raw ids).
    keys: Vec<u32>,
}

/// The substitution a [`SubstMemo`] entry is for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Subst {
    /// Universe parameters by levels, under the kernel's rules (`false`) or Meta's (`true`,
    /// `Expr.instantiateLevelParams`).
    LParams(bool),
    /// Loose bound variables by terms (`instantiate_rev`).
    Rev,
    /// The first so many loose bound variables by any terms, which nobody makes: only how many terms Lean's makes is kept.
    Unmade,
}

impl Subst {
    fn tag(self) -> u32 {
        match self {
            Subst::LParams(false) => 0,
            Subst::LParams(true) => 1,
            Subst::Rev => 2,
            Subst::Unmade => 3,
        }
    }
}

struct Entry {
    /// [`key_hash`].
    hash: u32,
    /// Where the key is in [`Results::keys`].
    start: u32,
    len: u32,
    result: ExprId,
    /// How many terms Lean's makes for it.
    made: u32,
}

/// A key's 32 hash bits: each of its ids folded in, its parts' lengths between them, and the
/// whole spread once at the end.
fn key_hash(e: ExprId, tag: u32, a: &[u32], b: &[u32]) -> u32 {
    let mut h = fold(
        fold(0x6c70_6d65_6d6f_0001, u64::from(e.raw())),
        u64::from(tag),
    );
    for &x in a {
        h = fold(h, u64::from(x));
    }
    h = fold(h, a.len() as u64);
    for &x in b {
        h = fold(h, u64::from(x));
    }
    let h = fmix64(h);
    (h ^ (h >> 32)) as u32
}

/// The table hash of 32 hash bits, spread over 64 bits (a table takes its buckets from the low
/// bits and its tags from the high ones).
#[inline(always)]
fn spread(h: u32) -> u64 {
    u64::from(h).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

fn key_eq(k: &[u32], e: ExprId, tag: u32, a: &[u32], b: &[u32]) -> bool {
    let n = a.len();
    k.len() == 3 + n + b.len()
        && k[0] == e.raw()
        && k[1] == tag
        && k[2] as usize == n
        && k[3..3 + n] == *a
        && k[3 + n..] == *b
}

impl Results {
    fn bytes(&self) -> usize {
        self.table.capacity() * (std::mem::size_of::<Entry>() + 1) + self.keys.capacity() * 4
    }

    fn get(&self, h: u32, e: ExprId, tag: u32, a: &[u32], b: &[u32]) -> Option<(ExprId, u32)> {
        let key = |x: &Entry| &self.keys[x.start as usize..(x.start + x.len) as usize];
        let is = |x: &Entry| x.hash == h && key_eq(key(x), e, tag, a, b);
        self.table.find(spread(h), is).map(|x| (x.result, x.made))
    }

    /// Keeps a result; there's room for its key.
    fn insert(
        &mut self,
        hash: u32,
        (e, tag): (ExprId, u32),
        a: &[u32],
        b: &[u32],
        (result, made): (ExprId, u32),
    ) {
        // (No more than [`MOST_WORDS`].)
        let (start, len) = (self.keys.len() as u32, (3 + a.len() + b.len()) as u32);
        self.keys.extend([e.raw(), tag, a.len() as u32]);
        self.keys.extend_from_slice(a);
        self.keys.extend_from_slice(b);
        let entry = Entry {
            hash,
            start,
            len,
            result,
            made,
        };
        let of = |x: &Entry| spread(x.hash);
        self.table.insert_unique(spread(hash), entry, of);
    }

    fn clear(&mut self) {
        self.table.clear();
        self.keys.clear();
    }
}

impl SubstMemo {
    /// The heap bytes of its entries.
    pub(crate) fn bytes(&self) -> usize {
        self.last.bytes() + self.before.bytes()
    }

    /// The result of substitution `s` in `e` (its parts `a` and `b`: parameters and levels, or
    /// the terms and nothing), if kept, and how many terms Lean's makes for it.
    pub fn get(&mut self, e: ExprId, s: Subst, a: &[u32], b: &[u32]) -> Option<(ExprId, u32)> {
        let tag = s.tag();
        let h = key_hash(e, tag, a, b);
        self.last.get(h, e, tag, a, b).or_else(|| {
            let r = self.before.get(h, e, tag, a, b)?;
            // (asked for again: it's one of the last)
            self.keep(h, e, tag, a, b, r);
            Some(r)
        })
    }

    /// Keeps `result` as substitution `s` in `e` (its parts `a` and `b`), which [`SubstMemo::get`] didn't find.
    pub fn insert(&mut self, e: ExprId, s: Subst, a: &[u32], b: &[u32], result: (ExprId, u32)) {
        let tag = s.tag();
        self.keep(key_hash(e, tag, a, b), e, tag, a, b, result);
    }

    fn keep(&mut self, h: u32, e: ExprId, tag: u32, a: &[u32], b: &[u32], result: (ExprId, u32)) {
        let words = 3 + a.len() + b.len();
        if words > MOST_WORDS {
            return;
        }
        if self.last.table.len() == MOST || self.last.keys.len() + words > MOST_WORDS {
            std::mem::swap(&mut self.last, &mut self.before);
            self.last.clear();
        }
        self.last.insert(h, (e, tag), a, b, result);
    }

    /// Forgets every result (the store's terms are dropped).
    pub fn clear(&mut self) {
        self.last.clear();
        self.before.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR46: the last results asked for are kept, a bounded number of them whatever comes, each found under its own
    /// key alone; one that is asked for again and again stays.
    #[test]
    fn the_last_results_are_kept_and_no_more() {
        let mut m = SubstMemo::default();
        let [x, always] = [7, 8].map(ExprId);
        let many = 20 * MOST as u32;
        let most =
            |m: &SubstMemo| m.bytes() <= 4 * (MOST * (size_of::<Entry>() + 1) + 4 * MOST_WORDS);
        m.insert(always, Subst::Rev, &[1], &[], (always, 3));
        for i in 0..many {
            let (a, r) = ([i, i + 1], (ExprId(i), i / 2));
            assert_eq!(m.get(x, Subst::Rev, &a, &[]), None);
            m.insert(x, Subst::Rev, &a, &[], r);
            assert_eq!(m.get(x, Subst::Rev, &a, &[]), Some(r));
            // (Each time around, three are asked for: fewer than `MOST` since this one was.)
            let old = i.saturating_sub(MOST as u32 / 3);
            let got = m.get(x, Subst::Rev, &[old, old + 1], &[]);
            assert_eq!(got, Some((ExprId(old), old / 2)), "{i}");
            assert_eq!(m.get(always, Subst::Rev, &[1], &[]), Some((always, 3)));
        }
        assert_eq!(m.get(x, Subst::Rev, &[0, 1], &[]), None);
        assert!(most(&m), "{} bytes", m.bytes());
        // Long keys: as many words as a result may have, and one more.
        for (n, kept) in [(MOST_WORDS - 3, true), (MOST_WORDS - 2, false)] {
            let long = vec![5; n];
            for i in 0..10 {
                m.insert(ExprId(i), Subst::Rev, &long, &[], (x, 0));
                let got = m.get(ExprId(i), Subst::Rev, &long, &[]);
                assert_eq!(got, kept.then_some((x, 0)));
            }
        }
        assert!(most(&m), "{} bytes", m.bytes());
    }

    /// spec 014 FR46: of two substitutions with one hash, each has its own result: a key is compared in full.
    #[test]
    fn a_result_is_found_by_its_key_and_not_by_its_hash() {
        let x = ExprId(7);
        let mut met = slean_base::hash::table::FxHashMap::<u32, u32>::default();
        let two =
            (0..).find_map(|i| Some([met.insert(key_hash(x, Subst::Rev.tag(), &[i], &[]), i)?, i]));
        let [a, b] = two.expect("32 bits are soon the same");
        let mut m = SubstMemo::default();
        m.insert(x, Subst::Rev, &[a], &[], (ExprId(1), 0));
        assert_eq!(m.get(x, Subst::Rev, &[b], &[]), None);
        m.insert(x, Subst::Rev, &[b], &[], (ExprId(2), 0));
        let got = [a, b].map(|i| m.get(x, Subst::Rev, &[i], &[]));
        assert_eq!(got, [1, 2].map(|r| Some((ExprId(r), 0))));
    }

    /// spec 014 FR46: once a store's terms are gone, no result is left, neither of the last ones nor of those before them: their
    /// ids are other terms' by then.
    #[test]
    fn no_result_outlives_its_terms() {
        let mut m = SubstMemo::default();
        let x = ExprId(7);
        let all = 0..MOST as u32 + 5;
        for i in all.clone() {
            m.insert(x, Subst::Rev, &[i], &[], (ExprId(i), 0));
        }
        let halves = [&m.before, &m.last].map(|r| r.table.len());
        assert_eq!(halves, [MOST, 5]);
        m.clear();
        for i in all {
            assert_eq!(m.get(x, Subst::Rev, &[i], &[]), None);
        }
    }
}
