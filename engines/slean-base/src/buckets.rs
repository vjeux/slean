//! Where Lean's `Std.HashMap` keeps an entry (Std/Data/DHashMap/Internal/Index.lean and Defs.lean, Lean 4, Apache 2.0).
//!
//! How many buckets a map has, which of them is a key's, and when their number doubles: every lookup goes by these three,
//! and so does the order in which a fold, a `toList` or a printed map shows the entries. Rust holds such maps in several
//! forms (Lean's objects, tables of its own, the maps that an import's threads fill together), and each asks here, so that
//! none reads or shows a map otherwise than Lean does (spec 002 FR40).

/// How many buckets a map has: a power of two, but in a `Std.HashMap.Raw` made by hand, which can have any number.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Buckets(usize);

impl Buckets {
    /// `{}`, which is `emptyWithCapacity 8`.
    pub const DEFAULT: Buckets = Buckets(16);

    /// `emptyWithCapacity capacity`'s: `(numBucketsForCapacity capacity).nextPowerOfTwo`. `None`: 2^64 or more, for
    /// which there is no memory.
    pub const fn for_capacity(capacity: usize) -> Option<Buckets> {
        let Some(n) = needed(capacity) else {
            return None;
        };
        match n.checked_next_power_of_two() {
            Some(n) => Some(Buckets(n)),
            None => None,
        }
    }

    /// A map's whose array of buckets is `n` long.
    pub const fn of(n: usize) -> Buckets {
        Buckets(n)
    }

    pub const fn count(self) -> usize {
        self.0
    }

    /// `mkIdx`: the bucket of a key whose hash is `hash`. `scrambleHash` brings the hash's upper bits down first, as
    /// the lower ones alone choose.
    #[inline]
    pub const fn index(self, hash: u64) -> usize {
        let fold = hash ^ (hash >> 32);
        let scrambled = fold ^ (fold >> 16);
        scrambled as usize & self.0.wrapping_sub(1)
    }

    /// What says of a hash in which bucket its key is, in every map with up to 2^32 ([`Buckets::of_short`]).
    #[inline]
    pub const fn short(hash: u64) -> u32 {
        // (all of the lower half)
        Buckets(1 << 32).index(hash) as u32
    }

    /// [`Buckets::index`] of a hash of which `short` says it.
    #[inline]
    pub const fn of_short(self, short: u32) -> usize {
        assert!(self.0 <= 1 << 32, "at most 2^32 buckets");
        short as usize & self.0.wrapping_sub(1)
    }

    /// Whether a map of `size` entries has enough of them: `numBucketsForCapacity size ≤ buckets`. `expandIfNecessary`
    /// doubles them where it has not.
    #[inline]
    pub const fn hold(self, size: usize) -> bool {
        matches!(needed(size), Some(n) if n <= self.0)
    }

    /// `expand`'s.
    pub const fn doubled(self) -> Buckets {
        Buckets(self.0 * 2)
    }
}

/// `numBucketsForCapacity capacity`: `capacity * 4 / 3`, so at most three entries to four buckets. `None` past 2^64.
const fn needed(capacity: usize) -> Option<usize> {
    capacity.checked_add(capacity / 3)
}

/// A `Std.HashMap` that has numbers for its entries: 0 for the one that came first, and so on. Which are in which bucket, and in which order, is as in Lean's own map into which the same keys
/// came one after the other, from `{}` on. Whoever has the entries keeps them by their numbers.
pub struct Numbered {
    /// Of each bucket its first entry, or [`NONE`].
    first: Vec<u32>,
    /// Of each entry [`Buckets::short`] of its key's hash, and the entry behind it in its bucket.
    entries: Vec<(u32, u32)>,
}

/// No entry.
const NONE: u32 = u32::MAX;

impl Default for Numbered {
    /// `{}`.
    fn default() -> Numbered {
        Numbered {
            first: vec![NONE; Buckets::DEFAULT.count()],
            entries: Vec::new(),
        }
    }
}

impl Numbered {
    /// How many entries there are.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The entry whose key `is` the one that's looked for, whose hash has this [`Buckets::short`]. Only those with the same one are asked.
    pub fn find(&self, short: u32, mut is: impl FnMut(u32) -> bool) -> Option<u32> {
        let at = self.first[Buckets(self.first.len()).of_short(short)];
        self.from(at)
            .find(|&at| self.entries[at as usize].0 == short && is(at))
    }

    /// One more entry, whose key no other one has: it comes first in its bucket, and where there are too few buckets then, twice as many get them all ([`Buckets::hold`]).
    pub fn add(&mut self, short: u32) -> u32 {
        let at = u32::try_from(self.entries.len()).ok();
        let at = at.filter(|at| *at != NONE).expect("fewer than 2^32 - 1");
        self.entries.push((short, NONE));
        Self::put(&mut self.first, &mut self.entries, at);
        let buckets = Buckets(self.first.len());
        if !buckets.hold(self.entries.len()) {
            let mut more = vec![NONE; buckets.doubled().count()];
            // (Lean's `expand`: bucket after bucket, each from its first entry on)
            for first in std::mem::take(&mut self.first) {
                let mut at = first;
                while at != NONE {
                    let next = self.entries[at as usize].1;
                    Self::put(&mut more, &mut self.entries, at);
                    at = next;
                }
            }
            self.first = more;
        }
        at
    }

    /// The entry `at` comes first in its bucket.
    fn put(first: &mut [u32], entries: &mut [(u32, u32)], at: u32) {
        let (short, next) = &mut entries[at as usize];
        let bucket = Buckets(first.len()).of_short(*short);
        *next = std::mem::replace(&mut first[bucket], at);
    }

    /// The entries of each bucket.
    pub fn buckets(&self) -> impl ExactSizeIterator<Item = impl Iterator<Item = u32>> {
        self.first.iter().map(|&at| self.from(at))
    }

    /// The entry `at`, and those behind it.
    fn from(&self, at: u32) -> impl Iterator<Item = u32> {
        let is = |at: u32| (at != NONE).then_some(at);
        std::iter::successors(is(at), move |&at| is(self.entries[at as usize].1))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR40: the answers are stock Lean 4.36.0's: how long `(HashMap.emptyWithCapacity n).inner.1.buckets` is,
    /// and in which of them the one entry is whose key has the hash.
    #[test]
    fn a_maps_buckets_are_leans() {
        let started = [0, 1, 2, 3, 5, 6, 8, 12, 13, 24, 25, 1000, 49152, 49153]
            .map(|n| Buckets::for_capacity(n).unwrap().count());
        assert_eq!(
            started,
            [1, 1, 2, 4, 8, 8, 16, 16, 32, 32, 64, 2048, 65536, 131_072]
        );
        assert_eq!(Buckets::for_capacity(8), Some(Buckets::DEFAULT));
        assert_eq!(Buckets::for_capacity(usize::MAX), None);
        for n in (0..1000).chain((usize::MAX / 4 - 9)..=usize::MAX / 4) {
            assert_eq!(needed(n), Some(n * 4 / 3));
        }

        let hashes = [
            0,
            1,
            15,
            16,
            1723,
            1 << 16,
            1 << 32,
            1 << 48,
            0xdead_beef_0123_4567,
            u64::MAX,
        ];
        assert_eq!(
            hashes.map(|h| Buckets::of(16).index(h)),
            [0, 1, 15, 0, 11, 1, 1, 1, 6, 0]
        );
        assert_eq!(
            hashes.map(|h| Buckets::of(1 << 20).index(h)),
            [0, 1, 15, 16, 1723, 65537, 65537, 65537, 74758, 983_040]
        );
    }

    /// spec 017 FR101: a table of numbers has the buckets of a map into which the same keys come, in each the same ones in the same order, as `insertIfNew` and `expand` leave them: the new one first, and where
    /// there are twice as many buckets each list turned round and put before what's there. (The same table in Lean, beside Lean's own map: `proofs/CopiesByTheirKeys.lean`.)
    #[test]
    fn a_table_of_numbers_has_a_maps_buckets() {
        let mut random = crate::random::Random::new(17);
        for most in [0, 1, 6, 7, 100, 3000] {
            let (mut ours, mut lists) = (Numbered::default(), vec![Vec::new(); 16]);
            assert!(ours.is_empty());
            for at in 0..most {
                // (a few hashes many times: a bucket may have many, and a key is found by what it is)
                let short = random.below(1 + most / 3) as u32;
                let none = ours.find(short, |_| false);
                assert_eq!(none, None);
                assert_eq!(ours.add(short), at as u32);
                let bucket = |n: usize, short: u32| Buckets::of(n).of_short(short);
                let n = lists.len();
                lists[bucket(n, short)].insert(0, (short, at as u32));
                if !Buckets::of(n).hold(at as usize + 1) {
                    let all: Vec<(u32, u32)> =
                        std::mem::take(&mut lists).into_iter().flatten().collect();
                    lists = vec![Vec::new(); 2 * n];
                    for its in all {
                        lists[bucket(2 * n, its.0)].insert(0, its);
                    }
                }
                let found = ours.find(short, |found| found == at as u32);
                assert_eq!(found, Some(at as u32));
            }
            let all: Vec<Vec<u32>> = ours.buckets().map(Iterator::collect).collect();
            let lists: Vec<Vec<u32>> = lists
                .into_iter()
                .map(|l| l.into_iter().map(|(_, at)| at).collect())
                .collect();
            assert!(all == lists && ours.len() == most as usize, "{most}");
        }
    }

    /// spec 002 FR40: the number doubles with the 13th entry of 16 buckets, the 25th of 32 and so on.
    #[test]
    fn the_buckets_double_where_leans_do() {
        let mut b = Buckets::DEFAULT;
        let mut at = Vec::new();
        for size in 1..=200 {
            if !b.hold(size) {
                b = b.doubled();
                at.push((size, b.count()));
            }
        }
        assert_eq!(at, [(13, 32), (25, 64), (49, 128), (97, 256), (193, 512)]);
        assert!(Buckets::of(usize::MAX).hold(usize::MAX / 4 * 3));
        assert!(!Buckets::of(usize::MAX).hold(usize::MAX));
        assert!(!Buckets::of(1 << 63).hold(usize::MAX));
    }
}
