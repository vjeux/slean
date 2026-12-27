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
