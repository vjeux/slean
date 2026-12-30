//! What somebody has found under a key, where whoever asks next comes to it with one look (spec 012 FR45).
//!
//! What it's for: a build of Mathlib asks 1.6 billion times which constant a name is, or which module it's of, a file again and again for the same few thousand names. The indexes of an import have a
//! million, and a search there reads memory that is in no cache at five places or more. (By samples such questions were 5.2% of a build's time with the indexes alone, and 2.0% with Lean's maps. Dec 30, 2026.)
//!
//! Any thread notes and asks, and nobody waits: an entry is one word, so nobody reads halves of two. It has some bits of its key and what was found, and the next one that comes to its place takes it.
//! Where the key is a part of a hash that's a guess, and whoever asks looks whether what's there is what they ask for. Where it's all of the key, it says it itself (proofs/FoundByOneLook.lean).

use std::sync::atomic::{AtomicU64, Ordering};

/// Words with `WHAT` bits for what was found, which is never 0, and the others for a key. A word is 0 where nobody has come.
pub struct Found<const WHAT: u32>(Box<[AtomicU64]>);

impl<const WHAT: u32> Found<WHAT> {
    /// One with `1 << places` places.
    pub fn new(places: u32) -> Self {
        let free = std::iter::repeat_with(AtomicU64::default);
        Found(free.take(1 << places).collect())
    }

    /// (By a hash's lowest bits: the highest ones say which files may have a name.)
    #[inline]
    fn place(&self, hash: u64) -> &AtomicU64 {
        &self.0[hash as usize & (self.0.len() - 1)]
    }

    /// What was found for `key` at the place of `hash`, if that's what is there.
    #[inline]
    pub fn get(&self, hash: u64, key: u64) -> Option<u64> {
        // (whoever goes by it finds what it leads to as it was when it was noted)
        let its = self.place(hash).load(Ordering::Acquire);
        let what = its & ((1 << WHAT) - 1);
        (its >> WHAT == key && what != 0).then_some(what)
    }

    /// `what` was found for `key`. One of the two that has more bits than there are for it isn't noted.
    pub fn put(&self, hash: u64, key: u64, what: u64) {
        if key >> (64 - WHAT) == 0 && what >> WHAT == 0 && what != 0 {
            self.place(hash)
                .store(key << WHAT | what, Ordering::Release);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 012 FR45: whoever asks is told what was noted for just that key, by whichever thread, or nothing; and what there's no room for isn't noted, instead of being taken for something else.
    #[test]
    fn what_was_found_is_told_for_its_key_alone() {
        const WHAT: u32 = 18;
        let found = Found::<WHAT>::new(4);
        let of = |i: u64| (i, i * 977 & ((1 << 46) - 1), i % 1000 + 1);
        crate::desks::each(8, |t| {
            for i in 0..20_000 {
                let (hash, key, what) = of(i * 8 + t as u64);
                assert!(found.get(hash, key).is_none_or(|its| its == what));
                found.put(hash, key, what);
                // (another thread's may be there by now)
                assert!(found.get(hash, key).is_none_or(|its| its == what));
            }
        });
        let found = Found::<WHAT>::new(4);
        for (key, what) in [
            (1 << 46, 5),
            (3, 1 << 18),
            (3, 0),
            (u64::MAX, 5),
            (3, u64::MAX),
        ] {
            found.put(7, key, what);
            assert_eq!(found.get(7, key), None);
            assert_eq!(found.get(7, 0), None);
            assert_eq!(found.get(7, 3), None);
        }
        let most = ((1 << 46) - 1, (1 << 18) - 1);
        found.put(7, most.0, most.1);
        assert_eq!(found.get(7, most.0), Some(most.1));
        assert_eq!(
            found.get(7 + 16, most.0),
            Some(most.1),
            "one place for both hashes"
        );
        assert_eq!((found.get(8, most.0), found.get(7, 0)), (None, None));
    }
}
