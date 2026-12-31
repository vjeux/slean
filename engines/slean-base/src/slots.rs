//! A table by dense numbers that any thread writes and all read without a lock.

use crate::sync::OnceLock;

/// A slot per number, written by any thread and read without a lock (spec 015 FR34): for the process-wide caches that the interpreter
/// reads at every function that it resolves, where a `RwLock`'s read (an atomic update of one word that all threads share) cost more than
/// the lookup it guarded. The numbers are dense, as a function's id is: each chunk of slots, made as first used, has twice as many as the
/// one before, and the first one 2^`FIRST`. (With fewer than 2^10 in that one, not every number of 32 bits has a slot.)
pub struct Slots<S, const FIRST: u32 = 10>([OnceLock<Box<[S]>>; 23]);

impl<S, const FIRST: u32> Slots<S, FIRST> {
    pub const fn new() -> Self {
        Slots([const { OnceLock::new() }; 23])
    }

    /// The chunk of `n`'s slot, and its place there.
    fn place(n: u32) -> (usize, usize) {
        let k = u64::from(n) + (1 << FIRST);
        let chunk = k.ilog2();
        ((chunk - FIRST) as usize, (k - (1 << chunk)) as usize)
    }

    /// The slot of `n` if its chunk was made.
    pub fn get(&self, n: u32) -> Option<&S> {
        let (chunk, at) = Self::place(n);
        self.0[chunk].get()?.get(at)
    }

    /// The chunks that were made.
    pub fn chunks(&self) -> impl Iterator<Item = &[S]> {
        self.0
            .iter()
            .filter_map(OnceLock::get)
            .map(|slots| &**slots)
    }
}

impl<S: Default, const FIRST: u32> Slots<S, FIRST> {
    /// The slot of `n`, its chunk made as first asked for.
    pub fn slot(&self, n: u32) -> &S {
        let (chunk, at) = Self::place(n);
        let slots = || std::iter::repeat_with(S::default).take(1 << (chunk + FIRST as usize));
        &self.0[chunk].get_or_init(|| slots().collect())[at]
    }
}

impl<S, const FIRST: u32> Default for Slots<S, FIRST> {
    fn default() -> Self {
        Slots::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 015 FR34: every number has a slot of its own, the last one in the last chunk.
    #[test]
    fn every_number_has_a_slot() {
        assert_eq!(Slots::<u8, 10>::place(1023), (0, 1023));
        assert_eq!(Slots::<u8, 10>::place(1024), (1, 0));
        assert_eq!(Slots::<u8, 10>::place(u32::MAX), (22, 1023));
        let few = Slots::<u8, 2>::place;
        assert_eq!([3, 4, 11, 12].map(few), [(0, 3), (1, 0), (1, 7), (2, 0)]);
    }
}
