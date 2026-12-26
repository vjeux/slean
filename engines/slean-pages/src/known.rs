//! The word of each row of a table (a name's hash, an expression's `data`), once somebody has worked it out. It follows from
//! the pack's rows alone, so whoever works it out again gets the same.

use crate::memory::Zeros;
use std::sync::atomic::Ordering::{Acquire, Relaxed, Release};

/// What is known of a row's word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Word {
    /// Nothing: it has to be worked out.
    Unknown,
    /// That there's none: no object can be made of the row, or of one below it.
    None,
    Is(u64),
}

/// How many rows have their state in one word of states.
const STATES: usize = 32;
const IS: u64 = 1;
const NONE: u64 = 2;

pub(crate) struct Known {
    words: Zeros,
    /// Two bits for each row, set once its word stands in `words`, or once it's known to have none.
    states: Zeros,
}

impl Known {
    /// Of `rows` rows, nothing known. `None` where the system gives no room for it.
    pub(crate) fn new(rows: usize) -> Option<Known> {
        Some(Known {
            words: Zeros::numbers(rows)?,
            states: Zeros::numbers(rows.div_ceil(STATES))?,
        })
    }

    #[inline]
    pub(crate) fn get(&self, row: u32) -> Word {
        let i = row as usize;
        let Some(states) = self.states.as_numbers().get(i / STATES) else {
            return Word::None;
        };
        // (acquired: the word was stored before its state)
        match states.load(Acquire) >> (2 * (i % STATES)) & 3 {
            0 => Word::Unknown,
            NONE => Word::None,
            _ => Word::Is(self.words.as_numbers()[i].load(Relaxed)),
        }
    }

    /// `word` is the row's. (Whoever comes to it at the same time stores the same.)
    #[inline]
    pub(crate) fn put(&self, row: u32, word: Option<u64>) {
        let i = row as usize;
        if let Some(word) = word {
            self.words.as_numbers()[i].store(word, Relaxed);
        }
        let state = if word.is_some() { IS } else { NONE };
        self.states.as_numbers()[i / STATES].fetch_or(state << (2 * (i % STATES)), Release);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR83: a row's word is what was put there, 0 too, and nothing before that.
    #[test]
    fn a_word_is_known_once_it_is_put() {
        let known = Known::new(100).unwrap();
        known.put(31, Some(0));
        known.put(32, None);
        known.put(99, Some(u64::MAX));
        for row in 0..100 {
            let want = match row {
                31 => Word::Is(0),
                32 => Word::None,
                99 => Word::Is(u64::MAX),
                _ => Word::Unknown,
            };
            assert_eq!(known.get(row), want, "row {row}");
        }
        assert_eq!(known.get(u32::MAX), Word::None, "past the table");
    }
}
