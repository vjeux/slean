//! The word of each row of a table (a name's hash, an expression's `data`), once somebody has worked it out. It follows from
//! the pack's rows alone, so whoever works it out again gets the same.

use crate::memory::Tables;
use std::sync::atomic::AtomicU64;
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
    words: &'static [AtomicU64],
    /// Two bits for each row, set once its word stands in `words`, or once it's known to have none.
    states: &'static [AtomicU64],
}

impl Known {
    /// How many bytes of tables it takes for `rows` rows.
    pub(crate) fn size(rows: usize) -> usize {
        8 * (rows + rows.div_ceil(STATES))
    }

    /// Of `rows` rows, nothing known, in `tables`.
    pub(crate) fn new(rows: usize, tables: &mut Tables) -> Known {
        Known {
            words: tables.numbers(rows),
            states: tables.numbers(rows.div_ceil(STATES)),
        }
    }

    #[inline]
    pub(crate) fn get(&self, row: u32) -> Word {
        let i = row as usize;
        let Some(states) = self.states.get(i / STATES) else {
            return Word::None;
        };
        // (acquired: the word was stored before its state)
        match states.load(Acquire) >> (2 * (i % STATES)) & 3 {
            0 => Word::Unknown,
            NONE => Word::None,
            _ => Word::Is(self.words[i].load(Relaxed)),
        }
    }

    /// `word` is the row's, if its object has one: whoever has made that says it here. Somebody may have known it before.
    #[inline]
    pub(crate) fn is(&self, row: u32, word: Option<u64>) {
        // (to look costs less than to say it once more)
        if word.is_some() && self.get(row) == Word::Unknown {
            self.put(row, word);
        }
    }

    /// `word` is the row's. (Whoever comes to it at the same time stores the same.)
    #[inline]
    pub(crate) fn put(&self, row: u32, word: Option<u64>) {
        let i = row as usize;
        if let Some(word) = word {
            self.words[i].store(word, Relaxed);
        }
        let state = if word.is_some() { IS } else { NONE };
        self.states[i / STATES].fetch_or(state << (2 * (i % STATES)), Release);
    }
}

/// What was worked out from a pack's rows.
pub(crate) struct Worked {
    /// Each name's hash.
    pub(crate) names: Known,
    /// Each level's word.
    pub(crate) levels: Known,
    /// Each expression's.
    pub(crate) exprs: Known,
}

impl Worked {
    /// How many bytes of tables it takes for so many names, levels and expressions.
    pub(crate) fn size(rows: [usize; 3]) -> usize {
        rows.map(Known::size).iter().sum()
    }

    /// Of so many, nothing yet, in `tables`.
    pub(crate) fn new([names, levels, exprs]: [usize; 3], tables: &mut Tables) -> Worked {
        Worked {
            names: Known::new(names, tables),
            levels: Known::new(levels, tables),
            exprs: Known::new(exprs, tables),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR83: a row's word is what was put there, 0 too, and nothing before that.
    #[test]
    fn a_word_is_known_once_it_is_put() {
        let numbers = |n: usize| (0..n).map(|_| AtomicU64::new(0)).collect::<Vec<_>>().leak();
        assert_eq!(Known::size(100), 8 * (100 + 4));
        let known = Known {
            words: numbers(100),
            states: numbers(4),
        };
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
