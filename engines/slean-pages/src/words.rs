//! What a process knows of each page of a region: nothing yet, that somebody makes it, or that it can be read.

#![forbid(unsafe_code)]

use crate::memory::Zeros;
use std::sync::atomic::Ordering::{AcqRel, Acquire};

const EMPTY: u8 = 0;
const MAKING: u8 = 1;
const OPEN: u8 = 2;

/// How often a thread looks whether another one is through with a page, before it makes the page itself. (That one may be
/// gone: a process that forks has its words as they were, and none of its other threads.)
const LOOKS: u32 = 1000;

/// A word for each page. It goes from empty to open, by way of "somebody makes it" or not, and never back.
pub(crate) struct Words(Zeros);

impl Words {
    /// Of so many pages, all empty. `None` where the system gives no room.
    pub(crate) fn new(pages: usize) -> Option<Words> {
        const { assert!(EMPTY == 0) };
        Zeros::bytes(pages).map(Words)
    }

    /// How many pages there are.
    pub(crate) fn len(&self) -> usize {
        self.0.as_bytes().len()
    }

    /// Whether `page` can be read.
    pub(crate) fn is_open(&self, page: usize) -> bool {
        self.0.as_bytes()[page].load(Acquire) == OPEN
    }

    /// Whether nobody has begun with `page`: it's the caller's to make.
    pub(crate) fn take(&self, page: usize) -> bool {
        self.0.as_bytes()[page]
            .compare_exchange(EMPTY, MAKING, AcqRel, Acquire)
            .is_ok()
    }

    /// Waits until `page` can be read; no longer than [`LOOKS`] looks. Whether it can.
    pub(crate) fn wait(&self, page: usize) -> bool {
        for look in 0..LOOKS {
            if self.is_open(page) {
                return true;
            }
            match look < LOOKS / 2 {
                true => std::hint::spin_loop(),
                false => std::thread::sleep(std::time::Duration::from_micros(50)),
            }
        }
        self.is_open(page)
    }

    /// Says that `page` can be read. Whoever says so has written all of it, and the system has let everybody read it. Whether nobody has said
    /// so before.
    pub(crate) fn open(&self, page: usize) -> bool {
        self.0.as_bytes()[page].swap(OPEN, AcqRel) != OPEN
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR83: one thread is given an empty page to make, and the others wait for it; one that nobody finishes is
    /// theirs in the end.
    #[test]
    fn a_page_is_one_threads_until_it_is_open() {
        let words = Words::new(2).unwrap();
        assert_eq!(words.len(), 2);
        let taken = std::sync::atomic::AtomicUsize::new(0);
        slean_base::sync::scope(|s| {
            for _ in 0..8 {
                s.spawn(|| match words.take(1) {
                    true => {
                        taken.fetch_add(1, AcqRel);
                        std::thread::sleep(std::time::Duration::from_millis(2));
                        assert!(words.open(1));
                    }
                    false => assert!(words.wait(1), "open by now"),
                });
            }
        });
        assert_eq!(taken.load(Acquire), 1);
        assert!(
            words.is_open(1) && !words.take(1) && !words.open(1),
            "never back"
        );
        assert!(words.take(0) && !words.take(0));
        assert!(!words.wait(0), "nobody finishes it");
    }
}
