//! A list that any thread adds to at its end, and that all read without a lock.

use crate::sync::OnceLock;

/// Entries that stay where and as they are once they're there (spec 010 FR117, proofs/ListThatGrows.lean): for a static with a few dozen of them that threads come to all the time,
/// since whoever looks for one goes past those before it.
pub struct Grows<T>(OnceLock<Box<(T, Grows<T>)>>);

impl<T> Grows<T> {
    pub const fn new() -> Grows<T> {
        Grows(OnceLock::new())
    }

    /// The entry that `is` says yes to, or else a new one at the end, which `make` gives. Of several that come to the end at once one makes his, and the others wait for that and look at it
    /// as at any other. (So `make` may not ask this list.)
    pub fn find_or_add(&self, is: impl Fn(&T) -> bool, make: impl Fn() -> T) -> &T {
        let mut at = self;
        loop {
            // (whoever has made one takes it, whatever `is` says of it: else he would make one after the other)
            let mut is_mine = false;
            let its = at.0.get_or_init(|| {
                is_mine = true;
                Box::new((make(), Grows::new()))
            });
            if is_mine || is(&its.0) {
                return &its.0;
            }
            at = &its.1;
        }
    }
}

impl<T> Default for Grows<T> {
    fn default() -> Grows<T> {
        Grows::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    /// spec 010 FR117: whoever looks for a key gets its entry, which is made once, however many come for it at the same moment; one that doesn't know its own entry again gets it all the same.
    #[test]
    fn a_list_that_grows_has_each_entry_once() {
        let made = AtomicUsize::new(0);
        let list: Grows<(usize, String)> = Grows::new();
        let get = |key: usize| {
            let make = || {
                made.fetch_add(1, Relaxed);
                (key, format!("entry {key}"))
            };
            list.find_or_add(|(its, _)| *its == key, make)
        };
        let go = std::sync::Barrier::new(16);
        let each = |first: usize| {
            go.wait();
            for round in 0..200 {
                let key = (first * 7 + round) % 24;
                assert_eq!(*get(key), (key, format!("entry {key}")));
            }
            std::ptr::from_ref(get(3)).addr()
        };
        let at: Vec<usize> = crate::sync::scope(|s| {
            let all: Vec<_> = (0..16).map(|first| s.spawn(move || each(first))).collect();
            all.into_iter().map(|t| t.join().unwrap()).collect()
        });
        assert!(at.iter().all(|a| *a == at[0]));
        assert_eq!(made.load(Relaxed), 24);
        let strange = list.find_or_add(|_| false, || (99, String::new()));
        assert_eq!(strange.0, 99);
    }
}
