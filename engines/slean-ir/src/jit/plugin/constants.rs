//! spec 015 FR18 on macOS and Windows: the constants of Lean's own library that a user's library reads from those by Lean's names ([`super::doors`]). Each has a variable there of 8 bytes,
//! whose first ones are the constant's. It gets the value that the constant has in this process: as the library is loaded, or behind the initializer that sets it.

use slean_base::sync::Mutex;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering::Release};

/// [`super::constant`], or what a test says in its place.
pub(super) type Says<'a> = &'a dyn Fn(&str) -> Result<Option<(usize, usize)>, String>;

/// Those that a library reads, and whose variables have no value yet, as far as that says it: constants of a module that nobody has initialized. (A number that's 0 is asked for again
/// behind each initializer.) One is here before anybody looks for its value, and until its variable has it.
#[derive(Default)]
pub(super) struct Constants(Mutex<BTreeMap<String, &'static AtomicU64>>);

impl Constants {
    /// Gives the constant `name`, whose variable is `at`, the value that it has in this process, once there is one. An error where it can't be had: then nobody waits for it, as the library
    /// that names it is refused.
    pub(super) fn sets(
        &self,
        name: &str,
        at: &'static AtomicU64,
        says: Says<'_>,
    ) -> Result<(), String> {
        // (before it's looked for: who sets it after that finds it here behind its initializer)
        self.0.lock().unwrap().insert(name.to_string(), at);
        let value = says(name).map(|its| {
            // SAFETY: a variable of so many bytes, which stays as long as the process, and has a value or gets it at this moment.
            its.map_or(0, |(from, bytes)| unsafe { super::value_at(from, bytes) })
        });
        // (0 is what the variable has from the beginning. Written once more it could come after the value that another thread has read since and written there.)
        if let Ok(value @ 1..) = value {
            at.store(value, Release);
        }
        if value != Ok(0) {
            self.0.lock().unwrap().remove(name);
        }
        value.map(drop)
    }

    /// Behind an initializer: gives those their values that somebody has set since. Each thread does it for all of them: whoever left some to another one that's at it would go on before
    /// they have their values.
    pub(super) fn sets_those_that_wait(&self, says: Says<'_>) {
        let waiting = self.0.lock().unwrap().clone();
        for (name, at) in waiting {
            // (what can't be had is said to whoever loads a library that names it, and keeps none of the others from its value)
            let _ = self.sets(&name, at, says);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Barrier;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::*};

    /// So many variables, all 0.
    fn variables(n: usize) -> &'static [AtomicU64] {
        let all: Vec<_> = (0..n).map(|_| AtomicU64::new(0)).collect();
        all.leak()
    }

    fn waiting(constants: &Constants) -> Vec<String> {
        constants.0.lock().unwrap().keys().cloned().collect()
    }

    fn values<const N: usize>(there: &[AtomicU64]) -> [u64; N] {
        std::array::from_fn(|i| there[i].load(Acquire))
    }

    /// spec 015 FR18: a constant that's set by one thread's initializer has its value for a library when that returns, though another thread, whose initializer returned before, is still at
    /// it. (On Windows that one had taken all that waited, and the second one went on with a null pointer: Dec 31, 2026.)
    #[test]
    fn each_thread_finds_what_its_initializer_has_set() {
        let (constants, there, own) = (Constants::default(), variables(2), variables(2));
        let place = |name: &str| &own[usize::from(name == "b")];
        let now = |name: &str| {
            let its = place(name);
            Ok((its.load(Acquire) != 0).then(|| (its.as_ptr().expose_provenance(), 8)))
        };
        for (name, at) in ["a", "b"].into_iter().zip(there) {
            constants.sets(name, at, &now).unwrap();
        }
        assert_eq!(waiting(&constants), ["a", "b"]);
        own[0].store(7, Release);
        // The first thread stands still where it looks for `a`, until the second one is through with what its own initializer has set.
        let (stands, goes_on) = (Barrier::new(2), Barrier::new(2));
        slean_base::sync::scope(|threads| {
            threads.spawn(|| {
                let first = AtomicUsize::new(0);
                let slowly = |name: &str| {
                    if first.fetch_add(1, Relaxed) == 0 {
                        stands.wait();
                        goes_on.wait();
                    }
                    now(name)
                };
                constants.sets_those_that_wait(&slowly);
            });
            stands.wait();
            own[1].store(9, Release);
            constants.sets_those_that_wait(&now);
            let got = values(there);
            goes_on.wait();
            assert_eq!(got, [7, 9]);
        });
        assert!(waiting(&constants).is_empty());
        assert_eq!(values(there), [7, 9]);
    }

    /// spec 015 FR18: one that's set after it was looked for has its value behind that initializer all the same; and what was read as 0 isn't written, since another thread may have written
    /// the value by then.
    #[test]
    fn a_constant_waits_before_anybody_looks_for_it() {
        let (constants, there, own) = (Constants::default(), variables(1), variables(1));
        let at = || (own[0].as_ptr().expose_provenance(), 8);
        let now = |_: &str| Ok((own[0].load(Acquire) != 0).then(at));
        let and_then_it_is_set = |_: &str| {
            own[0].store(5, Release);
            constants.sets_those_that_wait(&now);
            Ok(None)
        };
        constants.sets("a", &there[0], &and_then_it_is_set).unwrap();
        assert_eq!(values(there), [5]);
        // (a number that's 0 may be one that nobody has set yet)
        own[0].store(0, Release);
        constants.sets("a", &there[0], &|_| Ok(Some(at()))).unwrap();
        assert_eq!(
            (waiting(&constants), values(there)),
            (vec!["a".into()], [5])
        );
        // (and one of a byte has its byte alone, whatever stands behind it)
        own[0].store(0xffab, Release);
        constants
            .sets("a", &there[0], &|_| Ok(Some((at().0, 1))))
            .unwrap();
        assert!(waiting(&constants).is_empty());
        assert_eq!(values(there), [0xab]);
    }

    /// spec 015 FR18: a constant that can't be had is an error for the library that names it, and nobody waits for it; it keeps no other one from its value.
    #[test]
    fn what_cannot_be_had_stops_no_other() {
        let (constants, there, own) = (Constants::default(), variables(3), variables(1));
        let refuses = AtomicBool::new(false);
        let has = |name: &str| match name {
            "b" if refuses.load(Acquire) => Err("no such constant".to_string()),
            _ => Ok((own[0].load(Acquire) != 0).then(|| (own[0].as_ptr().expose_provenance(), 8))),
        };
        for (name, at) in ["a", "b", "c"].into_iter().zip(there) {
            constants.sets(name, at, &has).unwrap();
        }
        refuses.store(true, Release);
        own[0].store(3, Release);
        constants.sets_those_that_wait(&has);
        assert_eq!(values(there), [3, 0, 3]);
        assert!(waiting(&constants).is_empty());
        assert!(constants.sets("b", &there[1], &has).is_err());
        assert!(waiting(&constants).is_empty());
    }
}
