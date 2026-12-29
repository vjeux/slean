//! spec 015 FR55: a process-wide cache of what is opened from files (a pack, an image of IR
//! files), by key and checked by the files' identity: each value is opened once while it is used
//! (and the last few used are kept), and opened outside the cache's lock, so that a thread opening
//! one file never waits behind another file being opened, and threads asking for the same file
//! wait for the one opening it rather than opening it again.

use crate::sync::{Arc, Mutex, OnceLock, PoisonError, Weak};
use std::collections::{HashMap, VecDeque};
use std::hash::Hash;

/// A cache of values of type `T` by key `K`, each opened from files whose identity is an `I`; opening one may fail
/// with an `E`.
pub struct OpenCache<K, I, T, E = String> {
    inner: Mutex<Option<Inner<K, I, T, E>>>,
    /// How many of the values used last stay open while nothing else holds them.
    keep: usize,
}

struct Inner<K, I, T, E> {
    entries: HashMap<K, Entry<I, T, E>>,
    /// The values used last, at most `keep`, the most recent last.
    kept: VecDeque<Arc<T>>,
    /// How many entries the last sweep of closed values left ([`Inner::sweep`]).
    swept: usize,
}

struct Entry<I, T, E> {
    id: I,
    state: State<T, E>,
}

/// A slot every thread asking for the value waits on while one opens it.
type Slot<T, E> = Arc<OnceLock<Result<Arc<T>, E>>>;

enum State<T, E> {
    Opening(Slot<T, E>),
    /// Opened: alive while something holds it.
    Open(Weak<T>),
}

impl<K: Eq + Hash + Clone, I: Eq + Clone, T, E: Clone> OpenCache<K, I, T, E> {
    /// A cache that keeps the `keep` values used last open while nothing else holds them.
    pub const fn new(keep: usize) -> Self {
        OpenCache {
            inner: Mutex::new(None),
            keep,
        }
    }

    fn lock(&self) -> crate::sync::MutexGuard<'_, Option<Inner<K, I, T, E>>> {
        self.inner.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The value of `key` whose files have the identity `id`, if it's open.
    pub fn get(&self, key: &K, id: &I) -> Option<Arc<T>> {
        // Declared before the guard, so released after it.
        let mut released: Vec<Arc<T>> = Vec::new();
        let mut guard = self.lock();
        let inner = guard.as_mut()?;
        let State::Open(value) = &inner.entries.get(key).filter(|e| e.id == *id)?.state else {
            return None;
        };
        let value = value.upgrade()?;
        inner.keep(&value, self.keep, &mut released);
        Some(value)
    }

    /// The value of `key` whose files have the identity `id`: the one open, else the one being
    /// opened (waited for), else `open()`'s, run outside the cache's lock. An identity that
    /// changed (a file rewritten) opens it again. What the cache lets go of (a value no longer
    /// kept, an entry replaced) is released once the lock is not held: closing a value (a pack's
    /// unmapping) under it made every other thread wait.
    pub fn get_or_open(
        &self,
        key: K,
        id: I,
        open: impl FnOnce() -> Result<T, E>,
    ) -> Result<Arc<T>, E> {
        // Declared before the guards, so released after them.
        let mut released: Vec<Arc<T>> = Vec::new();
        let mut replaced: Vec<Entry<I, T, E>> = Vec::new();
        let slot = {
            let mut guard = self.lock();
            let inner = guard.get_or_insert_with(|| Inner {
                entries: HashMap::new(),
                kept: VecDeque::new(),
                swept: 0,
            });
            let found = match inner.entries.get(&key) {
                Some(e) if e.id == id => match &e.state {
                    State::Open(w) => w.upgrade().map(Ok),
                    State::Opening(s) => Some(Err(s.clone())),
                },
                _ => None,
            };
            match found {
                Some(Ok(v)) => {
                    inner.keep(&v, self.keep, &mut released);
                    return Ok(v);
                }
                Some(Err(s)) => s,
                None => {
                    let s: Slot<T, E> = Arc::new(OnceLock::new());
                    replaced.extend(inner.entries.insert(
                        key.clone(),
                        Entry {
                            id,
                            state: State::Opening(s.clone()),
                        },
                    ));
                    s
                }
            }
        };
        let r = slot.get_or_init(|| open().map(Arc::new)).clone();
        let mut guard = self.lock();
        let Some(inner) = guard.as_mut() else {
            return r;
        };
        if let Some(e) = inner.entries.get_mut(&key)
            && matches!(&e.state, State::Opening(s) if Arc::ptr_eq(s, &slot))
        {
            match &r {
                Ok(v) => e.state = State::Open(Arc::downgrade(v)),
                Err(_) => replaced.extend(inner.entries.remove(&key)),
            }
        }
        if let Ok(v) = &r {
            inner.keep(v, self.keep, &mut released);
        }
        inner.sweep();
        r
    }
}

impl<K, I, T, E> OpenCache<K, I, T, E> {
    /// Keeps the values that `are` meant open no longer, though they're among those used last: one that nothing else holds closes, and is
    /// opened again when it's asked for.
    pub fn let_go(&self, are: impl Fn(&T) -> bool) {
        let mut guard = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
        let Some(inner) = guard.as_mut() else {
            return;
        };
        let (released, kept): (Vec<_>, _) = inner.kept.drain(..).partition(|v| are(v));
        inner.kept = kept.into();
        // (released once the lock is not held, as in `get_or_open`)
        drop(guard);
        drop(released);
    }
}

impl<K, I, T, E> Inner<K, I, T, E> {
    /// Notes `v` used now: among the `keep` values kept open, the most recent; the value no longer
    /// kept goes to `released`.
    fn keep(&mut self, v: &Arc<T>, keep: usize, released: &mut Vec<Arc<T>>) {
        if keep == 0 {
            return;
        }
        if let Some(i) = self.kept.iter().position(|k| Arc::ptr_eq(k, v)) {
            released.extend(self.kept.remove(i));
        }
        self.kept.push_back(v.clone());
        while self.kept.len() > keep {
            released.extend(self.kept.pop_front());
        }
    }

    /// Forgets the entries of values nothing holds any more, once the entries doubled since the
    /// last sweep (at least 16): a sweep at every call scanned them all under the lock.
    fn sweep(&mut self) {
        if self.entries.len() < 2 * self.swept.max(16) {
            return;
        }
        self.entries.retain(|_, e| match &e.state {
            State::Open(w) => w.strong_count() > 0,
            State::Opening(_) => true,
        });
        self.swept = self.entries.len();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Duration;

    /// spec 011 FR33: whoever asks for a value that's open gets it, and it counts as used; none of another identity, and none that nobody has any more, or that isn't open yet.
    #[test]
    fn a_value_that_is_open_is_given_without_opening_it() {
        let cache: OpenCache<&str, u8, usize> = OpenCache::new(2);
        let opens = |key, value| cache.get_or_open(key, 1, || Ok(value)).unwrap();
        assert!(cache.get(&"a", &1).is_none());
        cache
            .get_or_open("a", 1, || {
                assert!(cache.get(&"a", &1).is_none(), "it's being opened");
                Ok(7)
            })
            .unwrap();
        assert_eq!(cache.get(&"a", &1).as_deref(), Some(&7));
        assert!(cache.get(&"a", &2).is_none());
        opens("b", 8);
        // (used just now, so it's the other one that goes)
        assert!(cache.get(&"a", &1).is_some());
        opens("c", 9);
        assert!(cache.get(&"a", &1).is_some() && cache.get(&"b", &1).is_none());
    }

    /// spec 015 FR55: threads asking at once for one value open it once, the others waiting for
    /// it, and all get the same value.
    #[test]
    fn a_value_asked_for_at_once_is_opened_once() {
        let cache: Arc<OpenCache<&str, u8, usize>> = Arc::new(OpenCache::new(0));
        let opens = Arc::new(AtomicUsize::new(0));
        let start = Arc::new(std::sync::Barrier::new(16));
        let got: Vec<Arc<usize>> = (0..16)
            .map(|_| {
                let (cache, opens, start) = (cache.clone(), opens.clone(), start.clone());
                crate::thread::spawn(move || {
                    start.wait();
                    cache
                        .get_or_open("pack", 1, || {
                            std::thread::sleep(Duration::from_millis(50));
                            Ok(opens.fetch_add(1, Ordering::SeqCst))
                        })
                        .unwrap()
                })
            })
            .collect::<Vec<_>>()
            .into_iter()
            .map(|t| t.join().unwrap())
            .collect();
        assert_eq!(opens.load(Ordering::SeqCst), 1, "opened once");
        assert!(got.iter().all(|v| Arc::ptr_eq(v, &got[0])), "one value");
    }

    /// spec 015 FR55: a value is opened outside the cache's lock: another key's value is got
    /// while the first is still being opened (opening under the lock, perf-snapshot found fifty
    /// Lake threads waiting fifteen minutes behind one pack's).
    #[test]
    fn opening_one_value_blocks_no_other() {
        let cache: Arc<OpenCache<&str, u8, u32>> = Arc::new(OpenCache::new(0));
        let (opened_b, wait_b) = std::sync::mpsc::channel();
        let (started_a, wait_a) = std::sync::mpsc::channel();
        let a = {
            let cache = cache.clone();
            crate::thread::spawn(move || {
                cache
                    .get_or_open("a", 1, || {
                        started_a.send(()).unwrap();
                        // Opening `a` lasts until `b` was got.
                        wait_b
                            .recv_timeout(Duration::from_secs(10))
                            .map_err(|_| "b waited behind a".to_string())?;
                        Ok(1)
                    })
                    .map(|v| *v)
            })
        };
        wait_a.recv_timeout(Duration::from_secs(10)).unwrap();
        let b = cache.get_or_open("b", 1, || Ok(2)).unwrap();
        opened_b.send(()).unwrap();
        assert_eq!(*b, 2);
        assert_eq!(a.join().unwrap(), Ok(1));
    }

    /// spec 015 FR55: the values used last stay open once nothing holds them (a pack's rows are
    /// not read again for each module loaded from it), at most `keep` of them; a value whose
    /// files' identity changed is opened again.
    #[test]
    fn the_values_used_last_stay_open() {
        let cache: OpenCache<&str, u8, u32> = OpenCache::new(1);
        let opens = AtomicUsize::new(0);
        let open = |v: u32| {
            opens.fetch_add(1, Ordering::SeqCst);
            Ok(v)
        };
        drop(cache.get_or_open("a", 1, || open(1)).unwrap());
        drop(cache.get_or_open("a", 1, || open(1)).unwrap());
        assert_eq!(opens.load(Ordering::SeqCst), 1, "kept open");
        drop(cache.get_or_open("b", 1, || open(2)).unwrap());
        drop(cache.get_or_open("a", 1, || open(1)).unwrap());
        assert_eq!(
            opens.load(Ordering::SeqCst),
            3,
            "only one kept: `a` gone with `b` kept"
        );
        assert_eq!(
            *cache.get_or_open("a", 2, || open(3)).unwrap(),
            3,
            "a new identity"
        );
        let none: OpenCache<&str, u8, u32> = OpenCache::new(0);
        drop(none.get_or_open("a", 1, || open(1)).unwrap());
        drop(none.get_or_open("a", 1, || open(1)).unwrap());
        assert_eq!(opens.load(Ordering::SeqCst), 6, "kept while held only");
    }

    /// spec 015 FR55: a value that's let go of closes at once where nothing else holds it, and later where something does; the others
    /// stay open.
    #[test]
    fn a_value_let_go_of_is_kept_no_longer() {
        let cache: OpenCache<&str, u8, Arc<u32>> = OpenCache::new(8);
        cache.let_go(|_| true);
        let (a, b) = (Arc::new(1), Arc::new(2));
        drop(cache.get_or_open("a", 1, || Ok(a.clone())).unwrap());
        let held = cache.get_or_open("b", 1, || Ok(b.clone())).unwrap();
        cache.let_go(|v| **v == 1);
        assert_eq!((Arc::strong_count(&a), Arc::strong_count(&b)), (1, 2));
        cache.let_go(|v| **v == 2);
        assert_eq!(Arc::strong_count(&b), 2, "somebody has it");
        drop(held);
        assert_eq!(Arc::strong_count(&b), 1);
        drop(cache.get_or_open("a", 1, || Ok(a.clone())).unwrap());
        assert_eq!(Arc::strong_count(&a), 2, "opened again, and kept");
    }

    /// A value that opens another through the same cache as it closes, as a test of where the
    /// cache releases what it lets go of.
    struct Reopens(&'static OpenCache<u32, u8, Reopens>, u32);

    impl Drop for Reopens {
        fn drop(&mut self) {
            if self.1 < 3 {
                let k = self.1 + 100;
                drop(self.0.get_or_open(k, 1, || Ok(Reopens(self.0, k))));
            }
        }
    }

    /// spec 015 FR55: what the cache lets go of is released outside its lock: a value no longer
    /// kept whose closing uses the cache closes (it waited for the lock it was dropped under).
    #[test]
    fn a_value_let_go_of_closes_outside_the_lock() {
        static CACHE: OpenCache<u32, u8, Reopens> = OpenCache::new(1);
        let (tx, rx) = std::sync::mpsc::channel();
        crate::thread::spawn(move || {
            for k in 0..3 {
                drop(CACHE.get_or_open(k, 1, || Ok(Reopens(&CACHE, k))).unwrap());
            }
            tx.send(()).unwrap();
        });
        assert!(
            rx.recv_timeout(Duration::from_secs(10)).is_ok(),
            "the values let go of closed"
        );
    }

    /// spec 015 FR55: the entries of values nothing holds are forgotten, so the cache's map does
    /// not grow with every file ever opened, without scanning it at every call.
    #[test]
    fn entries_of_closed_values_are_forgotten() {
        let cache: OpenCache<u32, u8, u32> = OpenCache::new(0);
        for k in 0..1000 {
            drop(cache.get_or_open(k, 1, || Ok(k)).unwrap());
        }
        let n = cache.lock().as_ref().unwrap().entries.len();
        assert!(n < 64, "{n} entries for values nothing holds");
    }
}
