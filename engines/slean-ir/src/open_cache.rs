//! spec 015 FR55: a process-wide cache of what slean-ir opens from files (a pack, an image of IR
//! files), by key and checked by the files' identity: each value is opened once while it is used
//! (and the last few used are kept), and opened outside the cache's lock, so that a thread opening
//! one file never waits behind another file being opened, and threads asking for the same file
//! wait for the one opening it rather than opening it again.

use std::collections::{HashMap, VecDeque};
use std::hash::Hash;
use std::sync::{Arc, Mutex, OnceLock, PoisonError, Weak};

/// A cache of values of type `T` by key `K`, each opened from files whose identity is an `I`.
pub(crate) struct OpenCache<K, I, T> {
    inner: Mutex<Option<Inner<K, I, T>>>,
    /// How many of the values used last stay open while nothing else holds them.
    keep: usize,
}

struct Inner<K, I, T> {
    entries: HashMap<K, Entry<I, T>>,
    /// The values used last, at most `keep`, the most recent last.
    kept: VecDeque<Arc<T>>,
}

struct Entry<I, T> {
    id: I,
    state: State<T>,
}

/// A slot every thread asking for the value waits on while one opens it.
type Slot<T> = Arc<OnceLock<Result<Arc<T>, String>>>;

enum State<T> {
    Opening(Slot<T>),
    /// Opened: alive while something holds it.
    Open(Weak<T>),
}

impl<K: Eq + Hash + Clone, I: Eq + Clone, T> OpenCache<K, I, T> {
    /// A cache that keeps the `keep` values used last open while nothing else holds them.
    pub(crate) const fn new(keep: usize) -> Self {
        OpenCache {
            inner: Mutex::new(None),
            keep,
        }
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Option<Inner<K, I, T>>> {
        self.inner.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The value of `key` whose files have the identity `id`: the one open, else the one being
    /// opened (waited for), else `open()`'s, run outside the cache's lock. An identity that
    /// changed (a file rewritten) opens it again.
    pub(crate) fn get_or_open(
        &self,
        key: K,
        id: I,
        open: impl FnOnce() -> Result<T, String>,
    ) -> Result<Arc<T>, String> {
        let slot = {
            let mut guard = self.lock();
            let inner = guard.get_or_insert_with(|| Inner {
                entries: HashMap::new(),
                kept: VecDeque::new(),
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
                    inner.keep(&v, self.keep);
                    return Ok(v);
                }
                Some(Err(s)) => s,
                None => {
                    let s: Slot<T> = Arc::new(OnceLock::new());
                    inner.entries.insert(
                        key.clone(),
                        Entry {
                            id,
                            state: State::Opening(s.clone()),
                        },
                    );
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
                Err(_) => {
                    inner.entries.remove(&key);
                }
            }
        }
        if let Ok(v) = &r {
            inner.keep(v, self.keep);
        }
        inner.entries.retain(|_, e| match &e.state {
            State::Open(w) => w.strong_count() > 0,
            State::Opening(_) => true,
        });
        r
    }
}

impl<K, I, T> Inner<K, I, T> {
    /// Notes `v` used now: among the `keep` values kept open, the most recent.
    fn keep(&mut self, v: &Arc<T>, keep: usize) {
        if keep == 0 {
            return;
        }
        self.kept.retain(|k| !Arc::ptr_eq(k, v));
        self.kept.push_back(v.clone());
        while self.kept.len() > keep {
            self.kept.pop_front();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Duration;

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
                std::thread::spawn(move || {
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
            std::thread::spawn(move || {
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
}
