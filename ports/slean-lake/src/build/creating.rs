//! spec 031 FR103: a value created once per key by concurrent callers (the build store's jobs,
//! `fetchOrCreate` in fetch.rs). Std and slean-rt's task manager only, so its test includes it
//! on its own.

use slean_base::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::collections::HashMap;
use std::hash::Hash;

/// The keys being created, each with the end of its creation (spec 031 FR121: a waiter waits for
/// its key's creation only, and a key is looked up in constant time, however many are being
/// created).
pub struct Creating<K> {
    keys: Mutex<Option<HashMap<K, Arc<Pending>>>>,
}

/// A creation's end: set, and its waiters woken, once it stored its value or unwound.
struct Pending {
    ended: Mutex<bool>,
    done: Condvar,
}

/// What [`Creating::find_or_create`] got: the value found, or what the creation returned.
pub enum Got<V, R> {
    Found(V),
    Created(R),
}

impl<K: Hash + Eq + Clone> Creating<K> {
    pub const fn new() -> Self {
        Creating {
            keys: Mutex::new(None),
        }
    }

    fn keys(&self) -> MutexGuard<'_, Option<HashMap<K, Arc<Pending>>>> {
        self.keys.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// The value of `key` as `find` finds it, else what `create` returns, which `store` then
    /// stores where `find` looks. `create` runs for one caller of a key at a time: another caller
    /// asking for that key meanwhile waits for it, lending its task manager worker (spec 010
    /// FR47), then finds what it stored. `find` runs with the keys being created locked, and the
    /// key stays being created until `store` returned, so a key is found or being created, never
    /// between. A creation that stores nothing (it failed) or unwinds leaves the key to the next
    /// caller. Keys that are equal share one creation at a time: a key standing for several
    /// values (a hash) makes their creations wait for each other, each still finding its own.
    pub fn find_or_create<V, R>(
        &self,
        key: K,
        find: impl Fn() -> Option<V>,
        create: impl FnOnce() -> R,
        store: impl FnOnce(&R),
    ) -> Got<V, R> {
        let mine = loop {
            let other = {
                let mut keys = self.keys();
                if let Some(v) = find() {
                    return Got::Found(v);
                }
                let keys = keys.get_or_insert_with(HashMap::new);
                match keys.get(&key) {
                    Some(p) => p.clone(),
                    None => {
                        let mine = Arc::new(Pending {
                            ended: Mutex::new(false),
                            done: Condvar::new(),
                        });
                        keys.insert(key.clone(), mine.clone());
                        break mine;
                    }
                }
            };
            slean_rt::task::blocking(|| {
                let mut ended = other.ended.lock().unwrap_or_else(|e| e.into_inner());
                while !*ended {
                    ended = other.done.wait(ended).unwrap_or_else(|e| e.into_inner());
                }
            });
        };
        /// The key no longer being created, when the creation stored its value or unwound.
        struct Done<'a, K: Hash + Eq + Clone> {
            creating: &'a Creating<K>,
            key: &'a K,
            mine: Arc<Pending>,
        }
        impl<K: Hash + Eq + Clone> Drop for Done<'_, K> {
            fn drop(&mut self) {
                if let Some(keys) = self.creating.keys().as_mut() {
                    keys.remove(self.key);
                }
                *self.mine.ended.lock().unwrap_or_else(|e| e.into_inner()) = true;
                self.mine.done.notify_all();
            }
        }
        let done = Done {
            creating: self,
            key: &key,
            mine,
        };
        let r = create();
        store(&r);
        drop(done);
        Got::Created(r)
    }
}
