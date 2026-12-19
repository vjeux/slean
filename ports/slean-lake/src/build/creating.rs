//! spec 031 FR103: a value created once per key by concurrent callers (the build store's jobs,
//! `fetchOrCreate` in fetch.rs). Std and slean-rt's task manager only, so its test includes it
//! on its own.

use std::sync::{Condvar, Mutex, MutexGuard};

/// The keys being created, and the creations' ends.
pub struct Creating<K> {
    keys: Mutex<Vec<K>>,
    done: Condvar,
}

/// What [`Creating::find_or_create`] got: the value found, or what the creation returned.
pub enum Got<V, R> {
    Found(V),
    Created(R),
}

impl<K: PartialEq + Clone> Creating<K> {
    pub const fn new() -> Self {
        Creating {
            keys: Mutex::new(Vec::new()),
            done: Condvar::new(),
        }
    }

    fn keys(&self) -> MutexGuard<'_, Vec<K>> {
        self.keys.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// The value of `key` as `find` finds it, else what `create` returns, which `store` then
    /// stores where `find` looks. `create` runs for one caller of a key at a time: another caller
    /// asking for that key meanwhile waits for it, lending its task manager worker (spec 010
    /// FR47), then finds what it stored. `find` runs with the keys being created locked, and the
    /// key stays being created until `store` returned, so a key is found or being created, never
    /// between. A creation that stores nothing (it failed) or unwinds leaves the key to the next
    /// caller.
    pub fn find_or_create<V, R>(
        &self,
        key: K,
        find: impl Fn() -> Option<V>,
        create: impl FnOnce() -> R,
        store: impl FnOnce(&R),
    ) -> Got<V, R> {
        {
            let mut keys = self.keys();
            loop {
                if let Some(v) = find() {
                    return Got::Found(v);
                }
                if !keys.contains(&key) {
                    keys.push(key.clone());
                    break;
                }
                keys = slean_rt::task::blocking(|| {
                    self.done.wait(keys).unwrap_or_else(|e| e.into_inner())
                });
            }
        }
        /// The key no longer being created, when the creation stored its value or unwound.
        struct Done<'a, K: PartialEq + Clone> {
            creating: &'a Creating<K>,
            key: &'a K,
        }
        impl<K: PartialEq + Clone> Drop for Done<'_, K> {
            fn drop(&mut self) {
                self.creating.keys().retain(|k| k != self.key);
                self.creating.done.notify_all();
            }
        }
        let done = Done {
            creating: self,
            key: &key,
        };
        let r = create();
        store(&r);
        drop(done);
        Got::Created(r)
    }
}
