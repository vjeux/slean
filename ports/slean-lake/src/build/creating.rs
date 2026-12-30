//! spec 031 FR103: a value created once per key by concurrent callers (the build store's jobs,
//! `fetchOrCreate` in fetch.rs). Std and slean-rt's task manager only, so its test includes it
//! on its own.

use slean_base::shares::Shares;
use slean_base::sync::{Arc, Condvar, Mutex};
use std::collections::HashSet;
use std::collections::hash_map::Entry;
use std::hash::Hash;
use std::time::Duration;

/// The keys being created, each with the end of its creation (spec 031 FR121: a waiter waits for
/// its key's creation only, and a key is looked up in constant time, however many are being
/// created), and what each key's making asked for. (Both in shares, spec 010 FR117: a build makes the jobs of many modules at once.)
pub struct Creating<K> {
    keys: Shares<K, Arc<Pending>>,
    /// The keys that a key's making asked for: its creation, or a job that it began. They only become more.
    needs: Shares<K, HashSet<K>>,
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
            keys: Shares::new(),
            needs: Shares::new(),
        }
    }

    /// Notes that the making of `by` asks for `key`, before it does.
    pub fn asks(&self, by: K, key: K) {
        self.needs.change(by, |its| its.or_default().insert(key));
    }

    /// Whether the making of `key` asked for `other`, or for one whose making did, and so on. (Of what's asked meanwhile perhaps: who waits asks this again.)
    fn needs(&self, key: &K, other: &K) -> bool {
        let (mut seen, mut todo) = (HashSet::from([key.clone()]), vec![key.clone()]);
        while let Some(k) = todo.pop() {
            if k == *other {
                return true;
            }
            self.needs.look(&k, |asked| {
                let new = |k: &&K| seen.insert((*k).clone());
                todo.extend(asked.into_iter().flatten().filter(new).cloned());
            });
        }
        false
    }

    /// The value of `key` as `find` finds it, else what `create` returns, which `store` then
    /// stores where `find` looks. `create` runs for one caller of a key at a time: another caller
    /// asking for that key meanwhile waits for it, lending its task manager worker (spec 010
    /// FR47) however many are lent, for the making may wait for a task that has none, then finds what it stored. The
    /// key stays being created until `store` returned, and who is to create it looks once more when it's his: so what
    /// another one stored is found, and nobody stores it twice. A creation that stores nothing (it failed) or unwinds leaves the key to the next
    /// caller. Keys that are equal share one creation at a time: a key standing for several
    /// values (a hash) makes their creations wait for each other, each still finding its own.
    ///
    /// A caller that would wait for itself, since the key's making needs the one whose making asks here (`by`;
    /// [`Creating::asks`]), doesn't wait, but creates the value too, as Lake always does.
    pub fn find_or_create<V, R>(
        &self,
        key: K,
        by: Option<&K>,
        find: impl Fn() -> Option<V>,
        create: impl FnOnce() -> R,
        store: impl FnOnce(&R),
    ) -> Got<V, R> {
        /// The key no longer being created, when the creation stored its value or unwound.
        struct Done<'a, K: Hash + Eq + Clone> {
            creating: &'a Creating<K>,
            key: &'a K,
            mine: Arc<Pending>,
        }
        impl<K: Hash + Eq + Clone> Drop for Done<'_, K> {
            fn drop(&mut self) {
                self.creating.keys.remove(self.key);
                *self.mine.ended.lock().unwrap_or_else(|e| e.into_inner()) = true;
                self.mine.done.notify_all();
            }
        }
        let done = loop {
            if let Some(v) = find() {
                return Got::Found(v);
            }
            let mine = Arc::new(Pending {
                ended: Mutex::new(false),
                done: Condvar::new(),
            });
            let other = self.keys.change(key.clone(), |place| match place {
                Entry::Occupied(other) => Some(other.get().clone()),
                Entry::Vacant(place) => {
                    place.insert(mine.clone());
                    None
                }
            });
            if let Some(other) = other {
                let waits_for_itself = || by.is_some_and(|by| self.needs(&key, by));
                match other.wait(waits_for_itself) {
                    true => continue,
                    false => break None,
                }
            }
            let done = Done {
                creating: self,
                key: &key,
                mine,
            };
            // (somebody may have stored it since this looked)
            match find() {
                Some(v) => return Got::Found(v),
                None => break Some(done),
            }
        };
        let r = create();
        store(&r);
        drop(done);
        Got::Created(r)
    }
}

impl Pending {
    /// Waits for the creation's end; false when `for_itself` says, now or later, that it wouldn't come. (What a making asks for
    /// grows while it is waited for: that is asked again, less and less often.) A creation mostly ends soon, and many may
    /// wait for it: as many of them lend their workers as there are. One that takes longer may wait for a job that has
    /// no worker: then each lends its own.
    fn wait(&self, for_itself: impl Fn() -> bool) -> bool {
        let ended_within = |moment: Duration| {
            let ended = self.ended.lock().unwrap_or_else(|e| e.into_inner());
            let waited = self.done.wait_timeout_while(ended, moment, |ended| !*ended);
            *waited.unwrap_or_else(|e| e.into_inner()).0
        };
        let ends = |soon: bool| {
            let mut moment = Duration::from_millis(1);
            loop {
                if ended_within(moment) {
                    return Some(true);
                }
                if for_itself() {
                    return Some(false);
                }
                if soon && moment.as_millis() > 50 {
                    return None;
                }
                moment = (moment * 2).min(Duration::from_secs(1));
            }
        };
        slean_rt::task::blocking(|| ends(true))
            .or_else(|| slean_rt::task::blocking_always(|| ends(false)))
            .unwrap_or(true)
    }
}
