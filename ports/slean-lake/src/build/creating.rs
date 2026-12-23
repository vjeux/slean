//! spec 031 FR103: a value created once per key by concurrent callers (the build store's jobs,
//! `fetchOrCreate` in fetch.rs). Std and slean-rt's task manager only, so its test includes it
//! on its own.

use slean_base::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::collections::{HashMap, HashSet};
use std::hash::Hash;
use std::time::Duration;

/// The keys being created, each with the end of its creation (spec 031 FR121: a waiter waits for
/// its key's creation only, and a key is looked up in constant time, however many are being
/// created), and what each key's making asked for.
pub struct Creating<K> {
    state: Mutex<Option<State<K>>>,
}

struct State<K> {
    keys: HashMap<K, Arc<Pending>>,
    /// The keys that a key's making asked for: its creation, or a job that it began.
    needs: HashMap<K, HashSet<K>>,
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
            state: Mutex::new(None),
        }
    }

    fn state(&self) -> MutexGuard<'_, Option<State<K>>> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Notes that the making of `by` asks for `key`, before it does.
    pub fn asks(&self, by: K, key: K) {
        let mut state = self.state();
        let needs = &mut state.get_or_insert_with(State::new).needs;
        needs.entry(by).or_default().insert(key);
    }

    /// Whether the making of `key` asked for `other`, or for one whose making did, and so on.
    fn needs(&self, key: &K, other: &K) -> bool {
        let state = self.state();
        let Some(state) = state.as_ref() else {
            return false;
        };
        let (mut seen, mut todo) = (HashSet::from([key]), vec![key]);
        while let Some(k) = todo.pop() {
            let asked = state.needs.get(k).into_iter().flatten();
            if k == other {
                return true;
            }
            todo.extend(asked.filter(|k| seen.insert(k)));
        }
        false
    }

    /// The value of `key` as `find` finds it, else what `create` returns, which `store` then
    /// stores where `find` looks. `create` runs for one caller of a key at a time: another caller
    /// asking for that key meanwhile waits for it, lending its task manager worker (spec 010
    /// FR47) however many are lent, for the making may wait for a task that has none, then finds what it stored. `find` runs with the keys being created locked, and the
    /// key stays being created until `store` returned, so a key is found or being created, never
    /// between. A creation that stores nothing (it failed) or unwinds leaves the key to the next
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
        let mine = loop {
            let other = {
                let mut state = self.state();
                if let Some(v) = find() {
                    return Got::Found(v);
                }
                let keys = &mut state.get_or_insert_with(State::new).keys;
                match keys.get(&key) {
                    Some(p) => p.clone(),
                    None => {
                        let mine = Arc::new(Pending {
                            ended: Mutex::new(false),
                            done: Condvar::new(),
                        });
                        keys.insert(key.clone(), mine.clone());
                        break Some(mine);
                    }
                }
            };
            let waits_for_itself = || by.is_some_and(|by| self.needs(&key, by));
            if !other.wait(waits_for_itself) {
                break None;
            }
        };
        /// The key no longer being created, when the creation stored its value or unwound.
        struct Done<'a, K: Hash + Eq + Clone> {
            creating: &'a Creating<K>,
            key: &'a K,
            mine: Arc<Pending>,
        }
        impl<K: Hash + Eq + Clone> Drop for Done<'_, K> {
            fn drop(&mut self) {
                if let Some(state) = self.creating.state().as_mut() {
                    state.keys.remove(self.key);
                }
                *self.mine.ended.lock().unwrap_or_else(|e| e.into_inner()) = true;
                self.mine.done.notify_all();
            }
        }
        let done = mine.map(|mine| Done {
            creating: self,
            key: &key,
            mine,
        });
        let r = create();
        store(&r);
        drop(done);
        Got::Created(r)
    }
}

impl<K> State<K> {
    fn new() -> State<K> {
        State {
            keys: HashMap::new(),
            needs: HashMap::new(),
        }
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
