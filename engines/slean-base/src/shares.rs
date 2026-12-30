//! A table of the process's that many threads look into and add to at the same moment.

use crate::hash::table::{FxBuildHasher, FxHashMap};
use crate::mem::with_room;
use crate::sync::{RwLock, RwLockReadGuard, RwLockWriteGuard};
use std::borrow::Borrow;
use std::cell::Cell;
use std::collections::hash_map::Entry;
use std::hash::{BuildHasher, Hash};

/// A table in shares with a lock each (spec 010 FR117): a key is always in the same one, so who comes for one thing doesn't wait for who comes for another. What
/// it gives for a key is what one table under one lock gives (proofs/TableInShares.lean); only what's asked of several keys isn't asked at one moment.
///
/// (An import's modules are built by all threads that there are, each in half a millisecond, and with each one they came to five tables 25 times. With one lock for
/// each of these, 176 threads slept some 3,800 times in one `import Lean`. Dec 28, 2026.)
pub struct Shares<K, V>([Share<K, V>; MANY]);

/// (On a cache line of its own, else whoever takes one lock takes the next one's away from who has it. None until something is in it: the program's
/// file has nothing of it, and a table that's never used takes no memory. It grows in the process's own memory: whoever puts the next one in is some file's thread.)
#[repr(align(128))]
struct Share<K, V>(RwLock<Option<FxHashMap<K, V>>>);

/// As many as a large machine has threads, so that two are seldom at one lock. It changes no answer, and a table that's used takes 32 KiB for them.
const MANY: usize = 256;

impl<K, V> Shares<K, V> {
    pub const fn new() -> Shares<K, V> {
        Shares([const { Share(RwLock::new(None)) }; MANY])
    }
}

impl<K, V> Default for Shares<K, V> {
    fn default() -> Shares<K, V> {
        Shares::new()
    }
}

impl<K, V> Share<K, V> {
    fn read(&self) -> RwLockReadGuard<'_, Option<FxHashMap<K, V>>> {
        self.0.read().unwrap_or_else(|e| e.into_inner())
    }

    fn write(&self) -> RwLockWriteGuard<'_, Option<FxHashMap<K, V>>> {
        self.0.write().unwrap_or_else(|e| e.into_inner())
    }
}

impl<K: Eq + Hash, V> Shares<K, V> {
    /// Which one has `key`, if it's anywhere.
    fn at<Q: Hash + ?Sized>(key: &Q) -> usize
    where
        K: Borrow<Q>,
    {
        // (bits that the table itself hardly goes by: it takes the lowest for an entry's place, and the highest to tell those of one place apart)
        (FxBuildHasher.hash_one(key) >> 40) as usize % MANY
    }

    /// What `f` makes of what the table has for `key`. (It may take no lock: others wait for it.)
    pub fn look<Q: Eq + Hash + ?Sized, R>(&self, key: &Q, f: impl FnOnce(Option<&V>) -> R) -> R
    where
        K: Borrow<Q>,
    {
        let its = self.0[Self::at(key)].read();
        f(its.as_ref().and_then(|its| its.get(key)))
    }

    /// What it has for `key`.
    pub fn get<Q: Eq + Hash + ?Sized>(&self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        V: Clone,
    {
        self.look(key, |its| its.cloned())
    }

    /// `f` at the place of `key`, which nobody else sees or changes meanwhile. (As with [`Shares::look`].)
    pub fn change<R>(&self, key: K, f: impl FnOnce(Entry<'_, K, V>) -> R) -> R {
        let mut its = self.0[Self::at(&key)].write();
        f(with_room(its.get_or_insert_default()).entry(key))
    }

    /// It has `v` for `key` from now on. What it had before.
    pub fn insert(&self, key: K, v: V) -> Option<V> {
        let mut its = self.0[Self::at(&key)].write();
        with_room(its.get_or_insert_default()).insert(key, v)
    }

    /// It has nothing for `key` from now on. What it had before.
    pub fn remove<Q: Eq + Hash + ?Sized>(&self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        let mut its = self.0[Self::at(key)].write();
        its.as_mut()?.remove(key)
    }

    /// All of `these` are there once this returns, as if put in one after the other: of two for one key the later one. (Who looks meanwhile may find some of them.)
    pub fn extend(&self, these: impl IntoIterator<Item = (K, V)>) {
        let these = these.into_iter().map(|(k, v)| (Self::at(&k), k, v));
        let mut these: Vec<_> = these.collect();
        // (each lock once. A sort that keeps those of one share in their order: the later one of a key stays.)
        // order: a share's number
        these.sort_by_key(|(at, ..)| *at);
        let mut these = these.into_iter().peekable();
        while let Some((at, k, v)) = these.next() {
            // (what these come over goes without the lock: its end can be anything's)
            let mut gone = vec![];
            let mut its = self.0[at].write();
            let there = its.get_or_insert_default();
            gone.extend(with_room(there).insert(k, v));
            while let Some((_, k, v)) = these.next_if(|(next, ..)| *next == at) {
                gone.extend(with_room(there).insert(k, v));
            }
            drop(its);
        }
    }

    /// `f` of each entry, one share after the other: of what's there all the while each once, and of what comes or goes meanwhile perhaps. (As with [`Shares::look`].)
    pub fn for_each(&self, mut f: impl FnMut(&K, &V)) {
        for share in &self.0 {
            // order: whoever gives `f` says why it doesn't matter
            share.read().iter().flatten().for_each(|(k, v)| f(k, v));
        }
    }
}

/// How many entries a [`Known`] has room for.
const KNOWN: usize = 1024;

/// Some of what a thread has found in a table whose entries stay as they are, by keys that are places in memory: it asks for these again without the table's lock, which all threads write to. (Of the arrays
/// that a thread asks for in a build of Mathlib nineteen in twenty are the last one of theirs that it asked for.)
pub struct Known<V>(Box<[Cell<Option<(usize, V)>>]>);

impl<V: Copy> Default for Known<V> {
    fn default() -> Known<V> {
        Known(crate::mem::for_the_process(|| {
            (0..KNOWN).map(|_| Cell::new(None)).collect()
        }))
    }
}

impl<V: Copy> Known<V> {
    /// What `look` finds for `key`, or has found for it before.
    #[inline]
    pub fn get(&self, key: usize, look: impl FnOnce() -> Option<V>) -> Option<V> {
        // (what lies in memory begins at a multiple of 8. The product's upper bits go by all of the key's)
        let at = (key as u64 >> 3).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - KNOWN.ilog2());
        let slot = &self.0[at as usize];
        if let Some((its, v)) = slot.get()
            && its == key
        {
            return Some(v);
        }
        let v = look()?;
        slot.set(Some((key, v)));
        Some(v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR59: a thread that asks a table again by what it remembers is told what the table says, also where two keys come to one place there; and what the table lacks is asked for each
    /// time, since it may come.
    #[test]
    fn what_a_thread_remembers_of_a_table_is_what_the_table_says() {
        let table: Shares<usize, usize> = Shares::new();
        let known = Known::default();
        let looks = Cell::new(0);
        let ask = |key: usize| {
            known.get(key, || {
                looks.set(looks.get() + 1);
                table.get(&key)
            })
        };
        assert_eq!([ask(8), ask(8)], [None, None]);
        let keys = || (0..4 * KNOWN).map(|i| 8 * i);
        table.extend(keys().map(|key| (key, key + 1)));
        for _ in 0..2 {
            assert!(keys().all(|key| ask(key) == Some(key + 1)));
        }
        let all = looks.replace(0);
        assert!((0..100).all(|_| ask(16) == Some(17)));
        assert!(
            all > 2 + keys().len() && looks.get() <= 1,
            "{all} {looks:?}"
        );
    }

    /// spec 010 FR117: it gives what one table gives, whoever put it there, and each entry once.
    #[test]
    fn a_table_in_shares_is_one_table() {
        const N: usize = 20_000;
        let table = Shares::<usize, usize>::new();
        crate::sync::scope(|s| {
            for t in 0..8 {
                let table = &table;
                s.spawn(move || {
                    // (a part one by one, a part at once, and both twice)
                    let mine = || (0..N).filter(move |i| i % 8 == t);
                    table.extend(mine().filter(|i| i % 3 == 0).map(|i| (i, 0)));
                    for i in mine() {
                        let before = table.insert(i, 2 * i);
                        assert_eq!(before, (i % 3 == 0).then_some(0));
                        assert_eq!(table.get(&i), Some(2 * i));
                    }
                    table.extend(mine().map(|i| (i, 2 * i)));
                });
            }
        });
        let mut all = vec![];
        table.for_each(|k, v| all.push((*k, *v)));
        all.sort_unstable();
        assert_eq!(all, (0..N).map(|i| (i, 2 * i)).collect::<Vec<_>>());
        assert_eq!(table.get(&N), None);
        let gone = table.change(7, |its| match its {
            Entry::Occupied(its) => Some(its.remove()),
            Entry::Vacant(_) => None,
        });
        assert_eq!((gone, table.get(&7)), (Some(14), None));
        table.change(7, |its| *its.or_insert(1) += 1);
        assert_eq!(table.look(&7, |its| its.copied()), Some(2));
    }

    /// spec 010 FR117: of many entries at once the last one of each key stays, as if they were put in one by one. (Sorted by shares without that order, half of these were wrong.)
    #[test]
    fn of_two_for_one_key_the_later_one_stays() {
        const N: usize = 5_000;
        let table = Shares::<usize, usize>::new();
        table.extend((0..N).map(|i| (i % 100, i)));
        let last: Vec<_> = (0..100).map(|k| table.get(&k)).collect();
        assert_eq!(last, (N - 100..N).map(Some).collect::<Vec<_>>());
    }

    /// spec 010 FR117: who is at one key holds up nobody who comes for another. (With one lock for all this stands still.)
    #[test]
    fn who_is_at_one_key_holds_up_nobody_at_another() {
        let table = Shares::<usize, usize>::new();
        let others =
            (1..10_000).filter(|k| Shares::<usize, usize>::at(k) != Shares::<usize, usize>::at(&0));
        let others: Vec<usize> = others.collect();
        assert!(
            others.len() > 9_000,
            "each has a hundredth of the keys at most"
        );
        let (says, told) = std::sync::mpsc::channel();
        crate::sync::scope(|s| {
            table.change(0, |its| {
                s.spawn(|| {
                    others.iter().for_each(|&k| _ = table.insert(k, k));
                    let there = others.iter().all(|k| table.get(k) == Some(*k));
                    let _ = says.send(there);
                });
                its.or_insert(0);
                assert_eq!(
                    told.recv_timeout(std::time::Duration::from_secs(60)),
                    Ok(true)
                );
            });
        });
        assert_eq!(table.get(&0), Some(0));
    }
}
