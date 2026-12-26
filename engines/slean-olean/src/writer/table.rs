//! The tables of the objects that are gone through: by what they are, and by where they are in memory.

use super::pieces::par_map_each;
use hashbrown::HashTable;
use slean_base::hash::table::FxBuildHasher;
use std::hash::{BuildHasher, Hash};

/// What a [`Table`] has, by its hash.
pub(super) trait Entry: Copy + PartialEq + Send + Sync {
    fn hash(&self) -> u64;
}

/// An object of the file: a hash of its bytes ([`super::put::hash_of`]), so that a table grows without a look at them, and where it begins.
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Written {
    pub hash: u64,
    pub at: u64,
}

impl Entry for Written {
    fn hash(&self) -> u64 {
        self.hash
    }
}

/// An object in memory that's remembered, and its word.
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Kept<Id> {
    pub id: Id,
    pub word: u64,
}

impl<Id: Copy + Eq + Hash + Send + Sync> Entry for Kept<Id> {
    fn hash(&self) -> u64 {
        FxBuildHasher.hash_one(self.id)
    }
}

/// Entries by their hash: in one table, until several threads have found some, and in [`TABLES`] from then on, each filled by one thread.
pub(super) struct Table<E>(Vec<HashTable<E>>);

const TABLES: usize = 64;

/// Which of them an entry with this hash is in. (By bits that no table goes by itself.)
fn table(hash: u64) -> usize {
    (hash >> 48) as usize % TABLES
}

impl<E: Entry> Table<E> {
    pub(super) fn new() -> Self {
        // (room for a small module: a table that grows from nothing cost 4% of what 49 of Mathlib's took)
        Table(vec![HashTable::with_capacity(7_000)])
    }

    pub(super) fn len(&self) -> usize {
        self.0.iter().map(HashTable::len).sum()
    }

    fn its(&self, hash: u64) -> usize {
        if self.0.len() == 1 { 0 } else { table(hash) }
    }

    pub(super) fn find(&self, hash: u64, is: impl Fn(&E) -> bool) -> Option<&E> {
        self.0[self.its(hash)].find(hash, is)
    }

    /// Adds `e`, which isn't there.
    pub(super) fn insert(&mut self, e: E) {
        let its = self.its(e.hash());
        self.0[its].insert_unique(e.hash(), e, E::hash);
    }

    /// Adds what several threads have found: each one's, [`divided`].
    pub(super) fn add(&mut self, mut found: Vec<Vec<Vec<E>>>) {
        if self.0.len() == 1 {
            found.push(divided(self.0.pop().into_iter().flatten()));
            self.0.resize_with(TABLES, HashTable::new);
        }
        self.0 = par_map_each(std::mem::take(&mut self.0), |t, mut table| {
            table.reserve(found.iter().map(|f| f[t].len()).sum(), E::hash);
            for e in found.iter().flat_map(|f| &f[t]) {
                table
                    .entry(e.hash(), |there| there == e, E::hash)
                    .or_insert(*e);
            }
            table
        });
    }
}

/// `entries` by the table that each is in.
pub(super) fn divided<E: Entry>(entries: impl Iterator<Item = E>) -> Vec<Vec<E>> {
    let mut all = vec![Vec::new(); TABLES];
    entries.for_each(|e| all[table(e.hash())].push(e));
    all
}
