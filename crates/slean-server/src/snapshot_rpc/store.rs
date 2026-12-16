//! The file worker's table of proof-state snapshots: opaque ids, a bounded size with
//! least-recently-used eviction, and explicit release (spec 032 FR5). Generic over the stored
//! value, so its bookkeeping is tested without a Lean runtime.

use std::collections::{BTreeMap, HashMap};

/// Snapshots kept per file worker when `SLEAN_TUNE=snapshot-capacity` is unset.
pub const DEFAULT_CAPACITY: usize = 1024;

/// A bounded map from opaque ids to values. Every lookup counts as a use; inserting into a full
/// table evicts the least recently used entry first.
pub struct SnapshotStore<T> {
    capacity: usize,
    prefix: String,
    next_id: u64,
    clock: u64,
    entries: HashMap<String, Entry<T>>,
    /// Last use (a tick of `clock`) to id, oldest first.
    by_use: BTreeMap<u64, String>,
    evicted: u64,
}

struct Entry<T> {
    value: T,
    last_use: u64,
}

impl<T: Clone> SnapshotStore<T> {
    /// An empty table holding at most `capacity` entries (at least one), whose ids start with
    /// `prefix`.
    pub fn new(capacity: usize, prefix: impl Into<String>) -> Self {
        SnapshotStore {
            capacity: capacity.max(1),
            prefix: prefix.into(),
            next_id: 1,
            clock: 0,
            entries: HashMap::new(),
            by_use: BTreeMap::new(),
            evicted: 0,
        }
    }

    fn tick(&mut self) -> u64 {
        self.clock += 1;
        self.clock
    }

    /// Stores `value` under a fresh id, evicting the least recently used entries while the table
    /// is full, and returns the id.
    pub fn insert(&mut self, value: T) -> String {
        while self.entries.len() >= self.capacity {
            let Some((_, oldest)) = self.by_use.pop_first() else {
                break;
            };
            self.entries.remove(&oldest);
            self.evicted += 1;
        }
        let id = format!("{}{}", self.prefix, self.next_id);
        self.next_id += 1;
        let t = self.tick();
        self.by_use.insert(t, id.clone());
        self.entries
            .insert(id.clone(), Entry { value, last_use: t });
        id
    }

    /// The value under `id`, marked as just used; `None` for an unknown, released or evicted id.
    pub fn get(&mut self, id: &str) -> Option<T> {
        let t = self.tick();
        let e = self.entries.get_mut(id)?;
        self.by_use.remove(&e.last_use);
        e.last_use = t;
        self.by_use.insert(t, id.to_string());
        Some(e.value.clone())
    }

    /// Removes the listed ids; returns how many were present.
    pub fn release<'a>(&mut self, ids: impl IntoIterator<Item = &'a str>) -> usize {
        let mut n = 0;
        for id in ids {
            if let Some(e) = self.entries.remove(id) {
                self.by_use.remove(&e.last_use);
                n += 1;
            }
        }
        n
    }

    /// Removes every entry; returns how many there were.
    pub fn clear(&mut self) -> usize {
        let n = self.entries.len();
        self.entries.clear();
        self.by_use.clear();
        n
    }

    /// The number of entries.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the table is empty.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The most entries the table holds.
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// How many entries were evicted to make room, since the table was made.
    pub fn evicted(&self) -> u64 {
        self.evicted
    }
}

/// The capacity `SLEAN_TUNE=snapshot-capacity` asks for, else [`DEFAULT_CAPACITY`].
pub fn capacity_from_env(var: Option<&str>) -> usize {
    var.and_then(|v| v.trim().parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or(DEFAULT_CAPACITY)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 032 FR5: ids are fresh, opaque strings with the store's prefix, never reused.
    #[test]
    fn snapshot_store_ids_are_fresh_and_never_reused() {
        let mut s = SnapshotStore::new(8, "p-");
        let a = s.insert(1);
        let b = s.insert(2);
        assert_ne!(a, b);
        assert!(a.starts_with("p-") && b.starts_with("p-"));
        assert_eq!(s.release([a.as_str()]), 1);
        let c = s.insert(3);
        assert_ne!(c, a, "a released id is not handed out again");
        assert_eq!(s.get(&a), None);
        assert_eq!(s.get(&c), Some(3));
    }

    /// spec 032 FR5: a full table evicts its least recently used entry, a lookup counting as a
    /// use.
    #[test]
    fn snapshot_store_evicts_least_recently_used() {
        let mut s = SnapshotStore::new(2, "s");
        let a = s.insert("a");
        let b = s.insert("b");
        assert_eq!(s.get(&a), Some("a"));
        let c = s.insert("c");
        assert_eq!(s.len(), 2);
        assert_eq!(s.get(&b), None, "b was the least recently used");
        assert_eq!(s.get(&a), Some("a"));
        assert_eq!(s.get(&c), Some("c"));
        assert_eq!(s.evicted(), 1);
    }

    /// spec 032 FR5: release frees exactly the listed ids, clear frees everything, unknown ids
    /// are ignored.
    #[test]
    fn snapshot_store_release_and_clear() {
        let mut s = SnapshotStore::new(10, "x");
        let ids: Vec<String> = (0..5).map(|i| s.insert(i)).collect();
        assert_eq!(s.release([ids[1].as_str(), ids[3].as_str(), "nope"]), 2);
        assert_eq!(s.len(), 3);
        assert_eq!(s.release([ids[1].as_str()]), 0, "released twice");
        assert_eq!(s.clear(), 3);
        assert!(s.is_empty());
        assert_eq!(s.get(&ids[0]), None);
    }

    /// spec 032 FR5: many inserts into a small table keep it at its capacity.
    #[test]
    fn snapshot_store_stays_bounded() {
        let mut s = SnapshotStore::new(16, "b");
        let mut last = String::new();
        for i in 0..10_000u32 {
            last = s.insert(i);
        }
        assert_eq!(s.len(), 16);
        assert_eq!(s.evicted(), 10_000 - 16);
        assert_eq!(s.get(&last), Some(9_999));
    }

    /// spec 032 FR5: the capacity comes from `SLEAN_TUNE=snapshot-capacity` when it is a positive
    /// number.
    #[test]
    fn snapshot_store_capacity_from_env() {
        assert_eq!(capacity_from_env(None), DEFAULT_CAPACITY);
        assert_eq!(capacity_from_env(Some("64")), 64);
        assert_eq!(capacity_from_env(Some(" 7 ")), 7);
        assert_eq!(capacity_from_env(Some("0")), DEFAULT_CAPACITY);
        assert_eq!(capacity_from_env(Some("lots")), DEFAULT_CAPACITY);
    }
}
