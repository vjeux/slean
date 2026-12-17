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
