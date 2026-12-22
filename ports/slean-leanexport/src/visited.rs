//! The indice `getIdx` gives names, levels and expressions, kept in Rust while `dumpEnv` runs
//! (upstream lean4#16705's `IndexSet`, for slean): each value is stored once, in a vector in the
//! order the export numbered it, and found through an open-addressing table of 4-byte slots kept
//! at most half full, so a value costs 16 to 24 bytes where an entry of Lean's
//! `Std.HashMap α Nat` costs 43 to 53.
//!
//! The numbering is the map's exactly: the same `Hashable` and `BEq` instances
//! (`slean_rt::containers::Key`), an index that is the number of distinct values inserted before it
//! (`m.insert x m.size`), and a value inserted again (a literal exported again while its first
//! export runs, which only a custom prelude reaches) keeping its one entry, under its new index,
//! as `HashMap.insert` replaces a key's value.
//!
//! `dumpEnv` runs the whole export in Rust, so nothing else can read the state's maps while it
//! runs: only there are the indices kept here ([`Session`]), and the state's maps stay empty.
//! Lean code running `M.run` itself reads and writes them as Lean does.

use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use slean_rt::containers::Key;
use std::cell::RefCell;

/// The index of each distinct value of a kind, in the order the export numbered them.
pub(crate) struct Visited<K> {
    /// The values, in insertion order: the value with index `i` is `keys[i]` (unless it was
    /// reindexed).
    keys: Vec<K>,
    /// The table: a power of two number of slots, `0` empty and `i + 1` the value `keys[i]`.
    slots: Vec<u32>,
    /// The values inserted again, by position, with the index their last insertion gave them.
    reindexed: std::collections::HashMap<u32, u64>,
}

/// The first slot `hash` probes in a table of `mask + 1` slots (the high bits mixed into the
/// low ones, as `Std.HashMap` does).
#[inline(always)]
fn home(hash: u64, mask: usize) -> usize {
    let h = hash ^ (hash >> 32);
    ((h ^ (h >> 16)) as usize) & mask
}

impl<K: Key + Clone> Visited<K> {
    pub(crate) fn new() -> Self {
        Visited {
            keys: Vec::new(),
            slots: vec![0; 1024],
            reindexed: std::collections::HashMap::new(),
        }
    }

    /// The number of distinct values (`m.size`).
    pub(crate) fn len(&self) -> usize {
        self.keys.len()
    }

    /// The slot holding a value equal to `k`, or the empty slot where it would go.
    #[inline]
    fn slot(&self, k: &K, hash: u64) -> usize {
        let mask = self.slots.len() - 1;
        let mut i = home(hash, mask);
        loop {
            let v = self.slots[i];
            if v == 0 || self.keys[(v - 1) as usize].key_eq(k) {
                return i;
            }
            i = (i + 1) & mask;
        }
    }

    /// `m[k]?`.
    #[inline]
    pub(crate) fn get(&self, k: &K) -> Option<u64> {
        let v = self.slots[self.slot(k, k.key_hash())];
        if v == 0 {
            return None;
        }
        let pos = v - 1;
        Some(match self.reindexed.get(&pos) {
            Some(&i) => i,
            None => u64::from(pos),
        })
    }

    /// `m.insert k idx`, `idx` being `m.size` (`getIdx`'s only insertion).
    pub(crate) fn insert(&mut self, k: K, idx: u64) {
        let hash = k.key_hash();
        let at = self.slot(&k, hash);
        let v = self.slots[at];
        if v != 0 {
            // Inserted again: the one entry takes the new index.
            self.reindexed.insert(v - 1, idx);
            return;
        }
        let pos = u32::try_from(self.keys.len())
            .ok()
            .filter(|&p| p < u32::MAX)
            .expect("an export has fewer than 2^32 - 1 distinct values of a kind");
        debug_assert_eq!(idx, u64::from(pos));
        self.keys.push(k);
        self.slots[at] = pos + 1;
        if 2 * self.keys.len() > self.slots.len() {
            self.grow();
        }
    }

    /// Doubles the table (the old one freed before the new one is filled).
    fn grow(&mut self) {
        let n = self.slots.len() * 2;
        self.slots = Vec::new();
        let mut slots = vec![0u32; n];
        let mask = n - 1;
        for (pos, k) in self.keys.iter().enumerate() {
            let mut i = home(k.key_hash(), mask);
            while slots[i] != 0 {
                i = (i + 1) & mask;
            }
            slots[i] = pos as u32 + 1;
        }
        self.slots = slots;
    }
}

/// The three kinds' indices while `dumpEnv` runs on this thread.
pub(crate) struct Session {
    pub(crate) names: Visited<Name>,
    pub(crate) levels: Visited<Level>,
    pub(crate) exprs: Visited<Expr>,
}

impl Session {
    /// `State`'s initial maps: `.anonymous` and `.zero` numbered 0.
    fn new() -> Session {
        use lean_types::init::prelude::NameApi;
        use lean_types::lean::level::LevelApi;
        let mut s = Session {
            names: Visited::new(),
            levels: Visited::new(),
            exprs: Visited::new(),
        };
        s.names.insert(Name::anonymous(), 0);
        s.levels.insert(Level::zero(), 0);
        s
    }
}

thread_local! {
    static SESSION: RefCell<Option<Session>> = const { RefCell::new(None) };
}

/// Runs `f` with this thread's indices in a [`Session`] (the previous one, if any, set aside
/// and restored after).
pub(crate) fn with_session<R>(f: impl FnOnce() -> R) -> R {
    struct Restore(Option<Session>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let prev = self.0.take();
            SESSION.with(|s| *s.borrow_mut() = prev);
        }
    }
    let prev = SESSION.with(|s| s.borrow_mut().replace(Session::new()));
    let _restore = Restore(prev);
    f()
}

/// `f` on the running session's indices of one kind; `None` without a session.
pub(crate) fn with<K, R>(
    kind: fn(&mut Session) -> &mut Visited<K>,
    f: impl FnOnce(&mut Visited<K>) -> R,
) -> Option<R> {
    SESSION.with(|s| s.borrow_mut().as_mut().map(|s| f(kind(s))))
}
