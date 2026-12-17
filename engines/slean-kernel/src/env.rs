//! The environment: constants by name, with the order in which they were declared.

use rustc_hash::FxHashMap;
use slean_term::decl::*;
use slean_term::*;

/// A constant of the environment.
#[derive(Clone, Debug)]
pub struct Entry {
    /// The constant.
    pub info: ConstantInfo,
    /// Its position in declaration order: a declaration checked at position `k` sees
    /// only constants of order `< k`.
    pub order: u32,
}

/// Lean 4.38's flags of an export's inductive types (spec 014 FR27), which its kernel checks and
/// obeys (`slean_ndjson::Export::renovation`): an export from Lean v4.36 has none, and is checked
/// as Lean v4.36 checks it.
#[derive(Default, Debug, Clone)]
pub struct Renovation {
    /// The flags of each inductive type.
    pub flags: FxHashMap<NameId, IndFlags>,
    /// The inductive types whose record wrote no `isReflexive` (lean4export 3.1).
    pub reflexive_unwritten: rustc_hash::FxHashSet<NameId>,
}

/// The constants known to the kernel.
#[derive(Default)]
pub struct Env {
    entries: Vec<Entry>,
    map: FxHashMap<NameId, u32>,
    /// The entry of each name below `dense.len()` (`u32::MAX`: none), indexed by name id:
    /// a store's name ids are dense, so most lookups need no hashing.
    dense: Vec<u32>,
    /// [`Renovation`], when the export has Lean 4.38's flags.
    renovation: Option<std::sync::Arc<Renovation>>,
}

/// The largest name id the dense index covers (larger and local ids use the map).
const DENSE_NAMES: u32 = 1 << 26;

impl Env {
    /// An empty environment.
    pub fn new() -> Env {
        Env::default()
    }

    /// Lean 4.38's flags of the export's inductive types (spec 014 FR27).
    pub fn set_renovation(&mut self, r: Option<std::sync::Arc<Renovation>>) {
        self.renovation = r;
    }

    /// Whether the export has Lean 4.38's flags (its declarations are checked as Lean 4.38
    /// checks them).
    pub fn renovated(&self) -> bool {
        self.renovation.is_some()
    }

    /// Lean 4.38's flags of inductive type `n`, if the export has them.
    pub fn ind_flags(&self, n: NameId) -> Option<IndFlags> {
        self.renovation.as_ref()?.flags.get(&n).copied()
    }

    /// Whether inductive type `n`'s record wrote `isReflexive`.
    pub fn reflexive_written(&self, n: NameId) -> bool {
        self.renovation
            .as_ref()
            .is_none_or(|r| !r.reflexive_unwritten.contains(&n))
    }

    /// The number of constants.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether there is no constant.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The constant named `n`, whatever its order.
    #[inline]
    pub fn get(&self, n: NameId) -> Option<&Entry> {
        if let Some(&i) = self.dense.get(n.0 as usize) {
            return (i != u32::MAX).then(|| &self.entries[i as usize]);
        }
        if n.0 < DENSE_NAMES {
            return None;
        }
        self.map.get(&n).map(|&i| &self.entries[i as usize])
    }

    /// Adds a constant; returns false if the name is taken.
    pub fn add(&mut self, info: ConstantInfo, order: u32) -> bool {
        let n = info.name();
        if self.map.contains_key(&n) {
            return false;
        }
        let i = self.entries.len() as u32;
        self.map.insert(n, i);
        // The anonymous name is the checkers' placeholder for an unused variable, which must never
        // resolve (spec 014 FR20): a constant of that name is held (a second one is refused) but
        // never found ([`Env::get`] answers a dense name from the dense index alone).
        if n.0 < DENSE_NAMES && n != NameId::ANONYMOUS {
            if self.dense.len() <= n.0 as usize {
                self.dense.resize(n.0 as usize + 1, u32::MAX);
            }
            self.dense[n.0 as usize] = i;
        }
        self.entries.push(Entry { info, order });
        true
    }

    /// Replaces a constant in place (same name).
    pub fn replace(&mut self, info: ConstantInfo) {
        if let Some(&i) = self.map.get(&info.name()) {
            self.entries[i as usize].info = info;
        }
    }

    /// Removes constant `n`: it is no longer found (its entry stays, out of reach). Whether it
    /// was there.
    pub fn hide(&mut self, n: NameId) -> bool {
        match self.map.remove(&n) {
            Some(_) => {
                if let Some(slot) = self.dense.get_mut(n.0 as usize) {
                    *slot = u32::MAX;
                }
                true
            }
            None => false,
        }
    }

    /// Iterates over the constants in insertion order.
    pub fn iter(&self) -> impl Iterator<Item = &Entry> {
        self.entries
            .iter()
            .enumerate()
            .filter(|(i, e)| self.map.get(&e.info.name()) == Some(&(*i as u32)))
            .map(|(_, e)| e)
    }
}
