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

/// The constants known to the kernel.
#[derive(Default)]
pub struct Env {
    entries: Vec<Entry>,
    map: FxHashMap<NameId, u32>,
}

impl Env {
    /// An empty environment.
    pub fn new() -> Env {
        Env::default()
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
        self.map.get(&n).map(|&i| &self.entries[i as usize])
    }

    /// Adds a constant; returns false if the name is taken.
    pub fn add(&mut self, info: ConstantInfo, order: u32) -> bool {
        let n = info.name();
        if self.map.contains_key(&n) {
            return false;
        }
        self.map.insert(n, self.entries.len() as u32);
        self.entries.push(Entry { info, order });
        true
    }

    /// Replaces a constant in place (same name).
    pub fn replace(&mut self, info: ConstantInfo) {
        if let Some(&i) = self.map.get(&info.name()) {
            self.entries[i as usize].info = info;
        }
    }

    /// Iterates over the constants in insertion order.
    pub fn iter(&self) -> impl Iterator<Item = &Entry> {
        self.entries.iter()
    }
}
