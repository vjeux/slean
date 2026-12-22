//! What a process knows of its native module initializers (spec 044 FR18): a generation that
//! moves whenever one may have appeared, a library loaded (slean-ir's `load_library`, Lean's
//! `Dynlib.load`) or a module initializer registered, for the facts kept about modules found
//! without one (slean-lean's `run_init_attr_for_mod`).

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

static GENERATION: AtomicU64 = AtomicU64::new(0);

/// How many times a library was loaded or a module initializer registered in this process.
pub fn initializers_generation() -> u64 {
    GENERATION.load(Ordering::Acquire)
}

/// A library was loaded, or a module initializer registered: a module found without a native
/// initializer may have one now.
pub fn note_initializers_changed() {
    GENERATION.fetch_add(1, Ordering::AcqRel);
}

static FOREIGN: AtomicBool = AtomicBool::new(false);

/// spec 043 FR20: a library with code that no one here compiled for this process is loaded, or about to
/// be (a plugin, `Dynlib.load`, `precompileModules`, a package's ahead-of-time library). It may call C
/// functions of its own, and it reads objects' fields without telling (slean-ir's `field_reads`).
pub fn note_foreign_code() {
    FOREIGN.store(true, Ordering::Release);
}

/// Whether such a library was loaded in this process.
pub fn foreign_code() -> bool {
    FOREIGN.load(Ordering::Acquire)
}

/// Keys known to hold while a generation stays the same (spec 044 FR18: the modules found
/// without initializers, by the address of their data, while no library was loaded and no region
/// unmapped): all forgotten once it moves.
#[derive(Default)]
pub struct Generational<K> {
    generation: (u64, u64),
    keys: std::collections::HashSet<K>,
}

impl<K: std::hash::Hash + Eq> Generational<K> {
    /// Whether `key` is known at the generation `now`.
    pub fn contains(&self, now: (u64, u64), key: &K) -> bool {
        self.generation == now && self.keys.contains(key)
    }

    /// `key` is known at the generation `now` (what was known at another one is forgotten).
    pub fn insert(&mut self, now: (u64, u64), key: K) {
        if self.generation != now {
            self.keys.clear();
            self.generation = now;
        }
        self.keys.insert(key);
    }
}

#[cfg(test)]
mod tests {
    use super::Generational;

    /// spec 044 FR18: what is known of a module's initializers is forgotten once a library was
    /// loaded or regions unmapped since (another module's data can then be at the same address).
    #[test]
    fn keys_are_forgotten_when_the_generation_moves() {
        let mut g = Generational::default();
        g.insert((0, 0), 0x1000usize);
        assert!(g.contains((0, 0), &0x1000));
        assert!(!g.contains((0, 1), &0x1000), "regions were unmapped since");
        assert!(!g.contains((1, 0), &0x1000), "a library was loaded since");
        g.insert((1, 0), 0x2000);
        assert!(
            !g.contains((1, 0), &0x1000),
            "forgotten at the new generation"
        );
        assert!(g.contains((1, 0), &0x2000));
    }
}
