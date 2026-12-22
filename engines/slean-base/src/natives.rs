//! What a process knows of its native module initializers (spec 044 FR18): a generation that
//! moves whenever one may have appeared, a library loaded (slean-ir's `load_library`, Lean's
//! `Dynlib.load`) or a module initializer registered, for the facts kept about modules found
//! without one (slean-lean's `run_init_attr_for_mod`).

use crate::stamp::Stamp;
use crate::sync::{Mutex, Once, OnceLock};
use std::collections::BTreeMap;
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
static SILENT: AtomicBool = AtomicBool::new(false);

/// What the process does before any silent code runs.
static BEFORE_SILENT: OnceLock<fn()> = OnceLock::new();

/// spec 043 FR20: native code that may call C functions of its own is part of this process, or about to be:
/// a library's that no one here compiled for it (a plugin, `Dynlib.load`, `precompileModules`, a
/// package's ahead-of-time library), or the program's own that slean's `libleanshared` is linked into.
pub fn note_foreign_code() {
    FOREIGN.store(true, Ordering::SeqCst);
}

/// Whether there is such code in this process.
pub fn foreign_code() -> bool {
    FOREIGN.load(Ordering::SeqCst)
}

/// spec 017 FR72: has `f` run before silent code does (once per process, and before any is noted).
pub fn before_silent_code(f: fn()) {
    let _ = BEFORE_SILENT.set(f);
}

/// spec 017 FR72: foreign code that may read objects' fields without telling (slean-ir's `field_reads`) is
/// part of this process, or about to be: any but what slean compiled itself.
pub fn note_silent_code() {
    static ONCE: Once = Once::new();
    note_foreign_code();
    SILENT.store(true, Ordering::SeqCst);
    // (a second library waits for it too)
    ONCE.call_once(|| {
        if let Some(f) = BEFORE_SILENT.get() {
            f();
        }
    });
}

/// Whether there is such code in this process.
pub fn silent_code() -> bool {
    SILENT.load(Ordering::SeqCst)
}

/// spec 043 FR10: what the file of each library this process loads was just before, by the path it is
/// loaded from; `None` when it had none, or another library was loaded from that path too.
static LIBRARIES: Mutex<BTreeMap<String, Option<Stamp>>> = Mutex::new(BTreeMap::new());

/// A library is about to be loaded from `path`: its code is this file's, whatever is at the path later.
pub fn note_library(path: &str) {
    let now = Stamp::at(std::path::Path::new(path), true);
    let mut libraries = LIBRARIES.lock().unwrap_or_else(|e| e.into_inner());
    let known = libraries.entry(path.to_owned()).or_insert(now);
    if *known != now {
        *known = None;
    }
}

/// The file this process's library `path` was loaded from ([`note_library`]); the file there now when it
/// was not loaded, or not by slean.
pub fn library_file(path: &str) -> Option<Stamp> {
    let libraries = LIBRARIES.lock().unwrap_or_else(|e| e.into_inner());
    let noted = libraries.get(path).copied();
    noted.unwrap_or_else(|| Stamp::at(std::path::Path::new(path), true))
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
