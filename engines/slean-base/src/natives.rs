//! What a process knows of its native module initializers (spec 044 FR18): a generation that
//! moves whenever one may have appeared, a library loaded (slean-ir's `load_library`, Lean's
//! `Dynlib.load`) or a module initializer registered, for the facts kept about modules found
//! without one (slean-lean's `run_init_attr_for_mod`).

use crate::file::FileId;
use crate::hash::table::FxHashSet;
use crate::sync::{Mutex, Once, OnceLock, RwLock};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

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

/// In a program linked against slean's library: the modules of that library whose initializers have run.
static INITIALIZED: OnceLock<RwLock<FxHashSet<&'static str>>> = OnceLock::new();

/// spec 035 FR33: from here on it is noted whose initializers run. (As a program starts that is linked against slean's
/// library. The library has the code of every module of slean's, Lake's too; the program has the modules that it imports
/// and what `lean_initialize` runs. Nobody has set the variables that another one's code reads, and Lake's code isn't in
/// stock Lean's programs at all.)
pub fn note_initializers() {
    let _ = INITIALIZED.set(RwLock::default());
}

/// The initializer of slean's module `module` runs.
pub fn note_initialized(module: &'static str) {
    if let Some(initialized) = INITIALIZED.get() {
        let mut initialized = initialized.write().unwrap_or_else(|e| e.into_inner());
        initialized.insert(module);
    }
}

/// Whether this is a program that isn't linked with the module of slean's that `module` names ([`note_initializers`]).
pub fn is_no_part_of_the_program(module: impl FnOnce() -> Option<String>) -> bool {
    INITIALIZED.get().is_some_and(|initialized| {
        let initialized = initialized.read().unwrap_or_else(|e| e.into_inner());
        module().is_some_and(|m| !initialized.contains(m.as_str()))
    })
}

/// What runs once an initializer of slean's modules has returned that no other one called ([`after_initializers`]), until it has.
static AFTER: Mutex<Option<fn()>> = Mutex::new(None);

/// Whether there is some; and since then, how many initializers run, one within another.
static WAITS: AtomicBool = AtomicBool::new(false);
static RUNNING: AtomicUsize = AtomicUsize::new(0);

/// spec 035 FR10: runs `f` as soon as an initializer of slean's modules has returned that no other one called. (They run on one
/// thread, as Lean's do, and none runs now.)
pub fn after_initializers(f: fn()) {
    *AFTER.lock().unwrap_or_else(|e| e.into_inner()) = Some(f);
    WAITS.store(true, Ordering::Relaxed);
}

/// An initializer of one of slean's modules runs, until this is dropped.
pub struct Initializing {
    is_counted: bool,
}

impl Initializing {
    #[inline]
    pub fn begin() -> Initializing {
        let is_counted = WAITS.load(Ordering::Relaxed);
        if is_counted {
            RUNNING.fetch_add(1, Ordering::Relaxed);
        }
        Initializing { is_counted }
    }
}

impl Drop for Initializing {
    #[inline]
    fn drop(&mut self) {
        if self.is_counted && RUNNING.fetch_sub(1, Ordering::Relaxed) == 1 {
            WAITS.store(false, Ordering::Relaxed);
            let after = AFTER.lock().unwrap_or_else(|e| e.into_inner()).take();
            if let Some(f) = after {
                f();
            }
        }
    }
}

static FOREIGN: AtomicBool = AtomicBool::new(false);

/// What the process does before any such code runs.
static BEFORE_FOREIGN: OnceLock<fn()> = OnceLock::new();

/// spec 017 FR59: has `f` run before native code runs that reads objects' fields without telling (once per
/// process, and before any is noted).
pub fn before_foreign_code(f: fn()) {
    let _ = BEFORE_FOREIGN.set(f);
}

/// spec 043 FR20: native code that reads objects' fields without telling (slean-ir's `field_reads`) and may
/// call C functions of its own is part of this process, or about to be: a library's that no one here
/// compiled for it (a plugin, `Dynlib.load`, `precompileModules`), or the program's own that slean's
/// `libleanshared` is linked into.
pub fn note_foreign_code() {
    static ONCE: Once = Once::new();
    FOREIGN.store(true, Ordering::SeqCst);
    // (a second library waits for it too)
    ONCE.call_once(|| {
        if let Some(f) = BEFORE_FOREIGN.get() {
            f();
        }
    });
}

/// Whether there is such code in this process.
pub fn foreign_code() -> bool {
    FOREIGN.load(Ordering::SeqCst)
}

/// The extension of the files that say what `lean` loads in memory in the place of a shared library (spec 015
/// FR77, `slean_ir::library::LoadList`): Lake gives it their paths where it would that library's.
pub const LOAD_LIST: &str = "slean-load";

/// Whether the library at `path` is one that `lean` loads in memory.
pub fn is_load_list(path: &str) -> bool {
    let extension = std::path::Path::new(path).extension();
    extension.is_some_and(|e| e == LOAD_LIST)
}

/// spec 043 FR10: what the file of each library this process loads was just before, by the path it is
/// loaded from; `None` when it had none, or another library was loaded from that path too.
static LIBRARIES: Mutex<BTreeMap<String, Option<FileId>>> = Mutex::new(BTreeMap::new());

/// A library is about to be loaded from `path`: its code is this file's, whatever is at the path later.
pub fn note_library(path: &str) {
    let now = FileId::at(std::path::Path::new(path), true);
    let mut libraries = LIBRARIES.lock().unwrap_or_else(|e| e.into_inner());
    let known = libraries.entry(path.to_owned()).or_insert(now);
    if *known != now {
        *known = None;
    }
}

/// The file this process's library `path` was loaded from ([`note_library`]); the file there now when it
/// was not loaded, or not by slean.
pub fn library_file(path: &str) -> Option<FileId> {
    let libraries = LIBRARIES.lock().unwrap_or_else(|e| e.into_inner());
    let noted = libraries.get(path).copied();
    noted.unwrap_or_else(|| FileId::at(std::path::Path::new(path), true))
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
    use super::{Generational, Initializing, after_initializers};
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// spec 035 FR10: what waits for slean's initializers runs once, when the one has returned that no other one called: not at the
    /// end of one of its imports', nor after a later one.
    #[test]
    fn what_waits_for_initializers_runs_after_the_first_whole_one() {
        static RAN: AtomicUsize = AtomicUsize::new(0);
        let ran = || RAN.load(Ordering::SeqCst);
        drop(Initializing::begin());
        after_initializers(|| {
            // (it initializes modules itself)
            drop(Initializing::begin());
            RAN.fetch_add(1, Ordering::SeqCst);
        });
        assert_eq!(ran(), 0);
        let whole = Initializing::begin();
        for _ in 0..2 {
            let import = Initializing::begin();
            drop(Initializing::begin());
            drop(import);
            assert_eq!(ran(), 0);
        }
        drop(whole);
        assert_eq!(ran(), 1);
        drop(Initializing::begin());
        assert_eq!(ran(), 1);
    }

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
