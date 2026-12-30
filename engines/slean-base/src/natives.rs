//! What a process knows of its native module initializers (spec 044 FR18): a generation that
//! moves whenever one may have appeared, a library loaded (slean-ir's `load_library`, Lean's
//! `Dynlib.load`) or a module initializer registered, for the facts kept about modules found
//! without one (slean-lean's `run_init_attr_for_mod`).

use crate::file::FileId;
use crate::hash::table::{FxBuildHasher, FxHashMap, FxHashSet};
use crate::sync::{Arc, Mutex, MutexGuard, Once, OnceLock, RwLock, Weak};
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
    one_comes();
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

/// What has to be done before such code runs, if nobody has done it by then: whoever comes to it first takes it.
pub(crate) type Before = Mutex<Option<Box<dyn FnOnce() + Send>>>;

/// The libraries of this process.
struct Libraries {
    /// spec 043 FR10: what the file of each one that it loads was just before, by the path it is
    /// loaded from; `None` when it had none, or another library was loaded from that path too.
    files: BTreeMap<String, Option<FileId>>,
    /// What has to be done before the next one's code runs, for as long as somebody has it.
    before: Vec<Weak<Before>>,
}

static LIBRARIES: Mutex<Libraries> = Mutex::new(Libraries {
    files: BTreeMap::new(),
    before: Vec::new(),
});

fn libraries() -> MutexGuard<'static, Libraries> {
    LIBRARIES.lock().unwrap_or_else(|e| e.into_inner())
}

/// spec 017 FR77: has `f` done before the next library's code runs ([`note_foreign_code`]), whichever thread brings that, unless `f` was dropped or taken by then. (Where there is
/// such code already, whoever asks [`foreign_code`] after this finds that.)
pub(crate) fn before_the_next(f: &Arc<Before>) {
    let mut libraries = libraries();
    libraries.before.retain(|one| one.strong_count() > 0);
    libraries.before.push(Arc::downgrade(f));
}

/// A library's code is about to be part of this process, and any thread may run it: what has to be done before is done.
pub(crate) fn one_comes() {
    let before = std::mem::take(&mut libraries().before);
    for f in before.iter().filter_map(Weak::upgrade) {
        crate::goes::run(&mut crate::goes::lock(&f));
    }
}

/// A library is about to be loaded from `path`: its code is this file's, whatever is at the path later.
pub fn note_library(path: &str) {
    let now = FileId::at(std::path::Path::new(path), true);
    let mut libraries = libraries();
    let known = libraries.files.entry(path.to_owned()).or_insert(now);
    if *known != now {
        *known = None;
    }
}

/// The file this process's library `path` was loaded from ([`note_library`]); the file there now when it
/// was not loaded, or not by slean.
pub fn library_file(path: &str) -> Option<FileId> {
    let noted = libraries().files.get(path).copied();
    noted.unwrap_or_else(|| FileId::at(std::path::Path::new(path), true))
}

/// Which libraries and initializers this process has, and which regions it has freed: another number after each change.
pub type Generation = (u64, u64);

/// The one of now.
pub fn generation() -> Generation {
    (initializers_generation(), crate::regions::generation())
}

/// What was found of modules' initializers (spec 044 FR18), by keys that have the addresses of what a module is: all of it is forgotten once
/// a library was loaded, an initializer registered or a region freed ([`generation`]).
pub struct KnownInits<K, V>(RwLock<(Generation, FxHashMap<K, V>)>);

impl<K: std::hash::Hash + Eq, V: Copy> KnownInits<K, V> {
    pub const fn new() -> Self {
        let nothing = FxHashMap::with_hasher(FxBuildHasher);
        KnownInits(RwLock::new(((0, 0), nothing)))
    }

    /// `f` with what's known of a key now, under one look for all that it asks.
    pub fn with<R>(&self, f: impl FnOnce(&dyn Fn(&K) -> Option<V>) -> R) -> R {
        let known = self.0.read().unwrap_or_else(|e| e.into_inner());
        let is_now = known.0 == generation();
        f(&|key| is_now.then(|| known.1.get(key).copied()).flatten())
    }

    /// Notes `what`, which was found of `key` since `then`, unless the generation is another one by now.
    pub fn note(&self, then: Generation, key: K, what: V) {
        let mut known = self.0.write().unwrap_or_else(|e| e.into_inner());
        if then != generation() {
            return;
        }
        if known.0 != then {
            *known = (then, FxHashMap::default());
        }
        known.1.insert(key, what);
    }
}

#[cfg(test)]
mod tests {
    use super::{KnownInits, generation, note_initializers_changed};

    /// spec 044 FR18: what is known of a module's initializers is forgotten once a library was loaded or a region freed since (another
    /// module's data can then be at the same address), and what was found before that isn't noted after it.
    #[test]
    fn what_was_found_is_forgotten_when_the_generation_moves() {
        // (other tests free regions, too)
        if !crate::goes_on_alone(
            "natives::tests::what_was_found_is_forgotten_when_the_generation_moves",
        ) {
            return;
        }
        for moves in [note_initializers_changed, crate::regions::count_freed] {
            let known: KnownInits<usize, char> = KnownInits::new();
            let of = |key: usize| known.with(|known| known(&key));
            let then = generation();
            known.note(then, 1, 'a');
            known.note(then, 2, 'b');
            assert_eq!([1, 2, 3].map(of), [Some('a'), Some('b'), None]);
            moves();
            assert_eq!([1, 2].map(of), [None, None]);
            known.note(then, 1, 'c');
            assert_eq!(of(1), None, "that was found before");
            known.note(generation(), 1, 'd');
            assert_eq!([1, 2].map(of), [Some('d'), None], "nothing comes back");
        }
    }
}
