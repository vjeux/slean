//! The executable form of IR declarations.
//!
//! [`compile`] turns a [`Decl`] into [`Code`]: variables become 0-based frame slots, callees
//! become process-wide interned ids ([`FnId`]), join points become per-function tables (Lean's
//! join points are not recursive and their indices are unique within a declaration), literals
//! are precomputed (objects are made persistent so compiled code can be shared by threads), and
//! self tail calls are marked as the C++ interpreter detects them.

use slean_base::hash::table::{FxBuildHasher, FxHasher};
pub use slean_base::hash::table::{FxHashMap as FxMap, FxHashSet as FxSet};
use slean_base::regions::{generation, let_go};
use slean_base::sync::{Mutex, OnceLock};
use std::hash::BuildHasher as _;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use crate::abi;
use crate::decode::DeclSig;
use crate::field_reads::{Read, Reads};
use crate::name::{Name, Owner};
use crate::on_values::OnValues;
use crate::types::*;

/// A process-wide interned function name.
pub type FnId = u32;

/// Held by a test that releases regions (`count_freed`) for as long as it reads what
/// was kept before or after its release: a release in a test running beside it, in the same
/// process, would empty the maps it reads.
#[cfg(test)]
pub(crate) fn regions_test_lock() -> slean_base::sync::MutexGuard<'static, ()> {
    static LOCK: slean_base::sync::Mutex<()> = slean_base::sync::Mutex::new(());
    LOCK.lock().unwrap_or_else(|p| p.into_inner())
}

/// What slean-ir read from persistent Lean objects (an imported declaration, its name), by their
/// addresses: a persistent object is never freed, but the region holding it is released with its
/// environment (`Environment.freeRegions`), and another region mapped there later holds other
/// objects at the same addresses. So the map answers nothing once [`generation`] moved
/// since it was filled, and is emptied before it takes another entry (spec 003 FR17). The entries
/// it empties are dropped, or forgotten for a map made [`ByAddr::forgetting`], whose values hold
/// Lean objects of the released regions (releasing one would read the unmapped memory).
pub struct ByAddr<V> {
    generation: u64,
    forget: bool,
    map: FxMap<usize, V>,
}

impl<V> ByAddr<V> {
    /// An empty map whose stale entries are dropped.
    pub fn new() -> Self {
        ByAddr {
            generation: generation(),
            forget: false,
            map: FxMap::default(),
        }
    }

    /// An empty map whose stale entries are forgotten, never dropped.
    pub fn forgetting() -> Self {
        let mut m = ByAddr::new();
        m.forget = true;
        m
    }

    /// The value recorded for `addr`, unless regions were released since it was.
    pub fn get(&self, addr: usize) -> Option<&V> {
        if self.generation != generation() {
            return None;
        }
        self.map.get(&addr)
    }

    /// The entries, for an update: emptied first if regions were released since they were
    /// recorded.
    pub fn current(&mut self) -> &mut FxMap<usize, V> {
        let now = generation();
        if self.generation != now {
            self.drop_stale();
            self.generation = now;
        }
        &mut self.map
    }

    /// Lets go of all entries, though none is stale: another thread may free a region just now.
    pub fn empties(&mut self) {
        let_go(self.generation, std::mem::take(&mut self.map));
    }

    /// Records `v` for `addr`.
    pub fn insert(&mut self, addr: usize, v: V) {
        self.current().insert(addr, v);
    }

    /// The map's own room, in bytes (its values' own allocations aside).
    pub fn footprint(&self) -> usize {
        self.map.capacity() * (std::mem::size_of::<(usize, V)>() + 1)
    }

    fn drop_stale(&mut self) {
        let stale = std::mem::take(&mut self.map);
        if self.forget {
            std::mem::forget(stale);
        }
    }
}

impl<V> Default for ByAddr<V> {
    fn default() -> Self {
        ByAddr::new()
    }
}

impl<V> Drop for ByAddr<V> {
    fn drop(&mut self) {
        if self.forget {
            self.empties();
        }
    }
}

/// spec 015 FR36: answers about functions kept per set of imports, by the address of an object
/// the imports made and every environment extending them shares (an environment's header): the
/// answer for a function is the same in each environment of those imports. Each set holds a value
/// of its own (`H`: the object, so that its address stays its own while the answers are kept);
/// all sets are dropped when one more than `max` comes, and forgotten like [`ByAddr::forgetting`]
/// once regions are released (the answers may hold objects of the imports' regions).
pub struct ByImports<H, V> {
    sets: ByAddr<(H, FxMap<(FnId, bool), V>)>,
    max: usize,
}

impl<H, V: Clone> ByImports<H, V> {
    /// No answers, at most `max` sets of imports at once.
    pub fn new(max: usize) -> Self {
        ByImports {
            sets: ByAddr::forgetting(),
            max,
        }
    }

    /// The answer recorded for `f` (or its boxed version) in the imports at `key`.
    pub fn get(&self, key: usize, f: FnId, boxed: bool) -> Option<V> {
        self.sets
            .get(key)
            .and_then(|(_, answers)| answers.get(&(f, boxed)).cloned())
    }

    /// What the imports at `key` hold, once recorded.
    pub fn held(&self, key: usize) -> Option<&H> {
        self.sets.get(key).map(|(h, _)| h)
    }

    /// Holds `h` for the imports at `key`, or what they hold already, which it gives back.
    pub fn hold(&mut self, key: usize, h: H) -> &H {
        &self.set(key, || h).0
    }

    /// `f` with what each set of imports holds and the answers recorded for it, which are gone from here then.
    pub fn hand_over(&mut self, mut f: impl FnMut(&H, FxMap<(FnId, bool), V>)) {
        // order: each goes by itself
        for (h, answers) in self.sets.current().values_mut() {
            f(h, std::mem::take(answers));
        }
    }

    /// Records `v` for `f` (or its boxed version) in the imports at `key`, holding `hold()` for
    /// imports not yet recorded.
    pub fn insert(&mut self, key: usize, hold: impl FnOnce() -> H, f: FnId, boxed: bool, v: V) {
        self.set(key, hold).1.insert((f, boxed), v);
    }

    /// The set of the imports at `key`, new with `hold()`.
    fn set(&mut self, key: usize, hold: impl FnOnce() -> H) -> &mut (H, FxMap<(FnId, bool), V>) {
        let sets = self.sets.current();
        if !sets.contains_key(&key) && sets.len() >= self.max {
            self.sets.empties();
        }
        (self.sets.current().entry(key)).or_insert_with(|| (hold(), FxMap::default()))
    }
}

/// spec 015 FR73: which versions of its module and of what that imports a function's code was
/// compiled from ([`worlds`]). An imported declaration's code is kept by the declaration and its
/// module's world: what is compiled from it (its callees' addresses, their inlined bodies, what
/// their types say) is its module's and those of the modules it imports, so two environments share
/// it only where all of these are the same.
pub type World = u32;

/// spec 015 FR73: the world of an imported declaration's code that is not compiled from the
/// environment asking for it (a body read from its module's file now, spec 015 FR60): never
/// compiled just in time.
pub const ALONE: World = 0;

/// spec 015 FR73: the world of the declarations of the module being elaborated: each is an object
/// of that elaboration alone.
pub const HERE: World = 1;

/// An imported module as an environment lists it, for [`worlds`].
pub struct SeenModule {
    pub name: FnId,
    /// What tells this version of the module from every other: where the environment read its data
    /// and its IR declarations from. `None` when either isn't known (an address could then be another
    /// object's later).
    pub version: Option<(ReadFrom, ReadFrom)>,
    /// The modules it imports, as its own data lists them.
    pub imports: std::sync::Arc<[Listed]>,
    /// Its names that are another module's in the environment ([`Taken`]).
    pub taken: Vec<Taken>,
    /// Its names that are its own in the environment, and that another module, imported after it, has too: `by`.
    pub also: Vec<Taken>,
    /// spec 015 FR77: the loaded library it is a module of ([`crate::library::Library::number`]), 0 for
    /// none.
    pub library: u32,
    /// spec 044 FR45: whether the environment's code runs this module's compiled code, which this process
    /// hides from other code ([`crate::abi::shows_only_here`]).
    pub shown: bool,
}

/// An import, as a module's data lists it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Listed {
    pub module: FnId,
    /// Whether it's a `meta` import.
    pub meta: bool,
}

impl From<FnId> for Listed {
    /// An import without `meta`.
    fn from(module: FnId) -> Listed {
        Listed {
            module,
            meta: false,
        }
    }
}

/// Where an environment read a part of a module from: what no other part has, now or later (spec 003 FR28).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadFrom {
    /// A pack, by the number given to its content.
    Pack(u64),
    /// The persistent object at this address, which stays there.
    Object(usize),
    /// The module has none of it.
    Nowhere,
}

impl ReadFrom {
    /// Its two words in a world's key: which of these it is, and by what.
    fn words(self) -> [u64; 2] {
        match self {
            ReadFrom::Nowhere => [0, 0],
            ReadFrom::Pack(number) => [1, number],
            ReadFrom::Object(addr) => [2, addr as u64],
        }
    }
}

/// spec 015 FR73: a name of an imported module that the environment gives to another one, imported
/// before it, so that code naming it runs that module's declaration.
#[derive(Clone, Copy, Debug)]
pub struct Taken {
    /// The name.
    pub name: FnId,
    /// The other module, by its place among those the environment imports.
    pub by: usize,
}

/// The worlds given in this process, for as long as it lives: what a key names is not another module's
/// later, a released region's addresses included (its bytes stay where they are, spec 003 FR17).
#[derive(Default)]
struct MetWorlds {
    /// The worlds that environments share, by their keys.
    given: hashbrown::HashTable<World>,
    /// Every world's key, one after the other: a module's name, its version and what it imports
    /// ([`worlds`]); none of a world that one environment alone has.
    keys: Vec<u64>,
    /// Where each world's key ends, the first after [`HERE`] first.
    ends: Vec<usize>,
    /// Answers of [`MetWorlds::has_all_of`], at most [`KNOWN_MAX`] once it returns.
    known: FxMap<(World, World), bool>,
}

/// See [`MetWorlds::known`].
const KNOWN_MAX: usize = 1 << 16;

/// How many words a world's key begins with that say of the module what it is: its name, the library it is of, whether
/// it's shown, and its version. Its imports come next, each a word, a world or one that is [`ABSENT`]; then its names
/// that are [`TAKEN`], each with a world.
const HEAD: usize = 7;

/// In a world's key, an import that the environment does not have, with the import's name.
const ABSENT: u64 = 1 << 32;

/// In a world's key, a name that is another module's there ([`Taken`]).
const TAKEN: u64 = 1 << 63;
/// In a world's key, what says which other module has a name of the module's too ([`SeenModule::also`]).
const ALSO: u64 = 1 << 62;

/// The hash of a world's key.
fn key_hash(key: &[u64]) -> u64 {
    use std::hash::Hasher as _;
    let mut h = FxHasher::default();
    key.iter().for_each(|&w| h.write_u64(w));
    h.finish()
}

impl MetWorlds {
    /// A new world, of the key `key`: no number stands for two.
    fn fresh(&mut self, key: &[u64]) -> World {
        self.keys.extend_from_slice(key);
        self.ends.push(self.keys.len());
        let w = HERE as usize + self.ends.len();
        World::try_from(w).expect("fewer than 2^32 worlds in a process")
    }

    fn of(&mut self, key: &[u64]) -> World {
        let hash = key_hash(key);
        if let Some(&w) = self.given.find(hash, |&w| self.key(w) == key) {
            return w;
        }
        let w = self.fresh(key);
        let (keys, ends) = (&self.keys, &self.ends);
        let hash_of = |&w: &World| key_hash(key_in(keys, ends, w));
        self.given.insert_unique(hash, w, hash_of);
        w
    }

    fn key(&self, w: World) -> &[u64] {
        key_in(&self.keys, &self.ends, w)
    }

    /// Whether an environment where a module has the world `here` has all of it that one has where the
    /// module's world is another one, `then` ([`has_all_of`]).
    fn has_all_of(&mut self, here: World, then: World) -> bool {
        if let Some(&known) = self.known.get(&(here, then)) {
            return known;
        }
        let n = self.key(here).len();
        // (no key: a world that no other environment has)
        let mut all = n > 0 && n == self.key(then).len();
        for i in 0..n {
            if !all {
                break;
            }
            let (now, before) = (self.key(here)[i], self.key(then)[i]);
            let worlds = now < ABSENT && before < ABSENT;
            all = now == before
                || i >= HEAD && now < ABSENT && before >> 32 == ABSENT >> 32
                || i >= HEAD && worlds && self.has_all_of(now as World, before as World);
        }
        self.known.insert((here, then), all);
        all
    }
}

/// The key of the world `w` in `keys`, where the worlds' ends are `ends` ([`MetWorlds`]); none for a number
/// that this process gave no world (one in a closure that another process saved).
fn key_in<'a>(keys: &'a [u64], ends: &[usize], w: World) -> &'a [u64] {
    let i = (w - HERE) as usize - 1;
    let Some(&end) = ends.get(i) else {
        return &[];
    };
    let start = i.checked_sub(1).map_or(0, |before| ends[before]);
    &keys[start..end]
}

fn met_worlds() -> slean_base::sync::MutexGuard<'static, MetWorlds> {
    static MET: OnceLock<slean_base::sync::Mutex<MetWorlds>> = OnceLock::new();
    let met = MET.get_or_init(Default::default);
    met.lock().unwrap_or_else(|e| e.into_inner())
}

/// spec 015 FR73: whether the code that a function of a module got in an environment where the module's
/// world is `then` is right in one where it is `here`: the module and each of its imports there were `then`,
/// directly and through others, are here in the same versions, run the same way. An import may be here that
/// was not there: the code does not depend on one it was compiled without. So it is where an import kept
/// for later ones is extended ([spec 044 FR21]) by a module that one of its own imports privately. Not the
/// other way round: code compiled with an import may hold what that import has.
///
/// [spec 044 FR21]: ../../../specs/044-session-isolated-refs/spec.md
pub fn has_all_of(here: World, then: World) -> bool {
    // (without the lock, which every thread of a process with many files comes to with this: each interpreter asks for each constant that an initializer set)
    if here == then {
        return true;
    }
    let mut met = met_worlds();
    let all = slean_base::mem::for_the_process(|| met.has_all_of(here, then));
    if met.known.len() > KNOWN_MAX {
        met.known = FxMap::default();
    }
    all
}

/// spec 015 FR73: the world of each of the modules `modules` an environment imports, in the
/// environment's order. Two environments give a module the same world only when it and every module
/// it imports, transitively, are in the same versions in both, and run the same way: a world stands
/// for the module's name, its version, the loaded library it is of, if any, whether the process shows its
/// own compiled code of it to the environment's code, and its imports' worlds, compared
/// whole. An import the environment does not have (a private one of a module it
/// reads the public part of) counts as such: the code compiled there does not depend on it. A name of
/// its own that is another module's in the environment counts with that module's world: the code naming
/// it, its own or that of a module importing it, runs that module's declaration there. One that a module imported after
/// it has too counts with that one's name and version: what the code of a module importing it can mean by the name depends
/// on who has it (spec 015 FR78). A module whose
/// version is not known has a world no other environment has, and so does each module importing it.
pub fn worlds(modules: &[SeenModule]) -> Vec<World> {
    let start = std::time::Instant::now();
    let mut met = met_worlds();
    let before_these = met.ends.len();
    let place: FxMap<FnId, usize> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name, i))
        .collect();
    // Each module's world once it has one, and whether another environment may have it.
    let mut given: Vec<Option<(World, bool)>> = vec![None; modules.len()];
    let mut on_path = vec![false; modules.len()];
    let mut path = Vec::new();
    let mut key: Vec<u64> = Vec::new();
    for i in 0..modules.len() {
        path.push(i);
        while let Some(&k) = path.last() {
            if given[k].is_some() {
                path.pop();
                continue;
            }
            on_path[k] = true;
            let m = &modules[k];
            key.clear();
            let mut shared = m.version.is_some();
            if let Some((data, ir)) = m.version {
                let runs = [m.name, m.library, m.shown.into()].map(u64::from);
                let head: [[u64; 2]; 2] = [data.words(), ir.words()];
                key.extend(runs.into_iter().chain(head.into_iter().flatten()));
                debug_assert_eq!(key.len(), HEAD);
            }
            // An import listed after this module, whose world comes first.
            let mut before = None;
            for import in m.imports.iter().map(|i| i.module) {
                match place.get(&import) {
                    None => key.push(ABSENT | u64::from(import)),
                    Some(&j) => match given[j] {
                        Some((w, of_all)) => {
                            shared &= of_all;
                            key.push(u64::from(w));
                        }
                        // (modules that import each other: files of no one build)
                        None if on_path[j] => shared = false,
                        None => before = Some(j),
                    },
                }
            }
            for t in &m.taken {
                match given[t.by] {
                    Some((w, of_all)) => {
                        shared &= of_all;
                        key.extend([TAKEN | u64::from(t.name), u64::from(w)]);
                    }
                    None if on_path[t.by] => shared = false,
                    None => before = Some(t.by),
                }
            }
            for t in &m.also {
                let other = &modules[t.by];
                let Some((data, ir)) = other.version else {
                    shared = false;
                    continue;
                };
                key.extend([ALSO | u64::from(t.name), u64::from(other.name)]);
                key.extend([data, ir].into_iter().flat_map(ReadFrom::words));
            }
            if let Some(j) = before {
                path.push(j);
                continue;
            }
            let w = slean_base::mem::for_the_process(|| match shared {
                true => met.of(&key),
                false => met.fresh(&[]),
            });
            given[k] = Some((w, shared));
            on_path[k] = false;
            path.pop();
        }
    }
    let new = met.ends.len() - before_these;
    drop(met);
    if let Some(t) = slean_base::log("jit") {
        let unknown: Vec<String> = modules
            .iter()
            .filter(|m| m.version.is_none())
            .map(|m| name_of(m.name).to_string())
            .collect();
        t.write(&format!(
            "slean-ir jit: worlds of {} imported modules: {} new, {} no other import's ({:.2} ms){}{}\n",
            modules.len(),
            new,
            given.iter().flatten().filter(|(_, shared)| !shared).count(),
            start.elapsed().as_secs_f64() * 1e3,
            if unknown.is_empty() { "" } else { ", of unknown versions: " },
            unknown.join(" "),
        ));
    }
    given
        .into_iter()
        .map(|g| g.expect("every module got its world").0)
        .collect()
}

#[cfg(test)]
mod worlds_tests {
    use super::*;
    use slean_base::regions::count_freed;

    fn id(s: &str) -> FnId {
        intern(&Name::from_dotted(&format!("WorldsTests.{s}")))
    }

    fn module(name: &str, version: usize, imports: &[&str]) -> SeenModule {
        SeenModule {
            name: id(name),
            version: Some([version, version + 1].map(ReadFrom::Object).into()),
            imports: imports.iter().map(|i| id(i).into()).collect(),
            taken: Vec::new(),
            also: Vec::new(),
            library: 0,
            shown: false,
        }
    }

    /// spec 015 FR73, FR78: a module has another world where a module imported after it has one of its names too, and so
    /// does each module importing it: by which module that is, and which version of it.
    #[test]
    fn a_module_whose_name_a_later_one_has_too_has_another_world() {
        let _regions = regions_test_lock();
        let at = |version: usize, also: &[FnId]| {
            let mut first = module("AF", 10, &[]);
            first.also = also.iter().map(|&name| Taken { name, by: 2 }).collect();
            worlds(&[first, module("AU", 20, &["AF"]), module("AL", version, &[])])
        };
        let (none, one) = (at(30, &[]), at(30, &[id("f")]));
        assert!(none[0] != one[0] && none[1] != one[1] && none[2] == one[2]);
        assert_eq!(one, at(30, &[id("f")]));
        for other in [at(40, &[id("f")]), at(30, &[id("g")])] {
            assert!(other[0] != one[0] && other[1] != one[1]);
        }
        // (neither is right for the other's code)
        assert!(!has_all_of(none[1], one[1]) && !has_all_of(one[1], none[1]));
    }

    /// spec 015 FR73: a module with a name that is another module's in the environment has a world of
    /// its own, and so does each module importing it, the same one wherever the same module took the
    /// same name; the module that took it keeps its own.
    #[test]
    fn a_module_whose_name_another_one_took_has_another_world() {
        let _regions = regions_test_lock();
        let at = |x: usize, taken: &[FnId]| {
            let mut p = module("TP", 20, &[]);
            p.taken = taken.iter().map(|&name| Taken { name, by: 0 }).collect();
            worlds(&[
                module("TX", x, &[]),
                p,
                module("TM", 24, &["TP"]),
                module("TO", 26, &[]),
            ])
        };
        let (free, taken) = (at(30, &[]), at(30, &[7]));
        assert_eq!((free[0], free[3]), (taken[0], taken[3]));
        assert_ne!(free[1], taken[1], "the module whose name it is");
        assert_ne!(free[2], taken[2], "a module importing it");
        assert_eq!(at(30, &[7]), taken);
        assert_eq!(at(30, &[]), free);
        for other in [at(32, &[7]), at(30, &[8]), at(30, &[7, 8])] {
            assert_ne!(other[1], taken[1], "another version, name, or one more");
            assert_ne!(other[2], taken[2]);
        }
    }

    /// spec 003 FR28: versions that a word of 64 bits had no room for are different ones: a pack's number and an address of
    /// the same bits, and two numbers that differ in the highest bit; so are a library's number of 2^31 and more and a module
    /// that is shown.
    #[test]
    fn what_a_world_is_of_has_a_word_of_its_own() {
        let _regions = regions_test_lock();
        let of = |from: ReadFrom, library, shown| {
            let mut m = module("Word.A", 1, &[]);
            m.version = Some((from, ReadFrom::Nowhere));
            (m.library, m.shown) = (library, shown);
            worlds(&[m])[0]
        };
        let high = 1 << 63;
        let all = [
            of(ReadFrom::Pack(5), 0, false),
            of(ReadFrom::Pack(5 | high), 0, false),
            of(ReadFrom::Object(5), 0, false),
            of(ReadFrom::Object(11), 0, false),
            of(ReadFrom::Pack(5), 1 << 31, false),
            of(ReadFrom::Pack(5), 0, true),
        ];
        let distinct: std::collections::HashSet<World> = all.into_iter().collect();
        assert_eq!(distinct.len(), all.len(), "{all:?}");
    }

    /// spec 015 FR77, spec 044 FR45: a module of a loaded library, or one run as the process's own native
    /// code, has another world than the same one interpreted, or of another library, and so has a module
    /// importing it.
    #[test]
    fn a_module_of_a_loaded_library_has_a_world_of_its_own() {
        let _regions = regions_test_lock();
        let modules = |(library, shown)| {
            let mut m = module("Loaded.A", 1, &[]);
            (m.library, m.shown) = (library, shown);
            worlds(&[m, module("Loaded.B", 2, &["Loaded.A"])])
        };
        let ways = [(0, false), (1, false), (2, false), (0, true)];
        let all = ways.map(modules);
        assert_eq!(ways.map(modules), all);
        for (x, y) in [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)] {
            assert!(all[x][0] != all[y][0] && all[x][1] != all[y][1]);
        }
    }

    /// spec 015 FR73: a module keeps its world in another environment while it and what it
    /// imports are the same, whatever other modules that environment has and in whatever order,
    /// and changes it when one it imports, directly or through another module, changes version;
    /// the version coming back (an edit undone) has the first one's world.
    #[test]
    fn a_world_is_a_modules_and_its_imports_versions() {
        let _regions = regions_test_lock();
        let at = |m: usize, x: usize, y: usize| {
            worlds(&[
                module("O", 8, &[]),
                module("M", m, &["O"]),
                module("X", x, &["M"]),
                module("Y", y, &["X"]),
            ])
        };
        let first = at(16, 32, 64);
        assert_eq!(first, at(16, 32, 64), "the same imports");
        assert!(first.iter().all(|&w| w != ALONE && w != HERE));
        // X's and Y's own data unchanged, M's not
        let edited = at(18, 32, 64);
        assert_eq!(edited[0], first[0], "O imports nothing that changed");
        assert!(edited[1..].iter().all(|w| !first.contains(w)));
        assert_eq!(edited, at(18, 32, 64), "the same edited imports");
        let again = at(20, 32, 64);
        assert!(
            again[1..]
                .iter()
                .all(|w| !edited.contains(w) && !first.contains(w))
        );
        assert_eq!(at(16, 32, 64), first, "the edit undone");
        // Other modules around them, and another order, change nothing.
        let more = worlds(&[
            module("X", 32, &["M"]),
            module("N", 40, &["O"]),
            module("M", 16, &["O"]),
            module("O", 8, &[]),
        ]);
        assert_eq!([more[3], more[2], more[0]], [first[0], first[1], first[2]]);
    }

    /// spec 015 FR73: an import the environment does not have is part of the world as such: the
    /// same in every environment without it, another where it is there, whatever its version.
    #[test]
    fn an_import_that_is_not_there_is_part_of_the_world() {
        let _regions = regions_test_lock();
        let without =
            |x: usize| worlds(&[module("AM", 72, &["APrivate"]), module("AX", x, &["AM"])]);
        let a = without(80);
        assert_eq!(a, without(80));
        assert_eq!(a[0], without(88)[0]);
        let with = |p: usize| {
            worlds(&[
                module("AM", 72, &["APrivate"]),
                module("AX", 80, &["AM"]),
                module("APrivate", p, &[]),
            ])
        };
        let b = with(96);
        assert!(b.iter().all(|w| !a.contains(w)));
        assert!(with(104).iter().all(|w| !a.contains(w) && !b.contains(w)));
        assert_eq!(b, with(96));
    }

    /// spec 015 FR73: nothing is shared where a version is not known: a module whose objects are
    /// not persistent, modules importing each other, and every module importing either, have
    /// worlds no other environment has, the same imports again included.
    #[test]
    fn a_module_of_an_unknown_version_shares_its_world_with_none() {
        let _regions = regions_test_lock();
        let list = || {
            let mut unknown = module("U", 0, &[]);
            unknown.version = None;
            vec![
                module("P", 8, &[]),
                unknown,
                module("UI", 16, &["P", "U"]),
                module("UII", 24, &["UI"]),
                module("C1", 40, &["C2"]),
                module("C2", 48, &["C1"]),
                module("Q", 56, &["P"]),
            ]
        };
        let (a, b) = (worlds(&list()), worlds(&list()));
        for k in 1..6 {
            assert!(!b.contains(&a[k]), "module {k}");
            assert_eq!(a.iter().filter(|&&w| w == a[k]).count(), 1, "module {k}");
        }
        for k in [0, 6] {
            assert_eq!(a[k], b[k], "module {k}");
        }
    }

    /// spec 015 FR73, spec 003 FR17: a module keeps its world when regions are released, whose addresses are
    /// no other file's later: code of a kept import, compiled before, is asked of environments made after.
    #[test]
    fn a_world_stays_a_modules_once_regions_are_released() {
        let _regions = regions_test_lock();
        let list = || worlds(&[module("RP", 8, &[]), module("RM", 16, &["RP", "RPrivate"])]);
        let before = list();
        count_freed();
        assert_eq!(before, list());
    }

    /// spec 015 FR73, spec 044 FR21: code compiled where a module lacked an import, a private one of its or
    /// of a module it imports, is right where the import is there, in whatever version, and not the other way
    /// round; nor where the module, or an import that was there, is another version, runs another way, or has
    /// another name taken.
    #[test]
    fn code_compiled_without_an_import_is_right_where_it_is_there() {
        let _regions = regions_test_lock();
        // HX imports HM, HM imports HO and, privately, HP
        let at = |o: usize, m: usize, p: Option<usize>, change: &dyn Fn(&mut Vec<SeenModule>)| {
            let mut all = vec![
                module("HO", o, &[]),
                module("HM", m, &["HO", "HP"]),
                module("HX", 24, &["HM"]),
            ];
            all.extend(p.map(|p| module("HP", p, &["HO"])));
            change(&mut all);
            worlds(&all)[..3].to_vec()
        };
        let as_they_are = |_: &mut Vec<SeenModule>| {};
        let then = at(8, 16, None, &as_they_are);
        for p in [32, 40] {
            let here = at(8, 16, Some(p), &as_they_are);
            assert_eq!(here[0], then[0], "HO imports neither");
            for k in 1..3 {
                assert_ne!(here[k], then[k]);
                assert!(has_all_of(here[k], then[k]) && !has_all_of(then[k], here[k]));
            }
            assert!(!has_all_of(here[1], then[2]) && !has_all_of(here[2], then[1]));
        }
        let [first, second] = [32, 40].map(|p| at(8, 16, Some(p), &as_they_are));
        assert!(!has_all_of(first[1], second[1]), "two versions of HP");
        let loaded = |all: &mut Vec<SeenModule>| all[1].library = 1;
        let name = Taken { name: 7, by: 0 };
        let taken = |all: &mut Vec<SeenModule>| all[1].taken = vec![name];
        for other in [
            at(10, 16, Some(32), &as_they_are),
            at(8, 18, Some(32), &as_they_are),
            at(8, 16, Some(32), &loaded),
            at(8, 16, Some(32), &taken),
        ] {
            assert!((1..3).all(|k| !has_all_of(other[k], then[k])));
        }
        // (a world that no other environment has)
        let unknown = |all: &mut Vec<SeenModule>| all[0].version = None;
        let [a, b] = [(); 2].map(|_| at(8, 16, Some(32), &unknown));
        assert!((0..3).all(|k| has_all_of(a[k], a[k]) && !has_all_of(a[k], b[k])));
    }
}

#[cfg(test)]
mod by_imports_tests {
    use super::*;
    use slean_base::regions::count_freed;

    /// spec 015 FR36: an answer is reused for the same imports only, for the same function and
    /// boxedness; every set is dropped when one more than the most kept comes, and none is
    /// answered once regions are released.
    #[test]
    fn answers_are_kept_per_imports() {
        let _regions = regions_test_lock();
        let mut c: ByImports<(), u32> = ByImports::new(2);
        let f = intern(&Name::from_dotted("ByImports.f"));
        let g = intern(&Name::from_dotted("ByImports.g"));
        c.insert(10, || (), f, false, 1);
        c.insert(10, || (), g, false, 2);
        assert_eq!(c.get(10, f, false), Some(1));
        assert_eq!(c.get(10, g, false), Some(2));
        assert_eq!(c.get(10, f, true), None, "the boxed version");
        assert_eq!(c.get(20, f, false), None, "other imports");
        c.insert(20, || (), f, false, 3);
        assert_eq!(
            (c.get(10, f, false), c.get(20, f, false)),
            (Some(1), Some(3))
        );
        c.insert(30, || (), f, false, 4);
        assert_eq!(c.get(10, f, false), None, "all dropped at the third set");
        assert_eq!(c.get(30, f, false), Some(4));
        count_freed();
        assert_eq!(c.get(30, f, false), None, "regions released");
    }

    /// spec 015 FR36: imports hold what was worked out for them before anything is found, and the first of two that did.
    #[test]
    fn imports_hold_one_thing() {
        let _regions = regions_test_lock();
        let mut c: ByImports<u32, u32> = ByImports::new(2);
        assert_eq!(c.held(10), None);
        assert_eq!(*c.hold(10, 7), 7);
        assert_eq!(*c.hold(10, 8), 7);
        let f = intern(&Name::from_dotted("ByImports.f"));
        c.insert(10, || 9, f, false, 1);
        assert_eq!((c.held(10), c.get(10, f, false)), (Some(&7), Some(1)));
    }
}

#[cfg(test)]
mod interner_tests {
    use super::*;

    /// spec 015 FR34: a function name has one id, whatever allocation of the name is asked
    /// (the decoder's, kept, or another's), through the interner's growth from empty to tens of
    /// thousands of names; `interned` finds an interned name and no other.
    #[test]
    fn a_name_has_one_id_through_the_interners_growth() {
        let names: Vec<Name> = (0..40_000)
            .map(|k| Name::from_dotted(&format!("Interner.Growth.f{k}")))
            .collect();
        let ids: Vec<FnId> = names.iter().map(intern).collect();
        for (k, n) in names.iter().enumerate() {
            // Another allocation of the same name: found by its hash, not its address.
            let again = Name::from_dotted(&format!("Interner.Growth.f{k}"));
            assert_eq!(intern(&again), ids[k]);
            assert_eq!(interned(&again), Some(ids[k]));
            assert_eq!(intern(n), ids[k]);
            assert_eq!(name_of(ids[k]), n);
        }
        assert_eq!(interned(&Name::from_dotted("Interner.Growth.never")), None);
    }

    /// spec 015 FR34: threads that intern the same names at the same time, while the interner grows, get the same ids, one for
    /// each name and owner, and find by it the name; a name that has very many owners is no slower to find than others.
    #[test]
    fn threads_that_intern_the_same_names_get_the_same_ids() {
        let name = |k: u32| match k % 2 {
            0 => Name::from_dotted(&format!("Interner.Threads.f{k}")),
            _ => Name::from_dotted("Interner.Threads.f").of(Owner::Module(k)),
        };
        const NAMES: u32 = 60_000;
        let all = std::sync::Barrier::new(8);
        let ids = |thread: u32| {
            all.wait();
            // (each thread from another one on)
            let mut ids: Vec<(u32, FnId)> = (0..NAMES)
                .map(|k| (k + thread * NAMES / 8) % NAMES)
                .map(|k| (k, intern(&name(k))))
                .inspect(|&(k, id)| assert_eq!(*name_of(id), name(k)))
                .collect();
            ids.sort_unstable();
            ids
        };
        let found: Vec<_> = slean_base::sync::scope(|s| {
            let threads: Vec<_> = (0..8).map(|t| s.spawn(move || ids(t))).collect();
            threads.into_iter().map(|t| t.join().unwrap()).collect()
        });
        assert!(found.iter().all(|ids| *ids == found[0]));
        let mut ids: Vec<FnId> = found[0].iter().map(|&(_, id)| id).collect();
        ids.sort_unstable();
        ids.dedup();
        assert_eq!(ids.len(), NAMES as usize);
    }

    /// spec 015 FR34: the interner is the one that `proofs/interner` proves right, for any number of threads. The proofs hold in
    /// stock Lean, on its three axioms; and their model does what this code does, call by call: it gives the same answers, and has
    /// the same in every slot of every table. The tables grow meanwhile, the first one is full at its end, so that names go on
    /// from its start, and some names have hashes with the same upper half.
    #[test]
    fn the_interner_is_the_proved_one() {
        use std::fmt::Write as _;
        let interner = Interner {
            names: FnSlots::new(),
            tables: [const { OnceLock::new() }; 23],
            table: AtomicUsize::new(0),
            len: Writers(Mutex::new(0)),
        };
        let bases: Vec<Name> = (0..1024)
            .map(|k| Name::from_dotted(&format!("Interner.Proved.f{k}")))
            .collect();
        let name = |k: u32| (&bases[k as usize % 1024], Owner::Module(k / 1024));
        let hash = |k: u32| hash_of(name(k).0.lean_hash(), Some(name(k).1));
        // names for the last eight slots of the first table, and pairs whose hashes have one upper half
        let at_the_end = (0..).filter(|&k| hash(k) >> 32 & 2047 >= 2040).take(40);
        let mut seen: FxMap<u64, u32> = FxMap::default();
        let of_one_half = |k: u32| Some([seen.insert(hash(k) >> 32, k)?, k]);
        let pairs: Vec<u32> = (0..400_000).filter_map(of_one_half).flatten().collect();
        assert!(pairs.len() >= 8, "{pairs:?}");
        let mut names: Vec<u32> = at_the_end
            .chain(pairs)
            .chain(1_000_000..1_009_000)
            .collect();
        let mut once = FxSet::default();
        names.retain(|&k| once.insert(k));
        let owned = |i: usize| name(names[i]).0.of(name(names[i]).1);
        let known = |n: &Name| interner.find(hash_of(n.lean_hash(), n.owner()), |m| m == n);
        let mut trace = String::from("hash");
        names
            .iter()
            .for_each(|&k| _ = write!(trace, " {}", hash(k)));
        for i in 0..names.len() {
            let _ = write!(trace, "\nintern {i} {}", interner.intern(&owned(i)));
            let _ = write!(
                trace,
                "\nintern {} {}",
                i / 3,
                interner.intern(&owned(i / 3))
            );
            for j in [(i + 1) % names.len(), i / 2] {
                let id = known(&owned(j)).map_or("none".to_string(), |id| id.to_string());
                let _ = write!(trace, "\ninterned {j} {id}");
            }
        }
        let len = *interner.len.0.lock().unwrap();
        trace += "\nnames";
        for id in 0..len {
            let of = |i: &usize| *interner.name(id) == owned(*i);
            let i = Some(id as usize)
                .filter(of)
                .or_else(|| (0..names.len()).find(of));
            let _ = write!(trace, " {}", i.unwrap());
        }
        for (k, table) in interner.tables.iter().filter_map(OnceLock::get).enumerate() {
            let _ = write!(trace, "\ntable {k}");
            table
                .iter()
                .for_each(|e| _ = write!(trace, " {}", e.load(Ordering::Relaxed)));
        }
        let _ = writeln!(
            trace,
            "\nat {} {len}",
            interner.table.load(Ordering::Relaxed)
        );

        let (theorems, said) = slean_test_env::tied("interner", &trace);
        assert_eq!(theorems.len(), 5, "{theorems:?}");
        println!("{said}");
        assert!(said.ends_with(" compared; 0 differ\n"), "{said}");
    }
}

pub use slean_base::slots::Slots as FnSlots;

/// The names that have ids. Nothing ever takes one away, so an id's name and a name's id are found without a lock (spec 015
/// FR34): with one, they took a tenth of the processor time of a Mathlib build on 160 processors.
struct Interner {
    names: FnSlots<OnceLock<Name>>,
    /// The ids by their names' hashes, in open addressing: 0 is a free slot, and an entry is the upper half of a hash, from
    /// which its place comes too, and an id plus one. Each table has twice the slots of the one before, and is never more than
    /// half full.
    tables: [OnceLock<Box<[AtomicU64]>>; 23],
    /// The table that has them all.
    table: AtomicUsize,
    /// How many names there are.
    len: Writers,
}

/// What a thread holds while it gives a name its id, apart from what every thread reads.
#[repr(align(128))]
struct Writers(Mutex<FnId>);

static INTERNER: Interner = Interner {
    names: FnSlots::new(),
    tables: [const { OnceLock::new() }; 23],
    table: AtomicUsize::new(0),
    len: Writers(Mutex::new(0)),
};

/// The hash of the function name that is `owner`'s and has the hash `name` ([`Name::lean_hash`]) as a name. (A name can be many
/// modules'.)
fn hash_of(name: u64, owner: Option<Owner>) -> u64 {
    FxBuildHasher.hash_one((name, owner))
}

/// The slots of `table` in which an entry with the upper half of `hash` can be: it's in front of the first free one.
fn slots_of(table: &[AtomicU64], hash: u64) -> impl Iterator<Item = &AtomicU64> {
    let (first, last) = ((hash >> 32) as usize, table.len() - 1);
    (first..=first + last).map(move |at| &table[at & last])
}

impl Interner {
    fn name(&self, id: FnId) -> &Name {
        let name = self.names.get(id).and_then(OnceLock::get);
        name.expect("a function id is a name's")
    }

    /// The id of the name that has the hash `hash` ([`hash_of`]) and that `is` says yes to, if it was interned.
    fn find(&self, hash: u64, is: impl Fn(&Name) -> bool) -> Option<FnId> {
        let table = self.tables[self.table.load(Ordering::Acquire)].get()?;
        slots_of(table, hash)
            .map(|slot| slot.load(Ordering::Acquire))
            .take_while(|&entry| entry != 0)
            .filter(|entry| entry >> 32 == hash >> 32)
            .map(|entry| entry as FnId - 1)
            .find(|&id| is(self.name(id)))
    }

    /// The table with twice the slots of the one before `at`, and with its entries.
    fn grown(&self, at: usize) -> Box<[AtomicU64]> {
        let free = std::iter::repeat_with(AtomicU64::default);
        let table: Box<[AtomicU64]> = free.take(2 << (at + 10)).collect();
        let before = at.checked_sub(1).and_then(|at| self.tables[at].get());
        let entries = before.into_iter().flatten();
        let entries = entries.map(|slot| slot.load(Ordering::Relaxed));
        entries.filter(|&e| e != 0).for_each(|e| put(&table, e));
        table
    }

    fn intern(&self, n: &Name) -> FnId {
        let hash = hash_of(n.lean_hash(), n.owner());
        let known = || self.find(hash, |m| m == n);
        if let Some(id) = known() {
            return id;
        }
        slean_base::mem::for_the_process(|| {
            // (before the lock: that's most of what a new name takes, and many threads read code at once)
            let own = n.for_the_process();
            let mut len = self.len.0.lock().unwrap();
            // (another thread may have come first)
            known().unwrap_or_else(|| self.add(own, hash, &mut len))
        })
    }

    /// [`Interner::intern`] of a name that isn't there yet.
    fn add(&self, n: Name, hash: u64, len: &mut FnId) -> FnId {
        let id = *len;
        self.names.slot(id).get_or_init(|| n);
        *len += 1;
        // Another thread finds the name once an entry says so. One that still looks into the table before a new one doesn't, and
        // comes here.
        let at = self.table.load(Ordering::Relaxed);
        let grows = *len as usize > 1 << (at + 10);
        let table = self.tables[at + usize::from(grows)].get_or_init(|| {
            if at == 0 && !grows {
                slean_base::mem::register_footprint(
                    "slean-ir's function names",
                    interner_footprint,
                );
            }
            self.grown(at + usize::from(grows))
        });
        put(table, hash >> 32 << 32 | u64::from(id + 1));
        if grows {
            self.table.store(at + 1, Ordering::Release);
        }
        id
    }
}

/// Puts `entry` into `table`.
fn put(table: &[AtomicU64], entry: u64) {
    let mut slots = slots_of(table, entry);
    let free = slots.find(|slot| slot.load(Ordering::Relaxed) == 0);
    free.expect("a table with room")
        .store(entry, Ordering::Release);
}

/// What the interner holds, in bytes: its tables, and its names' own allocations (shared with the
/// decoders that made them).
fn interner_footprint() -> usize {
    let len = *INTERNER.len.0.lock().unwrap_or_else(|p| p.into_inner());
    let chunks = INTERNER.names.chunks();
    let tables = INTERNER.tables.iter().filter_map(OnceLock::get);
    let names = (0..len).map(|id| INTERNER.name(id).heap_bytes());
    chunks.map(|slots| size_of_val(slots)).sum::<usize>()
        + tables.map(|table| size_of_val(&**table)).sum::<usize>()
        + names.sum::<usize>()
}

/// The id of a function's name: one for each one's whose function it can be ([`Name::of`]), and one for what an
/// environment gives by the name.
pub fn intern(n: &Name) -> FnId {
    INTERNER.intern(n)
}

/// The id of a function name interned before, without interning it.
pub fn interned(n: &Name) -> Option<FnId> {
    INTERNER.find(hash_of(n.lean_hash(), n.owner()), |m| m == n)
}

/// The id of nobody's function name that has the hash `hash` ([`Name::lean_hash`]) and that `is` says yes to, if one was
/// interned: for a name in another form, of which none is made for the question.
pub fn interned_as(hash: u64, is: impl Fn(&Name) -> bool) -> Option<FnId> {
    let is = |m: &Name| m.owner().is_none() && m.lean_hash() == hash && is(m);
    INTERNER.find(hash_of(hash, None), is)
}

/// The name of a function id.
pub fn name_of(id: FnId) -> &'static Name {
    INTERNER.name(id)
}

/// How a value is represented in a frame slot: the unboxed scalar kinds, or an object pointer
/// (`object`, `tobject`, `tagged`, `void` and erased values alike).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ty {
    Float,
    Float32,
    U8,
    U16,
    U32,
    U64,
    USize,
    Obj,
}

impl Ty {
    pub fn is_scalar(self) -> bool {
        self != Ty::Obj
    }
}

/// The slot type of IR type `t`.
pub fn ty(t: &IrType) -> Result<Ty, String> {
    Ok(match t {
        IrType::Float => Ty::Float,
        IrType::Float32 => Ty::Float32,
        IrType::UInt8 => Ty::U8,
        IrType::UInt16 => Ty::U16,
        IrType::UInt32 => Ty::U32,
        IrType::UInt64 => Ty::U64,
        IrType::USize => Ty::USize,
        IrType::Erased | IrType::Object | IrType::TObject | IrType::Tagged | IrType::Void => {
            Ty::Obj
        }
        IrType::Struct(..) | IrType::Union(..) => return Err(UNSUPPORTED_TYPE.to_string()),
    })
}

/// A frame slot, or an erased argument (passed as `box(0)`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum A {
    Slot(u32),
    Erased,
}

#[derive(Clone, Copy, Debug)]
pub struct ParamInfo {
    pub ty: Ty,
    pub borrow: bool,
    /// The IR type is `struct` or `union` ([`UNSUPPORTED_TYPE`] when native code is called).
    pub unsupported: bool,
    /// The IR type is `void`: compiled code hasn't this parameter.
    pub void: bool,
}

/// An expression whose value is stored into a slot.
#[derive(Debug)]
pub enum Ex {
    /// A constructor without fields: `box(tag)`.
    Tag(u32),
    Ctor {
        tag: u32,
        objs: u32,
        scalar_sz: u32,
        args: Box<[A]>,
    },
    Reset(u32, u32),
    Reuse {
        x: u32,
        ctor_tag: u32,
        ctor_is_ref: bool,
        objs: u32,
        scalar_sz: u32,
        update_header: bool,
        args: Box<[A]>,
    },
    Proj(u32, u32),
    /// The same of an object that may be [`Read::Opened`].
    ProjOpened(u32, u32),
    /// The same, of one that may be [`Read::Opened`] if it says so, where the value only moves, for these ([`Reads::moved`]); or it's a number that's only counted on from, of a generator of these kinds
    /// ([`crate::numbers::Counts::on`]).
    ProjMoved(u32, u32, bool, u64, Option<u8>),
    /// The same as [`Read::LetGo`].
    LetGo(u32, u32),
    UProj(u32, u32),
    /// Byte offset from the start of the object fields; and whether the object may be [`Read::Opened`].
    SProj(u32, u32, bool),
    /// A call, and whether Lean's interpreter makes it (spec 015 FR2): in a function of its own library, its C does.
    Fap(FnId, Box<[A]>, bool),
    /// A nullary function ("constant").
    Const(FnId),
    Pap(FnId, Box<[A]>),
    Ap(u32, Box<[A]>),
    Box(Ty, u32),
    Unbox(u32),
    /// A precomputed scalar (as slot bits) or persistent object.
    Lit(u64),
    /// An object of the IR (see [`LitObj`]), returned with a new reference.
    LitObj(u64),
    IsShared(u32),
}

#[derive(Debug)]
pub enum Op {
    Let(u32, Ty, Ex),
    /// The call that comes next gives a place in the file, which only goes on ([`crate::places`]): that function, and those that it goes to.
    PlaceMoves(Box<[FnId]>),
    /// The object that's made next is a place in a text ([`crate::places::makes_one`]).
    PlaceMade,
    /// A generator of names is made next with this prefix, anew ([`crate::numbers::made_anew`]).
    MadeAnew(A),
    /// Something is put next into a field of this object, which may be such a one ([`crate::numbers::set_anew`]).
    SetAnew(u32),
    /// An object that isn't made as one gets this next as its first field ([`crate::numbers::made_like_one`]).
    MadeLikeOne(A),
    Set(u32, u32, A),
    SetTag(u32, u32),
    USet(u32, u32, u32),
    /// Byte offset from the start of the object fields.
    SSet(u32, u32, u32, Ty),
    Inc(u32, u32),
    Dec(u32, u32),
    Del(u32),
}

#[derive(Debug)]
pub enum Term {
    Ret(A),
    Jmp(u32, Box<[A]>),
    /// Scrutinee slot, whether it holds an unboxed scalar, and the alternatives in order
    /// (`None` is `default`).
    Case(u32, bool, Box<[(Option<u32>, Block)]>),
    /// A self tail call: `let x := f ys; ret x` inside `f`.
    TailSelf(Box<[A]>),
    /// Raises the interpreter error (`unreachable`, and instructions `ir_interpreter.cpp` rejects
    /// when it runs them).
    Throw(Box<str>),
}

/// `ir_interpreter.cpp`'s message for an IR type it cannot represent (`struct`, `union`), thrown
/// where it reads the type.
pub const UNSUPPORTED_TYPE: &str = "unsupported IRType";
/// Its message for an instruction at a type it does not apply to.
pub const INVALID: &str = "invalid instruction";
/// Its message for `unreachable`.
pub const UNREACHABLE: &str = "unreachable code";
/// Its message for a `case` that doesn't name its value's constructor.
pub const INCOMPLETE_CASE: &str = "incomplete case";

/// Whether compiling an expression failed with an error `ir_interpreter.cpp` raises when the
/// instruction runs (so the compiled block raises it there).
fn raised_when_run(msg: &str) -> bool {
    msg == UNSUPPORTED_TYPE || msg == INVALID
}

#[derive(Debug)]
pub struct Block {
    pub ops: Box<[Op]>,
    pub term: Term,
}

#[derive(Debug)]
pub struct JoinPoint {
    pub params: Box<[u32]>,
    pub body: Block,
}

#[derive(Debug)]
pub struct Body {
    /// Number of slots (`DeclInfo.maxVar`).
    pub frame: u32,
    pub entry: Block,
    pub jps: Box<[JoinPoint]>,
    /// What [`crate::numbers::its_own`] says of it.
    pub(crate) its_own: Option<FxSet<VarId>>,
}

impl Body {
    /// Whether it calls no function and applies nothing, on no path, and `is` is so of each constant that it reads.
    pub(crate) fn reads_alone(&self, is: &dyn Fn(FnId) -> bool) -> bool {
        fn block(b: &Block, is: &dyn Fn(FnId) -> bool) -> bool {
            b.ops.iter().all(|op| match op {
                Op::Let(_, _, Ex::Fap(..) | Ex::Ap(..))
                | Op::PlaceMade
                | Op::MadeAnew(_)
                | Op::SetAnew(_) => false,
                Op::Let(_, _, Ex::Const(f)) => is(*f),
                _ => true,
            }) && match &b.term {
                Term::Case(_, _, alts) => alts.iter().all(|(_, b)| block(b, is)),
                Term::TailSelf(_) => false,
                Term::Ret(_) | Term::Jmp(..) | Term::Throw(_) => true,
            }
        }
        block(&self.entry, is) && self.jps.iter().all(|j| block(&j.body, is))
    }

    /// Each function and constant that it names, as often as it does, and whether running it runs that one, too: it may only close over it.
    pub fn names(&self) -> Vec<(FnId, bool)> {
        let mut found = Vec::new();
        self.for_each(&mut |e| match e {
            Ex::Fap(f, ..) | Ex::Const(f) => found.push((*f, true)),
            Ex::Pap(f, _) => found.push((*f, false)),
            _ => {}
        });
        found
    }

    /// Calls `f` with each expression that it binds.
    pub(crate) fn for_each(&self, f: &mut dyn FnMut(&Ex)) {
        self.for_each_op(&mut |op| {
            if let Op::Let(_, _, e) = op {
                f(e);
            }
        });
    }

    /// Calls `f` with each of its operations.
    pub(crate) fn for_each_op(&self, f: &mut dyn FnMut(&Op)) {
        let mut todo = vec![&self.entry];
        todo.extend(self.jps.iter().map(|j| &j.body));
        while let Some(b) = todo.pop() {
            b.ops.iter().for_each(&mut *f);
            if let Term::Case(_, _, alts) = &b.term {
                todo.extend(alts.iter().map(|(_, b)| b));
            }
        }
    }
}

/// A compiled declaration: its signature, and its body compiled on first use (most functions an
/// interpreter resolves run natively and never need theirs).
pub struct Code {
    pub name: Name,
    pub id: FnId,
    /// spec 015 FR75: a number no other code has or ever will: what is kept about a declaration past
    /// its code is known by it, never by its name, which another declaration has once this one is
    /// taken back (each `#eval`'s `_eval`), nor by the code's address, which another code gets once
    /// this one is dropped.
    pub number: u64,
    /// spec 015 FR73: the world of its module, [`HERE`] for the module being elaborated. (A loaded library's code has none
    /// and says [`HERE`] too: who asks whether it is the file's asks [`Code::is_the_files`].)
    pub world: World,
    /// The other world this code was last found to be from ([`Code::is`]), 0 for none: compiled code of a
    /// kept import asks at each call back.
    was_in: std::sync::atomic::AtomicU32,
    pub params: Box<[ParamInfo]>,
    pub ret: Ty,
    pub sorry_dep: Option<Name>,
    /// An `extern` declaration (no body).
    pub is_extern: bool,
    /// Lean's compiler makes a boxed version of it ([`crate::types::has_boxed_version`]).
    pub has_boxed: bool,
    /// The boxes that the interpreter makes to call its native code.
    pub boxes: crate::types::Boxes,
    /// An extern's C function as the interpreter calls it, if this is that function ([`crate::native::of`] says it).
    pub on_values: Option<OnValues>,
    /// The body is `⊥` (`mkDummyExternDecl`).
    pub body_is_unreachable: bool,
    /// The address of the Lean `Decl` object this code was compiled from (kept alive by the code),
    /// [`PACK_ORIGIN`] for an imported declaration's code decoded from its pack row (spec 015 FR64),
    /// or 0 for code from IR files.
    pub origin: usize,
    /// spec 015 FR74: whose functions the names in its body are, whatever the environment running it gives those names
    /// ([`Name::used_by`]): Lean's own library's, whose function this is too, or `None`, what the environment gives.
    pub names: Option<Owner>,
    /// spec 015 FR77: the loaded library it is code of ([`crate::library::Library::number`]), 0 for
    /// none: it runs in that library's environment, whoever calls it.
    pub library: u32,
    /// Its native code, once looked for ([`crate::native::of`]): the declaration's, not its name's (spec 015 FR73), as
    /// a package's function may have the name of one of a module it does not import.
    pub(crate) native: slean_base::sync::OnceLock<crate::native::Native>,
    /// Native code compiled for this declaration just in time (unless `SLEAN_JIT=0`), once it
    /// ran often enough in the interpreter (`calls`).
    pub jit: slean_base::sync::OnceLock<Option<JitCode>>,
    pub calls: std::sync::atomic::AtomicU32,
    /// The same code compiled again with the thorough register allocator once its quickly compiled
    /// version ran often (spec 015 FR12), which callers use from then on ([`Code::jit_code`]).
    pub tier2: slean_base::sync::OnceLock<JitCode>,
    /// spec 015 FR9: what [`crate::fixed`] worked out of it.
    pub(crate) noted: crate::fixed::Noted,
    /// spec 043 FR38: whether what it gives is for its caller to ask about, and of what it sees it tells.
    pub(crate) for_its_caller: slean_base::sync::OnceLock<bool>,
    pub(crate) tells_numbers: slean_base::sync::OnceLock<crate::numbers::How>,
    /// Its body, once somebody asked for it; or why that can't be read, which stays so.
    body: slean_base::sync::OnceLock<Result<Body, String>>,
    source: Option<BodySource>,
}

/// A number not given before ([`Code::number`]).
pub(crate) fn new_number() -> u64 {
    static GIVEN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    GIVEN.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1
}

impl Code {
    /// spec 015 FR75: whether this code, which an environment gives, is the declaration's whose code
    /// `other` is, from that environment or an earlier one: it is `other`, or one made again: an
    /// imported declaration's of the same name whose module is the same here and has all that it had
    /// there ([`has_all_of`]), from its `Decl` object or from its pack row; or, for the module being
    /// elaborated, whose codes are dropped when there are many, one from the `Decl` object this one
    /// keeps alive.
    pub fn is(&self, other: &Code) -> bool {
        if self.number == other.number {
            return true;
        }
        match (self.world, other.world) {
            (HERE, HERE) => self.origin > PACK_ORIGIN && self.origin == other.origin,
            _ => self.id == other.id && self.has_all_of(other.world),
        }
    }

    /// spec 015 FR74: whether it's a function of Lean's own library (or one in the environment of a precompiled library,
    /// where every name without an owner is the library's).
    pub fn is_leans(&self) -> bool {
        self.names == Some(Owner::Library)
    }

    /// Whether this code, an imported declaration's, is right for what was made where its module's world
    /// was `then` ([`has_all_of`]).
    fn has_all_of(&self, then: World) -> bool {
        use std::sync::atomic::Ordering::Relaxed;
        let here = self.world;
        if here <= HERE || then <= HERE {
            return false;
        }
        let known = here == then || self.was_in.load(Relaxed) == then;
        let all = known || has_all_of(here, then);
        if all && !known {
            self.was_in.store(then, Relaxed);
        }
        all
    }

    /// spec 044 FR33: whether this code, which an environment gives for a name, is the function's that a
    /// closure is over, made where the function's module had the world `then`: that module's, with all it
    /// had there. The name alone tells where nothing else does: the function was not an imported module's,
    /// or that module's version is not known.
    pub fn is_closures(&self, then: World) -> bool {
        then <= HERE || self.has_all_of(then) || met_worlds().key(then).is_empty()
    }

    /// spec 015 FR75: whether it's a function of the module being elaborated, whose names can mean something else in another
    /// environment of that module. (Said too of a function of Lean's own library that a loaded library's environment gives:
    /// it has no world and no library's number.)
    pub fn is_the_files(&self) -> bool {
        self.world == HERE && self.library == 0
    }

    /// Whether this code is an imported declaration's (read from its module's file), not one of the
    /// module being elaborated: compiled from a persistent `Decl` object, or decoded from its
    /// module's pack row ([`PACK_ORIGIN`]).
    pub fn is_imported(&self) -> bool {
        // SAFETY: any other `origin` but 0 is the `Decl` object the code keeps alive.
        self.origin == PACK_ORIGIN
            || self.origin != 0
                && unsafe { crate::abi::lean_is_persistent(self.origin as crate::abi::Obj) }
    }

    /// The code of the declaration of signature `sig`, which `decl` reads: when the body first runs, or now, where the
    /// functions it means are to be said now ([`Meaning::Each`]). `origin`: see [`Code::origin`]. `wrong`: what's said of what can't be read of it.
    pub fn read(
        sig: DeclSig,
        origin: usize,
        names: Meaning<'_>,
        decl: impl Fn() -> Result<Decl, String> + Send + Sync + 'static,
        wrong: impl Fn(String) -> String + Clone + Send + Sync + 'static,
    ) -> Result<Code, String> {
        let whose = wrong.clone();
        let code = match names {
            Meaning::Of(names) => {
                let leans = names == Some(Owner::Library);
                let body = move || compile_body(&crate::packobj::as_run(decl()?, leans), names);
                Code::lazy(sig, origin, names, Box::new(move || body().map_err(&whose)))
            }
            Meaning::Each(meant) => decl().and_then(|mut d| {
                d.map_callees(meant);
                let body = move || compile_body(&d, None);
                Code::lazy(sig, origin, None, Box::new(move || body().map_err(&whose)))
            }),
        };
        code.map_err(wrong)
    }

    /// The native code callers should use: the thoroughly compiled version once there is one, else
    /// the code compiled just in time, if any.
    pub fn jit_code(&self) -> Option<JitCode> {
        self.tier2
            .get()
            .copied()
            .or_else(|| self.jit.get().copied().flatten())
    }
}

/// Native code compiled for a declaration just in time: the function (its C signature) and its
/// boxed version (all arguments and the result boxed), which the interpreter calls, if it has one.
#[derive(Clone, Copy, Debug)]
pub struct JitCode {
    pub unboxed: usize,
    pub boxed: Option<usize>,
    /// spec 015 FR9: whether it tells evaluations apart ([`crate::fixed::tells`]). A closure over it holds the environment that it was made in,
    /// and this: where its entry is kept for whoever calls it ([`crate::jit::EntrySlot::key`]).
    pub tells: bool,
    pub slot: usize,
}

/// Compiles a body on demand.
pub type BodySource = Box<dyn Fn() -> Result<Body, String> + Send + Sync>;

/// Which functions the names in a declaration's body are, for whoever makes its code.
#[derive(Clone, Copy)]
pub enum Meaning<'a> {
    /// Those of one owner, or `None`, what the environment gives that runs it ([`Code::names`]).
    Of(Option<Owner>),
    /// spec 015 FR78: what this says of each, and whether it is closed over: asked once, as the code is made.
    Each(&'a dyn Fn(&Name, bool) -> Name),
}

/// spec 015 FR64: the [`Code::origin`] of an imported declaration's code decoded from its module's
/// pack row, which has no `Decl` object (odd: no object's address).
pub const PACK_ORIGIN: usize = 1;

impl std::fmt::Debug for Code {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Code")
            .field("name", &self.name)
            .field("params", &self.params)
            .field("ret", &self.ret)
            .field("is_extern", &self.is_extern)
            .finish()
    }
}

impl Code {
    /// The body, read and compiled on first use; `None` for `extern` declarations. One that can't be read is an error of the interpreter's for whoever runs it (spec 017
    /// FR74), and gives it back: raised here it would have to leave the lock behind.
    pub fn body(&self) -> crate::interp::IResult<Option<&Body>> {
        if let Some(Ok(body)) = self.body.get() {
            return Ok(Some(body));
        }
        if self.is_extern {
            return Ok(None);
        }
        let read = || {
            let read = self.source.as_ref().expect("a body or its source");
            match self.is_the_files() {
                true => read(),
                false => slean_base::mem::for_the_process(read),
            }
        };
        match self.body.get_or_init(read) {
            Ok(body) => Ok(Some(body)),
            // (what's wrong with a function of the file that's being elaborated is no file's: it was made here)
            Err(why) => Err(match self.origin == 0 || self.is_imported() {
                true => crate::interp::fail_to_read(why.clone()),
                false => crate::interp::fail(why.clone()),
            }),
        }
    }

    /// The body, if somebody has run it.
    pub(crate) fn body_made(&self) -> Option<&Body> {
        self.body.get()?.as_ref().ok()
    }

    /// A declaration whose body `source` compiles on first use. `params` and `ret` come from the
    /// declaration's signature; `origin` is the `Decl` object `source` keeps alive (see
    /// [`Code::origin`]).
    #[allow(clippy::too_many_arguments)]
    pub fn lazy(
        d: DeclSig,
        origin: usize,
        names: Option<Owner>,
        source: BodySource,
    ) -> Result<Code, String> {
        Ok(Code {
            id: intern(&d.name),
            name: d.name,
            params: param_infos(&d.params)?,
            ret: ty(&d.ty)?,
            sorry_dep: d.sorry_dep,
            is_extern: d.is_extern,
            has_boxed: d.has_boxed,
            boxes: crate::types::Boxes::of(&d.params, &d.ty),
            on_values: d.on_values,
            body_is_unreachable: d.body_is_unreachable,
            origin,
            number: new_number(),
            world: HERE,
            was_in: Default::default(),
            names,
            library: 0,
            native: Default::default(),
            jit: slean_base::sync::OnceLock::new(),
            tier2: slean_base::sync::OnceLock::new(),
            noted: Default::default(),
            for_its_caller: Default::default(),
            tells_numbers: Default::default(),
            calls: std::sync::atomic::AtomicU32::new(0),
            body: slean_base::sync::OnceLock::new(),
            source: Some(source),
        })
    }
}

fn param_infos(ps: &[Param]) -> Result<Box<[ParamInfo]>, String> {
    ps.iter()
        .map(|p| {
            // `ir_interpreter.cpp` reads parameter types only to call native code, where a
            // `struct` or `union` type is an error (`unsupported`); its slot holds an object.
            let (ty, unsupported) = match ty(&p.ty) {
                Ok(t) => (t, false),
                Err(_) => (Ty::Obj, true),
            };
            Ok(ParamInfo {
                ty,
                borrow: p.borrow,
                unsupported,
                void: matches!(p.ty, IrType::Void),
            })
        })
        .collect()
}

struct Compiler<'a> {
    self_id: FnId,
    /// Whose functions the body's names are ([`Code::names`]).
    names: Option<Owner>,
    frame: u32,
    jps: Vec<Option<JoinPoint>>,
    scope: FxMap<JoinPointId, u32>,
    decl: &'a Name,
    reads: Reads,
}

impl Compiler<'_> {
    fn slot(&self, x: VarId) -> Result<u32, String> {
        if x == 0 || x > self.frame {
            return Err(format!(
                "variable x_{x} outside the frame of {} ({} slots)",
                self.decl, self.frame
            ));
        }
        Ok(x - 1)
    }

    fn arg(&self, a: &Arg) -> Result<A, String> {
        Ok(match a {
            Arg::Var(x) => A::Slot(self.slot(*x)?),
            Arg::Erased => A::Erased,
        })
    }

    fn args(&self, ys: &[Arg]) -> Result<Box<[A]>, String> {
        ys.iter().map(|a| self.arg(a)).collect()
    }

    /// The id of the function that the body means by `n`.
    fn meant(&self, n: &Name) -> FnId {
        intern(&n.used_by(self.names))
    }

    fn lit(&self, v: &LitVal, t: Ty) -> Result<u64, String> {
        literal_bits(v, t)
    }
}

/// The slot value of literal `v` of type `t`: scalars as their bits, objects persistent. Needs the
/// runtime, which it binds to this process's when nothing has yet (spec 015 FR32: `leanc`'s shim
/// objects compile a program's modules without an interpreter having started). Lean's C++
/// interpreter uses the IR's own literal objects, so these allocations are not heartbeats.
pub fn literal_bits(v: &LitVal, t: Ty) -> Result<u64, String> {
    abi::load_process()?;
    abi::without_heartbeats(|| literal_bits_core(v, t))
}

fn literal_bits_core(v: &LitVal, t: Ty) -> Result<u64, String> {
    // SAFETY: the runtime is bound ([`literal_bits`]).
    unsafe {
        match v {
            LitVal::Str(s) => {
                let o = abi::mk_string(s);
                abi::lean_mark_persistent(o);
                Ok(o as u64)
            }
            LitVal::Num(n) => {
                let o = match n {
                    Nat::Small(v) => abi::lean_uint64_to_nat(*v),
                    Nat::Big(_) => {
                        let s = std::ffi::CString::new(n.to_decimal()).unwrap();
                        abi::lean_cstr_to_nat(s.as_ptr())
                    }
                };
                // (Lean's own conversions to a float take the number; the runtime's borrow it)
                if matches!(t, Ty::Float | Ty::Float32) {
                    abi::lean_inc(o);
                }
                let r = match t {
                    Ty::Float => abi::lean_float_of_nat(o).to_bits(),
                    Ty::Float32 => abi::lean_float32_of_nat(o).to_bits() as u64,
                    Ty::U8 | Ty::U16 | Ty::U32 | Ty::USize => abi::lean_usize_of_nat(o) as u64,
                    Ty::U64 => abi::lean_uint64_of_nat(o),
                    Ty::Obj => {
                        if !abi::lean_is_scalar(o) {
                            abi::lean_mark_persistent(o);
                        }
                        return Ok(o as u64);
                    }
                };
                abi::lean_dec(o);
                Ok(r)
            }
        }
    }
}

impl Compiler<'_> {
    fn expr(&self, e: &Expr, t: Ty) -> Result<Ex, String> {
        Ok(match e {
            Expr::Ctor(i, ys) => {
                if i.is_ref() {
                    Ex::Ctor {
                        tag: i.cidx,
                        objs: i.size,
                        scalar_sz: i.usize * 8 + i.ssize,
                        args: self.args(ys)?,
                    }
                } else {
                    Ex::Tag(i.cidx)
                }
            }
            Expr::Reset(n, x) => Ex::Reset(*n, self.slot(*x)?),
            Expr::Reuse(x, i, left, ys) => Ex::Reuse {
                x: self.slot(*x)?,
                ctor_tag: i.cidx,
                ctor_is_ref: i.is_ref(),
                objs: i.size,
                scalar_sz: i.usize * 8 + i.ssize,
                update_header: !left.tag,
                args: self.args(ys)?,
            },
            Expr::Proj(i, x) => Ex::Proj(*i, self.slot(*x)?),
            Expr::UProj(i, x) => Ex::UProj(*i, self.slot(*x)?),
            Expr::SProj(n, o, x) => {
                if !t.is_scalar() || t == Ty::USize {
                    return Err(INVALID.to_string());
                }
                Ex::SProj(n * 8 + o, self.slot(*x)?, false)
            }
            Expr::Fap(c, ys) => {
                if ys.is_empty() {
                    Ex::Const(self.meant(c))
                } else {
                    let by_lean = self.names != Some(Owner::Library) && !c.is_worked_out();
                    Ex::Fap(self.meant(c), self.args(ys)?, by_lean)
                }
            }
            Expr::Pap(c, ys) => Ex::Pap(self.meant(c), self.args(ys)?),
            Expr::Ap(x, ys) => Ex::Ap(self.slot(*x)?, self.args(ys)?),
            Expr::Box(bt, x) => Ex::Box(ty(bt)?, self.slot(*x)?),
            Expr::Unbox(x) => Ex::Unbox(self.slot(*x)?),
            Expr::Lit(_, obj) if obj.0 != 0 && t == Ty::Obj => Ex::LitObj(obj.0 as u64),
            Expr::Lit(v, _) => Ex::Lit(self.lit(v, t)?),
            Expr::IsShared(x) => Ex::IsShared(self.slot(*x)?),
        })
    }

    fn block(&mut self, b: &FnBody) -> Result<Block, String> {
        let mut ops = Vec::with_capacity(b.instrs.len());
        let mut saved = Vec::new();
        for (k, instr) in b.instrs.iter().enumerate() {
            let op = match instr {
                Instr::Vdecl(x, t, e) => {
                    // `ir_interpreter.cpp` reads the type before evaluating the expression.
                    let ir_ty = t;
                    let t = match ty(t) {
                        Ok(t) => t,
                        Err(msg) => return Ok(self.throwing(ops, saved, msg)),
                    };
                    // Self tail call: `let x := f ys; ret x` with nothing in between.
                    if let Expr::Fap(c, ys) = e
                        && k + 1 == b.instrs.len()
                        && matches!(b.term, Terminal::Ret(Arg::Var(r)) if r == *x)
                        && !ys.is_empty()
                        && self.meant(c) == self.self_id
                    {
                        let args = self.args(ys)?;
                        for (n, v) in saved.into_iter().rev() {
                            self.restore(n, v);
                        }
                        return Ok(Block {
                            ops: ops.into_boxed_slice(),
                            term: Term::TailSelf(args),
                        });
                    }
                    // A `Nat` literal of an erased or `void` type.
                    if matches!(e, Expr::Lit(LitVal::Num(_), _))
                        && matches!(ir_ty, IrType::Erased | IrType::Void)
                    {
                        return Ok(self.throwing(ops, saved, INVALID.to_string()));
                    }
                    let ex = match (e, self.reads.how(*x)) {
                        (Expr::Proj(i, y), how) => {
                            let y = self.slot(*y);
                            let on = self.reads.counts.on.get(x).copied();
                            y.map(|y| match (how, self.reads.moved(*x)) {
                                (Read::LetGo, _) => Ex::LetGo(*i, y),
                                (Read::Opened, 0) if on.is_none() => Ex::ProjOpened(*i, y),
                                (Read::Whole, 0) if on.is_none() => Ex::Proj(*i, y),
                                (how, moved) => {
                                    Ex::ProjMoved(*i, y, how == Read::Opened, moved, on)
                                }
                            })
                        }
                        _ => self.expr(e, t).map(|ex| match ex {
                            Ex::SProj(at, y, _) => Ex::SProj(at, y, self.reads.is_opened(*x)),
                            ex => ex,
                        }),
                    };
                    if let Expr::Ctor(i, _) | Expr::Reuse(_, i, ..) = e
                        && crate::places::makes_one(i)
                    {
                        ops.push(Op::PlaceMade);
                    }
                    if let Expr::Ctor(i, ys) | Expr::Reuse(_, i, _, ys) = e
                        && self.reads.counts.anew
                        && let Some(prefix) = crate::numbers::prefix_of_one(i, ys)
                    {
                        ops.push(Op::MadeAnew(self.arg(prefix)?));
                    }
                    if let Expr::Ctor(i, ys) | Expr::Reuse(_, i, _, ys) = e
                        && let Some(prefix) = crate::numbers::like_one(i, ys)
                    {
                        ops.push(Op::MadeLikeOne(self.arg(prefix)?));
                    }
                    if let Some(all) = self.reads.places.get(x) {
                        ops.push(Op::PlaceMoves(all.iter().map(|f| self.meant(f)).collect()));
                    }
                    match ex {
                        Ok(ex) => Op::Let(self.slot(*x)?, t, ex),
                        Err(msg) if raised_when_run(&msg) => {
                            return Ok(self.throwing(ops, saved, msg));
                        }
                        Err(msg) => return Err(msg),
                    }
                }
                Instr::Jdecl(j, xs, v) => {
                    let params = xs
                        .iter()
                        .map(|p| self.slot(p.x))
                        .collect::<Result<Box<[u32]>, String>>()?;
                    let idx = self.jps.len() as u32;
                    self.jps.push(None);
                    let body = self.block(v)?;
                    self.jps[idx as usize] = Some(JoinPoint { params, body });
                    saved.push((*j, self.scope.insert(*j, idx)));
                    continue;
                }
                Instr::Set(x, i, y) => {
                    if self.reads.counts.anew
                        && !y
                            .var()
                            .is_some_and(|y| self.reads.counts.on.contains_key(&y))
                    {
                        ops.push(Op::SetAnew(self.slot(*x)?));
                    }
                    if *i == 0 && y.var().is_some() {
                        ops.push(Op::MadeLikeOne(self.arg(y)?));
                    }
                    Op::Set(self.slot(*x)?, *i, self.arg(y)?)
                }
                Instr::SetTag(x, c) => Op::SetTag(self.slot(*x)?, *c),
                Instr::USet(x, i, y) => Op::USet(self.slot(*x)?, *i, self.slot(*y)?),
                Instr::SSet(x, i, o, y, t) => {
                    let t = match ty(t) {
                        Ok(t) => t,
                        Err(msg) => return Ok(self.throwing(ops, saved, msg)),
                    };
                    if !t.is_scalar() || t == Ty::USize {
                        return Ok(self.throwing(ops, saved, INVALID.to_string()));
                    }
                    Op::SSet(self.slot(*x)?, i * 8 + o, self.slot(*y)?, t)
                }
                Instr::Inc { x, n, .. } => Op::Inc(self.slot(*x)?, *n),
                Instr::Dec { x, n, .. } => Op::Dec(self.slot(*x)?, *n),
                Instr::Del(x) => Op::Del(self.slot(*x)?),
            };
            ops.push(op);
        }
        let term = match &b.term {
            Terminal::Ret(a) => Term::Ret(self.arg(a)?),
            Terminal::Jmp(j, ys) => {
                let idx = *self.scope.get(j).ok_or_else(|| {
                    format!("jump to unknown join point block_{j} in {}", self.decl)
                })?;
                Term::Jmp(idx, self.args(ys)?)
            }
            Terminal::Case { tid, x, x_ty, alts } => {
                let scalar = match ty(x_ty) {
                    Ok(t) => t.is_scalar(),
                    Err(msg) => return Ok(self.throwing(ops, saved, msg)),
                };
                let mut out = Vec::with_capacity(alts.len());
                for alt in alts {
                    match alt {
                        Alt::Ctor(i, b) => out.push((Some(i.cidx), self.block(b)?)),
                        Alt::Default(b) => out.push((None, self.block(b)?)),
                    }
                }
                if tid.last
                    && let Some((constructor, _)) = out.last_mut()
                {
                    *constructor = None;
                }
                Term::Case(self.slot(*x)?, scalar, out.into_boxed_slice())
            }
            Terminal::Unreachable => Term::Throw(UNREACHABLE.into()),
        };
        for (n, v) in saved.into_iter().rev() {
            self.restore(n, v);
        }
        Ok(Block {
            ops: ops.into_boxed_slice(),
            term,
        })
    }

    /// The block that runs `ops`, then raises `msg` where `ir_interpreter.cpp` throws it, when the
    /// instruction runs (the rest of the IR block is never reached).
    fn throwing(
        &mut self,
        ops: Vec<Op>,
        saved: Vec<(JoinPointId, Option<u32>)>,
        msg: String,
    ) -> Block {
        for (n, v) in saved.into_iter().rev() {
            self.restore(n, v);
        }
        Block {
            ops: ops.into_boxed_slice(),
            term: Term::Throw(msg.into()),
        }
    }

    fn restore(&mut self, j: JoinPointId, prev: Option<u32>) {
        match prev {
            Some(p) => self.scope.insert(j, p),
            None => self.scope.remove(&j),
        };
    }
}

/// Compiles a declaration. Needs the runtime (literals become Lean objects).
pub fn compile(d: &Decl) -> Result<Code, String> {
    compile_in(None, d)
}

/// [`compile`] of a declaration whose body's names are `names`' functions ([`Code::names`]).
pub fn compile_in(names: Option<Owner>, d: &Decl) -> Result<Code, String> {
    let name = d.name().clone();
    let id = intern(&name);
    let params = param_infos(d.params())?;
    let ret = ty(d.result_type())?;
    let has_boxed = crate::types::has_boxed_version(d.params(), d.result_type(), d.ext());
    let boxes = crate::types::Boxes::of(d.params(), d.result_type());
    match d {
        Decl::Extern {
            params: ps,
            ty,
            ext,
            ..
        } => Ok(Code {
            on_values: crate::on_values::of(ps, ty, ext),
            name,
            id,
            params,
            ret,
            sorry_dep: None,
            is_extern: true,
            has_boxed,
            boxes,
            body_is_unreachable: false,
            origin: 0,
            number: new_number(),
            world: HERE,
            was_in: Default::default(),
            names,
            library: 0,
            native: Default::default(),
            jit: slean_base::sync::OnceLock::new(),
            tier2: slean_base::sync::OnceLock::new(),
            noted: Default::default(),
            for_its_caller: Default::default(),
            tells_numbers: Default::default(),
            calls: std::sync::atomic::AtomicU32::new(0),
            body: slean_base::sync::OnceLock::new(),
            source: None,
        }),
        Decl::Fdecl { body, info, .. } => {
            let unreachable = body.instrs.is_empty() && matches!(body.term, Terminal::Unreachable);
            let compiled = compile_body(d, names)?;
            Ok(Code {
                name,
                id,
                params,
                ret,
                sorry_dep: info.sorry_dep.clone(),
                is_extern: false,
                has_boxed,
                boxes,
                on_values: None,
                body_is_unreachable: unreachable,
                origin: 0,
                number: new_number(),
                world: HERE,
                was_in: Default::default(),
                names,
                library: 0,
                native: Default::default(),
                jit: slean_base::sync::OnceLock::new(),
                tier2: slean_base::sync::OnceLock::new(),
                noted: Default::default(),
                for_its_caller: Default::default(),
                tells_numbers: Default::default(),
                calls: std::sync::atomic::AtomicU32::new(0),
                body: slean_base::sync::OnceLock::from(Ok(compiled)),
                source: None,
            })
        }
    }
}

/// Compiles the body of a function declaration, whose names are `names`' functions ([`Code::names`]).
pub fn compile_body(d: &Decl, names: Option<Owner>) -> Result<Body, String> {
    let Decl::Fdecl {
        name,
        params: ps,
        ty,
        body,
        info,
    } = d
    else {
        return Err(format!("{} is an extern declaration", d.name()));
    };
    let id = intern(&name.used_by(names));
    let frame = info.max_var.max(ps.iter().map(|p| p.x).max().unwrap_or(0));
    let mut c = Compiler {
        self_id: id,
        names,
        frame,
        jps: Vec::new(),
        scope: FxMap::default(),
        decl: name,
        reads: Reads::of(body),
    };
    for p in ps {
        c.slot(p.x)?;
    }
    let entry = c.block(body)?;
    let jps = c
        .jps
        .into_iter()
        .map(|j| j.expect("join point compiled"))
        .collect();
    let ps_ok = ps.iter().enumerate().all(|(i, p)| p.x as usize == i + 1);
    if !ps_ok {
        return Err(format!(
            "parameters of {name} are not x_1..x_n, which the calling convention needs"
        ));
    }
    let its_own = crate::numbers::its_own(name, ps, ty, body);
    Ok(Body {
        frame,
        entry,
        jps,
        its_own,
    })
}

#[cfg(test)]
mod intern_tests {
    use super::{intern, name_of};
    use crate::name::Name;

    /// spec 015 FR1: a function's id is the same however its name is passed (the interned
    /// allocation, a clone of it, an equal name built apart), and different names get different
    /// ids.
    #[test]
    fn names_intern_to_one_id_whatever_their_allocation() {
        let a = Name::from_dotted("Slean.Test.intern.a");
        let id = intern(&a);
        assert_eq!(intern(&a.clone()), id);
        let apart = Name::from_dotted("Slean.Test").str("intern").str("a");
        assert_eq!(intern(&apart), id);
        assert_eq!(*name_of(id), a);
        let b = Name::from_dotted("Slean.Test.intern.b");
        assert_ne!(intern(&b), id);
        assert_eq!(intern(&apart), id);
    }

    /// spec 015 FR74: a name has an id for each one's whose function it can be, and one of its own for what an
    /// environment gives; a name made beside one is the same one's, and one used in code of the library is the
    /// library's.
    #[test]
    fn a_name_has_an_id_for_each_owner() {
        use crate::name::Owner;
        let n = Name::from_dotted("Slean.Test.owner.f");
        let own = intern(&n);
        let module = |m: &str| Owner::Module(intern(&Name::from_dotted(m)));
        let owners = [
            Owner::Library,
            module("Slean.Test.A"),
            module("Slean.Test.B"),
        ];
        let used = owners.map(|o| intern(&n.of(o)));
        let mut ids: Vec<_> = used.into_iter().chain([own]).collect();
        ids.sort_unstable();
        ids.dedup();
        assert_eq!(ids.len(), 4, "one id for each");
        assert_eq!((intern(&n), name_of(own).owner()), (own, None));
        // (another allocation of the same name)
        let again = Name::from_dotted("Slean.Test.owner.f");
        for (o, f) in owners.into_iter().zip(used) {
            assert_eq!(intern(&again.of(o)), f);
            assert_eq!((name_of(f), name_of(f).plain()), (&n.of(o), n.clone()));
            assert_eq!(name_of(f).str("_boxed"), n.str("_boxed").of(o));
            assert_eq!(
                (n.used_by(Some(o)), n.of(o).used_by(None)),
                (n.of(o), n.of(o))
            );
        }
    }
}

#[cfg(test)]
mod by_addr_tests {
    use super::ByAddr;
    use slean_base::regions::count_freed;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static DROPS: AtomicUsize = AtomicUsize::new(0);

    /// A value counting its drops.
    struct Counted;

    impl Drop for Counted {
        fn drop(&mut self) {
            DROPS.fetch_add(1, Ordering::SeqCst);
        }
    }

    fn drops() -> usize {
        DROPS.load(Ordering::SeqCst)
    }

    /// spec 003 FR17: a map by the addresses of persistent objects answers nothing for an address
    /// recorded before regions were released (a region mapped there since holds other objects:
    /// `name_id`'s function ids, the decoders' names, the compiled and decoded declarations), and
    /// is emptied before it takes another entry: a plain map drops what it held, a forgetting one
    /// (whose values hold Lean objects of the released regions) never releases it, when emptied
    /// or dropped.
    #[test]
    fn maps_by_address_answer_nothing_once_regions_are_released() {
        let _regions = super::regions_test_lock();
        let (mut plain, mut forgetting) = (ByAddr::new(), ByAddr::forgetting());
        plain.insert(16, Counted);
        forgetting.insert(16, Counted);
        assert!(plain.get(16).is_some() && forgetting.get(16).is_some());

        count_freed();
        assert!(
            plain.get(16).is_none(),
            "a released region's address names nothing"
        );
        assert!(forgetting.get(16).is_none());

        let before = drops();
        plain.insert(32, Counted);
        assert_eq!(drops(), before + 1, "the stale plain value is dropped");
        forgetting.insert(32, Counted);
        assert_eq!(
            drops(),
            before + 1,
            "the stale value holding objects is forgotten"
        );
        assert!(plain.get(32).is_some() && forgetting.get(32).is_some());
        assert_eq!((plain.current().len(), forgetting.current().len()), (1, 1));

        // Dropped while current: released as usual. Dropped stale: a forgetting map's values stay.
        drop(plain);
        assert_eq!(drops(), before + 2);
        count_freed();
        drop(forgetting);
        assert_eq!(
            drops(),
            before + 2,
            "a stale forgetting map releases nothing when dropped"
        );
    }
}

#[cfg(test)]
mod unread_tests {
    use super::*;

    /// spec 017 FR74: code that can't be read is an error for each one who runs it, as often as it's run, and names the file; it's read once.
    #[test]
    fn a_body_that_can_t_be_read_is_an_error_each_time() {
        let read = std::sync::Arc::new(AtomicUsize::new(0));
        let sig = || DeclSig {
            name: Name::from_dotted("Slean.Test.unread"),
            params: Vec::new(),
            ty: IrType::Object,
            is_extern: false,
            has_boxed: false,
            body_is_unreachable: false,
            sorry_dep: None,
            on_values: None,
        };
        let decl = |read: std::sync::Arc<AtomicUsize>| {
            move || {
                read.fetch_add(1, Ordering::Relaxed);
                Err("its rows are damaged".to_string())
            }
        };
        let wrong = |e: String| format!("failed to read 'A.slean': {e}");
        let code = Code::read(
            sig(),
            PACK_ORIGIN,
            Meaning::Of(None),
            decl(read.clone()),
            wrong,
        )
        .unwrap();
        for _ in 0..3 {
            let e = code.body().expect_err("it can't be read");
            assert_eq!(e.0, "failed to read 'A.slean': its rows are damaged");
            assert_eq!(e.1, crate::interp::ErrorKind::Unreadable);
        }
        assert_eq!(read.load(Ordering::Relaxed), 1);
        assert!(code.body_made().is_none());
        // (with the functions that it names it's read at once)
        let each = |n: &Name, _: bool| n.clone();
        let e = Code::read(sig(), PACK_ORIGIN, Meaning::Each(&each), decl(read), wrong)
            .expect_err("it can't be read");
        assert_eq!(e, "failed to read 'A.slean': its rows are damaged");
    }
}

#[cfg(test)]
mod runtime_binding_tests {
    /// spec 015 FR32: a literal's bits are computed by the runtime, which `literal_bits` binds to
    /// this process's first: `leanc`'s shim objects compile a program's modules (Std.Async.Timer's
    /// big literals) without an interpreter having bound it (elaborator core's zero-`.a` run, Dec
    /// 16: "the Lean runtime is not loaded"). Checked in the source, as the stub entry's binding
    /// is (test binaries do not link the runtime).
    #[test]
    fn literal_bits_binds_the_runtime_first() {
        let src = include_str!("code.rs");
        let body = &src[src.find("pub fn literal_bits(").expect("literal_bits")..];
        let bind = body.find("abi::load_process()?").expect("the binding");
        assert!(
            bind < body
                .find("literal_bits_core(v, t)")
                .expect("the computation")
        );
    }
}

#[cfg(test)]
mod fn_slots_tests {
    use super::FnSlots;
    use std::sync::atomic::{AtomicU64, Ordering};

    /// spec 015 FR34: what threads store in a function's slot, any thread reads, without a lock;
    /// slots of chunks never asked for are not made, and an id past the table has none.
    #[test]
    fn fn_slots_hold_what_any_thread_stores() {
        let slots = std::sync::Arc::new(FnSlots::<AtomicU64>::default());
        assert!(slots.get(5).is_none(), "no chunk made yet");
        let threads: Vec<_> = (0..8u32)
            .map(|t| {
                let slots = slots.clone();
                slean_base::thread::spawn(move || {
                    for f in (t..100_000).step_by(8) {
                        slots.slot(f).store(u64::from(f) + 1, Ordering::Release);
                    }
                })
            })
            .collect();
        for t in threads {
            t.join().unwrap();
        }
        for f in 0..100_000u32 {
            assert_eq!(
                slots.get(f).unwrap().load(Ordering::Acquire),
                u64::from(f) + 1
            );
        }
        assert!(slots.get(1 << 20).is_none(), "a chunk never asked for");
    }
}
