//! `SLEAN_EXACT_INDEX`: library search's import tree (`findImportMatches`'s `LazyDiscrTree`,
//! behind `exact?` and `apply?`), saved after it is first built for an import and mapped, instead
//! of built, by every later process that imports the same modules the same way (Mathlib: 27-38 s
//! and 4 GB for the first `exact?` of a process; spec 027 FR6).
//!
//! `SLEAN_EXACT_INDEX=1` keeps the indexes in the cache directory (`$XDG_CACHE_HOME/slean/
//! exact-index`, else `~/.cache/slean/exact-index`), `SLEAN_EXACT_INDEX=<dir>` in `<dir>`; unset,
//! empty or `0`, no index is read or written. The directory is kept under
//! `SLEAN_EXACT_INDEX_MAX_BYTES` (default 20 GiB) by evicting the least recently used indexes,
//! and saving an index removes the other indexes of its import set (the same modules, search and
//! options, built from other files or by another binary: they can never be read again).
//!
//! Only a search whose caller names it (`with_role`, library search's `libSearchFindDecls`) is
//! indexed. Its tree is what `createImportedDiscrTree` computes from the imported modules, the
//! entry function, the dropped keys, the task size and the context it runs in, so the index is
//! keyed by all of them: the modules' names and imports (with their module-system flags, which
//! decide the private names the search may see), the identity of every region file of the import,
//! the search's role (and the entry function's digest, when it has one), the dropped keys, the
//! task size, the options and recursion limit, whether the dropped entries are kept, and the
//! slean binary. Within an import, the entries also depend on reducibility, which nothing after a
//! declaration's own module changes except entries its importers carry (ReducibilityAttrs.lean
//! refuses the rest) or local and scoped attributes of the current file: an environment with any
//! of those uses no index.
//!
//! The tree is built with a name generator of its own (`_slean_exact_index`), so the free
//! variables of its saved entries never collide with those of the processes that map it, and the
//! failures its construction logged are saved with it and logged again when it is mapped. The
//! process that builds a tree searches it at once and saves it on a dedicated task, which the
//! process waits for before it exits (`IO.Process.exit` runs [`wait_for_saves`]). One process at a
//! time saves an index (a lock file), and a tree that cannot be saved (it holds closures) is simply
//! not saved.
//! `SLEAN_EXACT_INDEX_LOG=<file>` appends one line per lookup and save.

use lean_obj::closure::Closure;
use lean_obj::graph::Walk;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::lean::compacted_region::{CompactedRegion, CompactedRegionApi};
use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironment};
use lean_types::{OptionApi, Prod, ProdApi};
use std::hash::{Hash, Hasher};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, SystemTime};

lean_obj::import! {
    /// `CompactedRegion.save fname key data depRegions prev allowClosures`.
    fn region_save(fname: &FilePath, key: &Name, data: &Obj, dep_regions: &LArray<CompactedRegion>, prev: lean_types::Option<Obj>, allow_closures: u8) -> core::result::Result<Obj, lean_types::init::system::io_error::Error> = "lean_compacted_region_save";
    /// `CompactedRegion.read fname depRegions`.
    fn region_read(fname: &FilePath, dep_regions: &LArray<CompactedRegion>) -> core::result::Result<Prod<Obj, CompactedRegion>, lean_types::init::system::io_error::Error> = "lean_compacted_region_read";
    /// `CompactedRegion.free region`.
    fn region_free(region: CompactedRegion) -> core::result::Result<Obj, lean_types::init::system::io_error::Error> = "lean_compacted_region_free";
}

/// The index directory, read once (see the module documentation).
fn dir() -> Option<&'static Path> {
    static D: OnceLock<Option<PathBuf>> = OnceLock::new();
    D.get_or_init(|| {
        let v = std::env::var_os("SLEAN_EXACT_INDEX").filter(|v| !v.is_empty() && v != "0")?;
        if v == "1" {
            cache_dir()
        } else {
            Some(PathBuf::from(v))
        }
    })
    .as_deref()
}

/// `$XDG_CACHE_HOME/slean/exact-index`, else `~/.cache/slean/exact-index`.
fn cache_dir() -> Option<PathBuf> {
    if let Some(d) = std::env::var_os("XDG_CACHE_HOME").filter(|d| !d.is_empty()) {
        return Some(PathBuf::from(d).join("slean").join("exact-index"));
    }
    let home = std::env::var_os("HOME").filter(|d| !d.is_empty())?;
    Some(
        PathBuf::from(home)
            .join(".cache")
            .join("slean")
            .join("exact-index"),
    )
}

/// The directory's budget: `SLEAN_EXACT_INDEX_MAX_BYTES`, else 20 GiB.
fn max_bytes() -> u64 {
    std::env::var("SLEAN_EXACT_INDEX_MAX_BYTES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(20 << 30)
}

thread_local! {
    /// The role of the import tree being looked up (see [`with_role`]).
    static ROLE: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}

/// Runs `f` with the import tree of its `findMatches` indexed under `role`: the name of the
/// search (its entry function, dropped keys and task size), which its caller gives because the
/// entry function it passes may be a Rust closure, which has no digest. Searches run outside it
/// use no index.
pub fn with_role<T>(role: &'static str, f: impl FnOnce() -> T) -> T {
    let prev = ROLE.with(|r| r.replace(Some(role)));
    let out = f();
    ROLE.with(|r| r.set(prev));
    out
}

fn role() -> Option<&'static str> {
    ROLE.with(|r| r.get())
}

/// `SLEAN_EXACT_INDEX_LOG=<file>`: one line per lookup (`hit`, `miss`, `refused (<why>)`) and save
/// (`saved`, `save-failed`, `save-skipped`, `removed`), with the index file, to check that runs
/// used an index without touching their output.
fn log(what: &str, path: &Path) {
    use std::io::Write;
    if let Some(f) = std::env::var_os("SLEAN_EXACT_INDEX_LOG")
        && let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(f)
    {
        let _ = writeln!(f, "{what} {}", path.display());
    }
}

/// The saved index of one import.
pub struct Index {
    dir: PathBuf,
    /// `<set>-`, the start of the file name of every index of this import set: the same modules,
    /// imports, search and options, whatever the identities of the files and the binary.
    set: String,
    path: PathBuf,
    key: Name,
}

/// What an index holds: the tree after its dropped keys were dropped (or their entries
/// extracted), the extracted entries, and the failures its construction logged.
pub struct Saved {
    pub tree: Obj,
    pub extracted: LArray<Obj>,
    pub failures: LArray<Obj>,
    /// The heartbeats the construction took on the searching thread (the tasks' are their own).
    pub heartbeats: u64,
}

fn hash_file(h: &mut impl Hasher, path: &str) -> bool {
    match std::fs::metadata(path) {
        Ok(m) => {
            (m.dev(), m.ino(), m.size(), m.mtime(), m.mtime_nsec()).hash(h);
            (m.ctime(), m.ctime_nsec()).hash(h);
            true
        }
        Err(_) => false,
    }
}

fn hash_obj(h: &mut impl Hasher, o: &Obj) -> bool {
    match Walk::new(1 << 22).closures().fingerprint(o) {
        Some(fp) => {
            fp.hash(h);
            true
        }
        None => false,
    }
}

/// The index for the current import tree, or `None` when indexes are off or this environment
/// cannot use one (local reducibility changes, or a part of the key that cannot be computed).
#[allow(clippy::too_many_arguments)]
pub fn for_import(
    env: &LeanEnvironment,
    options: &Obj,
    max_rec_depth: &Nat,
    add_entry: &Obj,
    dropped_keys: &Obj,
    constants_per_task: &Nat,
    keeps_dropped: bool,
) -> Option<Index> {
    let dir = dir()?;
    if !slean_env::reducibility_attrs::statuses_from_imports_only(env) {
        return None;
    }
    // (computed without allocating a Lean object: the key costs no heartbeats)
    let header = lean_calls::lean::environment::header(env);
    let mut h = std::collections::hash_map::DefaultHasher::new();
    "slean exact index 2".hash(&mut h);
    header.is_module().hash(&mut h);
    if !hash_obj(&mut h, header.module_names().as_obj()) {
        return None;
    }
    if !hash_obj(&mut h, header.modules().as_obj()) {
        return None;
    }
    // The entry function: the role its caller names it by (a Rust closure has no digest), and
    // its digest when it has one.
    role()?.hash(&mut h);
    if let Some(fp) = Walk::new(1 << 22).closures().fingerprint(add_entry) {
        fp.hash(&mut h);
    }
    for o in [dropped_keys, options] {
        if !hash_obj(&mut h, o) {
            return None;
        }
    }
    (
        constants_per_task.to_u64(),
        max_rec_depth.to_u64(),
        keeps_dropped,
    )
        .hash(&mut h);
    let set = format!("{:016x}", h.finish());
    // The files: the binary and every region of the import.
    if !hash_file(&mut h, "/proc/self/exe") {
        return None;
    }
    for r in header.regions().iter() {
        if !hash_file(&mut h, r.file_path().to_string().as_str()) {
            return None;
        }
    }
    let key = format!("{:016x}", h.finish());
    Some(Index {
        dir: dir.to_path_buf(),
        path: dir.join(format!("{set}-{key}.exact")),
        set: format!("{set}-"),
        key: Name::str(
            Name::str(Name::anonymous(), LString::new("_slean_exact_index")),
            LString::new(&key),
        ),
    })
}

/// The name generator the tree of a saved index is built with (`_slean_exact_index.<n>`).
pub fn name_generator() -> NameGenerator {
    NameGenerator::mk(
        Name::str(Name::anonymous(), LString::new("_slean_exact_index")),
        Nat::small(1),
    )
}

impl Index {
    /// The saved tree, mapped (its region stays mapped for the process), or `None` when there is
    /// none or it does not read.
    pub fn load(&self, env: &LeanEnvironment) -> Option<Saved> {
        if !self.path.is_file() {
            log("miss", &self.path);
            return None;
        }
        let header = lean_calls::lean::environment::header(env);
        let fname = FilePath::mk(LString::new(self.path.to_str()?));
        let pair = match region_read(&fname, header.regions()) {
            Ok(p) => p,
            Err(e) => {
                let why = lean_calls::init::system::io_error::to_string(e);
                log(&format!("refused ({})", why.as_str()), &self.path);
                return None;
            }
        };
        log("hit", &self.path);
        // Recently used: the last to be evicted.
        let _ = std::fs::File::options()
            .write(true)
            .open(&self.path)
            .and_then(|f| f.set_modified(SystemTime::now()));
        let root = Prod::<Obj, Prod<Obj, Prod<Obj, Obj>>>::cast_ref(pair.fst());
        let saved = Saved {
            tree: root.fst().clone(),
            extracted: LArray::<Obj>::cast_ref(root.snd().fst()).clone(),
            failures: LArray::<Obj>::cast_ref(root.snd().snd().fst()).clone(),
            heartbeats: Nat::cast_ref(root.snd().snd().snd()).to_u64()?,
        };
        // The objects live in the region: it is never freed.
        std::mem::forget(pair.snd().clone());
        std::mem::forget(pair);
        Some(saved)
    }

    /// Saves the tree for later processes on a dedicated task, which the process waits for when
    /// it exits (the search goes on with the tree it built). The task reads only what it is
    /// given, shared (marked multi-threaded when the task is spawned): the searching thread
    /// copies any node of the tree before changing it.
    pub fn save_in_background(
        &self,
        env: &LeanEnvironment,
        tree: &Obj,
        extracted: &LArray<Obj>,
        failures: &LArray<Obj>,
        heartbeats: u64,
    ) {
        let (Some(path), Some(dir)) = (self.path.to_str(), self.dir.to_str()) else {
            return;
        };
        let header = lean_calls::lean::environment::header(env);
        let data = Prod::<Obj, Prod<Obj, Prod<Obj, Obj>>>::new(
            tree.clone(),
            Prod::new(
                extracted.clone().into_obj(),
                Prod::new(
                    failures.clone().into_obj(),
                    Nat::from_u64(heartbeats).into_obj(),
                ),
            ),
        );
        let body = Closure::from_fn_with(
            vec![
                data.into_obj(),
                header.regions().clone().into_obj(),
                self.key.clone().into_obj(),
                LString::new(path).into_obj(),
                LString::new(dir).into_obj(),
                LString::new(&self.set).into_obj(),
            ],
            1,
            |caps, _world| {
                let path = Path::new(LString::cast_ref(&caps[3]).as_str());
                // A save that panics must not take the process down: the index is just not saved.
                let saved = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    save_now(
                        &caps[0],
                        LArray::<CompactedRegion>::cast_ref(&caps[1]),
                        Name::cast_ref(&caps[2]),
                        path,
                        Path::new(LString::cast_ref(&caps[4]).as_str()),
                        LString::cast_ref(&caps[5]).as_str(),
                    )
                }));
                if saved.is_err() {
                    log("save-failed (panic)", path);
                }
                // A `BaseIO` action returns its value itself (no `EST.Out`).
                Obj::boxed(0)
            },
        );
        // `Task.Priority.dedicated`: a thread of its own (the frontend waits for it before exiting:
        // [`wait_for_saves`]).
        let task: lean_types::Task<Obj> =
            lean_calls::init::system::io::base_io_as_task(body.into_obj(), Nat::small(9));
        static HOOKED: std::sync::Once = std::sync::Once::new();
        HOOKED.call_once(|| slean_rt::io::at_exit(wait_for_saves));
        pending()
            .lock()
            .unwrap()
            .push(lean_obj::Shared::new(task.into_obj()));
    }
}

/// The saves this process started, which [`wait_for_saves`] waits for.
fn pending() -> &'static std::sync::Mutex<Vec<lean_obj::Shared<Obj>>> {
    static P: OnceLock<std::sync::Mutex<Vec<lean_obj::Shared<Obj>>>> = OnceLock::new();
    P.get_or_init(Default::default)
}

/// Waits for the indexes this process is saving in the background (the frontend calls it before
/// the process exits, which would end the saves' tasks).
pub fn wait_for_saves() {
    let tasks = std::mem::take(&mut *pending().lock().unwrap());
    for t in tasks {
        let t = lean_obj::LTask::<Obj>::from_obj(t.into_inner());
        let _ = t.get();
    }
}

/// The keys [`save_now`] tries.
const SAVE_ATTEMPTS: u64 = 8;

/// A lock or temporary file this old was left by a process that died while saving.
const STALE: Duration = Duration::from_secs(30 * 60);

/// Saves `data` as the index at `path` (under `<path>.lock`, which another process saving the
/// same index holds: then this one saves nothing), then removes the other indexes of its import
/// set (`set`) and evicts the least recently used indexes of `dir` past its budget.
///
/// A region's base address comes from its key's hash, and a region whose address range overlaps
/// one of its dependencies' cannot be read where it is not mapped at its base (its pointers would
/// be ambiguous: the reader refuses it). An import's module regions are spread over the address
/// space, so a large tree's range may overlap one: each candidate is read back here, where the
/// module regions are mapped at their base addresses, and another key (`key.<n>`) is tried until
/// one reads.
fn save_now(
    data: &Obj,
    deps: &LArray<CompactedRegion>,
    key: &Name,
    path: &Path,
    dir: &Path,
    set: &str,
) {
    let _ = std::fs::create_dir_all(dir);
    let lock = path.with_extension("lock");
    let locked = || {
        use std::io::Write;
        std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&lock)
            .and_then(|mut f| write!(f, "{}", std::process::id()))
            .is_ok()
    };
    if !locked() {
        // A lock whose process is gone (or too old to be a save's) is a dead save's.
        let holder = std::fs::read_to_string(&lock).ok();
        let dead = holder
            .as_deref()
            .and_then(|p| p.trim().parse::<u32>().ok())
            .is_some_and(|pid| !Path::new(&format!("/proc/{pid}")).exists());
        if !(dead || older_than(&lock, STALE)) || std::fs::remove_file(&lock).is_err() || !locked()
        {
            log("save-skipped", path);
            return;
        }
    }
    let tmp = path.with_extension(format!("tmp{}", std::process::id()));
    let mut kept = false;
    if let Some(tmp_s) = tmp.to_str() {
        let fname = FilePath::mk(LString::new(tmp_s));
        for attempt in 0..SAVE_ATTEMPTS {
            let key = if attempt == 0 {
                key.clone()
            } else {
                Name::num(key.clone(), Nat::from_u64(attempt))
            };
            if region_save(&fname, &key, data, deps, lean_types::Option::none(), 0).is_err() {
                break;
            }
            if let Ok(pair) = region_read(&fname, deps) {
                let region = pair.snd().clone();
                // The root lives in the region about to be released (it has no reference count).
                std::mem::forget(pair);
                let _ = region_free(region);
                kept = std::fs::rename(&tmp, path).is_ok();
                if kept {
                    if attempt == 0 {
                        log("saved", path);
                    } else {
                        log(&format!("saved (key {attempt})"), path);
                    }
                }
                break;
            }
        }
    }
    if !kept {
        log("save-failed", path);
        let _ = std::fs::remove_file(&tmp);
    } else {
        remove_set(dir, set, path);
        evict(dir, max_bytes(), path);
    }
    let _ = std::fs::remove_file(&lock);
}

fn older_than(p: &Path, age: Duration) -> bool {
    std::fs::metadata(p)
        .and_then(|m| m.modified())
        .ok()
        .and_then(|t| SystemTime::now().duration_since(t).ok())
        .is_some_and(|d| d > age)
}

/// Removes the indexes of the import set `set` but `keep` (they were saved for other files or
/// another binary, and their keys can no longer be computed).
fn remove_set(dir: &Path, set: &str, keep: &Path) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        let name = e.file_name();
        let name = name.to_string_lossy();
        if p != keep && name.starts_with(set) && name.ends_with(".exact") {
            let _ = std::fs::remove_file(&p);
            log("removed", &p);
        }
    }
}

/// Keeps `dir`'s indexes under `max_bytes` by removing the least recently used ones (never
/// `keep`), and removes the temporary and lock files of saves that died.
pub fn evict(dir: &Path, max_bytes: u64, keep: &Path) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut indexes: Vec<(SystemTime, u64, PathBuf)> = vec![];
    for e in entries.flatten() {
        let p = e.path();
        let Ok(m) = e.metadata() else { continue };
        let Ok(t) = m.modified() else { continue };
        match p.extension().and_then(|x| x.to_str()) {
            Some("exact") => indexes.push((t, m.len(), p)),
            Some(x) if (x == "lock" || x.starts_with("tmp")) && older_than(&p, STALE) => {
                let _ = std::fs::remove_file(&p);
            }
            _ => {}
        }
    }
    indexes.sort();
    let mut total: u64 = indexes.iter().map(|i| i.1).sum();
    for (_, len, p) in indexes {
        if total <= max_bytes {
            break;
        }
        if p != keep && std::fs::remove_file(&p).is_ok() {
            total -= len;
            log("removed", &p);
        }
    }
}

/// This thread's heartbeat count (`IO.getNumHeartbeats`).
pub fn heartbeats() -> u64 {
    slean_core::rt::imports::get_num_heartbeats()
        .to_u64()
        .unwrap_or(u64::MAX)
}

/// Sets this thread's heartbeat count (an index charges what its construction took, and costs
/// nothing of its own).
pub fn set_heartbeats(count: u64) {
    slean_core::rt::imports::set_num_heartbeats(Nat::from_u64(count));
}

#[cfg(test)]
mod tests {
    use super::*;

    fn file(dir: &Path, name: &str, len: usize, age_secs: u64) -> PathBuf {
        let p = dir.join(name);
        std::fs::write(&p, vec![0u8; len]).unwrap();
        let t = SystemTime::now() - Duration::from_secs(age_secs);
        std::fs::File::options()
            .write(true)
            .open(&p)
            .unwrap()
            .set_modified(t)
            .unwrap();
        p
    }

    fn scratch(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-exact-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// spec 027 FR7: the least recently used indexes go first, never the one just saved, until
    /// the directory is under its budget; leftovers of saves that died go too.
    #[test]
    fn index_directories_keep_under_their_budget() {
        let d = scratch("evict");
        let a = file(&d, "s-a.exact", 100, 300);
        let b = file(&d, "s-b.exact", 50, 200);
        let c = file(&d, "t-c.exact", 10, 400);
        let old_lock = file(&d, "s-x.lock", 0, 3 * 3600);
        let new_tmp = file(&d, "s-y.tmp42", 5, 10);
        evict(&d, 70, &c);
        assert!(!a.exists() && b.exists() && c.exists());
        assert!(!old_lock.exists() && new_tmp.exists());
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 027 FR7: saving an index removes the other indexes of its import set, and only them.
    #[test]
    fn saving_an_index_removes_its_sets_older_ones() {
        let d = scratch("set");
        let old = file(&d, "s1-k1.exact", 1, 10);
        let new = file(&d, "s1-k2.exact", 1, 0);
        let other = file(&d, "s2-k3.exact", 1, 10);
        remove_set(&d, "s1-", &new);
        assert!(!old.exists() && new.exists() && other.exists());
        std::fs::remove_dir_all(&d).unwrap();
    }
}
