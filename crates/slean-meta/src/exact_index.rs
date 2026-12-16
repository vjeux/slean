//! Library search's saved import trees (`findImportMatches`'s `LazyDiscrTree`, behind `exact?`
//! and `apply?`): a tree saved after it was first built for an import is mapped, instead of
//! built, by every later process that imports the same modules the same way (Mathlib: the first
//! `exact?` of a process builds for ~8.5 s over ~40 CPU-seconds and +5 GB; a mapped index takes
//! 0.1 s; spec 027 FR6, FR7).
//!
//! Reading is on by default: a process maps a matching index from the cache directory
//! (`$XDG_CACHE_HOME/slean/exact-index`, else `~/.cache/slean/exact-index`). Saving costs the
//! process that builds the tree a ~30 s compaction and ~5 GB more at its peak for Mathlib, which a
//! command-line run should not pay unasked. So by default only a long-lived process (a server's
//! file worker, the resident daemon) saves, in the background, under a 5 GiB budget, and it
//! abandons an unfinished save when it exits. `SLEAN_TUNE=exact-index-save=all` (the cache
//! directory) or `SLEAN_TUNE=exact-index-dir=<dir>` makes any process save, under a 20 GiB budget,
//! and a run waits for its saves before it exits; `SLEAN_OFF=exact-index` reads and saves nothing.
//! `SLEAN_TUNE=exact-index-max-bytes` sets the budget. A tree is saved only when building it took
//! at least 2 s on the search's path (`SLEAN_TUNE=exact-index-min-build-ms`), and only while the
//! machine's available memory covers the save. The directory is kept under its budget by evicting
//! the least recently used indexes, and saving an index removes the other indexes of its import
//! set (the same modules, search and options, built from other files or by another binary: they
//! can never be read again).
//!
//! Only a search whose caller names it (`with_role`: library search's `libSearchFindDecls`, `rw?`'s
//! `rwFindDecls`) is indexed. Its tree is what `createImportedDiscrTree` computes from the imported
//! modules, the entry function, the dropped keys, the task size and the context it runs in, so the
//! index is keyed by all of them: the modules' names and imports (with their module-system flags,
//! which decide the private names the search may see), the identity of every region file of the
//! import, the search's role (and the entry function's digest, when it has one), the dropped keys,
//! the task size, the options and recursion limit, whether the dropped entries are kept, and the
//! slean binary. Within an import, the entries also depend on reducibility, which nothing after a
//! declaration's own module changes except entries its importers carry (ReducibilityAttrs.lean
//! refuses the rest) or local and scoped attributes of the current file: an environment with any
//! of those uses no index.
//!
//! The tree is built with a name generator of its own (`_slean_exact_index`), so the free
//! variables of its saved entries never collide with those of the processes that map it, and the
//! failures its construction logged are saved with it and logged again when it is mapped. The
//! process that builds a tree searches it at once and saves it on a dedicated task, which the
//! process finishes or abandons before it exits (`IO.Process.exit` runs [`finish_saves`]). One
//! process at a time saves an index (a lock file), and a tree that cannot be saved (it holds
//! closures) is simply not saved.
//! `SLEAN_LOG=exact-index=<file>` appends one line per lookup and save.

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
#[cfg(unix)]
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

/// What this process may do with indexes (see the module documentation).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Policy {
    pub dir: PathBuf,
    /// Whether this process saves the indexes it builds.
    pub saves: bool,
    /// Whether the process abandons an unfinished save when it exits (a long-lived process,
    /// which nobody waits for), instead of finishing it (a run that was asked to save).
    pub abandons: bool,
    /// The directory's default budget.
    pub max_bytes: u64,
}

/// The policy for `var` in a process that is long-lived or not, given the cache directory: `0`
/// (`SLEAN_OFF=exact-index`) reads and saves nothing; `1` (`SLEAN_TUNE=exact-index-save=all`: the
/// cache directory) or a directory (`SLEAN_TUNE=exact-index-dir=<dir>`) reads and saves from every
/// process; unset (or empty) reads the cache directory and saves only in a long-lived process (a
/// server's file worker or the daemon), under a smaller default budget.
pub fn decide(var: Option<&str>, long_lived: bool, cache: Option<PathBuf>) -> Option<Policy> {
    match var {
        Some("0") => None,
        None | Some("") => Some(Policy {
            dir: cache?,
            saves: long_lived,
            abandons: long_lived,
            max_bytes: slean_config::lru::budget("exact-index"),
        }),
        Some(v) => Some(Policy {
            dir: if v == "1" { cache? } else { PathBuf::from(v) },
            saves: true,
            abandons: long_lived,
            max_bytes: 20 << 30,
        }),
    }
}

/// This process's policy, read once (spec 007: `SLEAN_OFF=exact-index`, `SLEAN_TUNE=exact-index-dir`
/// and `exact-index-save=all`, as [`decide`]'s `var`).
fn policy() -> Option<&'static Policy> {
    static P: OnceLock<Option<Policy>> = OnceLock::new();
    P.get_or_init(|| {
        let var = if slean_config::off("exact-index") {
            Some("0".to_string())
        } else if let Some(d) =
            slean_config::tune::<String>("exact-index-dir").filter(|d| !d.is_empty())
        {
            Some(d)
        } else if slean_config::tune::<String>("exact-index-save").as_deref() == Some("all") {
            Some("1".to_string())
        } else {
            None
        };
        decide(var.as_deref(), long_lived(), cache_dir())
    })
    .as_ref()
}

/// A process that stays up while its user works: a server's file worker (`lean --worker`), the
/// server (`--server`), or the resident daemon (`slean daemon`, `slean serve`).
fn long_lived() -> bool {
    let args: Vec<String> = std::env::args().collect();
    args.iter().any(|a| a == "--worker" || a == "--server")
        || matches!(args.get(1).map(String::as_str), Some("daemon" | "serve"))
}

/// slean-config's cache `exact-index` (spec 007 FR1).
fn cache_dir() -> Option<PathBuf> {
    slean_config::cache_dir("exact-index")
}

/// `slean gc` (spec 007 FR9): the index directory kept under its budget now.
pub fn gc() {
    if let Some(p) = policy() {
        evict_all(&p.dir, max_bytes(p.max_bytes));
    }
}

/// spec 027 FR7, spec 007 FR9: the directory under one budget, its indexes and their slices
/// together: the indexes within `max_bytes` (the least recently used first), then the slices
/// within what the indexes leave. `slean gc` left the slices alone (13.7 GiB of them against a
/// 5 GiB budget on a shared agent box), and each save kept them under the whole budget on their
/// own (perf-snapshot, at the elaborator core's crate: a small fix).
pub fn evict_all(dir: &Path, max_bytes: u64) {
    evict(dir, max_bytes, Path::new(""));
    evict_slices(
        &dir.join("slices"),
        max_bytes.saturating_sub(index_bytes(dir)),
    );
}

/// The bytes of the indexes (`*.exact`) directly in `dir`.
fn index_bytes(dir: &Path) -> u64 {
    std::fs::read_dir(dir)
        .into_iter()
        .flatten()
        .flatten()
        .filter(|e| e.path().extension().is_some_and(|x| x == "exact"))
        .filter_map(|e| e.metadata().ok())
        .map(|m| m.len())
        .sum()
}

/// The directory's budget: `SLEAN_TUNE=exact-index-max-bytes`, else the policy's.
fn max_bytes(policy_default: u64) -> u64 {
    slean_config::tune("exact-index-max-bytes").unwrap_or(policy_default)
}

/// A tree is saved only when building it took at least this long on the search's path
/// (`SLEAN_TUNE=exact-index-min-build-ms`, else 2 s): a smaller import gains less from an index than
/// the index costs on disk.
fn min_build_ms() -> u64 {
    slean_config::tune("exact-index-min-build-ms").unwrap_or(2000)
}

/// The memory a save needs, from the bytes of the import's region files: about as much again
/// (the compactor's copy of the tree and its sharing tables: +4.9 GB for Mathlib's 1.36 GB tree
/// over 5.5 GB of regions), plus 1 GiB of margin.
fn save_needs(import_bytes: u64) -> u64 {
    import_bytes + (1 << 30)
}

/// `MemAvailable` of `/proc/meminfo`, in bytes.
fn mem_available() -> Option<u64> {
    let s = std::fs::read_to_string("/proc/meminfo").ok()?;
    let line = s.lines().find(|l| l.starts_with("MemAvailable:"))?;
    let kb: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
    Some(kb * 1024)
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

/// `SLEAN_LOG=exact-index[=<file>]`: one line per lookup (`hit`, `miss`, `refused (<why>)`) and save
/// (`saved`, `save-failed`, `save-skipped`, `removed`), with the index file, to check that runs
/// used an index without touching their output.
fn log(what: &str, path: &Path) {
    // one write per line: tasks log concurrently
    slean_config::logln!("exact-index", "{what} {}", path.display());
}

/// The saved index of one import.
pub struct Index {
    policy: &'static Policy,
    /// The bytes of the import's region files (what a save needs in memory: [`save_needs`]).
    import_bytes: u64,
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

/// Hashes `path`'s identity; its size, or `None` when it has none.
fn hash_file(h: &mut impl Hasher, path: impl AsRef<Path>) -> Option<u64> {
    let m = std::fs::metadata(path).ok()?;
    #[cfg(unix)]
    {
        (m.dev(), m.ino(), m.size(), m.mtime(), m.mtime_nsec()).hash(h);
        (m.ctime(), m.ctime_nsec()).hash(h);
        Some(m.size())
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        (m.file_size(), m.last_write_time(), m.creation_time()).hash(h);
        Some(m.file_size())
    }
}

/// Whether no process `pid` exists on this machine.
fn process_exited(pid: u32) -> bool {
    #[cfg(unix)]
    {
        match i32::try_from(pid) {
            Ok(p) if p > 0 => {
                nix::sys::signal::kill(nix::unistd::Pid::from_raw(p), None)
                    == Err(nix::errno::Errno::ESRCH)
            }
            // No process has such an id.
            _ => true,
        }
    }
    #[cfg(windows)]
    {
        slean_rt::process_exited(pid)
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
    let policy = policy()?;
    if !slean_env::reducibility_attrs::statuses_from_imports_only(env) {
        return None;
    }
    // (computed without allocating a Lean object: the key costs no heartbeats)
    let header = slean_env::environment::header(env);
    let mut h = std::collections::hash_map::DefaultHasher::new();
    "slean exact index 2".hash(&mut h);
    header.is_module().hash(&mut h);
    if !hash_obj(
        &mut h,
        lean_types::compat::env_header_module_names(&header).as_obj(),
    ) {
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
    // The files: the binary (the executable's own path: `/proc/self/exe` on Linux, from dyld on
    // macOS, which has no `/proc`) and every region of the import.
    hash_file(&mut h, std::env::current_exe().ok()?)?;
    let mut import_bytes = 0;
    for r in header.regions().iter() {
        import_bytes += hash_file(&mut h, r.file_path().to_string().as_str())?;
    }
    let key = format!("{:016x}", h.finish());
    let dir = &policy.dir;
    Some(Index {
        policy,
        import_bytes,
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
        let header = slean_env::environment::header(env);
        let fname = FilePath::mk(LString::new(self.path.to_str()?));
        let pair = match region_read(&fname, header.regions()) {
            Ok(p) => p,
            Err(e) => {
                let why = slean_init::system::init::system::io_error::to_string(e);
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

    /// Saves the tree for later processes on a dedicated task (the search goes on with the tree
    /// it built), when this process saves indexes and building the tree took at least
    /// [`min_build_ms`] (`build_ms`). The task reads only what it is given, shared (marked
    /// multi-threaded when the task is spawned): the searching thread copies any node of the tree
    /// before changing it. Before the process exits, [`finish_saves`] finishes or abandons it.
    #[allow(clippy::too_many_arguments)]
    pub fn save_in_background(
        &self,
        env: &LeanEnvironment,
        tree: &Obj,
        extracted: &LArray<Obj>,
        failures: &LArray<Obj>,
        heartbeats: u64,
        build_ms: u64,
    ) {
        if !self.policy.saves {
            return;
        }
        if build_ms < min_build_ms() {
            log(
                &format!("save-skipped (built in {build_ms} ms)"),
                &self.path,
            );
            return;
        }
        let (Some(path), Some(dir)) = (self.path.to_str(), self.policy.dir.to_str()) else {
            return;
        };
        let header = slean_env::environment::header(env);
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
        let done = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let finished = done.clone();
        let needs = save_needs(self.import_bytes);
        let max = max_bytes(self.policy.max_bytes);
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
            move |caps, _world| {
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
                        needs,
                        max,
                    )
                }));
                if saved.is_err() {
                    log("save-failed (panic)", path);
                }
                finished.store(true, std::sync::atomic::Ordering::SeqCst);
                // A `BaseIO` action returns its value itself (no `EST.Out`).
                Obj::boxed(0)
            },
        );
        // `Task.Priority.dedicated`: a thread of its own.
        let task: lean_types::Task<Obj> =
            lean_calls::init::system::io::base_io_as_task(body.into_obj(), Nat::small(9));
        // Lean's shell ends with `IO.Process.exit`, which runs the runtime's exit hooks.
        static HOOKED: std::sync::Once = std::sync::Once::new();
        HOOKED.call_once(|| slean_rt::io::at_exit(finish_saves));
        pending().lock().unwrap().push(Pending {
            task: lean_obj::Shared::new(task.into_obj()),
            path: self.path.clone(),
            done,
            abandons: self.policy.abandons,
        });
    }
}

/// A save this process started.
struct Pending {
    task: lean_obj::Shared<Obj>,
    path: PathBuf,
    done: std::sync::Arc<std::sync::atomic::AtomicBool>,
    abandons: bool,
}

fn pending() -> &'static std::sync::Mutex<Vec<Pending>> {
    static P: OnceLock<std::sync::Mutex<Vec<Pending>>> = OnceLock::new();
    P.get_or_init(Default::default)
}

/// The temporary file this process writes the index at `path` to.
fn tmp_path(path: &Path) -> PathBuf {
    path.with_extension(format!("tmp{}", std::process::id()))
}

/// Finishes the indexes this process is saving before it exits (the runtime runs it on
/// `IO.Process.exit`, the frontend when its run returns). A long-lived process, which nobody
/// waits for, abandons an unfinished save: its temporary file and its lock are removed, and a
/// later process saves the index. Any other process waits, since it was asked to save.
pub fn finish_saves() {
    let saves = std::mem::take(&mut *pending().lock().unwrap());
    for s in saves {
        if !s.abandons {
            let t = lean_obj::LTask::<Obj>::from_obj(s.task.into_inner());
            let _ = t.get();
            continue;
        }
        if s.done.load(std::sync::atomic::Ordering::SeqCst) {
            continue;
        }
        let _ = std::fs::remove_file(tmp_path(&s.path));
        let lock = s.path.with_extension("lock");
        let ours = std::fs::read_to_string(&lock)
            .is_ok_and(|p| p.trim() == std::process::id().to_string());
        if ours {
            let _ = std::fs::remove_file(&lock);
        }
        log("save-abandoned", &s.path);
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
#[allow(clippy::too_many_arguments)]
fn save_now(
    data: &Obj,
    deps: &LArray<CompactedRegion>,
    key: &Name,
    path: &Path,
    dir: &Path,
    set: &str,
    needs: u64,
    max_bytes: u64,
) {
    // A save never pushes the machine into swapping or out of memory.
    if mem_available().is_none_or(|m| m < needs) {
        log("save-skipped (memory)", path);
        return;
    }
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
            .is_some_and(process_exited);
        if !(dead || older_than(&lock, STALE)) || std::fs::remove_file(&lock).is_err() || !locked()
        {
            log("save-skipped (another process saves it)", path);
            return;
        }
    }
    let tmp = tmp_path(path);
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
        evict(dir, max_bytes, path);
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

// ----- Slices per module (spec 027 FR9) -----

/// The slices of one import (spec 027 FR9): for each imported module, the file its saved slice
/// is found at. A slice holds the entries the tree's construction pushes for the module's
/// constants (in push order) and the failures it met: a task maps the slices it finds instead of
/// computing those modules, so a new import set computes only the modules no earlier process
/// saved. A slice is keyed by everything its entries depend on: the search (role and entry
/// function), the options and recursion limit, the binary, whether the environment is a module
/// and imports the slice's module with `import all` (the private names it may see), the region
/// files of the module and of its import closure, and the statuses imported reducibility entries
/// give the closure's constants (an importer's attribute on a declaration of another module).
pub struct Slices {
    policy: &'static Policy,
    dir: PathBuf,
    /// Per module (import order): the slice's key, `None` when one of its region files is
    /// unknown.
    keys: Vec<Option<String>>,
}

impl lean_obj::external::ExternalValue for Slices {}

/// The class of [`Slices`]' external objects (handed to the tree's tasks).
pub fn slices_class() -> lean_obj::external::ExternalClass<Slices> {
    static CLASS: std::sync::LazyLock<lean_obj::external::ExternalClass<Slices>> =
        std::sync::LazyLock::new(lean_obj::external::ExternalClass::of);
    *CLASS
}

/// What a slice holds: a module's `InitEntry`s in push order, and its `ImportFailure`s.
pub struct Slice {
    pub entries: LArray<Obj>,
    pub failures: LArray<Obj>,
}

/// The module path a region file holds (`A/B/C` for `…/A/B/C.olean`, `.olean.server` or
/// `.olean.private`).
fn region_stem(path: &str) -> Option<&str> {
    [".olean", ".olean.server", ".olean.private"]
        .iter()
        .find_map(|x| path.strip_suffix(x))
}

/// The slices of the current import, or `None` when slices are off or this environment cannot
/// use them (the conditions of [`for_import`]).
pub fn slices_for_import(
    env: &LeanEnvironment,
    options: &Obj,
    max_rec_depth: &Nat,
    add_entry: &Obj,
) -> Option<Slices> {
    use lean_types::lean::environment::{EffectiveImportApi, ModuleDataApi};
    use lean_types::lean::setup::ImportApi;
    let policy = policy()?;
    if !slean_env::reducibility_attrs::statuses_from_imports_only(env) {
        return None;
    }
    let header = slean_env::environment::header(env);
    let mut base = std::collections::hash_map::DefaultHasher::new();
    "slean exact slice 1".hash(&mut base);
    header.is_module().hash(&mut base);
    role()?.hash(&mut base);
    if let Some(fp) = Walk::new(1 << 22).closures().fingerprint(add_entry) {
        fp.hash(&mut base);
    }
    if !hash_obj(&mut base, options) {
        return None;
    }
    max_rec_depth.to_u64().hash(&mut base);
    hash_file(&mut base, std::env::current_exe().ok()?)?;
    let names: Vec<Name> = lean_types::compat::env_header_module_names(&header)
        .iter()
        .cloned()
        .collect();
    let n = names.len();
    let mut by_name: std::collections::HashMap<Name, usize> =
        std::collections::HashMap::with_capacity(n);
    let mut by_path: std::collections::HashMap<String, usize> =
        std::collections::HashMap::with_capacity(n);
    for (i, m) in names.iter().enumerate() {
        by_name.insert(m.clone(), i);
        let s =
            slean_init::core_data::init::data::to_string::name::name_to_string(m.clone(), false);
        by_path.insert(s.as_str().replace('.', "/"), i);
    }
    // Each module's region files (their identities), by the longest module path ending each file.
    let mut ids: Vec<Option<u64>> = vec![None; n];
    for r in header.regions().iter() {
        let path = r.file_path().to_string();
        // (a module's compiled code, `.ir`, holds no constant the search reads)
        let Some(stem) = region_stem(path.as_str()) else {
            continue;
        };
        // the longest module path the file ends with
        let Some(i) = std::iter::once(stem)
            .chain(
                stem.char_indices()
                    .filter(|&(_, c)| c == '/')
                    .map(|(k, _)| &stem[k + 1..]),
            )
            .find_map(|s| by_path.get(s).copied())
        else {
            log(
                "slices-off (a region of no module)",
                Path::new(path.as_str()),
            );
            return None;
        };
        let mut h = std::collections::hash_map::DefaultHasher::new();
        hash_file(&mut h, path.as_str())?;
        // a module's parts, in the import's order
        ids[i] = Some(
            ids[i]
                .unwrap_or(0)
                .wrapping_mul(31)
                .wrapping_add(h.finish()),
        );
    }
    // Import closures, in import order (a module's imports come before it).
    let words = n.div_ceil(64);
    let mut closure: Vec<Vec<u64>> = Vec::with_capacity(n);
    for (i, md) in header.module_data().iter().enumerate() {
        let mut bits = vec![0u64; words];
        for imp in md.imports().iter() {
            let Some(&j) = by_name.get(imp.module()) else {
                log("slices-off (an import of no module)", &policy.dir);
                return None;
            };
            if j >= i {
                log("slices-off (imports out of order)", &policy.dir);
                return None;
            }
            for (w, b) in bits.iter_mut().zip(&closure[j]) {
                *w |= b;
            }
            bits[j / 64] |= 1 << (j % 64);
        }
        bits[i / 64] |= 1 << (i % 64);
        closure.push(bits);
    }
    if closure.len() != n {
        return None;
    }
    // The statuses importers give other modules' declarations, by the declaration's module.
    let mut extra: Vec<(usize, u64)> = Vec::new();
    for (decl, status) in slean_env::reducibility_attrs::imported_extra_statuses(env) {
        let Some(d) = slean_env::environment::get_module_idx_for_q(env, &decl)
            .get()
            .and_then(|d| d.to_u64().map(|d| d as usize))
        else {
            continue;
        };
        let mut h = std::collections::hash_map::DefaultHasher::new();
        if !hash_obj(&mut h, decl.as_obj()) {
            return None;
        }
        status.hash(&mut h);
        extra.push((d, h.finish()));
    }
    let modules = header.modules();
    let mut keys = Vec::with_capacity(n);
    for i in 0..n {
        let bits = &closure[i];
        let has = |j: usize| bits[j / 64] >> (j % 64) & 1 == 1;
        let mut h = base.clone();
        if !hash_obj(&mut h, names[i].as_obj()) {
            keys.push(None);
            continue;
        }
        modules
            .get(i)
            .is_some_and(|m| m.to_import().import_all())
            .hash(&mut h);
        // the closure's region files, as a set
        let (mut sum, mut count, mut known) = (0u64, 0u64, true);
        for (j, id) in ids.iter().enumerate() {
            if has(j) {
                match id {
                    Some(id) => {
                        sum = sum.wrapping_add(id.wrapping_mul(0x9e37_79b9_7f4a_7c15));
                        count += 1;
                    }
                    None => known = false,
                }
            }
        }
        if !known {
            keys.push(None);
            continue;
        }
        (sum, count).hash(&mut h);
        let mut xs = 0u64;
        for &(d, x) in &extra {
            if has(d) {
                xs = xs.wrapping_add(x);
            }
        }
        xs.hash(&mut h);
        keys.push(Some(format!("{:016x}", h.finish())));
    }
    let dir = policy.dir.join("slices");
    log(
        &format!(
            "slices ({} of {n} modules keyed)",
            keys.iter().filter(|k| k.is_some()).count()
        ),
        &dir,
    );
    Some(Slices { policy, dir, keys })
}

impl Slices {
    /// Whether this process saves the slices it computes.
    pub fn saves(&self) -> bool {
        self.policy.saves
    }

    fn path(&self, i: usize) -> Option<PathBuf> {
        let k = self.keys.get(i)?.as_ref()?;
        Some(self.dir.join(format!("{k}.slice")))
    }

    /// Module `i`'s saved slice, mapped (its region stays mapped for the process), or `None`.
    pub fn load(&self, i: usize, deps: &LArray<CompactedRegion>) -> Option<Slice> {
        let path = self.path(i)?;
        if !path.is_file() {
            return None;
        }
        let fname = FilePath::mk(LString::new(path.to_str()?));
        let pair = match region_read(&fname, deps) {
            Ok(p) => p,
            Err(e) => {
                let why = slean_init::system::init::system::io_error::to_string(e);
                log(&format!("refused ({})", why.as_str()), &path);
                return None;
            }
        };
        log("hit", &path);
        let root = Prod::<Obj, Obj>::cast_ref(pair.fst());
        let slice = Slice {
            entries: LArray::<Obj>::cast_ref(root.fst()).clone(),
            failures: LArray::<Obj>::cast_ref(root.snd()).clone(),
        };
        // The objects live in the region: it is never freed.
        std::mem::forget(pair.snd().clone());
        std::mem::forget(pair);
        Some(slice)
    }

    /// Saves the slices `computed` (module index, entries, failures) on a dedicated task, which
    /// the process finishes or abandons before it exits ([`finish_saves`]).
    pub fn save_in_background(
        &self,
        deps: &LArray<CompactedRegion>,
        computed: Vec<(usize, LArray<Obj>, LArray<Obj>)>,
    ) {
        if !self.policy.saves || computed.is_empty() {
            return;
        }
        let mut items: Vec<Obj> = Vec::new();
        let mut paths: Vec<String> = Vec::new();
        for (i, entries, failures) in computed {
            let Some(p) = self.path(i).and_then(|p| p.to_str().map(String::from)) else {
                continue;
            };
            if Path::new(&p).is_file() {
                continue;
            }
            items.push(Prod::<Obj, Obj>::new(entries.into_obj(), failures.into_obj()).into_obj());
            paths.push(p);
        }
        if items.is_empty() {
            return;
        }
        let Some(dir) = self.dir.to_str() else {
            return;
        };
        let done = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let finished = done.clone();
        let max = max_bytes(self.policy.max_bytes);
        let first = PathBuf::from(&paths[0]);
        let body = Closure::from_fn_with(
            vec![
                LArray::from_vec(items).into_obj(),
                deps.clone().into_obj(),
                LArray::from_vec(paths.iter().map(|p| LString::new(p)).collect()).into_obj(),
                LString::new(dir).into_obj(),
            ],
            1,
            move |caps, _world| {
                let dir = Path::new(LString::cast_ref(&caps[3]).as_str());
                let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let items = LArray::<Obj>::cast_ref(&caps[0]);
                    let deps = LArray::<CompactedRegion>::cast_ref(&caps[1]);
                    let paths = LArray::<LString>::cast_ref(&caps[2]);
                    let _ = std::fs::create_dir_all(dir);
                    for (data, p) in items.iter().zip(paths.iter()) {
                        save_slice(data, deps, Path::new(p.as_str()));
                    }
                    // the slices in what the indexes leave of the directory's budget
                    let indexes = dir.parent().map_or(0, index_bytes);
                    evict_slices(dir, max.saturating_sub(indexes));
                }));
                finished.store(true, std::sync::atomic::Ordering::SeqCst);
                Obj::boxed(0)
            },
        );
        let task: lean_types::Task<Obj> =
            lean_calls::init::system::io::base_io_as_task(body.into_obj(), Nat::small(9));
        static HOOKED: std::sync::Once = std::sync::Once::new();
        HOOKED.call_once(|| slean_rt::io::at_exit(finish_saves));
        pending().lock().unwrap().push(Pending {
            task: lean_obj::Shared::new(task.into_obj()),
            path: first,
            done,
            abandons: self.policy.abandons,
        });
    }
}

/// Saves one slice at `path` (written to a temporary file, read back, then renamed: a slice is
/// the same whoever saves it, so two processes saving it race harmlessly).
fn save_slice(data: &Obj, deps: &LArray<CompactedRegion>, path: &Path) {
    if path.is_file() {
        return;
    }
    let tmp = tmp_path(path);
    let Some(tmp_s) = tmp.to_str() else {
        return;
    };
    let Some(stem) = path.file_stem().and_then(|s| s.to_str()) else {
        return;
    };
    let fname = FilePath::mk(LString::new(tmp_s));
    let Some(path_s) = path.to_str() else {
        return;
    };
    let final_name = FilePath::mk(LString::new(path_s));
    let base = Name::str(
        Name::str(Name::anonymous(), LString::new("_slean_exact_slice")),
        LString::new(stem),
    );
    let mut kept = false;
    for attempt in 0..SAVE_ATTEMPTS {
        let key = if attempt == 0 {
            base.clone()
        } else {
            Name::num(base.clone(), Nat::from_u64(attempt))
        };
        if region_save(&fname, &key, data, deps, lean_types::Option::none(), 0).is_err() {
            break;
        }
        // Renamed first, then read back under its own name: the rename changes the file's
        // identity (its change time), and the read-back records the identity readers will see
        // as validated (spec 017 FR22), so the first process mapping the slice does not walk it.
        // A file another process reads in between is validated by that reader.
        if std::fs::rename(&tmp, path).is_err() {
            break;
        }
        if let Ok(pair) = region_read(&final_name, deps) {
            let region = pair.snd().clone();
            std::mem::forget(pair);
            let _ = region_free(region);
            kept = true;
            log("saved", path);
            break;
        }
        // unreadable at its base address (an overlap with a dependency): another key
        let _ = std::fs::remove_file(path);
    }
    if !kept {
        log("save-failed", path);
        let _ = std::fs::remove_file(&tmp);
    }
}

/// Keeps the slice directory under `max_bytes`, the least recently used slices first.
fn evict_slices(dir: &Path, max_bytes: u64) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut slices: Vec<(SystemTime, u64, PathBuf)> = vec![];
    for e in entries.flatten() {
        let p = e.path();
        let Ok(m) = e.metadata() else { continue };
        let Ok(t) = m.modified() else { continue };
        match p.extension().and_then(|x| x.to_str()) {
            Some("slice") => slices.push((t, m.len(), p)),
            Some(x) if x.starts_with("tmp") && older_than(&p, STALE) => {
                let _ = std::fs::remove_file(&p);
            }
            _ => {}
        }
    }
    slices.sort();
    let mut total: u64 = slices.iter().map(|i| i.1).sum();
    for (_, len, p) in slices {
        if total <= max_bytes {
            break;
        }
        if std::fs::remove_file(&p).is_ok() {
            total -= len;
            log("removed", &p);
        }
    }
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

    /// spec 027 FR7, spec 007 FR9: the indexes and their slices share the directory's budget: the
    /// indexes within it first, the slices in what they leave (the least recently used go).
    #[test]
    fn indexes_and_slices_share_the_directory_budget() {
        let d = scratch("evict-all");
        let a = file(&d, "s-a.exact", 100, 300);
        let b = file(&d, "s-b.exact", 50, 200);
        std::fs::create_dir_all(d.join("slices")).unwrap();
        let s1 = file(&d.join("slices"), "1.slice", 40, 500);
        let s2 = file(&d.join("slices"), "2.slice", 40, 400);
        let s3 = file(&d.join("slices"), "3.slice", 40, 100);
        // 200 bytes: both indexes (150) stay, the slices keep 50 (the newest one)
        evict_all(&d, 200);
        assert!(a.exists() && b.exists());
        assert!(!s1.exists() && !s2.exists() && s3.exists());
        // 120 bytes: the older index goes, then the slices keep 70
        evict_all(&d, 120);
        assert!(!a.exists() && b.exists() && s3.exists());
        // 50 bytes: the remaining index fills it, no slice is left
        evict_all(&d, 50);
        assert!(b.exists() && !s3.exists());
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 027 FR7: by default a command-line run only reads the cache directory; a long-lived
    /// process (a server's file worker, the daemon) also saves there, under the smaller budget,
    /// abandoning an unfinished save when it exits; `1` or a directory saves in any process; `0`
    /// is off.
    #[test]
    fn plain_cli_runs_never_save() {
        let cache = || Some(PathBuf::from("/cache/slean/exact-index"));
        let cli = decide(None, false, cache()).unwrap();
        assert_eq!(cli.dir, PathBuf::from("/cache/slean/exact-index"));
        assert!(!cli.saves);
        assert_eq!(decide(Some(""), false, cache()).unwrap().saves, false);
        let server = decide(None, true, cache()).unwrap();
        assert!(server.saves && server.abandons && server.max_bytes == 5 << 30);
        let asked = decide(Some("1"), false, cache()).unwrap();
        assert!(asked.saves && !asked.abandons && asked.max_bytes == 20 << 30);
        let dir = decide(Some("/tmp/ix"), true, cache()).unwrap();
        assert!(dir.dir == PathBuf::from("/tmp/ix") && dir.saves && dir.abandons);
        assert_eq!(decide(Some("0"), true, cache()), None);
        assert_eq!(decide(None, false, None), None);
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
