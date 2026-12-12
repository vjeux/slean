//! `SLEAN_EXACT_INDEX=<dir>`: library search's import tree (`findImportMatches`'s
//! `LazyDiscrTree`, behind `exact?` and `apply?`), saved after it is first built for an import and
//! mapped, instead of built, by every later process that imports the same modules the same way
//! (Mathlib: 27-38 s and 4 GB for the first `exact?` of a process; spec 027 FR6).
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
//! failures its construction logged are saved with it and logged again when it is mapped. A tree
//! that cannot be saved (it holds closures) is simply not saved. `SLEAN_EXACT_INDEX_LOG=<file>`
//! appends one line per lookup and save.

use lean_obj::graph::Walk;
use lean_obj::{LArray, Nat, Obj, Value};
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

lean_obj::import! {
    /// `CompactedRegion.save fname key data depRegions prev allowClosures`.
    fn region_save(fname: &FilePath, key: &Name, data: &Obj, dep_regions: &LArray<CompactedRegion>, prev: lean_types::Option<Obj>, allow_closures: u8) -> core::result::Result<Obj, lean_types::init::system::io_error::Error> = "lean_compacted_region_save";
    /// `CompactedRegion.read fname depRegions`.
    fn region_read(fname: &FilePath, dep_regions: &LArray<CompactedRegion>) -> core::result::Result<Prod<Obj, CompactedRegion>, lean_types::init::system::io_error::Error> = "lean_compacted_region_read";
    /// `CompactedRegion.free region`.
    fn region_free(region: CompactedRegion) -> core::result::Result<Obj, lean_types::init::system::io_error::Error> = "lean_compacted_region_free";
}

/// The index directory, read once.
fn dir() -> Option<&'static Path> {
    static D: OnceLock<Option<PathBuf>> = OnceLock::new();
    D.get_or_init(|| {
        std::env::var_os("SLEAN_EXACT_INDEX")
            .filter(|d| !d.is_empty())
            .map(PathBuf::from)
    })
    .as_deref()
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
/// (`saved`, `save-failed`), with the index file, to check that runs used an index without
/// touching their output.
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
    let header = lean_calls::lean::environment::header(env);
    let mut h = std::collections::hash_map::DefaultHasher::new();
    "slean exact index 1".hash(&mut h);
    if !hash_file(&mut h, "/proc/self/exe") {
        return None;
    }
    header.is_module().hash(&mut h);
    // (computed without allocating a Lean object: the key costs no heartbeats)
    if !hash_obj(&mut h, header.module_names().as_obj()) {
        return None;
    }
    if !hash_obj(&mut h, header.modules().as_obj()) {
        return None;
    }
    for r in header.regions().iter() {
        if !hash_file(&mut h, r.file_path().to_string().as_str()) {
            return None;
        }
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
    let key = format!("{:016x}", h.finish());
    Some(Index {
        path: dir.join(format!("{key}.exact")),
        key: Name::str(
            Name::str(
                Name::anonymous(),
                lean_obj::LString::new("_slean_exact_index"),
            ),
            lean_obj::LString::new(&key),
        ),
    })
}

/// The name generator the tree of a saved index is built with (`_slean_exact_index.<n>`).
pub fn name_generator() -> NameGenerator {
    NameGenerator::mk(
        Name::str(
            Name::anonymous(),
            lean_obj::LString::new("_slean_exact_index"),
        ),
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
        let fname = FilePath::mk(lean_obj::LString::new(self.path.to_str()?));
        let pair = match region_read(&fname, header.regions()) {
            Ok(p) => p,
            Err(e) => {
                let why = lean_calls::init::system::io_error::to_string(e);
                log(&format!("refused ({})", why.as_str()), &self.path);
                return None;
            }
        };
        log("hit", &self.path);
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

    /// Saves the tree for later processes (written to a temporary file, then renamed into
    /// place); a tree that cannot be saved is left unsaved.
    ///
    /// A region's base address comes from its key's hash, and a region whose address range
    /// overlaps one of its dependencies' cannot be read where it is not mapped at its base (its
    /// pointers would be ambiguous: the reader refuses it). An import's module regions are spread
    /// over the address space, so a large tree's range often overlaps one (about 40% of keys for
    /// Mathlib's 1.36 GB tree among 55,625 regions): each candidate is read back here, where the
    /// module regions are mapped at their base addresses, and another key (`key.<n>`) is tried
    /// until one reads.
    pub fn save(
        &self,
        env: &LeanEnvironment,
        tree: &Obj,
        extracted: &LArray<Obj>,
        failures: &LArray<Obj>,
        heartbeats: u64,
    ) {
        let header = lean_calls::lean::environment::header(env);
        let tmp = self
            .path
            .with_extension(format!("exact.tmp{}", std::process::id()));
        let Some(tmp_s) = tmp.to_str() else {
            return;
        };
        let _ = std::fs::create_dir_all(self.path.parent().unwrap_or(Path::new(".")));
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
        let fname = FilePath::mk(lean_obj::LString::new(tmp_s));
        for attempt in 0..SAVE_ATTEMPTS {
            let key = if attempt == 0 {
                self.key.clone()
            } else {
                Name::num(self.key.clone(), Nat::from_u64(attempt))
            };
            let saved = region_save(
                &fname,
                &key,
                data.as_obj(),
                header.regions(),
                lean_types::Option::none(),
                0,
            )
            .is_ok();
            if !saved {
                break;
            }
            if let Ok(pair) = region_read(&fname, header.regions()) {
                let region = pair.snd().clone();
                // The root lives in the region about to be released (it has no reference count).
                std::mem::forget(pair);
                let _ = region_free(region);
                if std::fs::rename(&tmp, &self.path).is_ok() {
                    if attempt == 0 {
                        log("saved", &self.path);
                    } else {
                        log(&format!("saved (key {attempt})"), &self.path);
                    }
                    return;
                }
                break;
            }
        }
        log("save-failed", &self.path);
        let _ = std::fs::remove_file(&tmp);
    }
}

/// The keys [`Index::save`] tries.
const SAVE_ATTEMPTS: u64 = 8;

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
