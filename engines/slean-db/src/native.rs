//! spec 017: modules held in `.slean` files, slean's native format, as readers find and load
//! them: a search-path directory's store (`<dir>/.store.slean`, holding many modules, a delta
//! over its base found among the search path's stores), a module's own `M.slean`, and the
//! machine-local region cache (DEC-2), where a module's regions are kept under its own content id
//! for mapping. `lean` (slean-env's `native_slean`) and the Rust readers (spec 017 FR46) share it.

use crate::error::{Error, Result};
use crate::values::{StoreReader, ids_of_path};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

/// A search-path directory's store.
pub const STORE_FILE: &str = ".store.slean";

/// Whether `.olean` files are written and preferred (`SLEAN_OLEAN=1`, set by `--olean`): a module whose
/// `.olean` exists is read from it; one held only natively (a release toolchain's core, which
/// ships as `lib/lean/.store.slean`) is still read from its store or its own `.slean`.
pub fn olean_only() -> bool {
    static O: OnceLock<bool> = OnceLock::new();
    *O.get_or_init(|| std::env::var_os("SLEAN_OLEAN").is_some_and(|v| v == "1"))
}

/// A module's part files: `(suffix, bytes)` per part.
pub type Files = Arc<Vec<(&'static str, Vec<u8>)>>;

/// A store opened in this process, with its modules' root packages.
pub struct Store {
    pub reader: StoreReader,
    pub roots: HashSet<String>,
}

type Opened = Arc<OnceLock<Option<Arc<Store>>>>;
type Hashes = Arc<OnceLock<Option<Arc<PartHashes>>>>;

/// A store path as this process last saw it: what it opened there and the store's part hashes,
/// the file's identity then, when it last looked, and when it last asked for it.
struct Slot {
    opened: Opened,
    hashes: Hashes,
    id: Option<slean_olean::archive::FileId>,
    checked: std::time::Instant,
    used: u64,
}

/// At most this many stores are kept per process: a long-lived process (the language server,
/// `slean serve`) that reads many drops the least recently asked for (those still in use stay alive
/// with their users).
pub const MAX_STORES: usize = 64;

/// A store's file is looked at again (its identity: device, inode, size, times) at most this often:
/// a store replaced under a process (reinstalled, rebuilt) is opened afresh within it.
pub const RECHECK: std::time::Duration = std::time::Duration::from_secs(1);

/// The stores asked for, by their paths' bytes (a `Path` hashes component by component), and the
/// last use's tick.
type Stores = Mutex<(u64, rustc_hash::FxHashMap<Box<[u8]>, Slot>)>;

fn stores() -> &'static Stores {
    static S: OnceLock<Stores> = OnceLock::new();
    S.get_or_init(Default::default)
}

/// The slot of the store path `path`: the same as long as the file there is the same (looked at
/// again after [`RECHECK`]), a fresh one when it was replaced; the least recently used dropped
/// past [`MAX_STORES`].
fn slot(path: &Path) -> (Opened, Hashes) {
    let key = path.as_os_str().as_encoded_bytes();
    let now = std::time::Instant::now();
    let mut guard = stores().lock().unwrap_or_else(|e| e.into_inner());
    let (tick, map) = &mut *guard;
    *tick += 1;
    let fresh = |id, used| Slot {
        opened: Opened::default(),
        hashes: Hashes::default(),
        id,
        checked: now,
        used,
    };
    match map.get_mut(key) {
        Some(s) => {
            if now.duration_since(s.checked) >= RECHECK {
                let id = slean_olean::archive::FileId::of_path(key);
                if id != s.id {
                    *s = fresh(id, *tick);
                }
                s.checked = now;
            }
            s.used = *tick;
            (s.opened.clone(), s.hashes.clone())
        }
        None => {
            if map.len() >= MAX_STORES
                && let Some(oldest) = map
                    .iter()
                    .min_by_key(|(_, s)| s.used)
                    .map(|(k, _)| k.clone())
            {
                map.remove(&oldest);
            }
            let s = fresh(slean_olean::archive::FileId::of_path(key), *tick);
            let r = (s.opened.clone(), s.hashes.clone());
            map.insert(key.into(), s);
            r
        }
    }
}

/// How many stores this process keeps (at most [`MAX_STORES`]).
pub fn stores_kept() -> usize {
    stores().lock().unwrap_or_else(|e| e.into_inner()).1.len()
}

/// The store at `path`, opened once per process, its delta base found among `search`'s stores
/// (a store that cannot be read is reported once on stderr, and is none). Threads asking for
/// it at once wait for the one that opens it (perf-daemon: lake's native build checks modules on
/// many threads, each of which opened, and before batch 25 decoded, its own copy of the store:
/// 172 GB).
pub fn store_at(path: &Path, search: &dyn Fn() -> Vec<PathBuf>) -> Option<Arc<Store>> {
    // Asked once a module of every import from every search-path directory: no allocation when
    // it is known, and its file looked at once a [`RECHECK`].
    let (opened, _) = slot(path);
    opened.get_or_init(|| open_store(path, search)).clone()
}

fn open_store(path: &Path, search: &dyn Fn() -> Vec<PathBuf>) -> Option<Arc<Store>> {
    // spec 035 FR22: a package pack holding a module is where it is held (`find_in_store`), but
    // it is no store: the pack's readers read it. (spec 031 FR106: the read observed.)
    let mut head = [0u8; 8];
    let pack = slean_base::observe::open(path)
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut head))
        .is_ok()
        && slean_pack::raw::is_pack(&head);
    if pack {
        return None;
    }
    if slean_base::observe::is_file(path) {
        // The search path as it is now (a delta's base is looked for when its columns are first
        // decoded, which may be later).
        let dirs = search();
        let find_base = move |id: [u8; 16]| {
            dirs.iter().map(|d| d.join(STORE_FILE)).find(|p| {
                slean_base::observe::is_file(p)
                    && crate::values::store_id_of_path(p).ok().flatten() == Some(id)
            })
        };
        match StoreReader::open(path, find_base) {
            Ok(reader) => {
                let roots = reader
                    .names()
                    .iter()
                    .filter_map(|n| n.split('.').next().map(str::to_owned))
                    .collect();
                Some(Arc::new(Store { reader, roots }))
            }
            Err(e) => {
                eprintln!("slean: {}: {e}; its modules are not read", path.display());
                None
            }
        }
    } else {
        None
    }
}

/// Where a module is held natively: a directory's store, or its own `.slean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Held {
    Store(PathBuf),
    Own(PathBuf),
}

impl Held {
    pub fn path(&self) -> &Path {
        match self {
            Held::Store(p) | Held::Own(p) => p,
        }
    }
}

/// spec 017 FR44: where the module `name` (dotted) of the search-path directory `dir` is held
/// natively: the directory's store when it holds the module, else the module's own `.slean` when
/// its `.olean` does not exist; `None` for its `.olean` files (with `SLEAN_OLEAN=1`, also when its
/// `.olean` exists and a store holds it).
pub fn find(dir: &Path, name: &str, search: &dyn Fn() -> Vec<PathBuf>) -> Option<Held> {
    if let Some(h) = find_in_store(dir, name, search) {
        return Some(h);
    }
    let mut olean = dir.to_path_buf();
    olean.extend(name.split('.'));
    let olean = olean.with_extension("olean");
    // spec 031 FR106: what a recorded `lake build` looked for (observed, absent ones included).
    if slean_base::observe::exists(&olean) {
        return None;
    }
    find_own(&olean)
}

/// (a) of [`find`]: the store of the search-path directory `dir`, when it holds the module `name`
/// (one lookup per process for a directory without a store).
pub fn find_in_store(dir: &Path, name: &str, search: &dyn Fn() -> Vec<PathBuf>) -> Option<Held> {
    find_in_value_store(dir, name, search).or_else(|| {
        // spec 035 FR22: a package pack of the directory (a CDN install's) holding the module:
        // held as a store's module is (its traces the install's, its parts the pack's).
        slean_pack::adapter::package_pack_holding(dir, name).map(Held::Store)
    })
}

/// [`find_in_store`]'s value store: the directory's `.store.slean` holding the module.
fn find_in_value_store(dir: &Path, name: &str, search: &dyn Fn() -> Vec<PathBuf>) -> Option<Held> {
    // `SLEAN_OLEAN=1`: the module's `.olean`, when it exists, wins over the store.
    if olean_only() {
        let mut olean = dir.to_path_buf();
        olean.extend(name.split('.'));
        if slean_base::observe::exists(olean.with_extension("olean")) {
            return None;
        }
    }
    // Each search-path directory's store file, looked for once a [`RECHECK`] (a module of every
    // import asks every directory); the store through [`store_at`], which follows a store
    // replaced under the process.
    type DirStores = rustc_hash::FxHashMap<Box<[u8]>, (Option<Arc<Path>>, std::time::Instant)>;
    static DIRS: OnceLock<Mutex<DirStores>> = OnceLock::new();
    let dirs = DIRS.get_or_init(Default::default);
    let key = dir.as_os_str().as_encoded_bytes();
    let now = std::time::Instant::now();
    let known = dirs
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(key)
        .filter(|(_, t)| now.duration_since(*t) < RECHECK)
        .map(|(p, _)| p.clone());
    let path = match known {
        Some(p) => p,
        None => {
            let path = dir.join(STORE_FILE);
            let p: Option<Arc<Path>> = slean_base::observe::is_file(&path).then(|| path.into());
            dirs.lock()
                .unwrap_or_else(|e| e.into_inner())
                .insert(key.into(), (p.clone(), now));
            p
        }
    }?;
    let store = store_at(&path, search)?;
    store
        .reader
        .has(name)
        .then(|| Held::Store(path.to_path_buf()))
}

/// The deepest module a held part's path is looked up as (`A.B.C` has 3 components).
const MAX_MODULE_DEPTH: usize = 24;

/// spec 017 FR45 (a store-only release's Lean core) and FR46 (a library slean built from source, `xtask
/// slean --library-from-source`: each module's own `.slean` where its `.olean` would be): the module
/// part held natively at `path`, a file the file system lacks: `<dir>/<A>/<B>.<suffix>` (a suffix of
/// [`crate::values::DATA_SUFFIXES`] or `IR_SUFFIXES`) where `<dir>/<A>/<B>.slean` is the module's own,
/// or else `<dir>/.store.slean` holds the module `A.B`, the directory nearest the file first: where it
/// is held, the module and the part's suffix. User code reaches such paths through `findOLean`
/// (TorchLean's `realPath (← findOLean m)` under the toolchain's `lib/lean`, `readModuleData`,
/// `pathExists`), and they read as the files would.
pub fn held_part(
    path: &Path,
    search: &dyn Fn() -> Vec<PathBuf>,
) -> Option<(Held, String, &'static str)> {
    let name = path.file_name()?.to_str()?;
    let suffix = crate::values::DATA_SUFFIXES
        .iter()
        .chain(crate::values::IR_SUFFIXES.iter())
        .filter(|s| name.len() > s.len() && name.ends_with(**s))
        .max_by_key(|s| s.len())?;
    let stem = &name[..name.len() - suffix.len()];
    if let Some(own) = find_own(&path.with_file_name(format!("{stem}.olean"))) {
        return Some((own, stem.to_string(), suffix));
    }
    let mut comps = vec![stem];
    let mut dir = path.parent()?;
    for _ in 0..MAX_MODULE_DEPTH {
        let module = comps.iter().rev().copied().collect::<Vec<_>>().join(".");
        if let Some(h) = find_in_store(dir, &module, search) {
            return Some((h, module, suffix));
        }
        comps.push(dir.file_name()?.to_str()?);
        dir = dir.parent()?;
    }
    None
}

/// The bytes of the module part file held natively at `path` ([`held_part`]), decoded (once per
/// module and process, [`module_files`]): slean-olean-abi's `CompactedRegion.read` of a path the
/// file system lacks.
pub fn held_part_bytes(path: &Path, search: &dyn Fn() -> Vec<PathBuf>) -> Option<Arc<[u8]>> {
    let (held, module, suffix) = held_part(path, search)?;
    if let Held::Store(_) = held {
        // A store's modules are decoded once a process by its reader.
        let files = module_files(&held, &module, search).ok()?;
        return files
            .iter()
            .find(|(s, _)| *s == suffix)
            .map(|(_, b)| Arc::from(b.as_slice()));
    }
    let key = (held.path().to_path_buf(), module);
    let decode = || -> Option<Vec<(&'static str, Option<Arc<[u8]>>)>> {
        Some(
            module_files(&held, &key.1, search)
                .ok()?
                .iter()
                .map(|(s, b)| (*s, Some(Arc::<[u8]>::from(b.as_slice()))))
                .collect(),
        )
    };
    let take = |parts: &mut Vec<(&'static str, Option<Arc<[u8]>>)>| {
        parts
            .iter_mut()
            .find(|(s, _)| *s == suffix)
            .and_then(|(_, b)| b.take())
    };
    let pending_parts = pending()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take(&key);
    let (bytes, parts) = match pending_parts {
        Some(mut p) => match take(&mut p) {
            Some(b) => (Some(b), p),
            // That part was handed out already (a second read of the same file while the
            // module's other parts wait: Lake's lint, a sibling import): decoded again.
            None => {
                let mut fresh = decode()?;
                (take(&mut fresh), fresh)
            }
        },
        None => {
            let mut fresh = decode()?;
            (take(&mut fresh), fresh)
        }
    };
    // The module's other parts wait for their reads; its entry goes with its last part.
    if parts.iter().any(|(_, b)| b.is_some()) {
        pending()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .put(key, parts);
    }
    bytes
}

/// The parts of the modules held in their own `.slean` that [`held_part_bytes`] decoded and has
/// not handed out yet, by the file and the module's name: a module is decoded once for its parts
/// (its `.olean`, `.olean.server`, `.olean.private`, `.ir.sig` and `.ir` are read one by one), each
/// part handed out once. The [`PENDING_MODULES`] last modules are kept: a part never read (a
/// `module`'s private part under a plain import) does not stay in memory.
#[derive(Default)]
struct Pending {
    parts: HashMap<(PathBuf, String), Vec<(&'static str, Option<Arc<[u8]>>)>>,
    order: std::collections::VecDeque<(PathBuf, String)>,
}

const PENDING_MODULES: usize = 64;

impl Pending {
    fn take(&mut self, key: &(PathBuf, String)) -> Option<Vec<(&'static str, Option<Arc<[u8]>>)>> {
        let p = self.parts.remove(key)?;
        self.order.retain(|k| k != key);
        Some(p)
    }

    fn put(&mut self, key: (PathBuf, String), parts: Vec<(&'static str, Option<Arc<[u8]>>)>) {
        self.order.push_back(key.clone());
        self.parts.insert(key, parts);
        while self.order.len() > PENDING_MODULES {
            if let Some(old) = self.order.pop_front() {
                self.parts.remove(&old);
            }
        }
    }
}

fn pending() -> &'static std::sync::Mutex<Pending> {
    static P: OnceLock<std::sync::Mutex<Pending>> = OnceLock::new();
    P.get_or_init(Default::default)
}

/// The size and modification time of the module part file held natively at `path`
/// ([`held_part`]), when its module holds that part ([`holds_part`]): the part's size when
/// `need_size` (0 otherwise, nothing decoded), and the modification time of the file holding it
/// (the store, or the module's own `.slean`).
pub fn held_part_meta(
    path: &Path,
    need_size: bool,
    search: &dyn Fn() -> Vec<PathBuf>,
) -> Option<(u64, std::time::SystemTime)> {
    let (held, module, suffix) = held_part(path, search)?;
    if !holds_part(&held, &module, suffix) {
        return None;
    }
    let mtime = std::fs::metadata(held.path()).ok()?.modified().ok()?;
    if !need_size {
        return Some((0, mtime));
    }
    let files = module_files(&held, &module, search).ok()?;
    let size = files.iter().find(|(s, _)| *s == suffix)?.1.len() as u64;
    Some((size, mtime))
}

/// Whether the module `name` held at `held` holds its part `suffix`, nothing decoded (spec 017
/// FR45): a module pack's part rows say (a module whose compilation is postponed holds no `.ir`,
/// which `leanir` writes beside it, and Lake rebuilds it when that file is gone), else the store's
/// table of part hashes; a file recording neither holds every part.
fn holds_part(held: &Held, name: &str, suffix: &str) -> bool {
    if let Held::Own(p) = held
        && let Ok(bytes) = crate::map_file(p)
        && slean_pack::raw::is_pack(bytes.as_ref())
    {
        return slean_pack::raw::Pack::open(Arc::new(bytes))
            .ok()
            .and_then(|pack| slean_pack::adapter::part_infos(&pack).ok())
            .is_some_and(|infos| {
                infos
                    .iter()
                    .any(|i| slean_pack::adapter::part_suffix(i.level) == Some(suffix))
            });
    }
    part_hashes(held, name).is_none_or(|hs| hs.iter().any(|(s, _)| *s == suffix))
}

/// (b) of [`find`]: the module's own `.slean` beside its `.olean` path `olean`, which the caller has
/// found missing.
pub fn find_own(olean: &Path) -> Option<Held> {
    let own = olean.with_extension("slean");
    slean_base::observe::is_file(&own).then_some(Held::Own(own))
}

/// The module `name`'s own content id where it is held.
pub fn module_id(held: &Held, name: &str, search: &dyn Fn() -> Vec<PathBuf>) -> Option<[u8; 16]> {
    match held {
        Held::Store(p) => store_at(p, search)?.reader.id_of(name),
        Held::Own(p) => {
            let (_, modules) = ids_of_path(p).ok()??;
            modules
                .into_iter()
                .find(|(n, _)| n == name)
                .map(|(_, id)| id)
        }
    }
}

/// The part files of the module `name` where it is held, decoded (from a store, as far as the
/// module needs, once per process).
pub fn module_files(held: &Held, name: &str, search: &dyn Fn() -> Vec<PathBuf>) -> Result<Files> {
    let corrupt = |m: String| Error::Corrupt(format!("{}: {m}", held.path().display()));
    match held {
        Held::Store(p) => {
            let store =
                store_at(p, search).ok_or_else(|| corrupt("not a readable store".into()))?;
            Ok(Arc::new(store.reader.module_files(name)?.ok_or_else(
                || corrupt(format!("the store holds no module {name}")),
            )?))
        }
        Held::Own(p) => {
            let bytes = crate::map_file(p)?;
            if slean_pack::raw::is_pack(bytes.as_ref()) {
                return pack_files(p, bytes);
            }
            let enc =
                crate::values::of_path(p)?.ok_or_else(|| corrupt("not a .slean store".into()))?;
            let dec = crate::values::decode(&enc)?;
            if dec.modules.len() != 1 {
                return Err(corrupt(format!(
                    "a module's .slean holds one module, not {}",
                    dec.modules.len()
                )));
            }
            Ok(Arc::new(dec.module_files(0)?))
        }
    }
}

/// spec 017 DEC-7: the machine-local region cache: slean's cache's `regions`
/// (`$XDG_CACHE_HOME/slean/regions`, else `~/.cache/slean/regions`: the oracle, xtask's checks and
/// tests keep their own through `XDG_CACHE_HOME`), none without a home it can be made in. A module's
/// regions are kept there under its own content id, written
/// from its `.slean` the first time it is read and mapped from there afterwards (its pages shared
/// between processes, nothing decoded), recorded as validated when written (spec 017 FR22: the
/// compactor's output). Nothing is kept beside a project's files.
pub fn cache_root() -> Option<&'static PathBuf> {
    static R: OnceLock<Option<PathBuf>> = OnceLock::new();
    R.get_or_init(|| {
        let root = cache_dir("regions")?;
        // A cache that cannot be made (a read-only or missing home, a sandbox) is no cache: its
        // modules are decoded in memory rather than filled again for each module read (a
        // store-only toolchain under `HOME=/nonexistent` spun at 600% CPU, each module read
        // decoding the store to fill entries it could not write).
        std::fs::create_dir_all(&root).ok()?;
        Some(root)
    })
    .as_ref()
}

/// Set once a cache entry could not be written: the cache is not filled again in this process,
/// its modules decoded in memory instead (spec 017 FR49).
static UNWRITABLE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// slean's machine-local cache directory `kind` (`regions`: [`cache_root`]'s default; `proofs`:
/// spec 017 FR48's proof-term cache): `$XDG_CACHE_HOME/slean/<kind>`, else
/// `~/.cache/slean/<kind>`; none without a home.
pub fn cache_dir(kind: &str) -> Option<PathBuf> {
    slean_base::cache_dir(kind)
}

/// `b` in lowercase hexadecimal (a cache entry's name: one a module a process imports, so no
/// formatting machinery per byte).
pub(crate) fn hex(b: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(b.len() * 2);
    for &x in b {
        s.push(char::from(DIGITS[usize::from(x >> 4)]));
        s.push(char::from(DIGITS[usize::from(x & 15)]));
    }
    s
}

/// The cache directory of the module with content id `id` (nothing checked on disk).
fn entry_dir(id: &[u8; 16]) -> Option<PathBuf> {
    Some(cache_root()?.join(hex(id)))
}

/// The cache directory of the module with content id `id`, and whether it is complete: its archive
/// opens (spec 017 FR49: an archive cut short or left unwritten, as a crash during a fill can leave
/// one, written without fsync, is not complete and is written again, rather than leaving its
/// module unreadable). Opened and closed: nothing kept open.
fn entry(id: &[u8; 16]) -> Option<(PathBuf, bool)> {
    let dir = entry_dir(id)?;
    let complete = dir.join(slean_olean::archive::FILE_NAME).is_file()
        && slean_olean::archive::Archive::open(&dir).is_some_and(|a| a.content_addressed());
    Some((dir, complete))
}

/// Writes a module's part files into its cache directory as one content-addressed region archive
/// (`.slean-regions`: one file to open, its regions mapped from it at their base addresses; two
/// inodes a module rather than a file a part), under a temporary name renamed into place and
/// announced as written (two processes writing the same entry write the same bytes); the part
/// files an earlier layout left there are removed. `None` when the cache cannot be written.
fn write_entry(dir: &Path, files: &[(&'static str, Vec<u8>)]) -> Option<()> {
    let refs: Vec<(&str, &[u8])> = files.iter().map(|(s, b)| (*s, &b[..])).collect();
    write_entry_refs(dir, &refs)
}

/// [`write_entry`] of borrowed part files.
fn write_entry_refs(dir: &Path, files: &[(&str, &[u8])]) -> Option<()> {
    std::fs::create_dir_all(dir).ok()?;
    let names: Vec<String> = files.iter().map(|(s, _)| format!("m{s}")).collect();
    let regions: Vec<(&str, &[u8])> = names
        .iter()
        .zip(files)
        .map(|(n, (_, b))| (n.as_str(), *b))
        .collect();
    slean_olean::archive::write_content_addressed(dir, &regions).ok()?;
    crate::values::announce_written(&dir.join(slean_olean::archive::FILE_NAME));
    collect_garbage_daily();
    for old in names.iter().map(String::as_str).chain([".complete"]) {
        let _ = std::fs::remove_file(dir.join(old));
    }
    Some(())
}

/// spec 017 DEC-7: the lock under which one process (or thread) at a time fills the region cache
/// from the store (or the module's own `.slean`) of content id `store` (`<cache>/.fill-<id>.lock`, taken, waited for if another process
/// holds it): a build's parallel `lean` workers would otherwise each decode the whole store at
/// once (perf-db: a native `lake build` of Mathlib, 23.6 GB). Released when dropped; none when
/// the cache cannot be written (then each fills alone, as before).
fn fill_lock(store: &[u8; 16]) -> Option<std::fs::File> {
    let root = cache_root()?;
    std::fs::create_dir_all(root).ok()?;
    let f = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(root.join(format!(".fill-{}.lock", hex(store))))
        .ok()?;
    f.lock().ok()?;
    Some(f)
}

/// spec 017 DEC-7: the stem of the module `name`'s cached part files (`<cache>/<id>/m.olean` and
/// the like: `.olean` files as Lean writes them), written from its decoded files when the cache
/// does not hold them yet; from a store, every module decoded with it is written too, the
/// modules' files built and written in parallel (the modules after it are asked for next).
/// `None` when there is no cache, the module has no id, or the cache cannot be written (a
/// read-only home: the module is then read in memory).
pub fn ensure_cached(
    held: &Held,
    name: &str,
    search: &dyn Fn() -> Vec<PathBuf>,
) -> Option<Result<PathBuf>> {
    if UNWRITABLE.load(std::sync::atomic::Ordering::Relaxed) {
        return None;
    }
    let id = module_id(held, name, search)?;
    let dir = entry_dir(&id)?;
    // Complete when its archive opens (opened once a process, the reader then maps the regions
    // from it: no `stat` of its own).
    if slean_olean::archive::shared_existing(dir.as_os_str().as_encoded_bytes())
        .is_some_and(|a| a.content_addressed())
    {
        return Some(Ok(dir.join("m")));
    }
    match held {
        Held::Store(p) => {
            let store = store_at(p, search)?;
            // One process at a time fills the cache from a store; another waits, then maps what
            // it wrote. A lock that cannot be made is a cache that cannot be written (a read-only
            // cache directory, kept as it is): no fill is tried, nothing decoded to be thrown away,
            // the modules read in memory.
            let Some(_lock) = fill_lock(&store.reader.content_id()) else {
                UNWRITABLE.store(true, std::sync::atomic::Ordering::Relaxed);
                return None;
            };
            if entry(&id).is_some_and(|(_, c)| c) {
                return Some(Ok(dir.join("m")));
            }
            let unwritable = std::sync::atomic::AtomicBool::new(false);
            let r = store.reader.for_each_ready(
                name,
                |id| entry(id).is_none_or(|(_, c)| c),
                |_, id, files| {
                    if let Some((d, _)) = entry(&id)
                        && write_entry(&d, &files).is_none()
                    {
                        unwritable.store(true, std::sync::atomic::Ordering::Relaxed);
                    }
                    Ok(())
                },
            );
            if let Err(e) = r {
                return Some(Err(e));
            }
            if unwritable.load(std::sync::atomic::Ordering::Relaxed) {
                UNWRITABLE.store(true, std::sync::atomic::Ordering::Relaxed);
                return None;
            }
        }
        Held::Own(_) => {
            // One thread or process at a time decodes a module's own `.slean` into the cache.
            let _lock = fill_lock(&id);
            if entry(&id).is_some_and(|(_, c)| c) {
                return Some(Ok(dir.join("m")));
            }
            // spec 017 FR28: a cold cache: the import walk fills the modules it discovers next on
            // workers ahead of it.
            slean_olean::prevalidate::note_fill();
            let files = match module_files(held, name, search) {
                Ok(f) => f,
                Err(e) => return Some(Err(e)),
            };
            if write_entry(&dir, &files).is_none() {
                UNWRITABLE.store(true, std::sync::atomic::Ordering::Relaxed);
                return None;
            }
        }
    }
    entry(&id).filter(|(_, c)| *c).map(|(d, _)| Ok(d.join("m")))
}

/// spec 017 FR46: the `.olean` that slean's Rust readers (the users of `slean_olean::closure`:
/// kcheck, `slean-db build`, `slean export`) read for the module `m` (its name's components) in
/// the search-path directory `dir` when `dir` holds it natively ([`find`]): its cached `m.olean`
/// (DEC-2), written there first when needed, its other parts beside it (the IR's included). `None`
/// when `dir` holds it as `.olean` files or not at all; an error when there is no writable cache.
///
/// A module found here has the cache entry as its path, so an encoder that derives a module's
/// package from its path (`values::encode`) would not know it: stores are encoded from `.olean`
/// workspaces, or from the parts themselves (`values::encode_parts`).
pub fn resolve(roots: &[PathBuf], dir: &Path, m: &[String]) -> Option<Result<PathBuf>> {
    let name = m.join(".");
    let search = || roots.to_vec();
    let held = find(dir, &name, &search)?;
    Some(match ensure_cached(&held, &name, &search) {
        Some(stem) => stem.map(|s| PathBuf::from(format!("{}.olean", s.display()))),
        None => Err(Error::Corrupt(format!(
            "{}: module {name} is held natively, and the region cache is not writable \
             ($XDG_CACHE_HOME/slean/regions): slean's Rust readers map such modules from it",
            held.path().display()
        ))),
    })
}

/// spec 017 FR46: the search path over `roots` for slean's Rust readers: modules held in `.slean`
/// files and stores found as `lean` finds them ([`resolve`]; with `SLEAN_OLEAN=1`, a module's `.olean`
/// first).
pub fn search_path(roots: Vec<PathBuf>) -> slean_olean::closure::SearchPath {
    let sp = slean_olean::closure::SearchPath::new(roots.clone());
    sp.with_resolver(Arc::new(
        move |dir: &Path, m: &slean_olean::closure::ModName| {
            resolve(&roots, dir, m).map(|r| r.map_err(|e| e.to_string()))
        },
    ))
}

/// spec 017 FR46: the modules the store of the search-path directory `dir` holds (dotted names,
/// from its module table alone), for those that list a directory's modules (`findAllWithExt`:
/// `leanchecker Mathlib`, the server). None without a store.
pub fn store_modules(dir: &str) -> Vec<String> {
    let store = Path::new(dir).join(STORE_FILE);
    if !slean_base::observe::is_file(&store) {
        return Vec::new();
    }
    match ids_of_path(&store) {
        Ok(Some((_, modules))) => modules.into_iter().map(|(n, _)| n).collect(),
        Ok(None) => Vec::new(),
        Err(e) => {
            eprintln!(
                "slean: {}: {e}; its modules are not listed",
                store.display()
            );
            Vec::new()
        }
    }
}

/// spec 017 DEC-7: fills the region cache with every module of the store at `path` (its delta
/// base found among `search`'s stores), as the first `lean` to import them would, but in a process
/// of its own: what a store's installer runs (the CDN's, the toolchain's), so that no import pays
/// for it, the decoded store freed when it ends. Returns how many modules it wrote (none: all
/// were cached); an error when there is no writable cache.
pub fn fill_cache(path: &Path, search: &dyn Fn() -> Vec<PathBuf>) -> Result<usize> {
    let store = store_at(path, search)
        .ok_or_else(|| Error::Corrupt(format!("{}: not a readable store", path.display())))?;
    if store.reader.names().is_empty() {
        return Ok(0);
    }
    if cache_root().is_none() {
        return Err(Error::Corrupt(
            "no region cache (no writable cache directory)".into(),
        ));
    }
    let _lock = fill_lock(&store.reader.content_id());
    let written = std::sync::atomic::AtomicUsize::new(0);
    let unwritable = std::sync::atomic::AtomicBool::new(false);
    store.reader.for_each_module(
        |id| entry(id).is_none_or(|(_, c)| c),
        |_, id, files| {
            match entry(&id).map(|(d, _)| write_entry(&d, &files)) {
                Some(Some(())) => {
                    written.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                }
                _ => unwritable.store(true, std::sync::atomic::Ordering::Relaxed),
            }
            Ok(())
        },
    )?;
    if unwritable.load(std::sync::atomic::Ordering::Relaxed) {
        return Err(Error::Corrupt("the region cache is not writable".into()));
    }
    Ok(written.into_inner())
}

type PartHashes = HashMap<String, Vec<(&'static str, u64)>>;

/// spec 017 FR45: the Lake hash of each part file of the module `name` where it is held natively
/// (`(suffix, hash)` per part, as Lake's traces record them: `computeBinFileHash`), read from the
/// store's or the module's own file's tables, nothing decoded (each file's read once per
/// process); `None` when the file records none (written before they were) or does not hold it.
pub fn part_hashes(held: &Held, name: &str) -> Option<Vec<(&'static str, u64)>> {
    let read = |path: &Path| {
        crate::values::part_hashes_of_path(path)
            .ok()
            .flatten()
            .map(|v| Arc::new(v.into_iter().collect::<PartHashes>()))
    };
    match held {
        // A store's, read once per version of its file (perf-daemon: a store replaced under a
        // long-lived process gave its old hashes).
        Held::Store(p) => {
            let (_, hashes) = slot(p);
            hashes.get_or_init(|| read(p)).as_ref()?.get(name).cloned()
        }
        // A module's own `.slean`, read each time: every rebuild of the module rewrites it. A module
        // pack (`lean -o M.slean`, spec 017 FR50) records its one module's.
        Held::Own(p) => match module_pack_part_hashes(p) {
            Some(h) => Some(h),
            None => read(p)?.get(name).cloned(),
        },
    }
}

/// spec 017 FR50: the part hashes the module pack at `path` records (`None`: not a module pack, or
/// one written before they were), read from its header and that section alone.
fn module_pack_part_hashes(path: &Path) -> Option<Vec<(&'static str, u64)>> {
    let mut magic = [0u8; 16];
    std::fs::File::open(path)
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut magic))
        .ok()?;
    if !slean_pack::raw::is_pack(&magic) || magic[12] != slean_pack::format::Profile::Module as u8 {
        return None;
    }
    let pack = slean_pack::adapter::open_mapped(path)?;
    let section = slean_pack::adapter::part_hashes(&pack)?;
    crate::values::parse_part_hashes_record(section).ok()
}

/// spec 017 FR49: puts a module's part files, as its writer has them (`lean -o M.slean`: the
/// regions it just saved), in the region cache under its content id `id`, unless the cache holds
/// it already: the modules that import it then map it at once, nothing decoded (a native build's
/// modules each read by their importers right after they are built). `false` when there is no
/// cache or it cannot be written (an importer then fills it as usual).
pub fn cache_module(id: &[u8; 16], parts: &[(String, Vec<u8>)]) -> bool {
    let Some((dir, complete)) = entry(id) else {
        return false;
    };
    if complete {
        return true;
    }
    let known = |s: &str| {
        crate::values::DATA_SUFFIXES
            .iter()
            .chain(crate::values::IR_SUFFIXES.iter())
            .any(|k| *k == s)
    };
    if !parts.iter().all(|(s, _)| known(s)) {
        return false;
    }
    let refs: Vec<(&str, &[u8])> = parts.iter().map(|(s, b)| (s.as_str(), &b[..])).collect();
    let _lock = fill_lock(id);
    entry(id).is_some_and(|(_, c)| c) || write_entry_refs(&dir, &refs).is_some()
}

/// spec 017 FR49 (DEC-2: an ephemeral cache, rebuilt when evicted): how many days a region cache
/// entry is kept unused (`SLEAN_TUNE=region-cache-days`, default 30; 0 keeps every entry).
pub fn retention_days() -> u64 {
    slean_base::tune("region-cache-days").unwrap_or(30)
}

/// spec 017 FR49: the most bytes of archives the region cache keeps (`SLEAN_TUNE=region-cache-max-gb`
/// gibibytes, default its share of `cache-max-gb`; 0 sets no bound): a native build writes an
/// entry for every module it builds, each edit a new one, faster than they age out.
pub fn max_bytes() -> u64 {
    slean_base::tune::<u64>("region-cache-max-gb").map_or_else(
        || slean_base::lru::budget("regions"),
        |g| g.saturating_mul(1 << 30),
    )
}

/// spec 017 FR49: removes the region cache's entries neither used nor written for `days` days (the
/// access time of an entry's archive, which the kernel moves on use at most daily under
/// `relatime`, and its modification time, both older), then, while its archives hold more than
/// `max_bytes`, the least recently used entries until they hold nine tenths of it; also the fill
/// locks unused for `days`, and what an interrupted collection left. Returns how many entries it
/// removed (0 for `days` or `max_bytes`: no bound of that kind). A process that has an entry's
/// regions mapped keeps them; the next to ask for it fills it again.
pub fn collect_garbage(days: u64, max_bytes: u64) -> usize {
    let Some(root) = cache_root() else {
        return 0;
    };
    let horizon = std::time::SystemTime::now()
        .checked_sub(std::time::Duration::from_secs(days.saturating_mul(86_400)))
        .filter(|_| days > 0);
    let old = |m: &std::fs::Metadata| {
        horizon
            .is_some_and(|h| m.accessed().is_ok_and(|t| t < h) && m.modified().is_ok_and(|t| t < h))
    };
    let Ok(dir) = std::fs::read_dir(root) else {
        return 0;
    };
    let mut removed = 0;
    // Out of sight at once (one rename), then removed.
    let mut remove = |path: &Path| {
        let trash = root.join(format!(".trash-{}-{removed}", std::process::id()));
        let ok = std::fs::rename(path, &trash).is_ok();
        if ok {
            let _ = std::fs::remove_dir_all(&trash);
            removed += 1;
        }
        ok
    };
    // The entries kept: when last used, their archive's size, where.
    let mut kept: Vec<(std::time::SystemTime, u64, PathBuf)> = Vec::new();
    for e in dir.flatten() {
        let (name, path) = (e.file_name(), e.path());
        let name = name.to_string_lossy();
        if name.len() == 32 && name.bytes().all(|b| b.is_ascii_hexdigit()) && is_entry(&path) {
            // An entry: its archive's times, or its directory's when it holds none.
            let archive = std::fs::metadata(path.join(slean_olean::archive::FILE_NAME));
            let size = archive.as_ref().map_or(0, |m| m.len());
            let Ok(meta) = archive.or_else(|_| std::fs::metadata(&path)) else {
                continue;
            };
            if old(&meta) {
                remove(&path);
            } else {
                let used = meta.accessed().or_else(|_| meta.modified());
                kept.push((used.unwrap_or(std::time::UNIX_EPOCH), size, path));
            }
        } else if name.starts_with(".fill-") && name.ends_with(".lock") {
            if std::fs::metadata(&path).is_ok_and(|m| old(&m)) {
                let _ = std::fs::remove_file(&path);
            }
        } else if name.starts_with(".trash-") {
            let _ = std::fs::remove_dir_all(&path);
        }
    }
    let mut total: u64 = kept.iter().map(|k| k.1).sum();
    if max_bytes > 0 && total > max_bytes {
        kept.sort_by_key(|k| k.0);
        for (_, size, path) in &kept {
            if total <= max_bytes / 10 * 9 {
                break;
            }
            if remove(path) {
                total -= size;
            }
        }
    }
    removed
}

/// Whether the directory `dir` holds only what a cache entry holds (its archive, the part files of
/// the layout before it, their marker, a writer's temporary file): a collection never removes
/// anything else, whatever the cache's root is set to.
fn is_entry(dir: &Path) -> bool {
    std::fs::read_dir(dir).is_ok_and(|d| {
        d.flatten().all(|f| {
            let n = f.file_name();
            let n = n.to_string_lossy();
            n == slean_olean::archive::FILE_NAME
                || n == ".complete"
                || n.starts_with("m.")
                || n.starts_with("tmp.")
                || n.starts_with(".slean-regions.tmp")
        })
    })
}

/// [`collect_garbage`] at most once an hour for the whole machine (`<cache>/.gc`, written when a
/// collection starts), on a thread of its own, once a process has written to the cache.
fn collect_garbage_daily() {
    static ONCE: OnceLock<()> = OnceLock::new();
    ONCE.get_or_init(|| {
        let (days, max) = (retention_days(), max_bytes());
        let Some(root) = cache_root().filter(|_| days > 0 || max > 0) else {
            return;
        };
        let stamp = root.join(".gc");
        let due = std::fs::metadata(&stamp)
            .and_then(|m| m.modified())
            .map_or(true, |t| {
                t.elapsed()
                    .is_ok_and(|e| e > std::time::Duration::from_secs(3_600))
            });
        if due && std::fs::write(&stamp, b"").is_ok() {
            std::thread::spawn(move || collect_garbage(days, max));
        }
    });
}

/// spec 017 FR47: with `SLEAN_LOG=region-stats[=<file>]`, writes one line to its log,
/// `regions <mapped> <resident>`: how many bytes of the region cache's archives this process maps,
/// and how many of them are resident (`/proc/self/smaps`: the `Size` and `Rss` of each mapping of a
/// cache entry's `.slean-regions`). An import maps a module's regions whole and reads what it
/// needs: the proofs it does not ask for stay on disk. Nothing where `/proc` is not (Darwin).
pub fn write_region_stats() {
    let Some(out) = slean_base::log("region-stats") else {
        return;
    };
    let (Some(root), Ok(smaps)) = (cache_root(), std::fs::read_to_string("/proc/self/smaps"))
    else {
        return;
    };
    let root = root.to_string_lossy().into_owned();
    let (mut mapped, mut resident, mut ours) = (0u64, 0u64, false);
    for line in smaps.lines() {
        let mut words = line.split_whitespace();
        let Some(first) = words.next() else {
            continue;
        };
        if !first.ends_with(':') {
            // A mapping: `start-end perms offset dev inode [path]`.
            let path = words.nth(4).unwrap_or("");
            ours = path.starts_with(root.as_str()) && path.ends_with("/.slean-regions");
            continue;
        }
        let kb = words
            .next()
            .and_then(|v| v.parse::<u64>().ok())
            .unwrap_or(0)
            * 1024;
        match first {
            "Size:" if ours => mapped += kb,
            "Rss:" if ours => resident += kb,
            _ => {}
        }
    }
    out.write(&format!("regions {mapped} {resident}\n"));
}

/// spec 017 DEC-9: a module pack's part files (what `lean -o M.slean` writes), written back as Lean
/// writes them (slean-pack's stock adapter).
fn pack_files(p: &Path, bytes: crate::Bytes) -> Result<Files> {
    let corrupt = |m: String| Error::Corrupt(format!("{}: {m}", p.display()));
    let pack = slean_pack::raw::Pack::open(Arc::new(bytes)).map_err(|e| corrupt(e.to_string()))?;
    let files = slean_pack::adapter::module_files(&pack).map_err(|e| corrupt(e.to_string()))?;
    files
        .into_iter()
        .map(|(info, b)| {
            let suffix = slean_pack::adapter::part_suffix(info.level)
                .ok_or_else(|| corrupt(format!("a part of level {}", info.level)))?;
            Ok((suffix, b))
        })
        .collect::<Result<Vec<_>>>()
        .map(Arc::new)
}
