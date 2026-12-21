//! spec 044 FR22: what an import knows of the files it reads: the names in the directories of its
//! modules (whether a module's loose parts or its own pack exist), the identities and headers of
//! the module and package packs, the package packs of a search-path directory. An import asks the
//! file system once and shares the answer with its other threads and, while the file or directory
//! is unchanged, with the imports after it in the process. Before this, every session of a lake
//! worker read the headers, listings and metadata of its whole import closure again, on each
//! thread its import ran on: about 16,000 `statx` and 7,700 `open`s for a Mathlib module
//! (Dec 19), and with many sessions in one process the file system's locks turned them into its
//! system time.
//!
//! An import reads files that are complete when it starts (Lake builds a module after the modules
//! it imports), so what it saw holds while it runs, and the next import checks again: a module
//! rebuilt, a file written or a package pack installed between two imports is seen by the second.
//! Each directory an import reads is checked once (its identity: a file renamed into it or out of
//! it changes it), not each file: a pack is written under another name and renamed into place, or
//! grown in place by `fill_pack`/`fill_slot` (sections past the content id), which a read beyond
//! the mapping catches (`Truncated`: re-stat and remap). Under a search-path directory, a directory
//! its parent lacks is not asked
//! of the file system at all: one listing of an installed package's `lib/lean`, holding only its
//! package pack, answers for every module of it. A thread outside any import asks every time.

use rustc_hash::{FxHashMap, FxHashSet};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, RwLock};

/// What tells a file replaced since it was read: its device, inode, size and modification time
/// on Unix, its size and modification time elsewhere.
pub type FileIdentity = (u64, u64, u64, Option<std::time::SystemTime>);

/// The [`FileIdentity`] in `meta`.
pub fn identity_of(meta: &std::fs::Metadata) -> FileIdentity {
    #[cfg(unix)]
    let (dev, ino) = {
        use std::os::unix::fs::MetadataExt as _;
        (meta.dev(), meta.ino())
    };
    #[cfg(not(unix))]
    let (dev, ino) = (0, 0);
    (dev, ino, meta.len(), meta.modified().ok())
}

/// Monotonic process-wide import clock bumped whenever any session begins an import
/// ([`begin_import_in`]) or requests a recheck ([`recheck`]). A directory or dir-derived fact
/// verified against the file system at clock `checked_at` satisfies every import whose
/// `since <= checked_at` — so concurrent in-process sessions share one cached snapshot without
/// invalidating each other or taking write locks.
static IMPORT_CLOCK: AtomicU64 = AtomicU64::new(0);

/// Number of `std::fs::metadata` calls performed by [`dir`], for concurrency/regression tests.
static DIR_STATS: AtomicU64 = AtomicU64::new(0);

/// Total directory `metadata` syscalls made by `fs_view::dir` in this process.
pub fn dir_stat_count() -> u64 {
    DIR_STATS.load(Ordering::Relaxed)
}

/// The import clock a session's current import started at (`since > 0`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Epoch {
    since: u64,
}

/// A session's (or the process's) imports: the [`IMPORT_CLOCK`] value of its current import, and
/// that import's search-path directories.
#[derive(Default)]
struct Imports {
    since: AtomicU64,
    roots: Mutex<(u64, Arc<Vec<PathBuf>>)>,
}

static IMPORTS: lean_obj::session::SessionLocal<Imports> = lean_obj::session::SessionLocal::new();

/// spec 044 FR8: resolves a relative path against the bound session's working directory when one
/// is set, and maps an empty directory path `""` (e.g. a bare filename's `parent()` or an empty
/// `LEAN_PATH` entry) to `"."`, so `fs_view` observes the same directory as `slean_rt::io` and
/// never calls `metadata("")` (`ENOENT`) or aliases relative paths across sessions.
pub(crate) fn resolve_path<'a>(p: &'a Path) -> std::borrow::Cow<'a, Path> {
    let p = if p.as_os_str().is_empty() {
        Path::new(".")
    } else {
        p
    };
    if p.is_absolute() {
        return std::borrow::Cow::Borrowed(p);
    }
    match slean_rt::session::resolve(p) {
        Some(r) => std::borrow::Cow::Owned(r),
        None => std::borrow::Cow::Borrowed(p),
    }
}

/// An import begins on the calling thread, finding its modules in the search-path directories
/// `roots`: the facts its session (or its process) saw before are checked again when it asks.
pub fn begin_import_in(roots: Vec<PathBuf>) {
    static READER: std::sync::Once = std::sync::Once::new();
    READER.call_once(|| slean_olean_abi::reader::set_identity(reader_identity));
    // Drop empty entries (e.g. trailing `:` in `LEAN_PATH="dir:"`): `Path::starts_with("")` is
    // true for every path, which would recurse `dir` up into `parent == ""` (`ENOENT`).
    let roots: Vec<PathBuf> = roots
        .into_iter()
        .filter(|r| !r.as_os_str().is_empty())
        .map(|r| resolve_path(&r).into_owned())
        .collect();
    let n = IMPORT_CLOCK.fetch_add(1, Ordering::AcqRel) + 1;
    IMPORTS.with(|i| {
        let mut r = i.roots.lock().unwrap_or_else(|e| e.into_inner());
        i.since.store(n, Ordering::Release);
        *r = (n, Arc::new(roots));
    });
}

/// spec 017 DEC-13: the calling thread's import (its session's) asks the file system again from
/// now on, as the next import would, its search-path directories kept: a file it saw is gone,
/// another process having compacted a module pack into its directory's package pack (the package
/// pack renamed into place, then the module pack deleted). Nothing to do outside an import.
pub fn recheck() {
    IMPORTS.with(|i| {
        if i.since.load(Ordering::Acquire) == 0 {
            return;
        }
        let mut r = i.roots.lock().unwrap_or_else(|e| e.into_inner());
        let n = IMPORT_CLOCK.fetch_add(1, Ordering::AcqRel) + 1;
        i.since.store(n, Ordering::Release);
        r.0 = n;
    });
}

/// [`begin_import_in`] the search path (`Lean.searchPathRef`).
pub fn begin_import() {
    let roots = crate::data::util::path::search_path_dirs();
    begin_import_in(roots.into_iter().map(PathBuf::from).collect());
}

/// The import the calling thread works for, `None` before its session's (or process's) first.
fn epoch() -> Option<Epoch> {
    let since = IMPORTS.with(|i| i.since.load(Ordering::Acquire));
    (since != 0).then_some(Epoch { since })
}

/// The calling thread's current import clock, if inside an import.
pub(crate) fn current_epoch() -> Option<u64> {
    epoch().map(|e| e.since)
}

/// The search-path directories of import `e` (none once another began).
fn roots(e: Epoch) -> Arc<Vec<PathBuf>> {
    IMPORTS.with(|i| {
        let r = i.roots.lock().unwrap_or_else(|e| e.into_inner());
        if r.0 == e.since {
            r.1.clone()
        } else {
            Arc::default()
        }
    })
}

/// How many shards a [`Facts`] map has.
const SHARDS: usize = 64;

/// A path's key in a [`Facts`] map, and a name's in a directory's listing ([`Dir`]): a 128-bit
/// hash of its bytes (`slean_olean::archive::path_key`). A map keeps no copy of each path, and
/// finding one hashes its bytes once, with no SipHash over its components (Mathlib's loose files:
/// 55,625 region files, each path's facts in several maps).
fn key(path: &Path) -> u128 {
    slean_olean::archive::path_key(path.as_os_str().as_encoded_bytes())
}

/// [`key`] of a directory entry's name.
fn name_key(name: &OsStr) -> u128 {
    slean_olean::archive::path_key(name.as_encoded_bytes())
}

/// A process-wide map from paths, in shards, so that the threads of many sessions seldom wait on
/// one another.
pub(crate) struct Facts<V> {
    shards: [RwLock<Option<FxHashMap<u128, V>>>; SHARDS],
}

impl<V: Clone> Facts<V> {
    pub(crate) const fn new() -> Self {
        Facts {
            shards: [const { RwLock::new(None) }; SHARDS],
        }
    }

    fn shard(&self, k: u128) -> &RwLock<Option<FxHashMap<u128, V>>> {
        &self.shards[(k >> 64) as usize % SHARDS]
    }

    /// What the map holds for `path`.
    pub(crate) fn get(&self, path: &Path) -> Option<V> {
        let k = key(path);
        let shard = self.shard(k).read().unwrap_or_else(|e| e.into_inner());
        shard.as_ref()?.get(&k).cloned()
    }

    /// Makes `v` what the map holds for `path`.
    pub(crate) fn put(&self, path: &Path, v: V) {
        let k = key(path);
        let mut shard = self.shard(k).write().unwrap_or_else(|e| e.into_inner());
        shard.get_or_insert_with(FxHashMap::default).insert(k, v);
    }
}

/// A directory as verified at [`IMPORT_CLOCK`] `checked_at`: its identity and its names
/// (`None`: no such directory). Stored behind `Arc` with an atomic `checked_at` so concurrent
/// sessions sharing an unchanged directory advance `checked_at` without taking a write lock.
struct Dir {
    checked_at: AtomicU64,
    identity: Option<FileIdentity>,
    names: Option<Arc<FxHashSet<u128>>>,
}

static DIRS: Facts<Arc<Dir>> = Facts::new();

/// The directory `d` as import `e` sees it: listed again only when its identity changed, and
/// verified against the file system at most once per [`IMPORT_CLOCK`] advance.
fn dir(d: &Path, e: Epoch) -> Arc<Dir> {
    let d = resolve_path(d);
    let d = d.as_ref();
    let held = DIRS.get(d);
    if let Some(h) = &held
        && h.checked_at.load(Ordering::Acquire) >= e.since
    {
        return h.clone();
    }
    // Capture the clock BEFORE any file-system probe so an import started concurrently after a
    // subsequent file write has `since > now` and will never observe a stale `checked_at`.
    let now = IMPORT_CLOCK.load(Ordering::Acquire);
    // under a search-path directory, a directory its parent lacks is not there
    if let (Some(parent), Some(name)) = (d.parent(), d.file_name())
        && !parent.as_os_str().is_empty()
        && roots(e)
            .iter()
            .any(|r| !r.as_os_str().is_empty() && parent.starts_with(r))
    {
        let p = dir(parent, e);
        if !p
            .names
            .as_ref()
            .is_some_and(|n| n.contains(&name_key(name)))
        {
            let checked = p.checked_at.load(Ordering::Acquire);
            if let Some(h) = &held
                && h.identity.is_none()
                && h.names.is_none()
            {
                h.checked_at.fetch_max(checked, Ordering::Release);
                return h.clone();
            }
            let none = Arc::new(Dir {
                checked_at: AtomicU64::new(checked),
                identity: None,
                names: None,
            });
            DIRS.put(d, none.clone());
            return none;
        }
    }
    DIR_STATS.fetch_add(1, Ordering::Relaxed);
    let identity = std::fs::metadata(d)
        .ok()
        .filter(|m| m.is_dir())
        .map(|m| identity_of(&m));
    if let Some(h) = &held
        && h.identity == identity
    {
        h.checked_at.fetch_max(now, Ordering::Release);
        return h.clone();
    }
    let names = identity.and_then(|_| {
        std::fs::read_dir(d)
            .ok()
            .map(|rd| Arc::new(rd.flatten().map(|e| name_key(&e.file_name())).collect()))
    });
    let seen = Arc::new(Dir {
        checked_at: AtomicU64::new(now),
        identity,
        names,
    });
    DIRS.put(d, seen.clone());
    seen
}

/// Directory `d`'s cached `(checked_at, identity)` within the current import, or `None` outside an
/// import.
pub(crate) fn dir_identity(d: &Path) -> Option<(u64, Option<FileIdentity>)> {
    let e = epoch()?;
    let seen = dir(d, e);
    Some((seen.checked_at.load(Ordering::Acquire), seen.identity))
}

/// Whether `path` is a directory (following symbolic links): from [`DIRS`] within an import.
pub fn is_dir(path: &Path) -> bool {
    let path = resolve_path(path);
    let Some(e) = epoch() else {
        return path.is_dir();
    };
    dir(&path, e).identity.is_some()
}

/// Whether the file system (or the process-local in-memory build store, spec 017 DEC-13) has
/// `path` (following symbolic links): from its directory's names within an import.
pub fn exists(path: &Path) -> bool {
    if slean_pack::mem_store::is_enabled() && slean_pack::mem_store::global().contains_path(path) {
        return true;
    }
    let path = resolve_path(path);
    let Some(e) = epoch() else {
        return path.exists();
    };
    match (path.parent(), path.file_name()) {
        (Some(d), Some(name)) => dir(d, e)
            .names
            .as_ref()
            .is_some_and(|n| n.contains(&name_key(name))),
        _ => path.exists(),
    }
}

/// The identity of the file at `path` (following symbolic links), or `None` when there is none:
/// within an import, asked of the file system once while its directory is unchanged.
pub fn stamp(path: &Path) -> Option<FileIdentity> {
    // spec 017 DEC-13: an in-memory compiled module pack carries a synthetic generation identity
    // (high bit set on `ino`, `dev = 0`) that bumps on every in-RAM recompile without touching disk.
    if slean_pack::mem_store::is_enabled()
        && let Some((generation, pack)) = slean_pack::mem_store::global().get_by_path(path)
    {
        return Some((
            0,
            generation | (1u64 << 63),
            pack.bytes().len() as u64,
            None,
        ));
    }
    // (its directory's identity when it was asked, and its own)
    known(&STAMP_FILES, path, |path| {
        std::fs::metadata(path).ok().map(|m| identity_of(&m))
    })
}

/// Cached `(parent directory identity, file identity)` pairs for [`stamp`].
static STAMP_FILES: Facts<(FileIdentity, FileIdentity)> = Facts::new();

/// Cached `(parent directory identity, region identity)` pairs for [`file_id`].
static FILE_IDS: Facts<(FileIdentity, slean_olean::archive::FileId)> = Facts::new();

/// The identity of the file at `path` as a region read records one (`FileId`: size, times, device,
/// inode; following symbolic links), or `None` when there is none: within an import, asked of the
/// file system once while its directory is unchanged, as [`stamp`]. The region reader asks it of
/// each region file whose shared region a read would take (spec 011 FR32), an import base of each
/// of its files (spec 044 FR17): a `statx` per file per import before, 6.3 a module for a library
/// of loose parts (`.olean`, `.olean.server`, `.olean.private`, `.ir`, `.ir.sig`).
pub fn file_id(path: &Path) -> Option<slean_olean::archive::FileId> {
    known(&FILE_IDS, path, |path| {
        std::fs::metadata(path)
            .ok()
            .map(|m| slean_olean::archive::FileId::of_metadata(&m))
    })
}

/// What `ask` says of the file at `path`, kept in `facts` with its directory's identity: within an
/// import, asked again only when its directory changed (a file renamed into or out of it).
fn known<T: Clone>(
    facts: &Facts<(FileIdentity, T)>,
    path: &Path,
    ask: impl Fn(&Path) -> Option<T>,
) -> Option<T> {
    let path = resolve_path(path);
    let path = path.as_ref();
    let Some(e) = epoch() else {
        return ask(path);
    };
    let (Some(d), Some(name)) = (path.parent(), path.file_name()) else {
        return ask(path);
    };
    let seen = dir(d, e);
    if !seen
        .names
        .as_ref()
        .is_some_and(|n| n.contains(&name_key(name)))
    {
        return None;
    }
    let d_identity = seen.identity?;
    if let Some((held_d, v)) = facts.get(path)
        && held_d == d_identity
    {
        return Some(v);
    }
    let v = ask(path)?;
    facts.put(path, (d_identity, v.clone()));
    Some(v)
}

/// Re-stats `path` directly and refreshes [`stamp`]'s and [`file_id`]'s cache entries. Used when an
/// in-place slot write (such as `lake_traces::fill_pack`) grew a pack file without changing its
/// parent directory's identity.
pub fn refresh_stamp(path: &Path) -> Option<FileIdentity> {
    let path = resolve_path(path);
    let path = path.as_ref();
    let meta = std::fs::metadata(path).ok()?;
    let id = identity_of(&meta);
    if let Some(d) = path.parent() {
        let d = resolve_path(d);
        if let Ok(dm) = std::fs::metadata(d.as_ref()) {
            let d_identity = identity_of(&dm);
            STAMP_FILES.put(path, (d_identity, id));
            FILE_IDS.put(
                path,
                (d_identity, slean_olean::archive::FileId::of_metadata(&meta)),
            );
        }
    }
    Some(id)
}

/// spec 044 FR22: the region reader's identities of the files it shares regions of come from
/// [`file_id`] (a recorded build's, spec 031 FR106, from the file system: each an event).
fn reader_identity(path: &str) -> Option<slean_olean::archive::FileId> {
    if slean_base::observe::on() {
        slean_olean::archive::FileId::of_path(path.as_bytes())
    } else {
        file_id(Path::new(path))
    }
}

/// What a pack file's header says.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PackHeader {
    /// A package pack's profile rather than a module pack's.
    pub package: bool,
    /// The pack's content id (bytes 48..80), `None` when the file stops before it.
    pub id: Option<[u8; 32]>,
}

/// The header of the pack at `path`, or `None` when it is no pack (or cannot be read): read once
/// while the file is unchanged ([`stamp`]).
pub fn pack_header(path: &Path) -> Option<PackHeader> {
    if slean_pack::mem_store::is_enabled()
        && let Some((_, pack)) = slean_pack::mem_store::global().get_by_path(path)
    {
        return Some(PackHeader {
            package: pack.profile == slean_pack::format::Profile::Package as u8,
            id: Some(pack.content_id),
        });
    }
    let path = resolve_path(path);
    let path = path.as_ref();
    static HEADERS: Facts<(FileIdentity, Option<PackHeader>)> = Facts::new();
    let identity = stamp(path)?;
    if let Some((held, h)) = HEADERS.get(path)
        && held == identity
    {
        return h;
    }
    let h = read_header(path);
    HEADERS.put(path, (identity, h));
    h
}

fn read_header(path: &Path) -> Option<PackHeader> {
    use std::io::Read as _;
    let mut head = [0u8; 80];
    let mut f = std::fs::File::open(path).ok()?;
    let mut n = 0;
    while n < head.len() {
        match f.read(&mut head[n..]) {
            Ok(0) => break,
            Ok(k) => n += k,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(_) => return None,
        }
    }
    if !slean_pack::raw::is_pack(&head[..n]) {
        return None;
    }
    Some(PackHeader {
        package: n >= 16 && head[12] == slean_pack::format::Profile::Package as u8,
        id: (n == head.len()).then(|| head[48..80].try_into().expect("32 bytes")),
    })
}

/// A directory-derived fact cached by [`of_dir`], storing an atomic [`IMPORT_CLOCK`] watermark so
/// concurrent sessions share unchanged directory facts with zero write-lock contention.
pub(crate) struct DirFactEntry<V> {
    checked_at: AtomicU64,
    identity: Option<FileIdentity>,
    value: V,
}

/// The facts [`of_dir`] keeps: by directory, the import clock it was last verified at, its
/// identity then, and the value.
pub(crate) type DirFacts<V> = Facts<Arc<DirFactEntry<V>>>;

/// What `make` computes from the directory `d` (and whether to keep it: a passing failure is
/// computed again next time), kept while the directory is unchanged: checked once per
/// [`IMPORT_CLOCK`] advance, and kept for good by a thread outside any import (the listings a
/// process kept before).
pub(crate) fn of_dir<V: Clone>(
    facts: &DirFacts<V>,
    d: &Path,
    make: impl FnOnce() -> (V, bool),
) -> V {
    let d = resolve_path(d);
    let d = d.as_ref();
    let e = epoch();
    let held = facts.get(d);
    if let Some(h) = &held
        && match e {
            None => true,
            Some(e) => h.checked_at.load(Ordering::Acquire) >= e.since,
        }
    {
        return h.value.clone();
    }
    let (checked_at, identity) = match e {
        Some(e) => {
            let seen = dir(d, e);
            (seen.checked_at.load(Ordering::Acquire), seen.identity)
        }
        None => (0, std::fs::metadata(d).ok().map(|m| identity_of(&m))),
    };
    if let Some(h) = &held
        && h.identity == identity
    {
        if e.is_some() {
            h.checked_at.fetch_max(checked_at, Ordering::Release);
        }
        return h.value.clone();
    }
    let (v, keep) = make();
    if keep {
        facts.put(
            d,
            Arc::new(DirFactEntry {
                checked_at: AtomicU64::new(checked_at),
                identity,
                value: v.clone(),
            }),
        );
    }
    v
}
