//! spec 044 FR22: what an import knows of the files it reads: the names in the directories of its
//! modules (whether a module's loose parts or its own pack exist), the identities and headers of
//! the module and package packs, the package packs of a search-path directory. An import asks the
//! file system once and shares the answer with its other threads, and with the imports of other
//! sessions that began before it was asked. Before this, every session of a lake worker read the
//! headers, listings and metadata of its whole import closure again, on each thread its import
//! ran on: about 16,000 `statx` and 7,700 `open`s for a Mathlib module (Dec 19), and with many
//! sessions in one process the file system's locks turned them into its system time.
//!
//! An import reads files that are complete when it starts (Lake builds a module after the modules
//! it imports), so what it saw holds while it runs. The next import asks again, everything: each
//! directory listed, each file's identity taken. (A directory's identity once answered for its
//! listing and for its files' identities, for every later import of the process. A file rewritten in
//! place changes no directory, and one renamed in within the tick of the clock the listing was made
//! in leaves its time as it was: a process went on with the modules there before, Dec 21.) What a
//! file holds, its header and its mapping, is kept while its identity is the same. Under a
//! search-path directory, a directory its parent lacks is not asked of the file system at all: one
//! listing of an installed package's `lib/lean`, holding only its package pack, answers for every
//! module of it. A thread outside any import asks every time.
//!
//! What a file's import saw stays for the parts of its modules that are read later (code, proofs,
//! the entries of an extension): they must be those of the files it read. It answers nothing else
//! once the import is made: a program running in the file that asks the search path for a module
//! gets what is there then ([`current`]), as Lean's does, a module it has just built included.

use rustc_hash::{FxHashMap, FxHashSet};
use slean_base::sync::{Arc, Mutex, RwLock};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

/// What tells a file replaced or rewritten since it was read: its device, inode, size and the time
/// of its last change on Unix (`st_ctime`: a copy that keeps modification times sets an old one),
/// its size and modification time elsewhere.
pub type FileIdentity = (u64, u64, u64, Option<std::time::SystemTime>);

/// The [`FileIdentity`] in `meta`.
pub fn identity_of(meta: &std::fs::Metadata) -> FileIdentity {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        let since = u64::try_from(meta.ctime())
            .ok()
            .map(|s| std::time::Duration::new(s, meta.ctime_nsec() as u32));
        let changed = since.and_then(|d| std::time::UNIX_EPOCH.checked_add(d));
        (meta.dev(), meta.ino(), meta.len(), changed)
    }
    #[cfg(not(unix))]
    (0, 0, meta.len(), meta.modified().ok())
}

/// Monotonic process-wide import clock bumped whenever any session begins an import
/// ([`begin_import_in`]) or requests a recheck ([`recheck`]). What was asked of the file system at
/// clock `checked_at` answers every import whose
/// `since <= checked_at`: concurrent in-process sessions share it without
/// invalidating each other or taking write locks.
static IMPORT_CLOCK: AtomicU64 = AtomicU64::new(0);

/// The number of directories [`dir`] listed, for the tests.
static DIR_READS: AtomicU64 = AtomicU64::new(0);

/// The number of directories the process's imports listed.
pub fn dir_read_count() -> u64 {
    DIR_READS.load(Ordering::Relaxed)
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
    /// How many of its imports run now.
    running: AtomicU64,
    roots: Mutex<(u64, Arc<Vec<PathBuf>>)>,
}

static IMPORTS: lean_obj::session::SessionLocal<Imports> = lean_obj::session::SessionLocal::new();

/// spec 044 FR8: resolves relative paths against the session cwd and maps `""` to `"."`.
pub(crate) fn resolve_path<'a>(p: &'a Path) -> std::borrow::Cow<'a, Path> {
    let p = if p.as_os_str().is_empty() {
        Path::new(".")
    } else {
        p
    };
    if !p.is_absolute()
        && let Some(r) = slean_rt::session::resolve(p)
    {
        return std::borrow::Cow::Owned(r);
    }
    std::borrow::Cow::Borrowed(p)
}

/// An import begins on the calling thread, finding its modules in `roots`.
pub fn begin_import_in(roots: Vec<PathBuf>) {
    static READER: crate::sync::Once = crate::sync::Once::new();
    READER.call_once(|| slean_olean_abi::reader::set_identity(reader_identity));
    let roots = roots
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

/// An import of the calling thread's session, which runs until this is dropped.
#[must_use]
pub struct Running(());

impl Drop for Running {
    fn drop(&mut self) {
        IMPORTS.with(|i| i.running.fetch_sub(1, Ordering::AcqRel));
    }
}

/// [`begin_import_in`] the search path (`Lean.searchPathRef`): an import that runs as long as the
/// value is held.
pub fn begin_import() -> Running {
    let roots = crate::data::util::path::search_path_dirs();
    begin_import_in(roots.into_iter().map(PathBuf::from).collect());
    IMPORTS.with(|i| i.running.fetch_add(1, Ordering::AcqRel));
    Running(())
}

thread_local! {
    /// Whether this thread asks the file system as a thread outside any import ([`current`]).
    static NO_IMPORT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `ask` answered from the running import's view of the files; from the files as they are now when
/// none of the session's imports runs.
pub fn current<R>(ask: impl FnOnce() -> R) -> R {
    if IMPORTS.with(|i| i.running.load(Ordering::Acquire)) > 0 {
        return ask();
    }
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            NO_IMPORT.with(|a| a.set(self.0));
        }
    }
    let _restore = Restore(NO_IMPORT.with(|a| a.replace(true)));
    ask()
}

/// The import the calling thread works for, `None` before its session's (or process's) first, and
/// in [`current`].
fn epoch() -> Option<Epoch> {
    if NO_IMPORT.with(|a| a.get()) {
        return None;
    }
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

/// A directory as asked of the file system at the [`IMPORT_CLOCK`] `checked_at`: whether there is
/// one, and its names (a link to nothing is none, as `pathExists` says), `None` when it cannot be
/// listed (no such directory, or one that may be entered and not read).
struct Dir {
    checked_at: u64,
    there: bool,
    names: Option<FxHashSet<u128>>,
}

impl Dir {
    /// Whether the directory holds `path`, named `name` in it.
    fn holds(&self, name: &OsStr, path: &Path) -> bool {
        match &self.names {
            Some(names) => names.contains(&name_key(name)),
            None => self.there && path.exists(),
        }
    }
}

static DIRS: Facts<Arc<Dir>> = Facts::new();

/// The directory `d` as import `e` sees it: listed once an import.
fn dir(d: &Path, e: Epoch) -> Arc<Dir> {
    let d = resolve_path(d);
    let d = d.as_ref();
    if let Some(h) = DIRS.get(d)
        && h.checked_at >= e.since
    {
        return h;
    }
    let mut checked_at = IMPORT_CLOCK.load(Ordering::Acquire);
    let mut absent = false;
    // under a search-path directory, a directory its parent lacks is not there
    if let (Some(parent), Some(name)) = (d.parent(), d.file_name())
        && !parent.as_os_str().is_empty()
        && roots(e)
            .iter()
            .any(|r| !r.as_os_str().is_empty() && parent.starts_with(r))
    {
        let p = dir(parent, e);
        if !p.holds(name, d) {
            checked_at = p.checked_at;
            absent = true;
        }
    }
    let names: Option<FxHashSet<u128>> = if absent {
        None
    } else {
        DIR_READS.fetch_add(1, Ordering::Relaxed);
        let there = |e: &std::fs::DirEntry| {
            !e.file_type().is_ok_and(|t| t.is_symlink()) || e.path().exists()
        };
        std::fs::read_dir(d).ok().map(|rd| {
            let names = rd.flatten().filter(there);
            names.map(|e| name_key(&e.file_name())).collect()
        })
    };
    let seen = Arc::new(Dir {
        checked_at,
        there: names.is_some() || !absent && d.is_dir(),
        names,
    });
    DIRS.put(d, seen.clone());
    seen
}

/// Whether `path` is a directory (following symbolic links): from [`DIRS`] within an import.
pub fn is_dir(path: &Path) -> bool {
    let path = resolve_path(path);
    let Some(e) = epoch() else {
        return path.is_dir();
    };
    dir(&path, e).there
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
        (Some(d), Some(name)) => dir(d, e).holds(name, &path),
        _ => path.exists(),
    }
}

/// The identity of the file at `path` (following symbolic links), or `None` when there is none:
/// asked of the file system once an import.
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
    known(&STAMP_FILES, path, |path| {
        std::fs::metadata(path).ok().map(|m| identity_of(&m))
    })
}

/// The files' identities for [`stamp`].
static STAMP_FILES: Facts<(u64, FileIdentity)> = Facts::new();

/// The region files' identities for [`file_id`].
static FILE_IDS: Facts<(u64, slean_olean::archive::FileId)> = Facts::new();

/// The identity of the file at `path` as a region read records one (`FileId`: size, times, device,
/// inode; following symbolic links), or `None` when there is none: within an import, asked of the
/// file system once an import, as [`stamp`]. The region reader asks it of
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

/// What `ask` says of the file at `path`, kept in `facts` with the import clock then: asked once an
/// import. (Its directory's identity does not tell it for later ones: a file rewritten in place,
/// by a copy over it, leaves its directory as it was, and a process kept its import of the file
/// there before for as long as it lived.)
fn known<T: Clone>(
    facts: &Facts<(u64, T)>,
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
    if !dir(d, e).holds(name, path) {
        return None;
    }
    if let Some((at, v)) = facts.get(path)
        && at >= e.since
    {
        return Some(v);
    }
    let at = IMPORT_CLOCK.load(Ordering::Acquire);
    let v = ask(path)?;
    facts.put(path, (at, v.clone()));
    Some(v)
}

/// Re-stats `path` directly and refreshes [`stamp`]'s and [`file_id`]'s answers for the current
/// import. Used when an in-place slot write (such as `lake_traces::fill_pack`) grew a pack file.
pub fn refresh_stamp(path: &Path) -> Option<FileIdentity> {
    let path = resolve_path(path);
    let path = path.as_ref();
    let at = IMPORT_CLOCK.load(Ordering::Acquire);
    let meta = std::fs::metadata(path).ok()?;
    let id = identity_of(&meta);
    STAMP_FILES.put(path, (at, id));
    FILE_IDS.put(path, (at, slean_olean::archive::FileId::of_metadata(&meta)));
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

/// What `make` computes for `path` from what the calling thread's import sees of the file system
/// (and whether to keep it: a passing failure is computed again next time): once an import, and
/// every time for a thread outside any.
pub(crate) fn once_an_import<V: Clone>(
    facts: &Facts<(u64, V)>,
    path: &Path,
    make: impl FnOnce() -> (V, bool),
) -> V {
    let path = resolve_path(path);
    let path = path.as_ref();
    let Some(e) = epoch() else {
        return make().0;
    };
    if let Some((at, v)) = facts.get(path)
        && at >= e.since
    {
        return v;
    }
    let (v, keep) = make();
    if keep {
        // (as old as this import: what it was made from may be)
        facts.put(path, (e.since, v.clone()));
    }
    v
}
