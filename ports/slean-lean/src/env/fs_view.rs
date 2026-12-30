//! spec 044 FR22: what an import knows of the files it reads: the names in the directories of its modules (whether a module's loose parts or its own pack exist), the
//! identities and headers of the module and package packs, the package packs of a search-path directory. An import asks the file system once, and shares the answer with its other
//! threads and with the imports of other sessions that began before it was asked (unless they have taken a file since that was seen later: [`is_too_early`]). (Each session of a lake
//! worker once asked for all of it by itself: 16,000 `statx` and 7,700 `open`s for a module of Mathlib.)
//!
//! An import reads files that are complete when it starts (Lake builds a module after the modules it imports), so what it saw holds while it runs. The next import asks again,
//! everything: each directory listed, each file's identity taken. A pack is kept while its file is the same version ([`pack`]). Under a search-path directory, a directory its parent
//! lacks is not asked of the file system at all: one listing of an installed package's `lib/lean`, holding only its package pack, answers for every module of it. A thread outside any
//! import asks every time.
//!
//! What a file's import saw stays for the parts of its modules that are read later (code, proofs, the entries of an extension): they must be those of the files it read. It answers
//! nothing else: a program running in the file, or in its import (`initialize`), that asks the search path for a module gets what is there then ([`now`]), as Lean's does, a module it
//! has just built included.

use slean_base::file::FileId;
use slean_base::hash::table::FxHashSet;
use slean_base::names::Part;
use slean_base::shares::Shares;
use slean_base::sync::{Arc, Mutex, Weak};
use slean_olean_abi::reader::{IMPORT_CLOCK, is_too_early, saw_a_file, takes};
use slean_pack::held::{Is, OnceAnImport, Unread, place};
use slean_pack::raw::Pack;
use std::borrow::Cow;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

/// The number of directories [`dir`] listed, for the tests.
static DIR_READS: AtomicU64 = AtomicU64::new(0);

/// The number of directories the process's imports listed.
pub fn dir_read_count() -> u64 {
    DIR_READS.load(Ordering::Relaxed)
}

/// A session's (or the process's) imports: the [`IMPORT_CLOCK`] value that its current import started at, that import's search-path
/// directories, each with that of its modules' setup files, and what [`package`] was told. What was asked of the file system at one value
/// of the clock answers every import that started then or before, of any session.
#[derive(Default)]
struct Imports {
    since: AtomicU64,
    roots: Mutex<(u64, Arc<Vec<PathBuf>>)>,
    packages: OnceAnImport<Import>,
}

static IMPORTS: lean_obj::session::SessionLocal<Imports> = lean_obj::session::SessionLocal::new();

/// spec 044 FR8: resolves relative paths against the session cwd and maps `""` to `"."`.
pub(crate) fn resolve_path<'a>(p: &'a Path) -> Cow<'a, Path> {
    let p = if p.as_os_str().is_empty() {
        Path::new(".")
    } else {
        p
    };
    if !p.is_absolute()
        && let Some(r) = slean_rt::session::resolve(p)
    {
        return Cow::Owned(r);
    }
    Cow::Borrowed(p)
}

/// An import begins on the calling thread, finding its modules in `roots`.
pub fn begin_import_in(roots: Vec<PathBuf>) {
    // (what a proof is kept under says which files the import read: spec 017 FR48)
    if crate::elab::proof_cache::dir().is_some() {
        slean_olean_abi::reader::ask_each_file();
    }
    // (with the directory of each one's setup files, which are asked about for each module but Lean's own:
    // `slean_pack::held::own_by`)
    let setups = |r: &PathBuf| {
        let lake_s = !slean_base::toolchain::is_in_own_library(r);
        let ir = lake_s.then(|| slean_base::layout::ir_beside(r)).flatten();
        ir.map(|(ir, _)| ir)
    };
    let roots = roots
        .into_iter()
        .filter(|r| !r.as_os_str().is_empty())
        .map(|r| resolve_path(&r).into_owned())
        .flat_map(|r| [setups(&r), Some(r)])
        .flatten()
        .collect();
    IMPORTS.with(|i| {
        let mut r = i.roots.lock().unwrap_or_else(|e| e.into_inner());
        // (counted under the lock: of two threads' imports begun at once, the later one's stays)
        let n = IMPORT_CLOCK.fetch_add(1, Ordering::AcqRel) + 1;
        i.since.store(n, Ordering::Release);
        *r = (n, Arc::new(roots));
    });
}

/// Who reads modules' files, or writes them. Nobody begins an import without saying it ([`begin_import`]), and nobody is given modules by one that hasn't begun ([`Begun`]).
/// `cargo xtask import-doors` is red for a function that calls such a read its own, or the file's, and isn't in the table of proofs/ChangedNames.lean.
///
/// (Until Dec 30, 2026 each of Lean's functions that import said for itself that it reads files which nobody lists. `Lean.Elab.processHeader` and `Lean.Language.Lean.process`
/// didn't, and so a module whose code looks into another one by these stayed as it was when that one had changed.)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Whose {
    /// A program's: Lean code asked for it, and it reads files that nobody lists, which of the search path's directories has a module and what each holds. A run's record says so
    /// (spec 043 FR34), and so does the plan of a `lake build` (spec 031 FR106).
    Programs,
    /// The file's own: its header's import, and the code of Lean's own library that it's given to run. What the run is given for these is compared by itself.
    TheFiles,
    /// slean's own, for no file's run: what a configuration of Lake's imports, a batch of files, the REPL, the language server. (Lake's library is there for
    /// every program: in a file's run it's one of that file's own that has called for it, and its record says so.)
    Sleans,
}

/// An import has begun, and somebody has said whose it is.
#[derive(Clone, Copy)]
pub struct Begun(Whose);

impl Begun {
    pub(crate) fn whose(self) -> Whose {
        self.0
    }
}

/// Modules' files are read or written for `whose`: says so to those who hold what a run or a command has done outside, but for what's compared by itself.
pub fn files_for(whose: Whose) {
    match whose {
        Whose::Programs => slean_rt::observe::did_something_outside(),
        Whose::Sleans => {
            slean_rt::observe::own(slean_rt::observe::did_something_outside);
            slean_rt::containers::asked::outside(None);
        }
        Whose::TheFiles => {}
    }
}

/// An import of the search path's (`Lean.searchPathRef`) begins on the calling thread: `whose` it is.
pub fn begin_import(whose: Whose) -> Begun {
    files_for(whose);
    let begun = Begun(whose);
    begins_once_more(begun);
    begun
}

/// The import that has begun begins once more, having read nothing: what's asked from here on counts.
pub(crate) fn begins_once_more(_: Begun) {
    let roots = crate::data::util::path::search_path_dirs();
    begin_import_in(roots.into_iter().map(PathBuf::from).collect());
}

thread_local! {
    /// Whether this thread asks the file system as one outside any import ([`now`]).
    static NO_IMPORT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { no_import: cell(NO_IMPORT) }
}

/// `ask` answered from the files as they are now, whatever an import saw of them: a program's
/// question, and so something outside Lean that it was told.
pub fn now<R>(ask: impl FnOnce() -> R) -> R {
    files_for(Whose::Programs);
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            NO_IMPORT.with(|a| a.set(self.0));
        }
    }
    let _restore = Restore(NO_IMPORT.with(|a| a.replace(true)));
    ask()
}

/// The [`IMPORT_CLOCK`] value of the import the calling thread works for, `None` before its session's (or process's) first, and in [`now`].
pub fn epoch() -> Option<u64> {
    let since = || IMPORTS.with(|i| i.since.load(Ordering::Acquire));
    (!NO_IMPORT.get()).then(since).filter(|&since| since != 0)
}

/// Runs `walk`, which reads region files for the import the calling thread works for, and is run again when
/// one was not what an earlier read of it said: where their bytes have to be compared, imports that
/// began together share that too ([`slean_olean_abi::reader::reading_for`]).
pub(crate) fn reading<R>(walk: impl FnMut() -> R) -> R {
    slean_olean_abi::reader::reading_for(epoch().unwrap_or(0), walk)
}

/// Which of the directories `path`, a search path, has the package `root`, as the import that the calling thread works for sees them.
pub(crate) fn package(path: &[PathBuf], root: Part<'_>) -> Result<Option<usize>, Unread> {
    match epoch() {
        Some(e) => IMPORTS.with(|i| i.packages.place(&Import, e, path, root)),
        None => place(&Import, path, root),
    }
}

/// The search-path directories of import `e` (none once another began).
fn roots(e: u64) -> Arc<Vec<PathBuf>> {
    IMPORTS.with(|i| {
        let r = i.roots.lock().unwrap_or_else(|e| e.into_inner());
        (r.0 == e).then(|| r.1.clone()).unwrap_or_default()
    })
}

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

/// A process-wide map from paths.
pub(crate) struct Facts<V>(Shares<u128, V>);

impl<V: Clone> Facts<V> {
    pub(crate) const fn new() -> Self {
        Facts(Shares::new())
    }

    /// What `f` makes of what the map holds for `path` ([`Shares::look`]).
    fn look<R>(&self, path: &Path, f: impl FnOnce(Option<&V>) -> R) -> R {
        self.0.look(&key(path), f)
    }

    /// What the map holds for `path`.
    pub(crate) fn get(&self, path: &Path) -> Option<V> {
        self.0.get(&key(path))
    }

    /// Makes `v` what the map holds for `path`.
    pub(crate) fn put(&self, path: &Path, v: V) {
        self.0.insert(key(path), v);
    }
}

/// A directory as asked of the file system at the [`IMPORT_CLOCK`] `checked_at`: whether there is
/// one, and its names (a link to nothing is none, as `pathExists` says), `None` when it cannot be
/// listed (no such directory, or one that may be entered and not read).
struct Dir {
    checked_at: u64,
    /// The number that it got when it was first found so, and since when it's been that all the time ([`saw_a_file`]).
    number: u64,
    there: bool,
    names: Option<Arc<FxHashSet<u128>>>,
    /// What it was, if it had been left alone for a while when it was listed, and was the same after: it has these names for as long as it's that. Else a listing can leave out a
    /// file that is always there, while others are written beside it or it is itself: on btrfs a file renamed over the one
    /// before gets another place in the directory, past which the listing may be (1 in 100, while a build went on).
    quiet: Option<FileId>,
}

impl Dir {
    /// Whether the directory holds `path`, named `name` in it.
    fn holds(&self, name: &OsStr, path: &Path) -> bool {
        match &self.names {
            Some(names) => names.contains(&name_key(name)) || self.quiet.is_none() && path.exists(),
            None => self.there && path.exists(),
        }
    }

    /// Whether it says by itself that it lacks a name. (Else the file system was just asked for that.)
    fn is_believed(&self) -> bool {
        match self.names {
            Some(_) => self.quiet.is_some(),
            None => !self.there,
        }
    }
}

static DIRS: Facts<Arc<Dir>> = Facts::new();

/// The directory `d` as import `e` sees it: listed once an import.
fn dir(d: &Path, e: u64) -> Arc<Dir> {
    listed(d, e, false)
}

/// [`dir`], and `again` where that was before a file was seen that the import has taken ([`is_too_early`]). (One look at it says mostly that it's as it was.)
fn listed(d: &Path, e: u64, again: bool) -> Arc<Dir> {
    let d = resolve_path(d);
    let d = d.as_ref();
    let last = DIRS.get(d);
    let mut checked_at = IMPORT_CLOCK.load(Ordering::Acquire);
    let mut number = None;
    if let Some(h) = last.as_ref().filter(|h| h.checked_at >= e) {
        if !(again && is_too_early(h.checked_at, h.number)) {
            return h.clone();
        }
        if h.quiet.is_some() && h.quiet == FileId::at(d, true) {
            let names = h.names.clone();
            let still = Dir {
                checked_at,
                names,
                ..**h
            };
            let still = Arc::new(still);
            DIRS.put(d, still.clone());
            return still;
        }
    }
    let mut absent = false;
    // under a search-path directory, a directory its parent lacks is not there
    if let (Some(parent), Some(name)) = (d.parent(), d.file_name())
        && !parent.as_os_str().is_empty()
        && roots(e)
            .iter()
            .any(|r| !r.as_os_str().is_empty() && parent.starts_with(r))
    {
        let p = listed(parent, e, again);
        if !p.holds(name, d) {
            // (that's its parent's answer, or the file system was asked just now)
            checked_at = p.checked_at;
            number = p.is_believed().then_some(p.number);
            absent = true;
        }
    }
    let now = std::time::SystemTime::now();
    let before = (!absent).then(|| FileId::at(d, true)).flatten();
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
    let quiet = before.filter(|id| id.settled(now) && Some(*id) == FileId::at(d, true));
    let there = names.is_some() || !absent && d.is_dir();
    let names = names.map(Arc::new);
    let same = last.filter(|h| h.quiet.is_some() && h.quiet == quiet);
    let seen = Arc::new(Dir {
        checked_at,
        number: (number.or(same.map(|h| h.number))).unwrap_or_else(saw_a_file),
        there,
        names,
        quiet,
    });
    DIRS.put(d, seen.clone());
    seen
}

/// `ask` of the directory `d`, which says whether something is there, for import `e`. That it isn't is an answer as a file's version is one ([`takes`]): the module may be somewhere else then. So
/// it's asked again where that was before a file was seen that the import has taken. (What's there is asked itself by whoever reads it.)
fn has(d: &Path, e: u64, ask: impl Fn(&Dir) -> bool) -> bool {
    let mut its = dir(d, e);
    let mut is_there = ask(&its);
    if !is_there && its.is_believed() && is_too_early(its.checked_at, its.number) {
        its = listed(d, e, true);
        is_there = ask(&its);
    }
    if !is_there {
        // (or the file system was asked just now)
        takes(match its.is_believed() {
            true => its.number,
            false => saw_a_file(),
        });
    }
    is_there
}

/// Whether `path` is a directory (following symbolic links): from [`DIRS`] within an import.
pub fn is_dir(path: &Path) -> bool {
    let path = resolve_path(path);
    let Some(e) = epoch() else {
        return path.is_dir();
    };
    has(&path, e, |d| d.there)
}

/// Whether the file system has `path` (following symbolic links): from its directory's names within an import.
pub fn exists(path: &Path) -> bool {
    let path = resolve_path(path);
    let Some(e) = epoch() else {
        return path.exists();
    };
    match (path.parent(), path.file_name()) {
        (Some(d), Some(name)) => has(d, e, |d| d.holds(name, &path)),
        _ => path.exists(),
    }
}

/// What the file at `path` is (following symbolic links), or `None` when there is none:
/// asked of the file system once an import. An import base asks it of each of its files (spec 044 FR17).
pub fn file_id(path: &Path) -> Option<FileId> {
    known(&FILE_IDS, path, |path| FileId::at(path, true))
}

/// The files' identities for [`file_id`].
static FILE_IDS: Facts<(u64, u64, FileId)> = Facts::new();

/// What `ask` says of the file at `path`, kept in `facts` with the import clock then: asked once an
/// import. (Its directory's identity does not tell it for later ones: a file rewritten in place,
/// by a copy over it, leaves its directory as it was, and a process kept its import of the file
/// there before for as long as it lived.)
fn known<T: Clone + PartialEq>(
    facts: &Facts<(u64, u64, T)>,
    path: &Path,
    ask: impl Fn(&Path) -> Option<T>,
) -> Option<T> {
    let path = resolve_path(path);
    let path = path.as_ref();
    let Some(e) = epoch() else {
        return ask(path);
    };
    if !exists(path) {
        return None;
    }
    asked(facts, path, e, ask)
}

/// What `ask` says of `path`, kept in `facts` with the import clock then, and with the number that this answer got first ([`saw_a_file`]): asked once an import, and again where that was before a
/// file was seen that the import has taken ([`is_too_early`]).
fn asked<T: Clone + PartialEq>(
    facts: &Facts<(u64, u64, T)>,
    path: &Path,
    e: u64,
    ask: impl Fn(&Path) -> Option<T>,
) -> Option<T> {
    let last = facts.get(path);
    if let Some((at, number, v)) = &last
        && *at >= e
        && !is_too_early(*at, *number)
    {
        takes(*number);
        return Some(v.clone());
    }
    let at = IMPORT_CLOCK.load(Ordering::Acquire);
    let v = ask(path)?;
    let same = last.filter(|(.., was)| *was == v);
    let number = same.map_or_else(saw_a_file, |(_, number, _)| number);
    takes(number);
    facts.put(path, (at, number, v.clone()));
    Some(v)
}

/// The pack in the file at `path`, as the import that the calling thread works for sees it: asked for once an import, and by one more look at the file where the import has taken another one that was
/// seen later ([`is_too_early`]). For the
/// imports after it, it's the same one while the file is the same version and somebody has the pack: one look at the file says that where its identity
/// tells of every change (`Pack::is_still_at`), else it's opened again (`slean_pack::install::open`). A process that runs sessions keeps a mapped one for good: the next sessions read the same files, and
/// each unmapping interrupts every processor that runs another of the process's threads.
pub fn pack(path: &Path) -> Result<Arc<Pack>, Arc<slean_pack::install::Error>> {
    /// When it was last asked what the file holds, and the version's number ([`saw_a_file`]).
    type Seen = (u64, u64);
    static PACKS: Facts<(Seen, Weak<Pack>, Option<Arc<Pack>>)> = Facts::new();
    let path = resolve_path(path);
    let path = path.as_ref();
    let Some(e) = epoch() else {
        return slean_pack::install::open(path);
    };
    // (Only the pack that's given is counted: each import asks for each of its modules, and in a build many do so at once.)
    let known = PACKS.look(path, |its| {
        its.and_then(|(its, pack, _)| Some((*its, pack.upgrade()?)))
    });
    let known = match known {
        Some(((asked, number), pack)) if asked >= e && !is_too_early(asked, number) => {
            takes(number);
            return Ok(pack);
        }
        known => known,
    };
    let at = IMPORT_CLOCK.load(Ordering::Acquire);
    let still = known.as_ref().filter(|(_, pack)| pack.is_still_at(path));
    let pack = match still {
        Some((_, pack)) => pack.clone(),
        None => slean_pack::install::open(path)?,
    };
    let same = known.filter(|(_, had)| Arc::ptr_eq(had, &pack));
    let number = same.map_or_else(saw_a_file, |((_, number), _)| number);
    let seen = (at, number);
    takes(number);
    let kept = lean_obj::session::enabled() && !pack.is_read();
    let kept = kept.then(|| pack.clone());
    PACKS.put(path, (seen, Arc::downgrade(&pack), kept));
    Ok(pack)
}

/// The real path of the directory at `path`: asked of the file system once an import.
pub fn real(path: &Path) -> Option<PathBuf> {
    let ask = |path: &Path| path.canonicalize().ok();
    let path = resolve_path(path);
    match epoch() {
        Some(e) => asked(&REAL_PATHS, &path, e, ask),
        None => ask(&path),
    }
}

/// The directories' real paths for [`real`].
static REAL_PATHS: Facts<(u64, u64, PathBuf)> = Facts::new();

/// The files as the import that the calling thread works for sees them, for whoever looks for a module
/// (`slean_pack::held`).
pub struct Import;

impl slean_pack::held::View for Import {
    fn exists(&self, path: &Path) -> bool {
        exists(path)
    }
    fn is_dir(&self, path: &Path) -> bool {
        is_dir(path)
    }
    fn is(&self, path: &Path) -> Is {
        is(path)
    }
    fn pack(&self, path: &Path) -> Result<Arc<Pack>, Unread> {
        pack(path)
    }
    fn real(&self, path: &Path) -> Option<PathBuf> {
        real(path)
    }
    fn start(&self, path: &Path) -> Option<Vec<u8>> {
        let there = exists(path);
        there.then(|| slean_pack::held::Now.start(&resolve_path(path)))?
    }
    fn says_another(&self, path: &Path) -> Option<bool> {
        slean_pack::held::asked_once(&resolve_path(path), &file_id(path)?)
    }
}

/// What the file at `path` is (`slean_pack::held::is`), as that import sees it: a module of a package's pack has none.
pub fn is(path: &Path) -> Is {
    if !exists(path) {
        return Is::None;
    }
    let by_its_header = || slean_pack::held::is(&resolve_path(path));
    // (No pack is opened that has no pack's header. A file by another name than a pack's is hardly ever one: an import from
    // Lean's own files asks this of every module's `.ir`.)
    if !slean_base::part::Part::Slean.is(path) && by_its_header() == Is::None {
        return Is::None;
    }
    match pack(path) {
        Ok(pack) => Is::of(pack.bytes()),
        // (no pack, another slean's or a damaged one: its header says which)
        Err(_) => by_its_header(),
    }
}
