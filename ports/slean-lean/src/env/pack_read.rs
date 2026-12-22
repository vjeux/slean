//! spec 017 DEC-9 (P1): a pack's modules as Lean objects built from its rows. `lean`'s import of a
//! module held in a pack (its own `.slean` written as a module pack, or a package pack holding it)
//! reads no `.olean` bytes and maps no region: each row an import reaches is built once a process,
//! on demand, children first (a row refers only to earlier rows of its table, checked where it is
//! read), and kept persistent ([`PackMat`]): names, levels and expressions through lean-types'
//! constructors, which compute Lean's cached hashes and data words as Lean does; the other values
//! as the objects they were (`Obj::new_ctor_from`); each part's `ModuleData` from the pack's part
//! rows, with a region of no bytes (nothing to map, nothing to free). The modules of one pack share
//! every row they both reach.

use lean_obj::{Int, LArray, LScalarArray, LString, Nat, Obj, Value};
use lean_types::computed as c;
use lean_types::init::core::NonScalar;
use lean_types::init::prelude::{
    Name, PosRaw, PosRawApi, Preresolved, PreresolvedApi, SourceInfo, SourceInfoApi, SubstringRaw,
    SubstringRawApi, Syntax, SyntaxApi,
};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compacted_region::{CompactedRegion, CompactedRegionApi};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, KVMap, KVMapApi};
use lean_types::lean::declaration::{
    AxiomVal, AxiomValApi, ConstantInfo, ConstantInfoApi, ConstantVal, ConstantValApi,
    ConstructorVal, ConstructorValApi, DefinitionSafety, DefinitionVal, DefinitionValApi,
    InductiveVal, InductiveValApi, OpaqueVal, OpaqueValApi, QuotKind, QuotVal, QuotValApi,
    RecursorRule, RecursorRuleApi, RecursorVal, RecursorValApi, ReducibilityHints,
    ReducibilityHintsApi, TheoremVal, TheoremValApi,
};
use lean_types::lean::environment::{ModuleData, OLeanLevel};
use lean_types::lean::expr::{
    BinderInfo, Expr, FVarId, FVarIdApi, Literal, LiteralApi, MVarId, MVarIdApi,
};
use lean_types::lean::level::{Level, LevelMVarId, LevelMVarIdApi};
use lean_types::{List, ListApi, Prod, ProdApi};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use slean_olean::decode as od;
use slean_pack::format::{Ref, value_kind};
use slean_pack::raw::{Consts, Error, Lists, Pack, ValueView, Values};
use slean_pack::terms::TermTables;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

type Parts = LArray<Prod<ModuleData, CompactedRegion>>;

/// A pack open in this process and what was built of it: its rows' objects, persistent, by id.
pub struct PackMat {
    /// Its file: what its parts' regions are named after (spec 011 FR32's kept imports check
    /// that it is the file they were built from).
    path: PathBuf,
    pack: Arc<Pack>,
    memo: std::cell::RefCell<Memo>,
    /// spec 017 FR58, FR65: its part rows and each module's chains, the process's ([`part_index`]).
    index: std::cell::OnceCell<Result<std::sync::Arc<PartIndex>, String>>,
}

/// A pack's part rows (its parts' headers) and each module's data and IR chain among them: scanned
/// once a module, an import was quadratic; read on each thread building ahead, 3.4% of `lean`.
type PartIndex = (Vec<slean_pack::adapter::PartInfo>, Chains);
type Chains = HashMap<(u32, bool), Vec<u32>>;

/// The process's [`PartIndex`] of `pack` (by content id), read now if no thread holds it.
fn part_index(pack: &Pack) -> Result<std::sync::Arc<PartIndex>, String> {
    use slean_base::sync::{Arc, LazyLock, Mutex, Weak};
    static HELD: LazyLock<Mutex<HashMap<[u8; 32], Weak<PartIndex>>>> =
        LazyLock::new(Default::default);
    let mut held = HELD.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(i) = held.get(&pack.content_id).and_then(Weak::upgrade) {
        return Ok(i);
    }
    let parts = slean_pack::adapter::part_infos(pack).map_err(|e| e.to_string())?;
    let mut chains = Chains::default();
    for (i, p) in parts.iter().enumerate() {
        let chain: &mut Vec<u32> = chains.entry((p.module, p.level >= 3)).or_default();
        chain.push(i as u32);
    }
    held.retain(|_, w| w.strong_count() > 0);
    let index = Arc::new((parts, chains));
    held.insert(pack.content_id, Arc::downgrade(&index));
    Ok(index)
}

/// The objects built of a pack's rows, by table and id (the import marks those its environment
/// reaches persistent, `markPersistent`; [`freeze`] marks them all).
#[derive(Default)]
struct Memo {
    strs: Table<LString>,
    nats: Table<Nat>,
    names: Table<Name>,
    levels: Table<Level>,
    exprs: Table<Expr>,
    values: Table<Obj>,
    consts: Table<ConstantInfo>,
    level_lists: HashMap<u32, List<Level>>,
    mdatas: HashMap<u32, KVMap>,
    syntax: HashMap<u32, Syntax>,
    /// Whether a name of the pack is one of [`DEFERRED_EXTS`], by id.
    deferred_names: HashMap<u32, bool>,
    /// Keeps the process-wide [`SharedMemo`] alive in [`SHARED_MEMOS`] while this memo is open;
    /// dropped automatically on [`release_open`].
    shared_owner: Option<Arc<SharedMemo>>,
}

impl Memo {
    /// An empty memo of the same tables' sizes.
    fn emptied(&self) -> Memo {
        Memo {
            strs: Table::Local(Lazy::new(self.strs.len())),
            nats: Table::Local(Lazy::new(self.nats.len())),
            names: Table::Local(Lazy::new(self.names.len())),
            levels: Table::Local(Lazy::new(self.levels.len())),
            exprs: Table::Local(Lazy::new(self.exprs.len())),
            values: Table::Local(Lazy::new(self.values.len())),
            consts: Table::Local(Lazy::new(self.consts.len())),
            ..Default::default()
        }
    }

    /// Lets go of every reference the memo holds without releasing it, its tables freed.
    fn forget(self) {
        self.strs.forget();
        self.nats.forget();
        self.names.forget();
        self.levels.forget();
        self.exprs.forget();
        self.values.forget();
        self.consts.forget();
        self.level_lists.into_values().for_each(std::mem::forget);
        self.mdatas.into_values().for_each(std::mem::forget);
        self.syntax.into_values().for_each(std::mem::forget);
    }
}

/// spec 017 FR59: the extensions whose imported entries Lean reads only through
/// `getModuleEntries` (their `addImportedFn` reads none): the compiler's declarations and
/// signatures, declaration ranges and docstrings. A pack-held module's entries of them are built
/// when first read, not at import (Mathlib's closure: 445 MB of its 677 MB of entries, core's
/// 516 MB of 606 MB, that an import built and few runs read).
const DEFERRED_EXTS: [&str; 6] = [
    "Lean.Compiler.LCNF.baseExt",
    "Lean.Compiler.LCNF.monoExt",
    "Lean.Compiler.LCNF.impureSigExt",
    "Lean.declRangeExt",
    "Lean.docStringExt",
    IR_EXT,
];

/// spec 017 FR59: the interpreter's IR declarations (`.ir` parts' `declMapExt` entries, read a
/// module at a time by `findEnvDecl` through `getModuleIREntries`): deferred, also when the parts
/// are built ahead (190 MB of an `import Lean`'s 971 MB of objects from the core's package pack).
const IR_EXT: &str = "Lean.IR.declMapExt";

/// [`DEFERRED_EXTS`] as names.
fn deferred_ext_names() -> Vec<Name> {
    static NAMES: crate::sync::OnceLock<Vec<lean_obj::Persistent<Name>>> =
        crate::sync::OnceLock::new();
    NAMES
        .get_or_init(|| {
            DEFERRED_EXTS
                .iter()
                .filter_map(|s| {
                    let n = s.split('.').fold(c::name_anonymous(), |p, comp| {
                        c::name_str(p, LString::new(comp))
                    });
                    n.as_obj().mark_persistent();
                    lean_obj::Persistent::of(&n)
                })
                .collect()
        })
        .iter()
        .map(lean_obj::Persistent::to_owned)
        .collect()
}

/// A module's deferred entries of one extension: the array an import put where they belong, which gets
/// them when they are built, the pack (its path as the import found it, its content id then) and the
/// row of the entries array.
struct Deferred {
    array: lean_obj::Persistent<LArray<Obj>>,
    path: Arc<Path>,
    /// The pack as the import opened it: an environment keeps its declarations when a build
    /// replaces the file, as stock Lean's mapped `.olean` does. Its directory is not read again
    /// from the mapping: Lake writes a built module's records into its pack in place.
    pack: Arc<Pack>,
    /// The number of the pack's content id ([`number_of`]).
    number: u64,
    row: u32,
    /// How many there are.
    len: usize,
    /// Set once `array` has them, or with why they cannot be read.
    built: crate::sync::OnceLock<Result<(), String>>,
}

/// The deferred entries, by their array's address.
fn deferred_table() -> &'static crate::sync::RwLock<HashMap<usize, Arc<Deferred>>> {
    static T: crate::sync::OnceLock<crate::sync::RwLock<HashMap<usize, Arc<Deferred>>>> =
        crate::sync::OnceLock::new();
    T.get_or_init(Default::default)
}

/// Whether this process deferred any entries: a process importing no pack never looks.
static ANY_DEFERRED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// How many arrays have no entries yet.
static WAITING: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Defers the `len` entries of row `row` of the pack at `path`: the array that stands for them, empty
/// until [`Deferred::build`] fills it. In a process with native code that may read it (spec 017
/// FR72), they are built now.
fn defer(path: Arc<Path>, pack: Arc<Pack>, row: u32, len: usize) -> LArray<Obj> {
    let array = LArray::<Obj>::to_fill(len);
    // A compactor writing the array (an `--incr-save` snapshot) writes the entries.
    slean_olean_abi::live::set_empty_array_hook(build_at);
    // (`SeqCst`, as `foreign_code`'s: this sees the code, or the code's note sees this)
    WAITING.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    let deferred = Deferred::record(&array, path, pack, (row, len), Default::default());
    // (asked once the table has it: `build_all`, run once there is such code, finds it there, or this
    // finds the code)
    if defers_nothing() {
        deferred.build_for_lean_code();
    }
    array
}

/// Whether no entries are left to be built, on this thread: the process has native code, which reads them
/// without telling (spec 017 FR72), and no import on this thread builds them at its end ([`Reading`]).
fn defers_nothing() -> bool {
    slean_base::natives::foreign_code() && READING.with(|r| r.borrow().is_none())
}

thread_local! {
    /// The import whose modules this thread reads ([`Reading`]).
    static READING: std::cell::RefCell<Option<Ahead>> = const { std::cell::RefCell::new(None) };
}

/// spec 017 FR72: an import at a level reads its modules on this thread while it lives. In a process with
/// native code, the entries they hold are built at its end, on threads, rather than module after module.
pub struct Reading {
    before: Option<Ahead>,
}

/// [`Reading`], from now on.
pub fn reading(level: OLeanLevel) -> Reading {
    let ahead = Ahead {
        level,
        found: 0,
        thread: None,
    };
    Reading {
        before: READING.with(|r| r.replace(Some(ahead))),
    }
}

/// spec 017 FR58: what an import builds ahead of its walk once it walks. What a pack holds of its header is
/// built before ([`preload_imports`]), with all it imports; what a module's own `.olean` file imports is
/// known when the walk reads the file.
struct Ahead {
    level: OLeanLevel,
    /// How many modules the walk found that a package's pack holds, and that were not built.
    found: usize,
    thread: Option<AheadThread>,
}

/// The thread that builds, with the helpers the process's budget lends, the modules sent to it and all
/// they import.
struct AheadThread {
    modules: std::sync::mpsc::Sender<(PathBuf, u32)>,
    /// The walk ended.
    over: Arc<std::sync::atomic::AtomicBool>,
    handle: std::thread::JoinHandle<()>,
}

impl Ahead {
    /// The walk found module `row` of the package pack at `path` not built, and builds it itself.
    fn found(&mut self, path: &Path, row: u32) {
        self.found += 1;
        // (a few are built sooner than by a thread)
        if self.found < 4 {
            return;
        }
        // (on idle cores only: threads beside a machine's other work cost it more than they save)
        if self.thread.is_none() && crate::env::parallel_import::idle_cores() > Some(0) {
            self.thread = AheadThread::start(self.level);
        }
        if let Some(t) = &self.thread {
            let _ = t.modules.send((path.to_path_buf(), row));
        }
    }
}

impl AheadThread {
    /// None while the process's budget has no place left.
    fn start(level: OLeanLevel) -> Option<AheadThread> {
        let place = slean_base::concurrency::acquire_worker()?;
        let (modules, sent) = std::sync::mpsc::channel::<(PathBuf, u32)>();
        let over = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let ended = over.clone();
        let work = move || {
            let _place = place;
            let mut seen = HashSet::default();
            // (its place lent while it waits: spec 010 FR58)
            while let Ok((path, row)) = slean_base::concurrency::yielding(|| sent.recv()) {
                // What fails here, the walk reads and reports itself.
                let _ = build_below(&path, row, level, &mut seen, &ended);
            }
            release_open();
        };
        let handle = std::thread::Builder::new()
            .name("slean-ahead".into())
            .spawn(work)
            .ok()?;
        Some(AheadThread {
            modules,
            over,
            handle,
        })
    }

    /// Ends it: what it reads is the import's, and the program's to change once the import returned
    /// (spec 003 FR17).
    fn end(self) {
        self.over.store(true, std::sync::atomic::Ordering::Relaxed);
        drop(self.modules);
        if let Err(p) = self.handle.join()
            && !std::thread::panicking()
        {
            std::panic::resume_unwind(p);
        }
    }
}

/// spec 017 FR58: builds, for an import at `level`, module `row` of the package pack at `path` and every
/// module of the pack that it imports, however far away, on this thread and the helpers the process's
/// budget lends on idle cores, in the order a walk comes to them, until `over`: those not `seen` before.
/// How many of them were not built.
pub fn build_below(
    path: &Path,
    row: u32,
    level: OLeanLevel,
    seen: &mut HashSet<([u8; 32], u32)>,
    over: &std::sync::atomic::AtomicBool,
) -> Result<usize, IoError> {
    let pack = PackMat::open(path)?;
    let id = pack.pack.content_id;
    let (mut todo, mut jobs) = (vec![row], Vec::new());
    while let Some(row) = todo.pop() {
        if !seen.insert((id, row)) {
            continue;
        }
        if preloaded_parts(id, row, false, reads_ahead(level, usize::MAX)).is_none() {
            jobs.push((path.to_path_buf(), row));
        }
        let imports = pack.imports_of(row).map_err(|e| fail(path, &e))?;
        for m in imports.iter().rev() {
            todo.extend(pack.module_row(m).map_err(|e| fail(path, &e))?);
        }
    }
    let threads = 1 + crate::env::parallel_import::idle_cores().unwrap_or(0);
    build_on_threads(&jobs, threads, level, over)?;
    Ok(jobs.len())
}

impl Drop for Reading {
    fn drop(&mut self) {
        let ahead = READING.with(|r| r.replace(self.before.take()));
        if let Some(thread) = ahead.and_then(|a| a.thread) {
            thread.end();
        }
        if defers_nothing() {
            build_all();
        }
    }
}

/// The deferred entries whose array is `entries`, not built yet; `None` for any other array.
fn unbuilt(entries: &LArray<Obj>) -> Option<Arc<Deferred>> {
    if !ANY_DEFERRED.load(std::sync::atomic::Ordering::Acquire) || entries.filled() {
        return None;
    }
    deferred_at(entries.as_obj().addr())
}

/// The deferred entries whose array is at `addr`, built or not.
fn deferred_at(addr: usize) -> Option<Arc<Deferred>> {
    let t = deferred_table().read().unwrap_or_else(|e| e.into_inner());
    t.get(&addr).cloned()
}

/// spec 017 FR59: whether `entries` (an imported entries array, empty) stands for a pack-held
/// module's deferred entries, not built yet.
pub fn is_deferred_marker(entries: &LArray<Obj>) -> bool {
    unbuilt(entries).is_some()
}

/// spec 017 FR59: how many entries an imported entries array has, deferred or not. The one way to ask
/// whether it has any: another thread may build them meanwhile, and an array found empty first, and
/// then not deferred any more, would pass for one without entries.
pub fn entries_len(entries: &LArray<Obj>) -> usize {
    unbuilt(entries).map_or_else(|| entries.len(), |d| d.len)
}

/// spec 017 FR59: builds the entries `entries` stands for, if it stands for deferred ones, from their
/// pack, in place: whoever holds the array has them from then on (once a process: persistent, shared
/// by its threads).
pub fn build(entries: &LArray<Obj>) -> Result<(), IoError> {
    match unbuilt(entries) {
        Some(d) => d.build(None).map_err(|e| fail(&d.path, &e)),
        None => Ok(()),
    }
}

/// [`build`] for a read of the entries that cannot fail in Lean.
pub fn built(entries: LArray<Obj>) -> LArray<Obj> {
    if let Some(d) = unbuilt(&entries) {
        d.build_for_lean_code();
    }
    entries
}

/// [`build`] of the array at `addr`, for a compactor writing it
/// (`slean_olean_abi::live::set_empty_array_hook`): a snapshot of the environment holds the
/// entries, not an empty array that no later process knows stands for them.
fn build_at(addr: usize) {
    if let Some(d) = deferred_at(addr) {
        // The packs' memos are kept for the next array: a compactor builds every module's in a row.
        match deferred_pack(&d) {
            Some(held) => d.build_with(&held),
            None => d.build_for_lean_code(),
        }
    }
}

/// spec 017 FR59: builds the entries every deferred array of `arrays` stands for.
pub fn build_each<'a>(arrays: impl Iterator<Item = &'a LArray<Obj>>) {
    build_many(arrays.filter_map(unbuilt).collect());
}

/// spec 017 FR59: [`build_each`] of the arrays in `entries`, a field Lean code reads of an object that has a
/// `ModuleData`'s shape: its `entries` (`Array (Name × Array EnvExtensionEntry)`), or anything.
pub fn build_module_entries(entries: &Obj) {
    if WAITING.load(std::sync::atomic::Ordering::Acquire) == 0 || !entries.is_array() {
        return;
    }
    fn of_pair(e: &Obj) -> Option<&LArray<Obj>> {
        let entries = e.ctor().filter(|c| c.has_shape(2, 0))?.field(1);
        entries.is_array().then(|| LArray::cast_ref(entries))
    }
    let pairs = LArray::<Obj>::cast_ref(entries).iter();
    let waiting: Vec<_> = pairs.map_while(of_pair).filter_map(unbuilt).collect();
    if waiting.is_empty() {
        return;
    }
    // Code that walks the modules' data comes here module after module: after some, all that wait are
    // built at once, on threads (one by one, `import Lean`'s took 14 s).
    static MODULES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    if MODULES.fetch_add(1, std::sync::atomic::Ordering::Relaxed) < 32 {
        build_many(waiting);
    } else {
        build_all();
    }
}

/// spec 017 FR59: builds every entry this process deferred: what native code that may read any of them needs
/// ([`slean_base::natives::before_foreign_code`]), and code that takes the extensions' states from
/// the environment's own array.
pub fn build_all() {
    if WAITING.load(std::sync::atomic::Ordering::SeqCst) == 0 {
        return;
    }
    let all = deferred_table().read().unwrap_or_else(|e| e.into_inner());
    let waiting = all.values().filter(|d| d.built.get().is_none());
    let waiting: Vec<_> = waiting.cloned().collect();
    drop(all);
    slean_base::logln!(
        "deferred-entries",
        "slean: all {} deferred arrays of entries built",
        waiting.len()
    );
    build_many(waiting);
}

/// spec 017 FR59: whether an import may have deferred entries of the extension whose state has the index
/// `idx`.
pub fn defers_entries_of(idx: usize) -> bool {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    if WAITING.load(std::sync::atomic::Ordering::Acquire) == 0 {
        return false;
    }
    // (the extensions are registered: entries were deferred)
    static INDICES: crate::sync::OnceLock<Vec<usize>> = crate::sync::OnceLock::new();
    let indices = INDICES.get_or_init(|| {
        let names = deferred_ext_names();
        crate::env::module_data::persistent_env_extensions()
            .iter()
            .filter(|d| names.contains(d.name()))
            .filter_map(|d| d.to_env_extension().idx().to_small())
            .collect()
    });
    indices.contains(&idx)
}

/// Builds `waiting`, the rows they share once, on the threads the process's budget lends as the
/// builds gain from them (spec 010 FR58); a few on this one.
fn build_many(waiting: Vec<Arc<Deferred>>) {
    if waiting.len() < 32 {
        return waiting.iter().for_each(|d| d.build_for_lean_code());
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    slean_base::concurrency::spread(waiting.len(), |worker| {
        let mut packs: HashMap<[u8; 32], Option<PackMat>> = HashMap::default();
        while let Some(d) = waiting.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            let held = packs
                .entry(d.pack.content_id)
                .or_insert_with(|| PackMat::of(&d.path, d.pack.clone(), true).ok());
            match held {
                Some(held) => d.build_with(held),
                None => d.build_for_lean_code(),
            }
            worker.done();
        }
        for held in packs.into_values().flatten() {
            held.memo.into_inner().forget();
        }
    });
}

impl Deferred {
    /// The record of `array`, persistent: the `len` entries of row `row` of the pack at `path`.
    fn record(
        array: &LArray<Obj>,
        path: Arc<Path>,
        pack: Arc<Pack>,
        (row, len): (u32, usize),
        built: crate::sync::OnceLock<Result<(), String>>,
    ) -> Arc<Deferred> {
        let deferred = Arc::new(Deferred {
            array: lean_obj::Persistent::of(array).expect("a persistent array"),
            path,
            number: number_of(pack.content_id),
            pack,
            row,
            len,
            built,
        });
        ANY_DEFERRED.store(true, std::sync::atomic::Ordering::Release);
        deferred_table()
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .insert(array.as_obj().addr(), deferred.clone());
        deferred
    }

    /// Builds the entries in their array, once, with `held`, the pack with a memo that later builds
    /// share, or with this thread's own, whose tables are let go of (kept, they held 180 MB of slots
    /// after an `import Lean`'s first `#eval`; let go of after each of a compactor's thousands of
    /// builds, they made an `--incr-save` of `import Lean` time out). The memo's objects are the
    /// entries', persistent.
    fn build(&self, held: Option<&PackMat>) -> Result<(), String> {
        let done = self.built.get_or_init(|| -> Result<(), String> {
            let own;
            let mat = match held {
                Some(held) => held,
                None => {
                    own = deferred_pack(self).ok_or("its tables cannot be read")?;
                    &own
                }
            };
            let elems = outside_heartbeats(|| mat.with(|b| b.elements(self.row)));
            if held.is_none() {
                slean_base::logln!(
                    "deferred-entries",
                    "slean: a module's {} deferred entries (row {} of {}) built whole",
                    self.len,
                    self.row,
                    self.path.display()
                );
                let fresh = mat.memo.borrow().emptied();
                mat.memo.replace(fresh).forget();
            }
            self.array.get().fill(&elems.map_err(|e| e.to_string())?);
            WAITING.fetch_sub(1, std::sync::atomic::Ordering::AcqRel);
            Ok(())
        });
        done.clone()
    }

    /// [`Deferred::build`] where Lean code reads the entries: as a mapped `.olean`'s, they are there.
    fn build_with(&self, held: &PackMat) {
        if let Err(e) = self.build(Some(held)) {
            self.unreadable(&e);
        }
    }

    /// [`Deferred::build_with`] with this thread's pack.
    fn build_for_lean_code(&self) {
        if let Err(e) = self.build(None) {
            self.unreadable(&e);
        }
    }

    fn unreadable(&self, e: &str) -> ! {
        panic!("slean: failed to read '{}': {e}", self.path.display())
    }
}

/// The pack for deferred builds, not the importing thread's (its build may be under way), opened
/// once a thread (a compactor builds thousands of arrays).
fn deferred_pack(d: &Deferred) -> Option<Rc<PackMat>> {
    DEFERRED_OPEN.with(|o| {
        if let Some(p) = o.borrow().get(&d.pack.content_id) {
            return Some(p.clone());
        }
        let p = Rc::new(PackMat::of(&d.path, d.pack.clone(), false).ok()?);
        o.borrow_mut().insert(p.pack.content_id, p.clone());
        Some(p)
    })
}

/// `f` outside the heartbeats of the elaboration it runs in, as the import builds: a command's
/// `maxHeartbeats` counts its own allocations, not those of the entries it first reads.
fn outside_heartbeats<T>(f: impl FnOnce() -> T) -> T {
    let heartbeats = slean_rt::alloc::get_num_heartbeats();
    let out = f();
    slean_rt::alloc::set_heartbeats(heartbeats);
    out
}

/// spec 017 FR59: the entries built alone from deferred entries ([`deferred_entry`]), by their
/// marker's address and value row.
fn single_table() -> &'static crate::sync::Mutex<HashMap<(usize, u32), lean_obj::Persistent<Obj>>> {
    static T: crate::sync::OnceLock<
        crate::sync::Mutex<HashMap<(usize, u32), lean_obj::Persistent<Obj>>>,
    > = crate::sync::OnceLock::new();
    T.get_or_init(Default::default)
}

/// spec 015 FR74: the pack that holds the entries of `entries`, an imported entries array of a
/// [`DEFERRED_EXTS`] extension, built or not: its path as the import found it, and its content id.
pub fn deferred_source(entries: &LArray<Obj>) -> Option<(Arc<Path>, [u8; 32])> {
    let d = deferred_at(entries.as_obj().addr())?;
    Some((d.path.clone(), d.pack.content_id))
}

/// The value row of the entry named `name` among the deferred entries at row `row` of `pack` (a
/// module's entries sorted by `Name.quickCmp`): a binary search on the names of the pack's table,
/// by the hashes it keeps, building none of them.
/// An entry's name is its first field (an IR declaration's, a signature's, a pair's), or that of the
/// structure its first field is: an LCNF `Decl` extends its `Signature`, which holds the name.
fn deferred_row(pack: &Pack, row: u32, name: &Name) -> Result<Option<u32>, Error> {
    use slean_rt::containers::name::{hash_of, quick_cmp};
    use std::cmp::Ordering::{Equal, Greater, Less};
    let key = hash_of(name.as_obj());
    let (tt, values) = (TermTables::of(pack)?, pack.values()?);
    let arr = values.get(row)?;
    let (mut lo, mut hi) = (0usize, arr.len());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let Ref::Value(d) = arr.field(mid)? else {
            return Err(bad("a named entry that is not a value".to_string()));
        };
        let mut field = values.get(d)?.field(0)?;
        if let Ref::Value(parent) = field {
            field = values.get(parent)?.field(0)?;
        }
        let ord = match field {
            Ref::Name(id) => match tt.name(id)?.hash().cmp(&key) {
                Equal => cmp_name(&tt, id, name)?,
                o => o,
            },
            Ref::Scalar(0) => quick_cmp(&c::name_anonymous(), name),
            _ => return Err(bad("an entry whose first field is no name".to_string())),
        };
        match ord {
            Less => lo = mid + 1,
            Greater => hi = mid,
            Equal => return Ok(Some(d)),
        }
    }
    Ok(None)
}

/// spec 017 FR59: where the entry named `name` of the deferred marker `entries` is (a module's IR
/// declarations), for a reader decoding it from the pack: the pack's path and content id, as the
/// import found them (spec 015 FR64: a reader mapping the path again checks the id), and the
/// entry's value row, found building no name ([`deferred_row`]). `None` when `entries` is not a
/// deferred marker, its entries were built already (read them), or its pack cannot be read;
/// `Some(None)` when no entry has the name.
pub fn find_deferred(
    entries: &LArray<Obj>,
    name: &Name,
) -> Option<Option<(Arc<Path>, [u8; 32], u32)>> {
    let d = unbuilt(entries)?;
    let found = deferred_row(&d.pack, d.row, name).ok()?;
    Some(found.map(|row| (d.path.clone(), d.pack.content_id, row)))
}

/// spec 017 FR59: the entry named `name` of the entries the deferred marker `entries` stands for
/// ([`find_deferred`]), built alone: the interpreter's lookup of one declaration built every
/// declaration of its module. `None` and `Some(None)` as [`find_deferred`].
pub fn deferred_entry(entries: &LArray<Obj>, name: &Name) -> Option<Option<Obj>> {
    let deferred = unbuilt(entries)?;
    let Some(d) = deferred_row(&deferred.pack, deferred.row, name).ok()? else {
        return Some(None);
    };
    let at = (entries.as_obj().addr(), d);
    let singles = || single_table().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(p) = singles().get(&at) {
        return Some(Some(p.to_owned()));
    }
    let held = deferred_pack(&deferred)?;
    let decl = outside_heartbeats(|| held.with(|b| b.value(d))).ok()?;
    decl.mark_persistent();
    if let Some(p) = lean_obj::Persistent::of(&decl) {
        singles().insert(at, p);
    }
    Some(Some(decl))
}

/// spec 017 FR59: the entry named `name` of a module's `entries` as imported (sorted by
/// `Name.quickCmp`), for a lookup of that one name: built alone where they are deferred
/// ([`deferred_entry`]), else what `find` finds in them (built whole already, or never deferred).
pub fn module_entry(
    entries: LArray<Obj>,
    name: &Name,
    find: impl FnOnce(&LArray<Obj>) -> Option<Obj>,
) -> Option<Obj> {
    match deferred_entry(&entries, name) {
        Some(found) => found,
        None => find(&built(entries)),
    }
}

/// A memo table: this thread's own ([`Lazy`]), or shared by the threads building a large closure
/// ahead ([`Shared`]).
enum Table<T: lean_obj::Value> {
    Local(Lazy<T>),
    Shared(Arc<Shared<T>>),
}

impl<T: lean_obj::Value> Default for Table<T> {
    fn default() -> Self {
        Table::Local(Lazy::new(0))
    }
}

impl<T: lean_obj::Value> Table<T> {
    #[inline(always)]
    fn get(&self, i: usize) -> Option<T> {
        match self {
            Table::Local(l) => l.get(i).and_then(|s| s.as_ref()).cloned(),
            Table::Shared(s) => s.get(i),
        }
    }

    #[inline(always)]
    fn has(&self, i: usize) -> bool {
        match self {
            Table::Local(l) => l.get(i).is_some_and(Option::is_some),
            Table::Shared(s) => s.0.get(i).is_some(),
        }
    }

    /// Row `i`'s object `v` stored: the object the row holds now (a shared table's row another
    /// thread stored first keeps that thread's).
    fn set(&mut self, i: usize, v: T) -> T {
        match self {
            Table::Local(l) => {
                if let Some(slot) = l.get_mut(i) {
                    *slot = Some(v.clone());
                }
                v
            }
            Table::Shared(s) => s.set(i, v),
        }
    }

    fn len(&self) -> usize {
        match self {
            Table::Local(l) => l.len,
            Table::Shared(s) => s.0.len(),
        }
    }

    /// `f(row, address)` for each row whose object it holds (spec 017 FR54).
    fn for_each_built(&self, f: impl FnMut(usize, usize)) {
        match self {
            Table::Local(l) => l.for_each_built(f),
            Table::Shared(s) => s.built_in(0..s.0.pages(), f),
        }
    }

    fn forget(self) {
        if let Table::Local(l) = self {
            l.into_values().for_each(std::mem::forget);
        }
    }
}

/// spec 017 FR58: a memo table the threads building a closure ahead share, so a row the modules of several
/// threads reach is built once (each thread's own memo built Mathlib's shared rows once a thread:
/// its parts took 23.5 GB on 8 threads, 7.9 GB on one). Its objects are persistent, which threads
/// share without counting references; a row two threads build at once keeps the first one's.
/// A cell a row ([`lean_obj::PersistentTable`]: a page of cells, a [`CHUNK`] of rows, read only
/// once a row of it is stored).
struct Shared<T: lean_obj::Value>(lean_obj::PersistentTable<T>);

impl<T: lean_obj::Value> Shared<T> {
    #[inline(always)]
    fn get(&self, i: usize) -> Option<T> {
        self.0.get(i).map(|p| p.to_owned())
    }

    /// `f(row, address)` for each row of chunks `chunks` whose object it holds (spec 017 FR54).
    fn built_in(&self, chunks: std::ops::Range<usize>, mut f: impl FnMut(usize, usize)) {
        self.0
            .for_each_stored(chunks, |i, p| f(i, p.get().as_obj().addr()))
    }

    /// Row `i`'s object `v` stored: `v` itself, unless another thread stored the row first.
    fn set(&self, i: usize, v: T) -> T {
        v.as_obj().mark_persistent();
        match lean_obj::Persistent::of(&v).and_then(|p| self.0.set(i, p)) {
            Some(s) if s.get().as_obj().addr() != v.as_obj().addr() => s.to_owned(),
            _ => v,
        }
    }
}

/// The shared memo tables of a pack ([`Shared`]).
struct SharedMemo {
    strs: Arc<Shared<LString>>,
    nats: Arc<Shared<Nat>>,
    names: Arc<Shared<Name>>,
    levels: Arc<Shared<Level>>,
    exprs: Arc<Shared<Expr>>,
    values: Arc<Shared<Obj>>,
    consts: Arc<Shared<ConstantInfo>>,
}

impl SharedMemo {
    /// Tables of the given row counts `[strs, nats, names, levels, exprs, values, consts]`.
    fn with_sizes(sizes: [usize; 7]) -> SharedMemo {
        SharedMemo {
            strs: Arc::new(Shared(lean_obj::PersistentTable::new(sizes[0]))),
            nats: Arc::new(Shared(lean_obj::PersistentTable::new(sizes[1]))),
            names: Arc::new(Shared(lean_obj::PersistentTable::new(sizes[2]))),
            levels: Arc::new(Shared(lean_obj::PersistentTable::new(sizes[3]))),
            exprs: Arc::new(Shared(lean_obj::PersistentTable::new(sizes[4]))),
            values: Arc::new(Shared(lean_obj::PersistentTable::new(sizes[5]))),
            consts: Arc::new(Shared(lean_obj::PersistentTable::new(sizes[6]))),
        }
    }

    /// A memo over these tables (its small maps its own), keeping `self` alive in [`SHARED_MEMOS`]
    /// until the memo is released.
    fn memo(self: &Arc<Self>) -> Memo {
        Memo {
            strs: Table::Shared(self.strs.clone()),
            nats: Table::Shared(self.nats.clone()),
            names: Table::Shared(self.names.clone()),
            levels: Table::Shared(self.levels.clone()),
            exprs: Table::Shared(self.exprs.clone()),
            values: Table::Shared(self.values.clone()),
            consts: Table::Shared(self.consts.clone()),
            shared_owner: Some(self.clone()),
            ..Memo::default()
        }
    }
}

/// spec 017 FR54, FR58: process-wide weak registry of live [`SharedMemo`] tables keyed by package
/// pack `content_id`. Concurrent imports across sessions share ONE memo table (with 8-byte
/// [`PersistentCell`] slots and 512-slot / 4 KiB chunks) instead of each thread allocating its own
/// multi-GiB `Lazy` memo; once the last concurrent import calls [`release_open`], the last
/// `Arc<SharedMemo>` drops and all chunk tables are freed immediately.
fn shared_memos() -> &'static crate::sync::Mutex<HashMap<[u8; 32], std::sync::Weak<SharedMemo>>> {
    static M: crate::sync::OnceLock<
        crate::sync::Mutex<HashMap<[u8; 32], std::sync::Weak<SharedMemo>>>,
    > = crate::sync::OnceLock::new();
    M.get_or_init(Default::default)
}

fn shared_memo_for(id: [u8; 32], sizes: [usize; 7]) -> Arc<SharedMemo> {
    let mut map = shared_memos().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(existing) = map.get(&id).and_then(std::sync::Weak::upgrade) {
        return existing;
    }
    map.retain(|_, w| w.strong_count() > 0);
    let fresh = Arc::new(SharedMemo::with_sizes(sizes));
    map.insert(id, Arc::downgrade(&fresh));
    // spec 017 FR54: kept for the process's snapshots.
    if keeping_memos() {
        kept_memos()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(id, fresh.clone());
    }
    fresh
}

fn prune_shared_memos() {
    let mut map = shared_memos().lock().unwrap_or_else(|e| e.into_inner());
    map.retain(|_, w| w.strong_count() > 0);
}

/// Number of package packs with a live shared memo in this process (for tests & diagnostics).
pub fn live_shared_memos() -> usize {
    let mut map = shared_memos().lock().unwrap_or_else(|e| e.into_inner());
    map.retain(|_, w| w.strong_count() > 0);
    map.len()
}

/// A memo table of a pack's table of `len` rows, in chunks of [`CHUNK`] slots made when a slot of
/// theirs is first written: a memo holds what the rows its imports reach need, not a slot of
/// every row of the pack (Mathlib's package pack has over 100 million expressions).
struct Lazy<T> {
    len: usize,
    chunks: Vec<Option<Box<[Option<T>]>>>,
    /// The slot of a row no chunk holds yet.
    empty: Option<T>,
}

/// The slots of a [`Lazy`] / [`Shared`] chunk: a page of a shared table's cells, keeping sparse
/// imports compact.
const CHUNK: usize = lean_obj::CELLS_PER_PAGE;

impl<T> Lazy<T> {
    fn new(len: usize) -> Lazy<T> {
        Lazy {
            len,
            chunks: std::iter::repeat_with(|| None)
                .take(len.div_ceil(CHUNK))
                .collect(),
            empty: None,
        }
    }

    fn get(&self, i: usize) -> Option<&Option<T>> {
        if i >= self.len {
            return None;
        }
        Some(match &self.chunks[i / CHUNK] {
            Some(c) => &c[i % CHUNK],
            None => &self.empty,
        })
    }

    fn get_mut(&mut self, i: usize) -> Option<&mut Option<T>> {
        if i >= self.len {
            return None;
        }
        let c = self.chunks[i / CHUNK]
            .get_or_insert_with(|| std::iter::repeat_with(|| None).take(CHUNK).collect());
        Some(&mut c[i % CHUNK])
    }

    /// `f(row, address)` for each row whose object it holds (spec 017 FR54).
    fn for_each_built(&self, mut f: impl FnMut(usize, usize))
    where
        T: Value,
    {
        for (ci, c) in self.chunks.iter().enumerate() {
            let Some(c) = c else { continue };
            for (j, v) in c.iter().enumerate() {
                if let Some(v) = v {
                    f(ci * CHUNK + j, v.as_obj().addr());
                }
            }
        }
    }

    /// The objects it holds.
    fn into_values(self) -> impl Iterator<Item = T> {
        self.chunks
            .into_iter()
            .flatten()
            .flat_map(|c| c.into_vec())
            .flatten()
    }
}

thread_local! {
    /// The packs this thread opened and keeps, by content id ([`PackMat::open`]).
    static OPEN: std::cell::RefCell<HashMap<[u8; 32], Rc<PackMat>>> = Default::default();
    /// The same packs by the path they were opened at, with that file's identity ([`identity`]):
    /// an import asks for one package pack once per module part, and a look at the file's metadata
    /// answers it, where reading the pack's header (its content id) opened the file each time
    /// (`lake build` of a file importing Mathlib: 202,000 opens of the CDN pack, 21.5 s of 33).
    static OPEN_AT: std::cell::RefCell<
        HashMap<PathBuf, (crate::env::fs_view::FileIdentity, Rc<PackMat>)>,
    > = Default::default();
    /// The packs this thread builds deferred entries from ([`deferred_pack`]), by content id.
    static DEFERRED_OPEN: std::cell::RefCell<HashMap<[u8; 32], Rc<PackMat>>> = Default::default();
}

/// A mapped pack file, as the pack's bytes.
struct Mapped(slean_olean::archive::ReadOnlyMap);

impl AsRef<[u8]> for Mapped {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// The mapping of the pack file at `path`, shared by the threads that open it while one holds it
/// (each mapping's pages count in the process's resident memory: 8 threads building a closure ahead
/// mapping Mathlib's package pack each peaked at 32.8 GB resident, 9.0 GB once they ended); a file
/// replaced since it was mapped (another inode, size or time) is mapped again. In a process running
/// sessions a mapping outlives the packs holding it (spec 044 FR22): the next sessions map the same
/// files, and each unmapping interrupts every processor running another of the process's threads.
fn mapping(path: &Path) -> Result<slean_pack::raw::Backing, IoError> {
    mapping_with(path, false)
}

/// Like [`mapping`], but re-stats `path` directly (what `fs_view`'s import saw of it aside)
/// and remaps if the file grew on disk (for instance after `lake_traces::fill_pack` appended a
/// trailing section in place).
fn mapping_fresh(path: &Path) -> Result<slean_pack::raw::Backing, IoError> {
    mapping_with(path, true)
}

fn mapping_with(path: &Path, fresh: bool) -> Result<slean_pack::raw::Backing, IoError> {
    // spec 017 DEC-13: serve an in-memory compiled module directly from RAM with zero syscalls.
    if slean_pack::mem_store::is_enabled()
        && let Some((_, pack)) = slean_pack::mem_store::global().get_by_path(path)
    {
        return Ok(pack.backing());
    }
    use crate::env::fs_view::{Facts, FileIdentity};
    // (the file's identity when mapped, the mapping, and in a process running sessions, a
    // reference that keeps it)
    type Map = (FileIdentity, std::sync::Weak<Mapped>, Option<Arc<Mapped>>);
    static MAPS: Facts<Map> = Facts::new();
    let identity = if fresh {
        crate::env::fs_view::refresh_stamp(path).ok_or_else(|| {
            std::fs::metadata(path)
                .map(|m| crate::env::fs_view::identity_of(&m))
                .map_err(|e| fail(path, &e))
                .unwrap_err()
        })?
    } else {
        identity(path)?
    };
    if !fresh
        && let Some((held, m, _)) = MAPS.get(path)
        && held == identity
        && let Some(m) = m.upgrade()
    {
        return Ok(m);
    }
    let map =
        slean_olean::archive::map_readonly(path).ok_or_else(|| fail(path, &"cannot be mapped"))?;
    let m = Arc::new(Mapped(map));
    let keep = lean_obj::session::enabled().then(|| m.clone());
    MAPS.put(path, (identity, Arc::downgrade(&m), keep));
    Ok(m)
}

/// The identity of the file at `path`, asked of the file system once an import (spec 044 FR22), or
/// why it cannot be read.
fn identity(path: &Path) -> Result<crate::env::fs_view::FileIdentity, IoError> {
    match crate::env::fs_view::stamp(path) {
        Some(identity) => Ok(identity),
        None => std::fs::metadata(path)
            .map(|m| crate::env::fs_view::identity_of(&m))
            .map_err(|e| fail(path, &e)),
    }
}

fn fail(path: &Path, e: &dyn std::fmt::Display) -> IoError {
    crate::env::module_data::user_error(&format!("failed to read '{}': {e}", path.display()))
}

fn bad(m: String) -> Error {
    Error::Directory(m)
}

impl PackMat {
    /// The pack at `path`, opened once a thread and kept (a package pack: its modules share the
    /// rows they reach; an import runs on one thread).
    pub fn open(path: &Path) -> Result<Rc<PackMat>, IoError> {
        let identity = identity(path)?;
        let at = OPEN_AT.with(|o| {
            o.borrow()
                .get(path)
                .filter(|(held, _)| *held == identity)
                .map(|(_, p)| p.clone())
        });
        if let Some(p) = at {
            return Ok(p);
        }
        // By content id: the same pack linked into several directories (a CDN install's one
        // object for a workspace) is one memo, and a pack replaced at the same path is read again.
        let id = pack_id(path).ok_or_else(|| fail(path, &"not a pack"))?;
        let p = match OPEN.with(|o| o.borrow().get(&id).cloned()) {
            Some(p) => p,
            None => {
                let p = Rc::new(PackMat::load(path)?);
                OPEN.with(|o| o.borrow_mut().insert(p.pack.content_id, p.clone()));
                p
            }
        };
        OPEN_AT.with(|o| {
            o.borrow_mut()
                .insert(path.to_path_buf(), (identity, p.clone()))
        });
        // spec 017 FR54: where its rows can be built again ([`row_object`]).
        pack_paths()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .entry(p.pack.content_id)
            .or_insert_with(|| path.to_path_buf());
        Ok(p)
    }

    /// [`PackMat::open`] of `path`, when the pack there is the one of content id `id`.
    fn open_as(path: &Path, id: [u8; 32]) -> Option<Rc<PackMat>> {
        let pack = PackMat::open(path).ok();
        pack.filter(|p| p.pack.content_id == id)
    }

    /// The pack at `path`, mapped read-only, nothing built yet. Package packs share a single
    /// process-wide [`SharedMemo`] keyed by `content_id` so concurrent sessions never duplicate
    /// multi-GiB memo tables; module packs use a short-lived local [`Lazy`] memo.
    pub fn load(path: &Path) -> Result<PackMat, IoError> {
        let pack = match Pack::open(mapping(path)?) {
            Ok(p) => p,
            Err(slean_pack::raw::Error::Truncated(_)) => {
                Pack::open(mapping_fresh(path)?).map_err(|e| fail(path, &e))?
            }
            Err(e) => return Err(fail(path, &e)),
        };
        Self::of(path, Arc::new(pack), true)
    }

    /// The pack `pack` of the file `path`. Without `allow_shared`, its memo is this thread's (cold
    /// deferred entry reads in `DEFERRED_OPEN` must not pin a process-wide [`SharedMemo`]).
    fn of(path: &Path, pack: Arc<Pack>, allow_shared: bool) -> Result<PackMat, IoError> {
        let tt = TermTables::of(&pack).map_err(|e| fail(path, &e))?;
        let [n_strs, _, n_nats, _, _] = tt.side_counts();
        let n_values = pack.values().map_err(|e| fail(path, &e))?.len();
        let n_consts = pack.consts().map_err(|e| fail(path, &e))?.len();
        let sizes = [
            n_strs as usize,
            n_nats as usize,
            tt.n_names as usize,
            tt.n_levels as usize,
            tt.n_exprs as usize,
            n_values as usize,
            n_consts as usize,
        ];
        // (spec 017 FR54: any pack's while its memo is kept, [`keep_memos`])
        let memo = if allow_shared
            && (pack.profile == slean_pack::format::Profile::Package as u8 || keeping_memos())
        {
            shared_memo_for(pack.content_id, sizes).memo()
        } else {
            Memo {
                strs: Table::Local(Lazy::new(sizes[0])),
                nats: Table::Local(Lazy::new(sizes[1])),
                names: Table::Local(Lazy::new(sizes[2])),
                levels: Table::Local(Lazy::new(sizes[3])),
                exprs: Table::Local(Lazy::new(sizes[4])),
                values: Table::Local(Lazy::new(sizes[5])),
                consts: Table::Local(Lazy::new(sizes[6])),
                ..Default::default()
            }
        };
        Ok(PackMat {
            path: path.to_path_buf(),
            pack,
            memo: std::cell::RefCell::new(memo),
            index: std::cell::OnceCell::new(),
        })
    }

    /// `f` with a builder over this pack (one at a time), in the persistent heap (spec 010 FR64).
    fn with<T>(&self, f: impl FnOnce(&mut Builder<'_>) -> Result<T, Error>) -> Result<T, Error> {
        let mut memo = self.memo.borrow_mut();
        let mut b = Builder {
            tt: TermTables::of(&self.pack)?,
            tables: (self.pack.values()?, self.pack.consts()?, self.pack.lists()?),
            m: &mut memo,
            scratch: Default::default(),
            vscratch: Default::default(),
        };
        slean_rt::alloc::persistent(|| f(&mut b))
    }

    /// The pack's [`PartIndex`].
    fn index(&self) -> Result<&PartIndex, Error> {
        let i = self.index.get_or_init(|| part_index(&self.pack));
        i.as_deref().map_err(|e| bad(e.clone()))
    }

    /// The rows of module `module`'s data chain (or with `ir` its IR chain) in its part rows.
    fn chain(&self, module: u32, ir: bool) -> &[u32] {
        let chain = self.index().ok().and_then(|i| i.1.get(&(module, ir)));
        chain.map_or(&[], |v| v)
    }

    /// Whether module `module` of the pack has a part of `level` (spec 017 FR45: the part files
    /// it would have; its IR chain's parts are levels 3 and 4, `.ir.sig` and `.ir`).
    pub fn has_part(&self, module: u32, level: u8) -> bool {
        let infos = self.index().map_or(&[][..], |i| &i.0[..]);
        self.chain(module, level >= 3)
            .iter()
            .any(|&i| infos[i as usize].level == level)
    }

    /// The parts of module `module` of the pack (its data parts, or with `ir` its IR parts, the
    /// first `limit`), each region named after the pack's file.
    pub fn parts_of(&self, module: u32, ir: bool, limit: usize) -> Result<Parts, Error> {
        self.parts_of_range(module, ir, 0, limit)
    }

    /// The number of parts of module `module`'s data chain (or with `ir` its IR chain).
    pub fn part_count(&self, module: u32, ir: bool) -> usize {
        self.chain(module, ir).len()
    }

    /// [`PackMat::parts_of`] of the parts `from..limit` of the chain alone (spec 017 FR65: an
    /// import builds the parts it reads, the later ones when a later import reads them).
    pub fn parts_of_range(
        &self,
        module: u32,
        ir: bool,
        from: usize,
        limit: usize,
    ) -> Result<Parts, Error> {
        let infos = &self.index()?.0;
        let chosen: Vec<&slean_pack::adapter::PartInfo> = self
            .chain(module, ir)
            .iter()
            .take(limit)
            .skip(from)
            .map(|&i| &infos[i as usize])
            .collect();
        self.with(|b| {
            let lists = b.tables.2;
            let mut parts = LArray::new();
            for p in chosen.iter().copied() {
                let mut const_names = Vec::with_capacity((p.consts.1 - p.consts.0) as usize);
                let mut constants = Vec::with_capacity(const_names.capacity());
                for i in p.consts.0..p.consts.1 {
                    let (name, ci) = b.constant(i)?;
                    const_names.push(name);
                    constants.push(ci);
                }
                let mut extra = Vec::new();
                for n in lists.get(p.extra)? {
                    extra.push(b.name(n)?);
                }
                let imports = b.value(p.imports)?;
                let entries = b.entries(p.entries, &self.path, &self.pack)?;
                let md = lean_types::compat::module_data_mk(
                    p.is_module,
                    LArray::from_obj(imports),
                    LArray::from_vec(const_names),
                    LArray::from_vec(constants),
                    LArray::from_vec(extra),
                    LArray::from_obj(entries),
                );
                // Named after the pack: the file it was built from, whose identity a kept import
                // checks (spec 011 FR32). A region of no bytes: nothing mapped, nothing to free
                // (slean-olean-abi's `CompactedRegion.free` leaves one alone).
                let file = FilePath::mk(LString::new(&self.path.to_string_lossy()));
                let region = CompactedRegion::mk(
                    file,
                    0,
                    false,
                    0,
                    0,
                    NonScalar::from_obj(md.clone().into_obj()),
                );
                parts = parts.push(Prod::new(md, region));
            }
            Ok(parts)
        })
    }
}

impl PackMat {
    /// The module row of the module named `m` in this pack, if it holds it: its INDEX's rows of
    /// `m`'s `Name.hash`, the names compared.
    pub fn module_row(&self, m: &Name) -> Result<Option<u32>, Error> {
        let hash = m.as_obj().ctor().map_or(1723, |c| c.u64(0));
        let index = slean_pack::index::Index::of(&self.pack)?;
        let modules = self.pack.modules()?;
        let tt = TermTables::of(&self.pack)?;
        for row in index.modules(hash) {
            if name_is(&tt, modules.get(row)?.name, m)? {
                return Ok(Some(row));
            }
        }
        Ok(None)
    }
}

/// Whether name row `id` of a pack is the name `m`.
fn name_is(tt: &TermTables<'_>, id: u32, m: &Name) -> Result<bool, Error> {
    Ok(cmp_name(tt, id, m)?.is_eq())
}

/// `Name.quickCmpAux` of name row `id` of a pack and the name `m` (slean-rt's `quick_cmp_aux`):
/// component by component from the last one, anonymous first, numbers before strings.
fn cmp_name(tt: &TermTables<'_>, mut id: u32, m: &Name) -> Result<std::cmp::Ordering, Error> {
    use lean_types::init::prelude::NameView as N;
    use slean_term::NameView as V;
    use std::cmp::Ordering::{Equal, Greater, Less};
    let mut n = m;
    loop {
        let (order, prefix, pre) = match (tt.name(id)?.view(), n.view()) {
            (V::Anonymous, N::Anonymous) => return Ok(Equal),
            (V::Anonymous, _) | (V::Num(..), N::Str { .. }) => return Ok(Less),
            (_, N::Anonymous) | (V::Str(..), N::Num { .. }) => return Ok(Greater),
            (V::Str(p, s), N::Str { pre, str }) => {
                (tt.str(s.0)?.as_bytes().cmp(str.as_bytes()), p, pre)
            }
            // (a row's number is under 2^64)
            (V::Num(p, k), N::Num { pre, i }) => (i.to_u64().map_or(Less, |i| k.cmp(&i)), p, pre),
        };
        if order != Equal {
            return Ok(order);
        }
        (id, n) = (prefix.0, pre);
    }
}

/// The package packs of a search-path directory: its `*.slean` files whose profile is a package
/// pack's (`lib/lean/core.slean`, a package's `<name>.package.slean`), found once an import
/// (spec 044 FR22).
pub fn package_packs(dir: &Path) -> Arc<Vec<PathBuf>> {
    static FOUND: crate::env::fs_view::Facts<(u64, Arc<Vec<PathBuf>>)> =
        crate::env::fs_view::Facts::new();
    crate::env::fs_view::once_an_import(&FOUND, dir, || {
        let mut out = Vec::new();
        // A directory one of whose packs could not be made raw is listed again next time (a
        // long-lived process, a session worker or Lake, keeps no listing a passing failure made).
        let mut failed = false;
        if let Ok(rd) = std::fs::read_dir(dir) {
            let mut files: Vec<PathBuf> = rd
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().is_some_and(|x| x == "slean") && p.is_file())
                .collect();
            files.sort();
            for f in files {
                if is_package_pack(&f) {
                    // spec 017 FR52: a pack shipped compact (a release's core, a CDN's object) is
                    // made raw once, where it is or in the cache, and read from there.
                    match slean_pack::install::raw_path(&f) {
                        Ok(raw) => out.push(raw),
                        Err(e) => {
                            failed = true;
                            slean_base::eprintln!("slean: {e}");
                        }
                    }
                }
            }
        }
        (Arc::new(out), !failed)
    })
}

/// Whether the file at `path` is a pack (a module pack or a package pack, raw or compact), by its
/// header's magic.
pub fn is_pack_file(path: &Path) -> bool {
    crate::env::fs_view::pack_header(path).is_some()
}

/// Whether the file at `path` is a package pack (raw or compact), by its header: the magic, then
/// the revision (u32 at 8) and the profile (byte 12).
pub fn is_package_pack(path: &Path) -> bool {
    crate::env::fs_view::pack_header(path).is_some_and(|h| h.package)
}

/// What the files of the module whose `.olean` path is `olean` say of the packs that may hold it
/// (spec 017 DEC-12, every reader's order), as the import sees the file system.
pub fn own_files(olean: &Path) -> slean_pack::held::Own {
    slean_pack::held::own_by(olean, crate::env::fs_view::exists, is_pack_file)
}

/// spec 017 FR54: the package pack that holds the module whose `.olean` path (as `findOLean` gives
/// it) is `olean`: one of the packs of the nearest directory above it that has package packs, the
/// module named by the path below that directory; `None` when none holds it.
pub fn holder_of(olean: &Path) -> Option<PathBuf> {
    holder_row(olean).map(|(p, _)| p)
}

/// [`holder_of`] with the module's row in the pack.
fn holder_row(olean: &Path) -> Option<(PathBuf, u32)> {
    // spec 017 DEC-12: no package pack holds a module whose own files are there
    if own_files(olean) != slean_pack::held::Own::Unsaid {
        return None;
    }
    let mut dir = olean.parent();
    while let Some(d) = dir {
        let packs = package_packs(d);
        if !packs.is_empty() {
            let stem = olean.with_extension("");
            let rel = stem.strip_prefix(d).ok()?;
            // Fast negative filter: skip opening/scanning multi-GiB package packs (e.g. a
            // workspace's `<pkg>.package.slean`) when none of `d`'s packs hold `rel`'s root.
            if let Some(first) = rel.components().next().and_then(|c| c.as_os_str().to_str())
                && !package_holds_root(d, first)
            {
                return None;
            }
            let mut m = c::name_anonymous();
            for comp in rel.components() {
                m = c::name_str(m, LString::new(&comp.as_os_str().to_string_lossy()));
            }
            return packs.iter().find_map(|p| {
                let row = PackMat::open(p).ok()?.module_row(&m).ok()??;
                Some((p.clone(), row))
            });
        }
        dir = d.parent();
    }
    None
}

/// spec 017 FR45, FR54: the package pack that holds the module part file `path` (a module's
/// `.olean`, `.olean.server`, `.olean.private`, `.ir.sig` or `.ir`, at the path `findOLean` gives
/// it), when the module has that part: what `IO.FS.realPath`, `IO.FS.metadata` and `pathExists`
/// answer for it (slean-rt's virtual file hook), as for a part a store holds.
pub fn part_holder(path: &Path) -> Option<PathBuf> {
    let s = path.to_str()?;
    // (the module's `.olean` path, the part's level: `.ir.sig` 3, `.ir` 4, as its chain's
    // parts are numbered)
    let (olean, level) = [
        (".olean.server", 1u8),
        (".olean.private", 2),
        (".ir.sig", 3),
        (".olean", 0),
        (".ir", 4),
    ]
    .iter()
    .find_map(|(suffix, level)| {
        s.strip_suffix(suffix)
            .map(|stem| (PathBuf::from(format!("{stem}.olean")), *level))
    })?;
    let (pack, row) = holder_row(&olean)?;
    PackMat::open(&pack)
        .ok()?
        .has_part(row, level)
        .then_some(pack)
}

/// spec 017 FR54: the modules the package packs of the search-path directory `dir` hold, each as
/// the path of its `.olean` under `dir` without the extension (what `findAllWithExt` lists them
/// as).
pub fn package_modules(dir: &Path) -> Vec<String> {
    let mut out = Vec::new();
    for path in package_packs(dir).iter() {
        if let Ok(pack) = PackMat::open(path) {
            out.extend(pack.module_paths().unwrap_or_default());
        }
    }
    out
}

/// Whether a package pack of the search-path directory `dir` holds a module of the root package
/// `pkg` (`findOLean`'s root, `Init` of `Init.Data.List`), its roots read again only when its
/// package packs change (spec 044 FR22: shared by a process's threads and sessions).
pub fn package_holds_root(dir: &Path, pkg: &str) -> bool {
    // (the packs read, by path and content id, and the roots they hold)
    type Roots = (Vec<(PathBuf, Option<[u8; 32]>)>, HashSet<String>);
    static ROOTS: crate::env::fs_view::Facts<Arc<Roots>> = crate::env::fs_view::Facts::new();
    let packs: Vec<_> = package_packs(dir)
        .iter()
        .map(|p| (p.clone(), pack_id(p)))
        .collect();
    if packs.is_empty() {
        return false;
    }
    if let Some(held) = ROOTS.get(dir)
        && held.0 == packs
    {
        return held.1.contains(pkg);
    }
    let mut roots = HashSet::default();
    for (path, _) in &packs {
        let Ok(pack) = PackMat::open(path) else {
            continue;
        };
        let _ = pack.roots(&mut roots);
    }
    let holds = roots.contains(pkg);
    ROOTS.put(dir, Arc::new((packs, roots)));
    holds
}

impl PackMat {
    /// Each of the pack's modules as the path of its `.olean` under its search-path directory,
    /// without the extension (`Init/Data/List`).
    fn module_paths(&self) -> Result<Vec<String>, Error> {
        let tt = TermTables::of(&self.pack)?;
        let modules = self.pack.modules()?;
        let mut out = Vec::with_capacity(modules.len() as usize);
        for row in 0..modules.len() {
            let mut n = modules.get(row)?.name;
            let mut parts = Vec::new();
            loop {
                match tt.name(n)?.view() {
                    slean_term::NameView::Anonymous => break,
                    slean_term::NameView::Str(p, s) => {
                        parts.push(tt.str(s.0)?.to_owned());
                        n = p.0;
                    }
                    slean_term::NameView::Num(p, k) => {
                        parts.push(k.to_string());
                        n = p.0;
                    }
                }
            }
            parts.reverse();
            out.push(parts.join("/"));
        }
        Ok(out)
    }
}

impl PackMat {
    /// Adds the root package of each of the pack's modules to `out`.
    fn roots(&self, out: &mut HashSet<String>) -> Result<(), Error> {
        let tt = TermTables::of(&self.pack)?;
        let modules = self.pack.modules()?;
        for row in 0..modules.len() {
            let mut n = modules.get(row)?.name;
            let mut root = None;
            loop {
                match tt.name(n)?.view() {
                    slean_term::NameView::Anonymous => break,
                    slean_term::NameView::Str(p, s) => {
                        root = Some(tt.str(s.0)?.to_owned());
                        n = p.0;
                    }
                    slean_term::NameView::Num(p, k) => {
                        root = Some(k.to_string());
                        n = p.0;
                    }
                }
            }
            if let Some(r) = root {
                out.insert(r);
            }
        }
        Ok(())
    }
}

/// spec 017 FR54: the parts of module `m` (its data parts, or with `ir` its IR parts) from a
/// package pack of the search-path directory `dir` that holds it; `None` when none holds it.
pub fn read_package(
    dir: &Path,
    m: &Name,
    ir: bool,
    limit: usize,
) -> Option<Result<Parts, IoError>> {
    for path in package_packs(dir).iter() {
        let pack = match PackMat::open(path) {
            Ok(p) => p,
            Err(e) => return Some(Err(e)),
        };
        match pack.module_row(m) {
            Ok(Some(row)) => {
                let id = pack.pack.content_id;
                let total = pack.part_count(row, ir);
                let need = limit.min(total);
                let _flight = match claim_or_wait_part((id, row, ir), need) {
                    Ok(p) => return Some(Ok(p)),
                    Err(g) => g,
                };
                READING.with(|r| {
                    if let Some(ahead) = r.borrow_mut().as_mut() {
                        ahead.found(path, row);
                    }
                });
                let parts = match parts_to(&pack, path, row, ir, need, total) {
                    Ok(p) => p,
                    Err(e) => return Some(Err(e)),
                };
                return Some(Ok(preloaded_parts(id, row, ir, need).unwrap_or(parts)));
            }
            Ok(None) => {}
            Err(e) => return Some(Err(fail(path, &e))),
        }
    }
    None
}

/// The parts of the module pack at `path` ([`PackMat::parts_of`] of its one module), the pack
/// unmapped afterwards (a module pack shares nothing with another).
pub fn read_parts(path: &Path, ir: bool, limit: usize) -> Result<Parts, IoError> {
    let _flight = if let Some(id) = pack_id(path) {
        match claim_or_wait_part((id, 0, ir), limit) {
            Ok(p) => return Ok(p),
            Err(g) => Some(g),
        }
    } else {
        None
    };
    let p = PackMat::load(path)?;
    let p_id = p.pack.content_id;
    let total = p.part_count(0, ir);
    let need = limit.min(total);
    let parts = parts_to(&p, path, 0, ir, need, total);
    // Every object built is the parts' (only the rows they reach were built), kept persistent:
    // the memo's references are let go of without releasing each (its tables themselves freed).
    p.memo.into_inner().forget();
    let parts = parts?;
    Ok(preloaded_parts(p_id, 0, ir, need).unwrap_or(parts))
}

/// The little-endian `N`-byte words of `b`, each read by `f` (a scalar array's, a number's limbs).
fn le<const N: usize, T>(b: &[u8], f: fn([u8; N]) -> T) -> Vec<T> {
    b.as_chunks::<N>().0.iter().map(|&c| f(c)).collect()
}

/// The widest loose bound variable range a Lean term has (`Expr.mkData`'s bound).
const MAX_LOOSE_BVAR_RANGE: u64 = (1 << 20) - 1;

/// Builds the objects of a pack's rows into its memo, each once, children first.
struct Builder<'a> {
    tt: TermTables<'a>,
    tables: (Values<'a>, Consts<'a>, Lists<'a>),
    m: &'a mut Memo,
    /// [`Builder::expr`]'s steps and results, [`Builder::name`]'s chain: kept across rows.
    scratch: ((Vec<ExprJob>, Vec<Expr>), Vec<(u32, slean_term::NameView)>),
    /// [`Builder::value`]'s rows to visit or build, their references, and a row's objects.
    vscratch: (
        Vec<(u32, Option<(usize, ValueView<'a>)>)>,
        Vec<Ref>,
        Vec<Obj>,
    ),
}

/// A subterm to visit, or a node to build from its subterms' objects ([`Builder::expr`]).
#[derive(Clone, Copy)]
enum ExprJob {
    Visit(u32),
    Build(u32, slean_term::ExprView),
}

impl Builder<'_> {
    fn str(&mut self, id: u32) -> Result<LString, Error> {
        if let Some(s) = self.m.strs.get(id as usize) {
            return Ok(s);
        }
        let s = LString::new(self.tt.str(id)?);
        Ok(self.m.strs.set(id as usize, s))
    }

    fn big_nat(&mut self, id: u32) -> Result<Nat, Error> {
        if let Some(n) = self.m.nats.get(id as usize) {
            return Ok(n);
        }
        let n = Nat::from_limbs(&self.tt.nat(id)?.to_u64_digits());
        Ok(self.m.nats.set(id as usize, n))
    }

    fn nat_value(&mut self, v: slean_term::NatValue) -> Result<Nat, Error> {
        Ok(match v {
            slean_term::NatValue::Small(n) => Nat::from_u64(n),
            slean_term::NatValue::Big(id) => self.big_nat(id.0)?,
        })
    }

    /// spec 017 FR59: a part's `entries` (`Array (Name × Array EnvExtensionEntry)`), each pair built
    /// but the entries of a [`DEFERRED_EXTS`] extension: an array that gets them when they are first
    /// read ([`defer`]).
    fn entries(&mut self, row: u32, path: &Path, pack: &Arc<Pack>) -> Result<Obj, Error> {
        let values = self.tables.0;
        let arr = values.get(row)?;
        if arr.kind != value_kind::ARRAY {
            return self.value(row);
        }
        let mut out = Vec::with_capacity(arr.len());
        for f in arr.fields() {
            let f = f?;
            let Ref::Value(pv) = f else {
                out.push(self.obj(f)?);
                continue;
            };
            let pair = values.get(pv)?;
            let mut fs = pair.fields();
            let deferred = match (pair.kind == value_kind::CTOR, fs.next(), fs.next()) {
                (true, Some(Ok(Ref::Name(n))), Some(Ok(Ref::Value(es)))) if self.deferred(n)? => {
                    let entries = values.get(es)?;
                    let some = entries.kind == value_kind::ARRAY && entries.len() > 0;
                    some.then(|| (n, es, entries.len()))
                }
                _ => None,
            };
            match deferred {
                // (built with the rest, the rows they share once, where nothing may wait; and recorded
                // all the same: [`deferred_source`])
                Some((n, es, len)) if defers_nothing() => {
                    let array = LArray::<Obj>::from_obj(self.value(es)?);
                    array.as_obj().mark_persistent();
                    let built = crate::sync::OnceLock::from(Ok(()));
                    Deferred::record(&array, Arc::from(path), pack.clone(), (es, len), built);
                    out.push(Prod::new(self.name(n)?, array).into_obj());
                }
                Some((n, es, len)) => {
                    let array = defer(Arc::from(path), pack.clone(), es, len);
                    out.push(Prod::new(self.name(n)?, array).into_obj());
                }
                None => out.push(self.value(pv)?),
            }
        }
        Ok(LArray::from_vec(out).into_obj())
    }

    /// The elements of the array at value row `row`, persistent.
    fn elements(&mut self, row: u32) -> Result<Vec<lean_obj::Persistent<Obj>>, Error> {
        let values = self.tables.0;
        let array = values.get(row)?;
        let mut out = Vec::with_capacity(array.len());
        for f in array.fields() {
            let x = self.obj(f?)?;
            x.mark_persistent();
            out.extend(lean_obj::Persistent::of(&x));
        }
        Ok(out)
    }

    /// Whether name `n` of the pack is one of [`DEFERRED_EXTS`] (memoized by id).
    fn deferred(&mut self, n: u32) -> Result<bool, Error> {
        if let Some(&d) = self.m.deferred_names.get(&n) {
            return Ok(d);
        }
        let mut d = false;
        for want in deferred_ext_names() {
            if name_is(&self.tt, n, &want)? {
                d = true;
                break;
            }
        }
        self.m.deferred_names.insert(n, d);
        Ok(d)
    }

    /// Name `id`, its unbuilt prefixes first.
    #[inline]
    fn name(&mut self, id: u32) -> Result<Name, Error> {
        if let Some(n) = self.m.names.get(id as usize) {
            return Ok(n);
        }
        self.build_name(id)
    }

    /// Name `id`, not built yet ([`Builder::name`]).
    fn build_name(&mut self, id: u32) -> Result<Name, Error> {
        use slean_term::NameView as V;
        // The unbuilt rows up from `id`, each decoded once, to the first prefix built (or the
        // anonymous name); then each built on the one before it.
        let (mut chain, mut n) = (std::mem::take(&mut self.scratch.1), id);
        let mut prefix = loop {
            match self.tt.name(n)?.view() {
                V::Anonymous => break self.m.names.set(n as usize, c::name_anonymous()),
                v @ (V::Str(p, _) | V::Num(p, _)) => {
                    chain.push((n, v));
                    if let Some(b) = self.m.names.get(p.0 as usize) {
                        break b;
                    }
                    n = p.0;
                }
            }
        };
        while let Some((n, v)) = chain.pop() {
            let built = match v {
                V::Str(_, s) => {
                    let s = self.str(s.0)?;
                    c::name_str(prefix, s)
                }
                V::Num(_, k) => c::name_num(prefix, Nat::from_u64(k)),
                V::Anonymous => unreachable!("a prefix chain holds no anonymous row"),
            };
            prefix = self.m.names.set(n as usize, built);
        }
        self.scratch.1 = chain;
        Ok(prefix)
    }

    /// Level `id`, its unbuilt children first.
    fn level(&mut self, id: u32) -> Result<Level, Error> {
        use slean_term::LevelView as V;
        if let Some(l) = self.m.levels.get(id as usize) {
            return Ok(l);
        }
        let mut stack = vec![(id, false)];
        while let Some((l, ready)) = stack.pop() {
            if self.m.levels.has(l as usize) {
                continue;
            }
            let v = self.tt.level(l)?;
            if !ready {
                stack.push((l, true));
                let kids: &[slean_term::LevelId] = match &v {
                    V::Succ(a) => std::slice::from_ref(a),
                    V::Max(a, b) | V::IMax(a, b) => &[*a, *b],
                    _ => &[],
                };
                for k in kids {
                    if !self.m.levels.has(k.0 as usize) {
                        stack.push((k.0, false));
                    }
                }
                continue;
            }
            let get = |m: &Memo, k: slean_term::LevelId| m.levels.get(k.0 as usize);
            let built = match v {
                V::Zero => c::level_zero(),
                V::Succ(a) => c::level_succ(get(self.m, a).ok_or_else(|| bad("level".into()))?),
                V::Max(a, b) => c::level_max(
                    get(self.m, a).ok_or_else(|| bad("level".into()))?,
                    get(self.m, b).ok_or_else(|| bad("level".into()))?,
                ),
                V::IMax(a, b) => c::level_imax(
                    get(self.m, a).ok_or_else(|| bad("level".into()))?,
                    get(self.m, b).ok_or_else(|| bad("level".into()))?,
                ),
                V::Param(n) => c::level_param(self.name(n.0)?),
                V::MVar(n) => c::level_mvar(LevelMVarId::mk(self.name(n.0)?)),
            };
            self.m.levels.set(l as usize, built);
        }
        self.m
            .levels
            .get(id as usize)
            .ok_or_else(|| bad(format!("level {id} not built")))
    }

    fn level_list(&mut self, id: u32) -> Result<List<Level>, Error> {
        if let Some(l) = self.m.level_lists.get(&id) {
            return Ok(l.clone());
        }
        let mut ls = Vec::new();
        for l in self.tt.levels(id)? {
            ls.push(self.level(l.0)?);
        }
        let l = List::from_vec(ls);
        self.m.level_lists.insert(id, l.clone());
        Ok(l)
    }

    fn substring(&mut self, s: slean_term::Substring) -> Result<SubstringRaw, Error> {
        Ok(SubstringRaw::mk(
            self.str(s.str.0)?,
            PosRaw::mk(Nat::from_u64(s.start)),
            PosRaw::mk(Nat::from_u64(s.stop)),
        ))
    }

    fn source_info(&mut self, i: slean_term::SourceInfo) -> Result<SourceInfo, Error> {
        Ok(match i {
            slean_term::SourceInfo::Original {
                leading,
                pos,
                trailing,
                end_pos,
            } => SourceInfo::original(
                self.substring(leading)?,
                PosRaw::mk(Nat::from_u64(pos)),
                self.substring(trailing)?,
                PosRaw::mk(Nat::from_u64(end_pos)),
            ),
            slean_term::SourceInfo::Synthetic {
                pos,
                end_pos,
                canonical,
            } => SourceInfo::synthetic(
                PosRaw::mk(Nat::from_u64(pos)),
                PosRaw::mk(Nat::from_u64(end_pos)),
                canonical,
            ),
            slean_term::SourceInfo::None => SourceInfo::none(),
        })
    }

    /// Syntax node `id` (its arguments earlier nodes, built first).
    fn syntax(&mut self, id: u32) -> Result<Syntax, Error> {
        if let Some(s) = self.m.syntax.get(&id) {
            return Ok(s.clone());
        }
        let s = match self.tt.syntax(id)? {
            slean_term::SyntaxNode::Missing => Syntax::missing(),
            slean_term::SyntaxNode::Node { info, kind, args } => {
                let info = self.source_info(info)?;
                let mut xs = Vec::with_capacity(args.len());
                for a in args {
                    xs.push(self.syntax(a.0)?);
                }
                Syntax::node(info, self.name(kind.0)?, LArray::from_vec(xs))
            }
            slean_term::SyntaxNode::Atom { info, val } => {
                let info = self.source_info(info)?;
                Syntax::atom(info, self.str(val.0)?)
            }
            slean_term::SyntaxNode::Ident {
                info,
                raw_val,
                val,
                preresolved,
            } => {
                let info = self.source_info(info)?;
                let raw = self.substring(raw_val)?;
                let mut ps = Vec::with_capacity(preresolved.len());
                for p in preresolved {
                    ps.push(match p {
                        slean_term::Preresolved::Namespace(n) => {
                            Preresolved::namespace(self.name(n.0)?)
                        }
                        slean_term::Preresolved::Decl(n, fields) => {
                            let mut fs = Vec::with_capacity(fields.len());
                            for f in fields {
                                fs.push(self.str(f.0)?);
                            }
                            Preresolved::decl(self.name(n.0)?, List::from_vec(fs))
                        }
                    });
                }
                Syntax::ident(info, raw, self.name(val.0)?, List::from_vec(ps))
            }
        };

        self.m.syntax.insert(id, s.clone());
        Ok(s)
    }

    fn mdata(&mut self, id: u32) -> Result<KVMap, Error> {
        if let Some(m) = self.m.mdatas.get(&id) {
            return Ok(m.clone());
        }
        let kv = self.tt.mdata(id)?;
        let mut entries = Vec::with_capacity(kv.0.len());
        for (k, v) in kv.0 {
            let v = match v {
                slean_term::DataValue::String(s) => DataValue::of_string(self.str(s.0)?),
                slean_term::DataValue::Bool(b) => DataValue::of_bool(b),
                slean_term::DataValue::Name(n) => DataValue::of_name(self.name(n.0)?),
                slean_term::DataValue::Nat(n) => DataValue::of_nat(self.nat_value(n)?),
                slean_term::DataValue::Int { neg, mag } => {
                    let m = self.nat_value(mag)?;
                    let i = Int::of_nat(&m);
                    DataValue::of_int(if neg { i.neg() } else { i })
                }
                slean_term::DataValue::Syntax(s) => DataValue::of_syntax(self.syntax(s.0)?),
            };
            entries.push(Prod::new(self.name(k.0)?, v));
        }
        let m = KVMap::mk(List::from_vec(entries));
        self.m.mdatas.insert(id, m.clone());
        Ok(m)
    }

    /// Expression `id`, its unbuilt subterms first: each node looked up once (built: its object)
    /// or decoded once, its subterms visited, then built from their objects on a result stack.
    fn expr(&mut self, id: u32) -> Result<Expr, Error> {
        use slean_term::ExprView as V;
        if let Some(e) = self.m.exprs.get(id as usize) {
            return Ok(e);
        }
        let (mut jobs, mut out) = std::mem::take(&mut self.scratch.0);
        jobs.push(ExprJob::Visit(id));
        'jobs: while let Some(job) = jobs.pop() {
            let (e, v) = match job {
                ExprJob::Visit(e) => 'leaf: {
                    if let Some(x) = self.m.exprs.get(e as usize) {
                        out.push(x);
                        continue 'jobs;
                    }
                    let v = self.tt.expr(e)?;
                    // The node's build, then its subterms' visits, the first on top.
                    let (build, visit) = (ExprJob::Build(e, v), ExprJob::Visit);
                    match v {
                        V::App(f, a) => jobs.extend([build, visit(a.0), visit(f.0)]),
                        V::Lam(_, t, b, _) | V::Pi(_, t, b, _) => {
                            jobs.extend([build, visit(b.0), visit(t.0)])
                        }
                        V::Let(_, t, val, b, _) => {
                            jobs.extend([build, visit(b.0), visit(val.0), visit(t.0)])
                        }
                        V::MData(_, x) | V::Proj(_, _, x) => jobs.extend([build, visit(x.0)]),
                        _ => break 'leaf (e, v),
                    }
                    continue 'jobs;
                }
                ExprJob::Build(e, v) => (e, v),
            };
            let x = self.build_expr_node(e, v, &mut out)?;
            out.push(self.m.exprs.set(e as usize, x));
        }
        let r = out.pop();
        self.scratch.0 = (jobs, out);
        r.ok_or_else(|| bad(format!("expression {id} not built")))
    }

    /// Node `e` of view `v` built from its subterms' objects, the last ones on `out`.
    fn build_expr_node(
        &mut self,
        e: u32,
        v: slean_term::ExprView,
        out: &mut Vec<Expr>,
    ) -> Result<Expr, Error> {
        use slean_term::ExprView as V;
        let bi = |b: slean_term::BinderInfo| match b {
            slean_term::BinderInfo::Default => BinderInfo::Default,
            slean_term::BinderInfo::Implicit => BinderInfo::Implicit,
            slean_term::BinderInfo::StrictImplicit => BinderInfo::StrictImplicit,
            slean_term::BinderInfo::InstImplicit => BinderInfo::InstImplicit,
        };
        let mut take = || {
            out.pop()
                .ok_or_else(|| bad(format!("expression {e}: a subterm not built")))
        };
        Ok(match v {
            // A loose range past `Expr.mkData`'s 2^20 - 1 is its internal panic: a pack's row
            // is refused instead.
            V::BVar(i) if u64::from(i) >= MAX_LOOSE_BVAR_RANGE => {
                return Err(bad(format!(
                    "expression {e}: bound variable {i} past Lean's range"
                )));
            }
            V::BVar(i) => c::expr_bvar(Nat::from_u64(i as u64)),
            V::FVar(f) => c::expr_fvar(FVarId::mk(self.name(f.0)?)),
            V::MVar(n) => c::expr_mvar(MVarId::mk(self.name(n.0)?)),
            V::Sort(l) => c::expr_sort(self.level(l.0)?),
            V::Const(n, ls) => {
                let ls = self.level_list(ls.0)?;
                c::expr_const(self.name(n.0)?, ls)
            }
            V::App(..) => {
                let a = take()?;
                let f = take()?;
                c::expr_app(f, a)
            }
            V::Lam(n, _, _, i) => {
                let b = take()?;
                let t = take()?;
                c::expr_lam(self.name(n.0)?, t, b, bi(i))
            }
            V::Pi(n, _, _, i) => {
                let b = take()?;
                let t = take()?;
                c::expr_forall_e(self.name(n.0)?, t, b, bi(i))
            }
            V::Let(n, _, _, _, nondep) => {
                let b = take()?;
                let val = take()?;
                let t = take()?;
                c::expr_let_e(self.name(n.0)?, t, val, b, nondep)
            }
            V::NatSmall(n) => c::expr_lit(Literal::nat_val(Nat::from_u64(n))),
            V::NatBig(n) => {
                let n = self.big_nat(n.0)?;
                c::expr_lit(Literal::nat_val(n))
            }
            V::Str(s) => {
                let s = self.str(s.0)?;
                c::expr_lit(Literal::str_val(s))
            }
            V::MData(m, _) => {
                let x = take()?;
                let m = self.mdata(m.0)?;
                c::expr_mdata(m, x)
            }
            V::Proj(n, i, _) => {
                let x = take()?;
                c::expr_proj(self.name(n.0)?, Nat::from_u64(i as u64), x)
            }
        })
    }

    /// The object of a reference (its row built first).
    fn obj(&mut self, r: Ref) -> Result<Obj, Error> {
        Ok(match r {
            Ref::Scalar(v) => Obj::boxed(v as usize),
            Ref::Value(v) | Ref::Nat(v) => self.value(v)?,
            Ref::Name(n) => self.name(n)?.into_obj(),
            Ref::Level(l) => self.level(l)?.into_obj(),
            Ref::Expr(e) => self.expr(e)?.into_obj(),
            Ref::Str(s) => self.str(s)?.into_obj(),
        })
    }

    /// Value `id`, the unbuilt values it refers to first, each row's references decoded once (the
    /// lists are taken: a field's build, an expression's metadata, can build values again).
    fn value(&mut self, id: u32) -> Result<Obj, Error> {
        if let Some(o) = self.m.values.get(id as usize) {
            return Ok(o);
        }
        let values = self.tables.0;
        let (mut stack, mut refs, mut fields) = std::mem::take(&mut self.vscratch);
        stack.clear();
        stack.push((id, None));
        while let Some((v, at)) = stack.pop() {
            let (start, row) = match at {
                Some(at) => at,
                None if self.m.values.has(v as usize) => continue,
                None => {
                    let (row, start, before) = (values.get(v)?, refs.len(), stack.len());
                    for f in row.fields() {
                        refs.push(f?);
                    }
                    stack.push((v, Some((start, row))));
                    for &r in &refs[start..] {
                        if let Ref::Value(k) | Ref::Nat(k) = r
                            && !self.m.values.has(k as usize)
                        {
                            stack.push((k, None));
                        }
                    }
                    if stack.len() > before + 1 {
                        continue;
                    }
                    // Every value it holds built: built now.
                    stack.pop();
                    (start, row)
                }
            };
            fields.clear();
            for &r in &refs[start..] {
                fields.push(self.obj(r)?);
            }
            refs.truncate(start);
            let o = match row.kind {
                value_kind::CTOR => Obj::new_ctor_from(row.tag, fields.drain(..), row.scalars),
                value_kind::ARRAY => LArray::from_vec(std::mem::take(&mut fields)).into_obj(),
                value_kind::SARRAY => match row.tag {
                    8 => LScalarArray::from_slice(&le(row.scalars, f64::from_le_bytes)).into_obj(),
                    4 => LScalarArray::from_slice(&le(row.scalars, f32::from_le_bytes)).into_obj(),
                    _ => LScalarArray::<u8>::from_slice(row.scalars).into_obj(),
                },
                value_kind::NAT => {
                    let limbs = le(row.scalars, u64::from_le_bytes);
                    if row.tag != 0 {
                        Int::from_parts(true, &limbs).into_obj()
                    } else {
                        Nat::from_limbs(&limbs).into_obj()
                    }
                }
                value_kind::THUNK => {
                    let x = fields.drain(..).next().unwrap_or_else(|| Obj::boxed(0));
                    if row.tag == slean_olean::image::TAG_TASK {
                        lean_obj::LTask::<Obj>::pure(x).into_obj()
                    } else {
                        lean_obj::LThunk::<Obj>::pure(x).into_obj()
                    }
                }
                k => return Err(bad(format!("a value row of kind {k}"))),
            };
            self.m.values.set(v as usize, o);
        }
        self.vscratch = (stack, refs, fields);
        self.m
            .values
            .get(id as usize)
            .ok_or_else(|| bad(format!("value {id} not built")))
    }

    fn names_list(&mut self, ns: &[slean_term::NameId]) -> Result<List<Name>, Error> {
        let mut out = Vec::with_capacity(ns.len());
        for n in ns {
            out.push(self.name(n.0)?);
        }
        Ok(List::from_vec(out))
    }

    /// Constant row `id`: its name and its `ConstantInfo`.
    fn constant(&mut self, id: u32) -> Result<(Name, ConstantInfo), Error> {
        let row = self.tables.1.get(id)?;
        let name = self.name(row.name)?;
        if let Some(ci) = self.m.consts.get(id as usize) {
            return Ok((name, ci));
        }
        let ci = slean_pack::adapter::const_info(&row, &self.tables.2, &self.tables.0)
            .map_err(|e| bad(e.to_string()))?;
        let built = self.constant_info(&ci)?;
        Ok((name, self.m.consts.set(id as usize, built)))
    }

    fn constant_info(
        &mut self,
        ci: &od::ConstantInfo<slean_term::NameId, slean_term::ExprId>,
    ) -> Result<ConstantInfo, Error> {
        let cv0 = ci.cv();
        let lps = self.names_list(&cv0.level_params)?;
        let cv = ConstantVal::mk(self.name(cv0.name.0)?, lps, self.expr(cv0.ty.0)?);
        let nat = Nat::from_u64;
        Ok(match ci {
            od::ConstantInfo::Axiom { is_unsafe, .. } => {
                ConstantInfo::axiom_info(AxiomVal::mk(cv, *is_unsafe))
            }
            od::ConstantInfo::Defn {
                value,
                hints,
                safety,
                all,
                ..
            } => ConstantInfo::defn_info(DefinitionVal::mk(
                cv,
                self.expr(value.0)?,
                match hints {
                    od::ReducibilityHints::Opaque => ReducibilityHints::opaque(),
                    od::ReducibilityHints::Abbrev => ReducibilityHints::abbrev(),
                    od::ReducibilityHints::Regular(h) => ReducibilityHints::regular(*h),
                },
                match safety {
                    od::DefinitionSafety::Unsafe => DefinitionSafety::Unsafe,
                    od::DefinitionSafety::Safe => DefinitionSafety::Safe,
                    od::DefinitionSafety::Partial => DefinitionSafety::Partial,
                },
                self.names_list(all)?,
            )),
            od::ConstantInfo::Thm { value, all, .. } => ConstantInfo::thm_info(TheoremVal::mk(
                cv,
                self.expr(value.0)?,
                self.names_list(all)?,
            )),
            od::ConstantInfo::Opaque {
                value,
                is_unsafe,
                all,
                ..
            } => ConstantInfo::opaque_info(OpaqueVal::mk(
                cv,
                self.expr(value.0)?,
                *is_unsafe,
                self.names_list(all)?,
            )),
            od::ConstantInfo::Quot { kind, .. } => ConstantInfo::quot_info(QuotVal::mk(
                cv,
                match kind {
                    od::QuotKind::Type => QuotKind::Type,
                    od::QuotKind::Ctor => QuotKind::Ctor,
                    od::QuotKind::Lift => QuotKind::Lift,
                    od::QuotKind::Ind => QuotKind::Ind,
                },
            )),
            od::ConstantInfo::Induct {
                num_params,
                num_indices,
                all,
                ctors,
                num_nested,
                is_rec,
                is_unsafe,
                is_reflexive,
                ..
            } => ConstantInfo::induct_info(InductiveVal::mk(
                cv,
                nat(*num_params),
                nat(*num_indices),
                self.names_list(all)?,
                self.names_list(ctors)?,
                nat(*num_nested),
                *is_rec,
                *is_unsafe,
                *is_reflexive,
            )),
            od::ConstantInfo::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
                is_unsafe,
                ..
            } => ConstantInfo::ctor_info(ConstructorVal::mk(
                cv,
                self.name(induct.0)?,
                nat(*cidx),
                nat(*num_params),
                nat(*num_fields),
                *is_unsafe,
            )),
            od::ConstantInfo::Rec {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
                is_unsafe,
                ..
            } => {
                let mut rs = Vec::with_capacity(rules.len());
                for r in rules {
                    rs.push(RecursorRule::mk(
                        self.name(r.ctor.0)?,
                        nat(r.nfields),
                        self.expr(r.rhs.0)?,
                    ));
                }
                ConstantInfo::rec_info(RecursorVal::mk(
                    cv,
                    self.names_list(all)?,
                    nat(*num_params),
                    nat(*num_indices),
                    nat(*num_motives),
                    nat(*num_minors),
                    List::from_vec(rs),
                    *k,
                    *is_unsafe,
                ))
            }
        })
    }
}

/// spec 017 FR54, FR58: the parts built from packs in this process, persistent, by pack (its
/// content id, as [`PackMat::open`] keeps packs: the one pack a CDN install links into each
/// package's directory is found through whichever link a reader names), module row and chain
/// (data or IR): a later import in the process (a session's, a Lake worker's next module, a REPL's
/// next command) reads them instead of building them again, also after building them ahead
/// ([`preload_imports`]), whose walk finds a module through the first search-path directory
/// holding it where Lake's `--setup` names its package's link (keyed by path, every part
/// `lake build` read missed: 18 s of a 24 s file importing Mathlib).
type Preloaded = HashMap<([u8; 32], u32, bool), (lean_obj::Persistent<Parts>, bool)>;

fn preloaded() -> &'static crate::sync::Mutex<Preloaded> {
    static P: crate::sync::OnceLock<crate::sync::Mutex<Preloaded>> = crate::sync::OnceLock::new();
    P.get_or_init(Default::default)
}

/// The content id in the header of the pack at `path` (bytes 48..80, after the magic), read
/// alone: what a process's built parts and open packs are keyed by, so that a pack replaced
/// since (a rebuilt module, an updated toolchain) is read again.
pub(crate) fn pack_id(path: &Path) -> Option<[u8; 32]> {
    crate::env::fs_view::pack_header(path)?.id
}

/// The first `limit` of the parts built ahead for module `row` of the pack whose content id is
/// `id`, if any.
fn preloaded_parts(id: [u8; 32], row: u32, ir: bool, limit: usize) -> Option<Parts> {
    let (p, complete) = kept_parts(id, row, ir)?;
    if limit >= p.len() {
        // A chain built only in part (spec 017 FR65) answers only for what it holds.
        return (complete || limit == p.len()).then_some(p);
    }
    Some(LArray::from_vec(p.iter().take(limit).cloned().collect()))
}

/// The parts kept for module `row` of the pack `id` ([`keep_parts`]) and whether they are its
/// whole chain.
fn kept_parts(id: [u8; 32], row: u32, ir: bool) -> Option<(Parts, bool)> {
    preloaded()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&(id, row, ir))
        .map(|(p, complete)| (p.to_owned(), *complete))
}

/// spec 017 FR65: the first `need` parts of module `row`'s chain of `pack` (at `path`): those
/// kept, and the others built now and kept with them; `total` is the chain's length.
fn parts_to(
    pack: &PackMat,
    path: &Path,
    row: u32,
    ir: bool,
    need: usize,
    total: usize,
) -> Result<Parts, IoError> {
    extend_kept(pack, row, ir, need, total).map_err(|e| fail(path, &e))
}

/// [`parts_to`], its failure the pack's.
fn extend_kept(
    pack: &PackMat,
    row: u32,
    ir: bool,
    need: usize,
    total: usize,
) -> Result<Parts, Error> {
    let id = pack.pack.content_id;
    let have = kept_parts(id, row, ir).map(|(p, _)| p);
    let from = have.as_ref().map_or(0, |p| p.len());
    let mut all: Vec<_> = have
        .map(|p| p.iter().cloned().collect())
        .unwrap_or_default();
    if from < need {
        let more = pack.parts_of_range(row, ir, from, need)?;
        all.extend(more.iter().cloned());
    }
    let parts = LArray::from_vec(all);
    keep_parts(id, row, ir, &parts, parts.len() >= total);
    Ok(parts)
}

/// spec 015 FR73: the content ids of the packs read, each with the number standing for it: its place
/// in the list, given once, never to another content.
#[derive(Default)]
struct Numbers {
    of: HashMap<[u8; 32], u64>,
    ids: Vec<[u8; 32]>,
}

static NUMBERS: slean_base::sync::LazyLock<slean_base::sync::Mutex<Numbers>> =
    slean_base::sync::LazyLock::new(Default::default);

/// spec 015 FR73: the number standing for the content id `id` of a pack ([`Numbers`]).
fn number_of(id: [u8; 32]) -> u64 {
    let mut numbers = NUMBERS.lock().unwrap_or_else(|e| e.into_inner());
    let Numbers { of, ids } = &mut *numbers;
    *of.entry(id).or_insert_with(|| {
        ids.push(id);
        ids.len() as u64 - 1
    })
}

/// spec 015 FR73: the number ([`number_of`]) of the pack each kept part's data ([`keep_parts`]) was
/// read from, by the data's address (persistent, never freed).
fn data_packs() -> &'static slean_base::sync::RwLock<HashMap<usize, u64>> {
    static D: slean_base::sync::OnceLock<slean_base::sync::RwLock<HashMap<usize, u64>>> =
        slean_base::sync::OnceLock::new();
    D.get_or_init(Default::default)
}

/// spec 015 FR73: for each of `objects`, a number standing for the content of the pack an import read
/// it from, when it is a module's data or the marker of its deferred entries
/// ([`is_deferred_marker`]); `None` for any other object. A pack's content id covers every part of
/// the modules it holds, so a module read from packs of one number is the same build of it, whichever
/// parts (public, private, IR) each import read.
///
/// Each table is read under its own lock, one after the other, and nothing is called under either:
/// an import adds to both, and while it waits to, no other thread can start reading.
pub fn pack_numbers(objects: &[&Obj]) -> Vec<Option<u64>> {
    let mut numbers: Vec<Option<u64>> = {
        let data = data_packs().read().unwrap_or_else(|e| e.into_inner());
        objects
            .iter()
            .map(|o| data.get(&o.addr()).copied())
            .collect()
    };
    let deferred = deferred_table().read().unwrap_or_else(|e| e.into_inner());
    for (o, n) in objects.iter().zip(&mut numbers) {
        if n.is_none() {
            *n = deferred.get(&o.addr()).map(|d| d.number);
        }
    }
    numbers
}

/// spec 044 FR22: for each of `objects` as in [`pack_numbers`], the content id of the pack an import read it
/// from.
pub fn packs_read(objects: &[&Obj]) -> Vec<Option<[u8; 32]>> {
    let read = pack_numbers(objects);
    let numbers = NUMBERS.lock().unwrap_or_else(|e| e.into_inner());
    let id = |n: u64| numbers.ids.get(n as usize).copied();
    read.into_iter().map(|n| n.and_then(id)).collect()
}

/// spec 044 FR22: notes that the modules of a loaded snapshot's environment, by its regions, were read from
/// the packs the snapshot names, each by its path and its content id ([`packs_read`]). (Their data lies in
/// the snapshot's own region, which is never unmapped: nothing else is ever at its addresses.)
pub fn note_packs_read(regions: &LArray<CompactedRegion>, packs: &[(PathBuf, [u8; 32])]) {
    use lean_types::lean::compacted_region::CompactedRegionApi as _;
    let numbers = packs.iter().map(|(p, id)| (p.as_path(), number_of(*id)));
    let numbers: HashMap<&Path, u64> = numbers.collect();
    let of_pack = |r: &CompactedRegion| {
        let path = r.file_path().to_string();
        let number = numbers.get(Path::new(path.as_str()))?;
        Some((r.root().as_obj().addr(), *number))
    };
    let read: Vec<(usize, u64)> = regions.iter().filter_map(of_pack).collect();
    let mut data = data_packs().write().unwrap_or_else(|e| e.into_inner());
    data.extend(read);
}

/// Keeps `parts` (the module's chain, `complete` when it is all of it) for later imports,
/// persistent.
fn keep_parts(id: [u8; 32], row: u32, ir: bool, parts: &Parts, complete: bool) {
    parts.as_obj().mark_persistent();
    let number = number_of(id);
    data_packs()
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .extend(parts.iter().map(|p| (p.fst().as_obj().addr(), number)));
    if let Some(p) = lean_obj::Persistent::of(parts) {
        preloaded()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert((id, row, ir), (p, complete));
    }
}

/// spec 017 FR58: the modules of an import's closure whose parts [`preload_imports`] builds, found
/// (on this thread, nothing built) by [`plan_imports`] and built by [`Preload::build`] (spec 017
/// FR59: their IR declarations stay deferred).
pub struct Preload {
    /// (pack, module row) of each module a pack holds, not built yet.
    jobs: Vec<(PathBuf, u32)>,
    /// A hash of the header's imports, search path and level, recorded once they are built (`None`: built
    /// already in this process).
    done_key: Option<u64>,
    /// The import's level, which decides the parts it reads ([`reads_ahead`]).
    level: OLeanLevel,
}

/// The headers whose imports were built ahead in this process ([`Preload::done_key`]).
static PRELOADED: crate::sync::Mutex<std::collections::BTreeSet<u64>> =
    crate::sync::Mutex::new(std::collections::BTreeSet::new());

/// spec 017 FR58: the modules `imports` of an import at `level`, the search path already set: the
/// parts of their closure's modules a pack holds, built ahead (a large closure on threads sharing
/// each pack's memo) and kept for the import that reads them; how many modules were built.
pub fn preload_imports(imports: Vec<Name>, level: OLeanLevel) -> Result<usize, IoError> {
    plan_imports(imports, level)?.build()
}

/// spec 017 FR65: how many of the `total` parts of a module's data chain an import at `level`
/// reads (`loadData`'s parts, as `module_data` reads them): the exported part; the server's too in
/// the server; every part, the private one with the module's proofs, at the private level (a
/// file that is not a `module` imports everything).
pub fn reads_ahead(level: OLeanLevel, total: usize) -> usize {
    match level {
        OLeanLevel::Private => total,
        OLeanLevel::Server => total.min(2),
        OLeanLevel::Exported => total.min(1),
    }
}

/// spec 017 FR58: [`preload_imports`]'s closure of `imports`, nothing built yet: a header's imports
/// hold `Init` unless it is a `prelude` (`headerToImports`), and a `prelude` file importing nothing
/// builds nothing (it built Init's 668 modules, 0.9 s of CPU and 650 MB, for no module it read).
pub fn plan_imports(imports: Vec<Name>, level: OLeanLevel) -> Result<Preload, IoError> {
    // A header whose imports were built ahead already in this process (with the same search
    // path) needs no walk again: the parts are kept by pack content id, so a pack replaced since
    // is read by the worker itself.
    let mut done_key: Vec<String> = imports
        .iter()
        .filter_map(crate::env::native_slean::dotted)
        .collect();
    done_key.sort();
    done_key.extend(crate::data::util::path::search_path_dirs());
    // spec 017 FR65: built ahead for a level, the parts it reads.
    done_key.push(format!("\0level {}", level as u8));
    // (of two headers of one hash, the later's parts are built as it reads them)
    let done_key = {
        use std::hash::{Hash as _, Hasher as _};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        done_key.hash(&mut h);
        h.finish()
    };
    if PRELOADED
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .contains(&done_key)
    {
        return Ok(Preload {
            jobs: Vec::new(),
            done_key: None,
            level,
        });
    }
    let find = |m: &Name| {
        let olean = crate::data::util::path::find_olean_own(m.clone())?;
        Ok(locate(m, Path::new(olean.to_string().as_str())))
    };
    // each module a pack holds, not built yet
    let jobs = held_by_packs(imports, &find)?
        .into_iter()
        .filter(|w| preloaded_parts(w.id, w.row, false, reads_ahead(level, usize::MAX)).is_none())
        .map(|w| (w.path.clone(), w.row))
        .collect();
    Ok(Preload {
        jobs,
        done_key: Some(done_key),
        level,
    })
}

/// spec 017 FR58: the modules of the closure of `imports` that packs hold, `find` naming a module's pack and its
/// row there (`None`: not held by a pack, an `.olean`, a store; what it imports is its import's to
/// read).
pub fn held_by_packs(
    imports: Vec<Name>,
    find: &dyn Fn(&Name) -> Result<Option<(PathBuf, u32)>, IoError>,
) -> Result<Vec<Arc<Walked>>, IoError> {
    let named = |m: Name| Some((crate::env::native_slean::dotted(&m)?.into(), m));
    let mut todo: Vec<(Arc<str>, Name)> = imports.into_iter().filter_map(named).collect();
    let mut seen: HashSet<Arc<str>> = HashSet::default();
    let mut held = Vec::new();
    // Each pack's content id, read once a walk: a module an earlier walk found in a pack replaced
    // since is looked up again.
    let mut ids: HashMap<PathBuf, Option<[u8; 32]>> = HashMap::default();
    while let Some((key, m)) = todo.pop() {
        if !seen.insert(key.clone()) {
            continue;
        }
        let known = {
            let all = walked().read().unwrap_or_else(|e| e.into_inner());
            all.get(&key).cloned()
        };
        let known = known.filter(|w| {
            *ids.entry(w.path.clone())
                .or_insert_with(|| pack_id(&w.path))
                == Some(w.id)
        });
        let found = match known {
            Some(w) => w,
            None => {
                let Some((path, row)) = find(&m)? else {
                    continue;
                };
                // Open once a pack, not once a module: a package pack's every module reads its
                // part rows from the one opened.
                let pack = PackMat::open(&path)?;
                let imports = pack.imports_of(row).map_err(|e| fail(&path, &e))?;
                let named = |m: Name| {
                    m.as_obj().mark_persistent();
                    let key = crate::env::native_slean::dotted(&m)?.into();
                    Some((key, lean_obj::Persistent::of(&m)?))
                };
                let w = Arc::new(Walked {
                    id: pack.pack.content_id,
                    path,
                    row,
                    imports: imports.into_iter().filter_map(named).collect(),
                });
                let mut all = walked().write().unwrap_or_else(|e| e.into_inner());
                all.insert(key, w.clone());
                w
            }
        };
        let imports = found.imports.iter();
        todo.extend(imports.map(|(key, m)| (key.clone(), m.to_owned())));
        held.push(found);
    }
    Ok(held)
}

impl Preload {
    /// The modules whose parts it builds.
    pub fn len(&self) -> usize {
        self.jobs.len()
    }

    /// Whether it builds none.
    pub fn is_empty(&self) -> bool {
        self.jobs.is_empty()
    }

    /// Builds the parts of its modules (a large closure on threads sharing each pack's memo) and
    /// keeps them for the import that reads them: the number of modules built.
    pub fn build(self) -> Result<usize, IoError> {
        let Preload {
            jobs,
            done_key,
            level,
        } = self;
        let Some(done_key) = done_key else {
            return Ok(0);
        };
        build_jobs(jobs, done_key, level)
    }
}

type PartKey = ([u8; 32], u32, bool);
type FlightGate = Arc<(crate::sync::Mutex<bool>, std::sync::Condvar)>;

/// spec 017 FR54, FR58: per-module single-flight registry preventing concurrent sessions from
/// duplicate-building (and leaking duplicate persistent copies of) the same module's parts when
/// many imports start simultaneously over the same package pack.
fn in_flight() -> &'static crate::sync::Mutex<HashMap<PartKey, FlightGate>> {
    static F: crate::sync::OnceLock<crate::sync::Mutex<HashMap<PartKey, FlightGate>>> =
        crate::sync::OnceLock::new();
    F.get_or_init(Default::default)
}

struct FlightGuard {
    key: PartKey,
    gate: FlightGate,
}

impl Drop for FlightGuard {
    fn drop(&mut self) {
        in_flight()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&self.key);
        let (lock, cv) = &*self.gate;
        *lock.lock().unwrap_or_else(|e| e.into_inner()) = true;
        cv.notify_all();
    }
}

/// Non-blocking single-flight claim for cooperative pre-builds (`build_jobs`): skips keys already
/// built to the first `need` parts or currently being built by another thread so sessions split a
/// large closure cleanly. A chain kept only in part (spec 017 FR65: an import at the exported level
/// built its exported part alone) is claimed again, to be extended: claimed only when not kept at
/// all, the build ahead of a later import at the private level did nothing, and the import then
/// built the private parts one module after another.
fn try_claim_part(key: PartKey, need: usize) -> Option<FlightGuard> {
    if preloaded_parts(key.0, key.1, key.2, need).is_some() {
        return None;
    }
    let mut map = in_flight().lock().unwrap_or_else(|e| e.into_inner());
    if preloaded_parts(key.0, key.1, key.2, need).is_some() || map.contains_key(&key) {
        return None;
    }
    let gate: FlightGate = Arc::new((crate::sync::Mutex::new(false), std::sync::Condvar::new()));
    map.insert(key, gate.clone());
    Some(FlightGuard { key, gate })
}

/// Blocking single-flight claim for demand reads (`read_package`, `read_parts`): waits on any
/// peer building `key` and returns its cached parts, else grants exclusive build ownership.
fn claim_or_wait_part(key: PartKey, limit: usize) -> Result<Parts, FlightGuard> {
    loop {
        if let Some(p) = preloaded_parts(key.0, key.1, key.2, limit) {
            return Ok(p);
        }
        let gate = {
            let mut map = in_flight().lock().unwrap_or_else(|e| e.into_inner());
            if let Some(p) = preloaded_parts(key.0, key.1, key.2, limit) {
                return Ok(p);
            }
            let Some(gate) = map.get(&key).cloned() else {
                let gate: FlightGate =
                    Arc::new((crate::sync::Mutex::new(false), std::sync::Condvar::new()));
                map.insert(key, gate.clone());
                return Err(FlightGuard { key, gate });
            };
            gate
        };
        let (lock, cv) = &*gate;
        let done = lock.lock().unwrap_or_else(|e| e.into_inner());
        drop(crate::sync::wait_until(cv, done, |done| *done));
    }
}

/// spec 017 FR58, FR65: the build ahead of module `row` of the package pack at `path` for an
/// import at `level`: its data chain up to the parts the import reads (its exported part, the
/// server's in the server, and every part at the private level, a file that is not a `module`, the
/// private one with its proofs) and its IR chain whole, each extended from what is kept already,
/// unless kept that far or built by another thread meanwhile. How many parts it built, of the data
/// chain and of the IR chain.
pub fn build_ahead(path: &Path, row: u32, level: OLeanLevel) -> Result<[usize; 2], IoError> {
    let held = PackMat::open(path)?;
    let id = held.pack.content_id;
    let mut built = [0; 2];
    for ir in [false, true] {
        let total = held.part_count(row, ir);
        let ahead = if ir { total } else { reads_ahead(level, total) };
        let Some(_flight) = try_claim_part((id, row, ir), ahead) else {
            continue;
        };
        let from = kept_parts(id, row, ir).map_or(0, |(p, _)| p.len());
        extend_kept(&held, row, ir, ahead, total).map_err(|e| fail(path, &e))?;
        built[usize::from(ir)] = ahead.saturating_sub(from);
    }
    Ok(built)
}

/// [`Preload::build`] of `jobs`, `done_key` recorded once they are built.
fn build_jobs(
    jobs: Vec<(PathBuf, u32)>,
    done_key: u64,
    level: OLeanLevel,
) -> Result<usize, IoError> {
    let n = jobs.len();
    // A few modules (a request adding a header's own after an earlier one's) are built here,
    // from the packs this thread keeps open across requests: their rows shared with the modules
    // built before are built once, and no thread is started for them.
    if n <= ON_THIS_THREAD {
        for (path, row) in &jobs {
            build_ahead(path, *row, level)?;
        }
    } else {
        build_on_threads(&jobs, n, level, &std::sync::atomic::AtomicBool::new(false))?;
    }
    PRELOADED
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(done_key);
    Ok(n)
}

/// Builds `jobs` ([`build_ahead`]) on this thread and the helpers the process's budget lends, `threads` at
/// most, until `over`.
fn build_on_threads(
    jobs: &[(PathBuf, u32)],
    threads: usize,
    level: OLeanLevel,
    over: &std::sync::atomic::AtomicBool,
) -> Result<(), IoError> {
    // Every `PackMat::open` for a package pack already shares the process-wide `SharedMemo`
    // by `content_id`, and concurrent imports cooperate through `try_claim_part`; the helpers
    // come from the process's budget (spec 010 FR58), which concurrent imports share.
    use std::sync::atomic::Ordering::Relaxed;
    let (next, failed) = (
        std::sync::atomic::AtomicUsize::new(0),
        crate::sync::Mutex::new(None),
    );
    let run_worker = |w: &slean_base::concurrency::Worker<'_, '_>| {
        while !over.load(Relaxed)
            && let Some((path, row)) = jobs.get(next.fetch_add(1, Relaxed))
        {
            if let Err(e) = build_ahead(path, *row, level) {
                *failed.lock().unwrap_or_else(|e| e.into_inner()) =
                    Some(format!("{}: {e:?}", path.display()));
            }
            w.done();
        }
        if w.is_helper() {
            // This helper's packs, opened for the build, go now: its thread is the pool's.
            release_open();
        }
    };
    // (native code has every entry built with its module: twice the work)
    let most = if slean_base::natives::foreign_code() {
        usize::MAX
    } else {
        MOST_BUILDING
    };
    let threads = threads.min(jobs.len().div_ceil(16)).min(most);
    slean_base::concurrency::spread_with_mem(threads, PRELOAD_WORKER_BYTES, run_worker);
    match failed.into_inner().unwrap_or_else(|e| e.into_inner()) {
        Some(e) => Err(crate::env::module_data::user_error(&e)),
        None => Ok(()),
    }
}

/// The most threads that build an import's modules ([`build_on_threads`]). More of them wait for one
/// another's rows and memory: `import Lean` took 0.32 s and 4.8 s of CPU on 160 threads, 0.34 s and 2.1 s
/// on 16. In a process with native code, whose entries are built too, no limit but the machine's: a
/// program's took 0.26 s on 160, 0.39 s on 16.
const MOST_BUILDING: usize = 16;

/// The most modules [`preload_imports`] builds on its own thread; more are built on threads of their
/// own (a first request's whole closure: Mathlib's 9,000 modules in 6 s on 8 threads).
const ON_THIS_THREAD: usize = 512;

/// What a thread building a closure's parts ([`build_jobs`]) holds: its allocator heap and memos,
/// about 11 MiB each on a cold `import Mathlib` (10,499 modules' parts, 8.6 s on one thread):
/// 9.16 GB on 8 threads, 9.41 GB on 32, 9.86 GB on 64. As many build at once as the process's
/// budget lends and its memory's room holds (spec 010 FR58).
const PRELOAD_WORKER_BYTES: u64 = 16 << 20;

/// What a walk of [`preload_imports`] learned of a module held by a pack: the pack, its content id
/// then, the module's row and the modules it imports.
pub struct Walked {
    path: PathBuf,
    id: [u8; 32],
    row: u32,
    imports: Vec<(Arc<str>, lean_obj::Persistent<Name>)>,
}

/// spec 017 FR58: the modules earlier walks found in packs, by name: the process's later
/// imports, whatever session makes them, read the imports only of the modules none read yet. Each session
/// read them all again, and let go of the names without freeing them ([`SharedMemo`]): 88 million over a
/// `lake build` of Mathlib, 8 GB.
/// (Of two modules of one name on two sessions' search paths, the one met last: what is built ahead
/// is only read by an import that finds it by its pack's content.)
fn walked() -> &'static crate::sync::RwLock<HashMap<Arc<str>, Arc<Walked>>> {
    static W: crate::sync::OnceLock<crate::sync::RwLock<HashMap<Arc<str>, Arc<Walked>>>> =
        crate::sync::OnceLock::new();
    W.get_or_init(Default::default)
}

/// The pack holding module `m` whose `.olean` path is `olean`, and its module row: its own, else a
/// package pack of the search-path directory its root resolves to (spec 017 FR54, DEC-12's order).
fn locate(m: &Name, olean: &Path) -> Option<(PathBuf, u32)> {
    let name = crate::env::native_slean::dotted(m)?;
    let s = olean.to_string_lossy();
    let dir = s.get(..s.len().checked_sub(name.len() + ".olean".len() + 1)?)?;
    match own_files(olean) {
        slean_pack::held::Own::Pack(own) => return Some((own, 0)),
        slean_pack::held::Own::Apart => return None,
        slean_pack::held::Own::Unsaid => {}
    }
    for path in package_packs(Path::new(dir)).iter() {
        if let Ok(p) = PackMat::open(path)
            && let Ok(Some(row)) = p.module_row(m)
        {
            return Some((path.clone(), row));
        }
    }
    None
}

impl PackMat {
    /// The modules module `row` imports (its first part's `imports`), built alone.
    fn imports_of(&self, row: u32) -> Result<Vec<Name>, Error> {
        use lean_types::lean::setup::ImportApi as _;
        let infos = &self.index()?.0;
        let Some(first) = self.chain(row, false).first().map(|&i| &infos[i as usize]) else {
            return Ok(Vec::new());
        };
        let imports = first.imports;
        self.with(|b| {
            let arr = LArray::<lean_types::lean::setup::Import>::from_obj(b.value(imports)?);
            Ok(arr.iter().map(|i| i.module().clone()).collect())
        })
    }
}

/// The table of a snapshot's reference to a module's deferred entries (spec 017 FR59's marker, by
/// the row of its entries): not a table of the pack; the loader makes the marker again, and the
/// entries are built when a read first needs them, as after an import.
const DEFERRED_TABLE: u8 = 7;

/// spec 017 FR54: whether the memos of the packs this process reads are kept for its life
/// ([`keep_memos`]).
static KEEP_MEMOS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// spec 017 FR54: keeps the memos of the packs this process reads from now on (a process that may
/// save a snapshot: a session server from its start, a run saving one before its import): every
/// object a pack's row built stays findable by its row ([`snapshot_packs`]'s references), whichever
/// import built it and whenever. Otherwise an import's memos go when it ends ([`release_open`]).
pub fn keep_memos(on: bool) {
    KEEP_MEMOS.store(on, std::sync::atomic::Ordering::Relaxed);
}

/// Whether packs' memos are kept ([`keep_memos`]).
pub fn keeping_memos() -> bool {
    KEEP_MEMOS.load(std::sync::atomic::Ordering::Relaxed)
}

/// The memos [`keep_memos`] keeps, by pack content id.
fn kept_memos() -> &'static crate::sync::Mutex<HashMap<[u8; 32], Arc<SharedMemo>>> {
    static M: crate::sync::OnceLock<crate::sync::Mutex<HashMap<[u8; 32], Arc<SharedMemo>>>> =
        crate::sync::OnceLock::new();
    M.get_or_init(Default::default)
}

/// spec 017 FR54: the pack paths each content id was opened at ([`PackMat::open`]), for a row named
/// by its pack's content id alone ([`row_object`]).
fn pack_paths() -> &'static crate::sync::Mutex<HashMap<[u8; 32], PathBuf>> {
    static M: crate::sync::OnceLock<crate::sync::Mutex<HashMap<[u8; 32], PathBuf>>> =
        crate::sync::OnceLock::new();
    M.get_or_init(Default::default)
}

/// The object row `row` of table `table` (a [`slean_pack::RowTable`]'s number, spec 017 FR66) of
/// `mat` builds (persistent, built once per memo).
fn build_row(mat: &PackMat, table: u8, row: u32) -> Result<Obj, Error> {
    mat.with(|b| {
        Ok(match table {
            0 => b.str(row)?.into_obj(),
            1 => b.big_nat(row)?.into_obj(),
            2 => b.name(row)?.into_obj(),
            3 => b.level(row)?.into_obj(),
            4 => b.expr(row)?.into_obj(),
            5 => b.value(row)?,
            6 => b.constant(row)?.1.into_obj(),
            t => return Err(bad(format!("a row of table {t}"))),
        })
    })
}

/// The address of the object row `row` of `table` of `mat` built already, if it did.
fn built_row(mat: &PackMat, table: u8, row: u32) -> Option<usize> {
    let m = mat.memo.borrow();
    let i = row as usize;
    fn addr<T: Value>(o: Option<T>) -> Option<usize> {
        o.map(|o| o.as_obj().addr())
    }
    match table {
        0 => addr(m.strs.get(i)),
        1 => addr(m.nats.get(i)),
        2 => addr(m.names.get(i)),
        3 => addr(m.levels.get(i)),
        4 => addr(m.exprs.get(i)),
        5 => addr(m.values.get(i)),
        6 => addr(m.consts.get(i)),
        _ => None,
    }
}

/// spec 017 FR54: the object of a pack's row, built in this process (the pack opened at the path
/// its content id was opened at before) or the one built already: a constant's row gives its
/// `ConstantInfo`.
pub fn row_object(row: &slean_pack::PackRow) -> Result<Obj, IoError> {
    let path = pack_paths()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&row.pack)
        .cloned()
        .ok_or_else(|| {
            crate::env::module_data::user_error("a row of a pack this process did not open")
        })?;
    let mat = PackMat::open(&path)?;
    if mat.pack.content_id != row.pack {
        return Err(fail(&path, &"was replaced since its row was named"));
    }
    build_row(&mat, row.table as u8, row.row).map_err(|e| fail(&path, &e))
}

/// The packs of the snapshot this thread saves or loads ([`snapshot_packs`]), and when it saves,
/// the reference ([`slean_olean_abi::live::pack_ref`]) of each object their memos hold, by address
/// (made at the save's first question). `None` for a pack that isn't where it was any more, or is
/// another: a save refers to none of its rows.
struct SnapshotState {
    packs: Vec<Option<Rc<PackMat>>>,
    refs: Option<Refs>,
    /// The references a save wrote, to rows and to deferred markers, and a load resolved (for
    /// `SLEAN_LOG=incr`).
    rows: u64,
    markers: u64,
    resolved: u64,
}

thread_local! {
    /// spec 017 FR54: the snapshot this thread saves or loads ([`snapshot_packs`]).
    static SNAPSHOT: std::cell::RefCell<Option<SnapshotState>> =
        const { std::cell::RefCell::new(None) };
}

/// Whether this thread saves or loads a snapshot naming its packs ([`snapshot_packs`]).
pub fn saving_snapshot() -> bool {
    SNAPSHOT.with(|s| s.borrow().is_some())
}

/// spec 017 FR54: [`snapshot_packs`]' guard: the state before it, set again when it drops.
pub struct SnapshotPacks {
    prev: Option<SnapshotState>,
}

impl Drop for SnapshotPacks {
    fn drop(&mut self) {
        let prev = self.prev.take();
        let st = SNAPSHOT.with(|s| std::mem::replace(&mut *s.borrow_mut(), prev));
        if let Some(st) = st
            && st.rows + st.markers + st.resolved > 0
        {
            slean_base::logln!(
                "incr",
                "slean incr: snapshot: {} row references and {} deferred entries written, {} references resolved",
                st.rows,
                st.markers,
                st.resolved
            );
        }
    }
}

/// spec 017 FR54: the packs a snapshot being saved or loaded on this thread may refer to rows of,
/// in the snapshot's order (its `.deps`' pack paths, each once), while the guard lives. A save's
/// compactor writes a reference for an object one of their memos holds (kept by [`keep_memos`],
/// on before the import or since the process started) and for a module's deferred entries (spec
/// 017 FR59); a load builds a referred row again (or takes the one built already) and makes a
/// deferred marker again. Each pack is opened (as an import opens it), by its path, and is one of the
/// content id given with it or none.
pub fn snapshot_packs(packs: &[(PathBuf, [u8; 32])]) -> SnapshotPacks {
    slean_olean_abi::live::set_pack_ref_hook(snapshot_ref);
    slean_olean_abi::reader::set_pack_resolve_hook(snapshot_resolve);
    slean_olean_abi::reader::set_pack_prebuild_hook(snapshot_prebuild);
    let packs = packs.iter().map(|(p, id)| PackMat::open_as(p, *id));
    let packs = packs.collect();
    let prev = SNAPSHOT.with(|s| {
        s.replace(Some(SnapshotState {
            packs,
            refs: None,
            rows: 0,
            markers: 0,
            resolved: 0,
        }))
    });
    SnapshotPacks { prev }
}

/// The shards of a snapshot's references by address ([`snapshot_refs`]), built on threads.
const REF_SHARDS: usize = 64;

fn ref_shard(addr: usize) -> usize {
    ((addr as u64 >> 4).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 58) as usize
}

/// A snapshot's references ([`slean_olean_abi::live::pack_ref`]) of the objects its packs' memos
/// hold, by address, in [`REF_SHARDS`] shards.
struct Refs {
    shards: Vec<rustc_hash::FxHashMap<usize, u64>>,
}

impl Refs {
    fn get(&self, addr: usize) -> Option<u64> {
        self.shards[ref_shard(addr)].get(&addr).copied()
    }

    fn len(&self) -> usize {
        self.shards.iter().map(|s| s.len()).sum()
    }
}

/// The references of `table`'s rows built in chunks `chunks` of `t`, by [`ref_shard`].
fn shared_refs<T: Value>(
    t: &Shared<T>,
    chunks: std::ops::Range<usize>,
    dep: u16,
    table: u8,
) -> Vec<Vec<(usize, u64)>> {
    let mut out: Vec<Vec<(usize, u64)>> = (0..REF_SHARDS).map(|_| Vec::new()).collect();
    t.built_in(chunks, |row, addr| {
        if addr & 1 == 0
            && let Ok(row) = u32::try_from(row)
        {
            out[ref_shard(addr)].push((addr, slean_olean_abi::live::pack_ref(dep, table, row)));
        }
    });
    out
}

/// The references of the objects the memos of `packs` hold (the kept memo of each, read on
/// threads, and its own), by address: `pack_ref(index in packs, table, row)`.
fn snapshot_refs(packs: &[Option<Rc<PackMat>>]) -> Refs {
    type Job<'a> = Box<dyn FnOnce() -> Vec<Vec<(usize, u64)>> + Send + 'a>;
    let kept: Vec<(u16, Arc<SharedMemo>)> = packs
        .iter()
        .enumerate()
        .filter_map(|(dep, mat)| {
            let k = kept_memos()
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .get(&mat.as_ref()?.pack.content_id)
                .cloned()?;
            Some((u16::try_from(dep).ok()?, k))
        })
        .collect();
    // Jobs of at most this many chunks of a table.
    const SPAN: usize = 2048;
    let mut jobs: Vec<Job<'_>> = Vec::new();
    fn add_jobs<'a, T: Value>(jobs: &mut Vec<Job<'a>>, t: &'a Shared<T>, dep: u16, table: u8) {
        let n = t.0.pages();
        let mut at = 0;
        while at < n {
            let end = (at + SPAN).min(n);
            jobs.push(Box::new(move || shared_refs(t, at..end, dep, table)));
            at = end;
        }
    }
    for (dep, k) in &kept {
        add_jobs(&mut jobs, &k.strs, *dep, 0);
        add_jobs(&mut jobs, &k.nats, *dep, 1);
        add_jobs(&mut jobs, &k.names, *dep, 2);
        add_jobs(&mut jobs, &k.levels, *dep, 3);
        add_jobs(&mut jobs, &k.exprs, *dep, 4);
        add_jobs(&mut jobs, &k.values, *dep, 5);
        add_jobs(&mut jobs, &k.consts, *dep, 6);
    }
    // On the threads the process's budget lends as the jobs gain from them (spec 010 FR58).
    let n_jobs = jobs.len();
    let jobs = crate::sync::Mutex::new(jobs.into_iter());
    let parts: crate::sync::Mutex<Vec<Vec<Vec<(usize, u64)>>>> = Default::default();
    slean_base::concurrency::spread(n_jobs, |w| {
        loop {
            let job = jobs.lock().unwrap_or_else(|e| e.into_inner()).next();
            let Some(job) = job else { break };
            let out = job();
            parts.lock().unwrap_or_else(|e| e.into_inner()).push(out);
            w.done();
        }
    });
    let parts = parts.into_inner().unwrap_or_else(|e| e.into_inner());
    // Each shard's map from every job's part of it, on threads.
    let shards: Vec<rustc_hash::FxHashMap<usize, u64>> =
        slean_base::concurrency::par_map(REF_SHARDS, |i| {
            let n: usize = parts.iter().map(|p| p[i].len()).sum();
            let mut m = rustc_hash::FxHashMap::default();
            m.reserve(n);
            for p in &parts {
                for &(a, w) in &p[i] {
                    m.entry(a).or_insert(w);
                }
            }
            m
        });
    let mut refs = Refs { shards };
    // The packs' own memos on this thread (a module pack's local one).
    for (dep, mat) in packs.iter().enumerate() {
        let Ok(dep) = u16::try_from(dep) else {
            break;
        };
        let Some(mat) = mat else { continue };
        let m = mat.memo.borrow();
        fn add(refs: &mut Refs, dep: u16, table: u8) -> impl FnMut(usize, usize) + '_ {
            move |row: usize, addr: usize| {
                if addr & 1 == 0
                    && let Ok(row) = u32::try_from(row)
                {
                    refs.shards[ref_shard(addr)]
                        .entry(addr)
                        .or_insert(slean_olean_abi::live::pack_ref(dep, table, row));
                }
            }
        }
        m.strs.for_each_built(add(&mut refs, dep, 0));
        m.nats.for_each_built(add(&mut refs, dep, 1));
        m.names.for_each_built(add(&mut refs, dep, 2));
        m.levels.for_each_built(add(&mut refs, dep, 3));
        m.exprs.for_each_built(add(&mut refs, dep, 4));
        m.values.for_each_built(add(&mut refs, dep, 5));
        m.consts.for_each_built(add(&mut refs, dep, 6));
    }
    refs
}

/// spec 017 FR54: builds ahead the distinct rows the words of a snapshot's data `data` refer to
/// (a word with the reference mark; a word of a string or a number that only looks like one names
/// a row built for nothing, or none), on threads sharing the packs' memos, so that the read's
/// fixup of each finds it built (one thread building an `import Lean` snapshot's 525,000 constants
/// and their names one by one took 3.7 s).
fn snapshot_prebuild(data: &[u8]) {
    let named = |m: &Option<Rc<PackMat>>| {
        let m = m.as_ref()?;
        Some((m.path.clone(), m.pack.content_id))
    };
    let Some(packs) = SNAPSHOT.with(|s| {
        s.borrow()
            .as_ref()
            .map(|st| st.packs.iter().map(named).collect::<Vec<_>>())
    }) else {
        return;
    };
    let mut refs = le(data, u64::from_le_bytes);
    refs.retain(|&w| {
        slean_olean_abi::live::pack_ref_parts(w)
            .is_some_and(|(dep, t, _)| (dep as usize) < packs.len() && t < DEFERRED_TABLE)
    });
    refs.sort_unstable();
    refs.dedup();
    // Constants first: building one builds the names and expressions it holds.
    refs.sort_by_key(|&w| std::cmp::Reverse((w >> 35) & 0xF));
    // Fewer rows than this are built as the read's fixup comes to them.
    if refs.len() < 4096 {
        return;
    }
    let t = std::time::Instant::now();
    let next = std::sync::atomic::AtomicUsize::new(0);
    const BATCH: usize = 256;
    // On the threads the process's budget lends as the build gains from them (spec 010 FR58),
    // each opening the packs itself.
    slean_base::concurrency::spread(refs.len().div_ceil(BATCH), |worker| {
        let open =
            |p: &Option<(PathBuf, _)>| p.as_ref().and_then(|(p, id)| PackMat::open_as(p, *id));
        let mats: Vec<Option<Rc<PackMat>>> = packs.iter().map(open).collect();
        loop {
            let at = next.fetch_add(BATCH, std::sync::atomic::Ordering::Relaxed);
            if at >= refs.len() {
                break;
            }
            for &w in &refs[at..(at + BATCH).min(refs.len())] {
                let Some((dep, table, row)) = slean_olean_abi::live::pack_ref_parts(w) else {
                    continue;
                };
                if let Some(Some(mat)) = mats.get(dep as usize)
                    && built_row(mat, table, row).is_none()
                    && let Ok(o) = build_row(mat, table, row)
                {
                    // (persistent: the memo holds it)
                    std::mem::forget(o);
                }
            }
            worker.done();
        }
        drop(mats);
        if worker.is_helper() {
            release_open();
        }
    });
    slean_base::logln!(
        "incr",
        "slean incr: snapshot: {} rows built ahead in {:.0?}",
        refs.len(),
        t.elapsed()
    );
}

/// The reference a snapshot's compactor writes for the object at `addr` (slean-olean-abi's
/// `live::pack_ref`): the row of a pack of the snapshot's ([`snapshot_packs`]) that built it, or
/// for a deferred marker (spec 017 FR59), its entries' row.
fn snapshot_ref(addr: usize) -> Option<u64> {
    SNAPSHOT.with(|s| {
        let mut s = s.borrow_mut();
        let st = s.as_mut()?;
        if ANY_DEFERRED.load(std::sync::atomic::Ordering::Acquire) {
            let d = deferred_table()
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .get(&addr)
                .map(|d| (d.pack.content_id, d.row));
            if let Some((id, row)) = d {
                let of =
                    |m: &Option<Rc<PackMat>>| m.as_ref().is_some_and(|m| m.pack.content_id == id);
                let dep = st.packs.iter().position(of)?;
                st.markers += 1;
                return Some(slean_olean_abi::live::pack_ref(
                    u16::try_from(dep).ok()?,
                    DEFERRED_TABLE,
                    row,
                ));
            }
        }
        if st.refs.is_none() {
            let t = std::time::Instant::now();
            let refs = snapshot_refs(&st.packs);
            slean_base::logln!(
                "incr",
                "slean incr: snapshot: {} objects of {} packs' memos indexed in {:.0?}",
                refs.len(),
                st.packs.len(),
                t.elapsed()
            );
            st.refs = Some(refs);
        }
        let w = st.refs.as_ref()?.get(addr)?;
        st.rows += 1;
        Some(w)
    })
}

/// The deferred markers a load made ([`snapshot_resolve`]), by their pack and entries' row: a
/// snapshot refers to one marker from each place that held it.
fn made_markers() -> &'static crate::sync::Mutex<HashMap<([u8; 32], u32), usize>> {
    static M: crate::sync::OnceLock<crate::sync::Mutex<HashMap<([u8; 32], u32), usize>>> =
        crate::sync::OnceLock::new();
    M.get_or_init(Default::default)
}

/// The object a snapshot's reference stands for (row `row` of `table` of its `dep`-th pack,
/// [`snapshot_packs`]), by address: the row built again, or the object built already; a deferred
/// marker made again for a deferred entries' reference.
fn snapshot_resolve(dep: u16, table: u8, row: u32) -> Result<usize, String> {
    let mat = SNAPSHOT
        .with(|s| {
            let mut s = s.borrow_mut();
            let st = s.as_mut()?;
            st.resolved += 1;
            st.packs.get(dep as usize).cloned().flatten()
        })
        .ok_or_else(|| {
            format!("a reference to a row of pack {dep}, which the reader was not given")
        })?;
    if table == DEFERRED_TABLE {
        let key = (mat.pack.content_id, row);
        let mut made = made_markers().lock().unwrap_or_else(|e| e.into_inner());
        if let Some(&a) = made.get(&key) {
            return Ok(a);
        }
        let len = mat.pack.values().and_then(|v| Ok(v.get(row)?.len()));
        let len = len.map_err(|e| format!("{}: {e}", mat.path.display()))?;
        let array = defer(Arc::from(mat.path.as_path()), mat.pack.clone(), row, len);
        let a = array.as_obj().addr();
        // (persistent: the table holds it)
        std::mem::forget(array);
        made.insert(key, a);
        return Ok(a);
    }
    // A row built already (an import's, or an earlier reference's): its object, no builder.
    if let Some(a) = built_row(&mat, table, row) {
        return Ok(a);
    }
    build_row(&mat, table, row)
        .map(|o| {
            let a = o.addr();
            // (persistent: the memo holds it)
            std::mem::forget(o);
            a
        })
        .map_err(|e| format!("{}: {e}", mat.path.display()))
}

/// How many packs this thread holds open ([`PackMat::open`]'s).
pub fn open_packs() -> usize {
    OPEN.with(|o| o.borrow().len())
}

/// spec 017 FR54: drops this thread's open packs (an import that has read every part, a thread
/// building a closure ahead at its end): their memos, whose objects stay alive through the parts
/// that hold them (kept for the process's later imports), and their mappings.
pub fn release_open() {
    OPEN_AT.with(|o| o.borrow_mut().clear());
    OPEN.with(|o| {
        for (_, p) in o.borrow_mut().drain() {
            if let Ok(p) = Rc::try_unwrap(p) {
                p.memo.into_inner().forget();
            }
        }
    });
    // (released, not forgotten: a build that failed leaves rows that nothing holds)
    DEFERRED_OPEN.with(|o| o.borrow_mut().clear());
    prune_shared_memos();
}
