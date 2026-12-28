//! spec 017 DEC-9 (P1): a pack's modules as Lean objects built from its rows. `lean`'s import of a
//! module held in a pack (its own `.slean` written as a module pack, or a package pack holding it)
//! reads no `.olean` bytes and maps no region: each row an import reaches is built once a process,
//! on demand, children first (a row refers only to earlier rows of its table, checked where it is
//! read), and kept persistent ([`PackMat`]): names, levels and expressions through lean-types'
//! constructors, which compute Lean's cached hashes and data words as Lean does; the other values
//! as the objects they were (`Obj::new_ctor_from`); each part's `ModuleData` from the pack's part
//! rows, with a region of no bytes (nothing to map, nothing to free). The modules of one pack share
//! every row they both reach.

use crate::env::digest_of::{Digest, DigestOf};
use crate::env::import_needs::{Asks, How, Takes};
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
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::environment::ModuleData;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::lean::level::Level;
use lean_types::{List, ListApi, Prod, ProdApi};
use slean_base::code_exts::CodeExt;
use slean_base::hash::table::{FxHashMap as HashMap, FxHashSet as HashSet};
use slean_base::names::{self, NameLit};
use slean_base::number::{Integer, Natural};
use slean_base::term_data::{Levels, TooBig};
use slean_base::term_objects::Ctor;
use slean_olean_abi::reader::Imported;
use slean_pack::format::{Profile, Ref, value_kind};
use slean_pack::held::{Found, Held, Is, Now, module_in, packages};
use slean_pack::raw::{Consts, Error, Key, Lists, Pack, ValueView, Values};
use slean_pack::terms::TermTables;
use slean_rt::turns::{Gate, Turn, Turns};
use slean_term::objects::{self, MakesExprs, MakesLevels, MakesNames, Number};
use slean_term::{ExprId, LevelId, LevelsId, MDataId, NameId, NameNumber, NatId, StrId, decl};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

/// The first parts of a module, each with the region it's in.
pub type Parts = LArray<Prod<ModuleData, CompactedRegion>>;

/// A pack open in this process and what was built of it: its rows' objects, persistent, by id.
pub struct PackMat {
    /// Its file: what its parts' regions are named after (spec 011 FR32's kept imports check
    /// that it is the file they were built from).
    path: PathBuf,
    pack: Arc<Pack>,
    memo: std::cell::RefCell<Memo>,
    /// spec 017 FR58, FR65: its part rows and each module's chains, the process's ([`part_index`]).
    index: std::cell::OnceCell<Result<std::sync::Arc<PartIndex>, String>>,
    /// spec 017 FR83: where its constants' terms are, which are made when somebody reads them ([`region_of`]): asked for with the first
    /// constant, so that an import that reads none of the pack opens nothing.
    region: std::cell::OnceCell<Option<&'static slean_pages::Region>>,
}

/// spec 017 FR83: the region of the pack at `path`, the process's one. `None`: its terms are all made at the import, and the log says why.
fn region_of(path: &Path, pack: &Arc<Pack>) -> Option<&'static slean_pages::Region> {
    type Regions = HashMap<Key, Option<&'static slean_pages::Region>>;
    static ALL: crate::sync::Mutex<Option<Regions>> = crate::sync::Mutex::new(None);
    if pack.profile != Profile::Package as u8 {
        return None;
    }
    let mut all = ALL.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(known) = all.as_ref().and_then(|all| all.get(&pack.key())) {
        return *known;
    }
    let region = open_region(path, pack);
    slean_base::logln!(
        "env-loader",
        "types and values of {}: {}",
        path.display(),
        when_made(&region)
    );
    let region = region.ok();
    all.get_or_insert_default().insert(pack.key(), region);
    region
}

fn open_region(
    path: &Path,
    pack: &Arc<Pack>,
) -> Result<&'static slean_pages::Region, &'static str> {
    match slean_base::debug("terms-now") {
        true => Err("SLEAN_DEBUG=terms-now says so"),
        false => slean_pages::Region::open(pack, path, || beside(path, pack)),
    }
}

fn when_made(region: &Result<&'static slean_pages::Region, &'static str>) -> String {
    match region {
        Ok(_) => "made when they're read".to_string(),
        Err(why) => format!("made at the import: {why}"),
    }
}

/// spec 017 FR83: when the terms of Lean's own library are made in this process, and why not later, for `lean --slean-version`; `None`
/// where that library is no pack that can be read.
pub fn when_terms_are_made() -> Option<String> {
    let path = slean_base::toolchain::Toolchain::own()?
        .root()
        .join(slean_base::layout::LEAN_LIB)
        .join(slean_pack::install::CORE);
    let pack = open_pack(&path).ok()?;
    Some(when_made(&open_region(&path, &pack)))
}

/// The objects that the terms of the region of `pack` refer to and that aren't in it ([`slean_pages::Beside`]).
fn beside(path: &Path, pack: &Arc<Pack>) -> Option<slean_pages::Beside> {
    // (none is asked for while one is opened)
    let all = PackMat::with_region(path, pack.clone(), false, None.into()).ok()?;
    let [_, _, nats, mdatas, _] = TermTables::of(pack).ok()?.side_counts();
    // (each is kept for good, and nothing it holds is in the region)
    let kept = |o: Obj| {
        o.mark_persistent();
        o.addr()
    };
    let made = all.with(|b| {
        Ok(slean_pages::Beside {
            nats: (0..nats)
                .map(|i| Ok(kept(b.big_nat(i)?.into_obj())))
                .collect::<Result<_, Error>>()?,
            mdatas: (0..mdatas)
                .map(|i| Ok(kept(b.mdata(i)?.into_obj())))
                .collect::<Result<_, Error>>()?,
        })
    });
    made.ok()
}

/// A pack's part rows (its parts' headers) and each module's data and IR chain among them: scanned
/// once a module, an import was quadratic; read on each thread building ahead, 3.4% of `lean`.
type PartIndex = (Vec<slean_pack::adapter::PartInfo>, Chains);
type Chains = HashMap<(u32, bool), Vec<u32>>;

/// The process's [`PartIndex`] of `pack`, read now if no thread holds it.
fn part_index(pack: &Pack) -> Result<std::sync::Arc<PartIndex>, String> {
    use slean_base::sync::{Arc, LazyLock, Mutex, Weak};
    static HELD: LazyLock<Mutex<HashMap<Key, Weak<PartIndex>>>> = LazyLock::new(Default::default);
    let mut held = HELD.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(i) = held.get(&pack.key()).and_then(Weak::upgrade) {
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
    held.insert(pack.key(), Arc::downgrade(&index));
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
    level_lists: Table<List<Level>>,
    mdatas: Table<KVMap>,
    syntax: Table<Syntax>,
    /// Whether a name of the pack is one of [`DEFERRED_EXTS`], by id.
    deferred_names: HashMap<u32, bool>,
    /// Keeps the process-wide [`SharedMemo`] alive in [`SHARED_MEMOS`] while this memo is open;
    /// dropped automatically on [`release_open`].
    _shared_owner: Option<Arc<SharedMemo>>,
}

/// How many rows a pack has of each table of a [`Memo`], in their order there.
type Sizes = [usize; 10];

impl Memo {
    /// An empty memo of one thread's own.
    fn own(sizes: Sizes) -> Memo {
        fn table<T: Value>(len: usize) -> Table<T> {
            Table::Local(Lazy::new(len))
        }
        Memo {
            strs: table(sizes[0]),
            nats: table(sizes[1]),
            names: table(sizes[2]),
            levels: table(sizes[3]),
            exprs: table(sizes[4]),
            values: table(sizes[5]),
            consts: table(sizes[6]),
            level_lists: table(sizes[7]),
            mdatas: table(sizes[8]),
            syntax: table(sizes[9]),
            ..Default::default()
        }
    }

    /// An empty memo of the same tables' sizes.
    fn emptied(&self) -> Memo {
        Memo::own([
            self.strs.len(),
            self.nats.len(),
            self.names.len(),
            self.levels.len(),
            self.exprs.len(),
            self.values.len(),
            self.consts.len(),
            self.level_lists.len(),
            self.mdatas.len(),
            self.syntax.len(),
        ])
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
        self.level_lists.forget();
        self.mdatas.forget();
        self.syntax.forget();
    }
}

/// spec 017 FR59: the extensions whose imported entries Lean reads only through
/// `getModuleEntries` (their `addImportedFn` reads none): the compiler's declarations and
/// signatures, declaration ranges and docstrings. A pack-held module's entries of them are built
/// when first read, not at import (Mathlib's closure: 445 MB of its 677 MB of entries, core's
/// 516 MB of 606 MB, that an import built and few runs read).
static DEFERRED_EXTS: crate::sync::LazyLock<[names::Name; 6]> = crate::sync::LazyLock::new(|| {
    let exts = [
        name!("Lean.Compiler.LCNF.baseExt"),
        name!("Lean.Compiler.LCNF.monoExt"),
        name!("Lean.Compiler.LCNF.impureSigExt"),
        name!("Lean.declRangeExt"),
        name!("Lean.docStringExt"),
        IR_EXT,
    ];
    exts.map(names::Name::from)
});

/// spec 017 FR59: the interpreter's IR declarations (`.ir` parts' `declMapExt` entries, read a
/// module at a time by `findEnvDecl` through `getModuleIREntries`): deferred, also when the parts
/// are built ahead (190 MB of an `import Lean`'s 971 MB of objects from the core's package pack).
const IR_EXT: NameLit = CodeExt::Functions.name();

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

/// Defers the entries of some rows of the pack at `path`, each a row and how many it has: the arrays that stand for them, empty
/// until [`Deferred::build`] fills them. In a process with native code that may read them (spec 017
/// FR72), they are built now.
fn defer(path: &Path, pack: &Arc<Pack>, rows: &[(u32, usize)]) -> Vec<LArray<Obj>> {
    // (their entries are written into them later, so they aren't among what's closed: spec 003 FR33)
    let arrays = rows
        .iter()
        .map(|&(_, len)| slean_rt::alloc::not_persistent(|| LArray::<Obj>::to_fill(len)));
    let arrays: Vec<_> = arrays.collect();
    // Who copies an array without knowing what it is, or writes it into a file (an `--incr-save` snapshot), has the entries.
    slean_rt::object::set_entries_of(build_at);
    // (`SeqCst`, as `foreign_code`'s: this sees the code, or the code's note sees this)
    WAITING.fetch_add(arrays.len(), std::sync::atomic::Ordering::SeqCst);
    let deferred = Deferred::record(path, pack, arrays.iter().zip(rows), false);
    // (asked once the table has them: `build_all`, run once there is such code, finds them there, or this
    // finds the code)
    if defers_nothing() {
        deferred.iter().for_each(|d| d.build_for_lean_code());
    }
    arrays
}

/// Whether no entries are left to be built, on this thread: the process has native code, which reads them
/// without telling (spec 017 FR72), and no import on this thread builds them at its end ([`Reading`]).
fn defers_nothing() -> bool {
    slean_base::natives::foreign_code() && !READING.with(std::cell::Cell::get)
}

thread_local! {
    /// Whether this thread reads the modules of an import ([`Reading`]).
    static READING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { reading: cell(READING) }
}

/// spec 017 FR72: an import reads its modules on this thread while it lives. In a process with native code,
/// the entries they hold are built at its end, on threads, rather than module after module.
pub struct Reading {
    before: bool,
}

/// [`Reading`], from now on.
pub fn reading() -> Reading {
    Reading {
        before: READING.with(|r| r.replace(true)),
    }
}

impl Drop for Reading {
    fn drop(&mut self) {
        READING.with(|r| r.set(self.before));
        if defers_nothing() {
            build_all();
        }
    }
}

/// The deferred entries whose array is `entries`, not built yet; `None` for any other array.
fn unbuilt(entries: &LArray<Obj>) -> Option<Arc<Deferred>> {
    if !ANY_DEFERRED.load(std::sync::atomic::Ordering::Acquire) || !entries.may_wait() {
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

/// [`build`] of the array at `addr`, for whoever copies it, or writes it into a file
/// (`slean_rt::object::with_entries`): a snapshot of the environment holds the entries, not an empty array that no later
/// process knows stands for them, and so does the copy that `shareCommon` makes.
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
/// `ModuleData`'s shape: its `entries` (`Array (Name × Array EnvExtensionEntry)`), or anything. (A program's own array of a number and an
/// array each comes here at each read, too: one of its first pairs says that it isn't that.)
pub fn build_module_entries(entries: &Obj) {
    if WAITING.load(std::sync::atomic::Ordering::Acquire) == 0 || !entries.is_array() {
        return;
    }
    fn of_pair(e: &Obj) -> Option<&LArray<Obj>> {
        let pair = e.ctor().filter(|c| c.has_shape(2, 0))?;
        let (ext, entries) = (pair.field(0), pair.field(1));
        // (a name has two fields and its hash, or it's the anonymous one)
        let is_name = ext.unbox() == Some(0) || ext.ctor().is_some_and(|n| n.has_shape(2, 8));
        (is_name && entries.is_array()).then(|| LArray::cast_ref(entries))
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
/// ([`slean_base::natives::before_foreign_code`]), and code that takes the extensions' states from the environment's own array
/// ([`build_in_states`]).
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
    if WAITING.load(std::sync::atomic::Ordering::Acquire) == 0 {
        return false;
    }
    deferred_indices().contains(&idx)
}

/// The indices of the states of [`DEFERRED_EXTS`]' extensions, once entries were deferred: they're registered by then.
fn deferred_indices() -> &'static [usize] {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    static INDICES: crate::sync::OnceLock<Vec<usize>> = crate::sync::OnceLock::new();
    INDICES.get_or_init(|| {
        let deferred = |n: &Name| DEFERRED_EXTS.contains(&lean_types::names::kept(n));
        crate::env::module_data::persistent_env_extensions()
            .iter()
            .filter(|d| deferred(d.name()))
            .filter_map(|d| d.to_env_extension().idx().to_small())
            .collect()
    })
}

/// spec 017 FR72: Lean code reads `states` where an environment has the states of its extensions, or where another structure of that shape
/// has anything else. If entries wait in it they're built, and all others that wait with them: such code comes again, and finds out only
/// once.
pub fn build_in_states(states: &Obj) {
    if WAITING.load(std::sync::atomic::Ordering::Acquire) != 0
        && entries_wait_in(states, deferred_indices)
    {
        build_all();
    }
}

/// Whether entries that wait to be built are in `states`, an environment's states of its extensions or anything else, by those of the
/// extensions that have these indices ([`imported_in`]).
pub fn entries_wait_in<'a>(states: &Obj, indices: impl FnOnce() -> &'a [usize]) -> bool {
    let mut entries = imported_in(states, indices).flat_map(|of| of.iter().map_while(an_array));
    entries.any(is_deferred_marker)
}

/// Whether `states` can be an environment's states of its extensions: one of the extensions whose entries may wait has
/// a state in it.
pub(crate) fn can_be_states(states: &Obj) -> bool {
    imported_in(states, deferred_indices).next().is_some()
}

/// The imported entries, module by module, of the extensions that have these indices, where `states` has the states of
/// all extensions. Nobody says of `states` what it is, so each step asks. A state has its imported entries and what the
/// extension made of them.
fn imported_in<'a, 's>(
    states: &'s Obj,
    indices: impl FnOnce() -> &'a [usize],
) -> impl Iterator<Item = &'s LArray<Obj>> {
    let states = an_array(states);
    let indices = states.map_or(&[][..], |_| indices());
    indices.iter().filter_map(move |&i| {
        let state = states?.get(i)?.ctor().filter(|c| c.has_shape(2, 0))?;
        an_array(state.field(0))
    })
}

fn an_array(x: &Obj) -> Option<&LArray<Obj>> {
    x.is_array().then(|| LArray::cast_ref(x))
}

/// Builds `waiting`, the rows they share once, on the threads the process's budget lends as the
/// builds gain from them (spec 010 FR58); a few on this one.
fn build_many(waiting: Vec<Arc<Deferred>>) {
    if waiting.len() < 32 {
        return waiting.iter().for_each(|d| d.build_for_lean_code());
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    // Each package's tables, held until all is built: they go with the last thread that has them.
    let of_packages = waiting
        .iter()
        .filter(|d| d.pack.profile == Profile::Package as u8);
    let of_packages: HashMap<Key, &Arc<Deferred>> =
        of_packages.map(|d| (d.pack.key(), d)).collect();
    let open = |d: &&Arc<Deferred>| PackMat::of(&d.path, d.pack.clone(), true).ok();
    let held_by_this: Vec<PackMat> = of_packages.values().filter_map(open).collect();
    slean_base::concurrency::spread(waiting.len(), |worker| {
        let mut packs: HashMap<Key, Option<PackMat>> = HashMap::default();
        while let Some(d) = waiting.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            let held = packs
                .entry(d.pack.key())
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
        slean_rt::alloc::close_persistent();
    });
    drop(held_by_this);
}

impl Deferred {
    /// The records of `arrays`, persistent, each with its row of the pack at `path` and how many entries that has; `built`: they have
    /// them. All that one part of a module has go into the table at once, before anybody has one of them. (Array after array, the threads
    /// that build Mathlib ahead took the table's lock 60,000 times, and waited for each other.)
    fn record<'a>(
        path: &Path,
        pack: &Arc<Pack>,
        arrays: impl Iterator<Item = (&'a LArray<Obj>, &'a (u32, usize))>,
        built: bool,
    ) -> Vec<Arc<Deferred>> {
        let (path, number) = (Arc::<Path>::from(path), number_of(pack.key()));
        let of = |(array, &(row, len)): (&LArray<Obj>, &(u32, usize))| {
            Arc::new(Deferred {
                array: lean_obj::Persistent::of(array).expect("a persistent array"),
                path: path.clone(),
                number,
                pack: pack.clone(),
                row,
                len,
                built: match built {
                    true => crate::sync::OnceLock::from(Ok(())),
                    false => Default::default(),
                },
            })
        };
        let all: Vec<Arc<Deferred>> = arrays.map(of).collect();
        ANY_DEFERRED.store(true, std::sync::atomic::Ordering::Release);
        let of_array = all
            .iter()
            .map(|d| (d.array.get().as_obj().addr(), d.clone()));
        deferred_table()
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .extend(of_array);
        all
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
        slean_rt::object::damaged(&self.path, e)
    }
}

/// The pack for deferred builds, not the importing thread's (its build may be under way), opened
/// once a thread (a compactor builds thousands of arrays).
fn deferred_pack(d: &Deferred) -> Option<Rc<PackMat>> {
    DEFERRED_OPEN.with(|o| {
        if let Some(p) = o.borrow().get(&d.pack.key()) {
            return Some(p.clone());
        }
        let p = Rc::new(PackMat::of(&d.path, d.pack.clone(), false).ok()?);
        o.borrow_mut().insert(p.pack.key(), p.clone());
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
/// [`DEFERRED_EXTS`] extension, built or not: its path as the import found it, and which pack it is.
pub fn deferred_source(entries: &LArray<Obj>) -> Option<(Arc<Path>, Key)> {
    let d = deferred_at(entries.as_obj().addr())?;
    Some((d.path.clone(), d.pack.key()))
}

/// The value row of the entry named `name` among the deferred entries at row `row` of `pack` (a
/// module's entries sorted by `Name.quickCmp`): Lean's binary search ([`crate::compiler_ir::bin_search_at`]) on the names
/// of the pack's table, by the hashes it keeps, building none of them.
fn deferred_row(pack: &Pack, row: u32, name: &Name) -> Result<Option<u32>, Error> {
    let entries = NamedEntries::of(pack, row)?;
    let found = crate::compiler_ir::bin_search_at(entries.len(), entries.against(name))?;
    found.map(|at| entries.row(at)).transpose()
}

/// Deferred entries by their names, which no name is built to read.
/// An entry's name is its first field (an IR declaration's, a signature's, a pair's), or that of the
/// structure its first field is: an LCNF `Decl` extends its `Signature`, which holds the name.
struct NamedEntries<'a> {
    names: TermTables<'a>,
    values: Values<'a>,
    entries: ValueView<'a>,
}

impl<'a> NamedEntries<'a> {
    fn of(pack: &'a Pack, row: u32) -> Result<Self, Error> {
        let (names, values) = (TermTables::of(pack)?, pack.values()?);
        let entries = values.get(row)?;
        Ok(NamedEntries {
            names,
            values,
            entries,
        })
    }

    fn len(&self) -> usize {
        self.entries.len()
    }

    /// The value row of the entry at place `at`.
    fn row(&self, at: usize) -> Result<u32, Error> {
        match self.entries.field(at)? {
            Ref::Value(d) => Ok(d),
            _ => Err(bad("a named entry that is not a value".to_string())),
        }
    }

    /// The name of the entry at place `at`: an id, or none for the anonymous one.
    fn name(&self, at: usize) -> Result<Option<u32>, Error> {
        let mut field = self.values.get(self.row(at)?)?.field(0)?;
        if let Ref::Value(parent) = field {
            field = self.values.get(parent)?.field(0)?;
        }
        match field {
            Ref::Name(id) => Ok(Some(id)),
            Ref::Scalar(0) => Ok(None),
            _ => Err(bad("an entry whose first field is no name".to_string())),
        }
    }

    /// How the name of the entry at a place compares with `name`, by `Name.quickCmp`.
    fn against(&self, name: &Name) -> impl Fn(usize) -> Result<std::cmp::Ordering, Error> {
        use slean_rt::containers::name::{hash_of, quick_cmp};
        let key = hash_of(name.as_obj());
        move |at| match self.name(at)? {
            Some(id) => match self.names.name(id)?.hash().cmp(&key) {
                std::cmp::Ordering::Equal => cmp_name(&self.names, id, name),
                o => Ok(o),
            },
            None => Ok(quick_cmp(&c::name_anonymous(), name)),
        }
    }
}

/// spec 015 FR92: how many of a module's `entries` as imported have the name `name`. (They are sorted by `Name.quickCmp`:
/// those of one name stand together.) Deferred ones are read in their pack, and none is built.
pub fn count_named(entries: LArray<Obj>, name: &Name) -> usize {
    fn count<E>(
        n: usize,
        order: impl Fn(usize) -> Result<std::cmp::Ordering, E>,
    ) -> Result<usize, E> {
        let (mut lo, mut hi) = (0, n);
        while lo < hi {
            let mid = (lo + hi) / 2;
            match order(mid)?.is_lt() {
                true => lo = mid + 1,
                false => hi = mid,
            }
        }
        let first = lo;
        while lo < n && order(lo)?.is_eq() {
            lo += 1;
        }
        Ok(lo - first)
    }
    let deferred = |d: &Deferred| {
        let entries = NamedEntries::of(&d.pack, d.row)?;
        count(entries.len(), entries.against(name))
    };
    if let Some(Ok(n)) = unbuilt(&entries).map(|d| deferred(&d)) {
        return n;
    }
    let entries = built(entries);
    let order = |at| {
        let its = entries.get(at).and_then(name_of_entry);
        its.ok_or(())
            .map(|its| slean_rt::containers::name::quick_cmp(its, name))
    };
    count(entries.len(), order).unwrap_or(0)
}

/// spec 015 FR92: whether two of a module's `entries` as imported have one name, or names of one hash ([`count_named`]).
pub fn names_one_twice(entries: LArray<Obj>) -> bool {
    use slean_rt::containers::Key as _;
    let deferred = |d: &Deferred| {
        let entries = NamedEntries::of(&d.pack, d.row)?;
        let hash = |at| match entries.name(at)? {
            Some(id) => entries.names.name(id).map(|n| Some(n.hash())),
            None => Ok(None),
        };
        let hashes = (0..entries.len()).map(hash);
        hashes.collect::<Result<Vec<_>, Error>>()
    };
    let hashes = match unbuilt(&entries).map(|d| deferred(&d)) {
        Some(Ok(hashes)) => hashes,
        _ => (built(entries).iter())
            .map(|e| name_of_entry(e).map(|n| n.key_hash()))
            .collect(),
    };
    hashes.windows(2).any(|two| two[0] == two[1])
}

/// The name of an entry whose first field it is.
fn name_of_entry(e: &Obj) -> Option<&Name> {
    Some(Name::cast_ref(e.ctor()?.field(0)))
}

/// A pack's value row, for a reader that maps the pack again: the pack's path, which pack it is, and the row.
pub type RowIn = (Arc<Path>, Key, u32);

/// spec 017 FR59: where the entry named `name` of the deferred marker `entries` is (a module's IR
/// declarations), for a reader decoding it from the pack: the pack's path and which pack it is, as the
/// import found them (spec 015 FR64: a reader mapping the path again checks that), and the
/// entry's value row, found building no name ([`deferred_row`]). `None` when `entries` is not a
/// deferred marker, its entries were built already (read them), or its pack cannot be read;
/// `Some(None)` when no entry has the name.
pub fn find_deferred(entries: &LArray<Obj>, name: &Name) -> Option<Option<RowIn>> {
    let d = unbuilt(entries)?;
    let found = deferred_row(&d.pack, d.row, name).ok()?;
    Some(found.map(|row| (d.path.clone(), d.pack.key(), row)))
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
    // (another thread may have built it meanwhile)
    let one = lean_obj::Persistent::of(&decl);
    let one = one.map(|p| singles().entry(at).or_insert(p).to_owned());
    Some(Some(one.unwrap_or(decl)))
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

    /// Row `i`'s object `v` stored, persistent: the object the row holds now (a shared table's row another
    /// thread stored first keeps that thread's).
    fn set(&mut self, i: usize, v: T) -> T {
        match self {
            Table::Local(l) => {
                v.as_obj().mark_persistent();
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
/// share without counting references; a row two threads build at once keeps the first one's. Every table that a
/// row's object can be reached by is shared so: how much the objects of an import share doesn't depend on which
/// thread built which of them.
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
    level_lists: Arc<Shared<List<Level>>>,
    mdatas: Arc<Shared<KVMap>>,
    syntax: Arc<Shared<Syntax>>,
}

impl SharedMemo {
    /// Empty tables.
    fn with_sizes(sizes: Sizes) -> SharedMemo {
        fn table<T: Value>(len: usize) -> Arc<Shared<T>> {
            Arc::new(Shared(lean_obj::PersistentTable::new(len)))
        }
        SharedMemo {
            strs: table(sizes[0]),
            nats: table(sizes[1]),
            names: table(sizes[2]),
            levels: table(sizes[3]),
            exprs: table(sizes[4]),
            values: table(sizes[5]),
            consts: table(sizes[6]),
            level_lists: table(sizes[7]),
            mdatas: table(sizes[8]),
            syntax: table(sizes[9]),
        }
    }

    /// A memo over these tables, keeping `self` alive in [`SHARED_MEMOS`] until the memo is released.
    fn memo(self: &Arc<Self>) -> Memo {
        Memo {
            strs: Table::Shared(self.strs.clone()),
            nats: Table::Shared(self.nats.clone()),
            names: Table::Shared(self.names.clone()),
            levels: Table::Shared(self.levels.clone()),
            exprs: Table::Shared(self.exprs.clone()),
            values: Table::Shared(self.values.clone()),
            consts: Table::Shared(self.consts.clone()),
            level_lists: Table::Shared(self.level_lists.clone()),
            mdatas: Table::Shared(self.mdatas.clone()),
            syntax: Table::Shared(self.syntax.clone()),
            _shared_owner: Some(self.clone()),
            ..Memo::default()
        }
    }
}

/// spec 017 FR54, FR58: process-wide weak registry of live [`SharedMemo`] tables by package
/// pack. Concurrent imports across sessions share ONE memo table (with 8-byte
/// [`PersistentCell`] slots and 512-slot / 4 KiB chunks) instead of each thread allocating its own
/// multi-GiB `Lazy` memo; once the last concurrent import calls [`release_open`], the last
/// `Arc<SharedMemo>` drops and all chunk tables are freed immediately.
fn shared_memos() -> &'static crate::sync::Mutex<HashMap<Key, std::sync::Weak<SharedMemo>>> {
    static M: crate::sync::OnceLock<crate::sync::Mutex<HashMap<Key, std::sync::Weak<SharedMemo>>>> =
        crate::sync::OnceLock::new();
    M.get_or_init(Default::default)
}

fn shared_memo_for(id: Key, sizes: Sizes) -> Arc<SharedMemo> {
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

/// Whether the process has a shared memo of the package pack `pack` (for tests: what others have is theirs).
pub fn shares_a_memo(pack: Key) -> bool {
    let map = shared_memos().lock().unwrap_or_else(|e| e.into_inner());
    map.get(&pack).is_some_and(|memo| memo.strong_count() > 0)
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
    /// The packs this thread opened and keeps ([`PackMat::open`]).
    static OPEN: std::cell::RefCell<HashMap<Key, Rc<PackMat>>> = Default::default();
    /// The packs this thread builds deferred entries from ([`deferred_pack`]).
    static DEFERRED_OPEN: std::cell::RefCell<HashMap<Key, Rc<PackMat>>> = Default::default();
}

/// The pack at `path` as an import opens it ([`crate::env::fs_view::pack`]), or why it cannot be read: one of another
/// number (spec 017 FR73) in the words stock Lean has for an `.olean` that another version wrote.
pub fn open_pack(path: &Path) -> Result<Arc<Pack>, IoError> {
    crate::env::fs_view::pack(path).map_err(|e| unread(path, &e))
}

fn unread(path: &Path, e: &slean_pack::install::Error) -> IoError {
    match e.of_pack() {
        Some(Error::Made) => made_by_another(path),
        Some(Error::Altered) if path.ends_with(slean_base::part::PACKAGE_PACK) => {
            // (nobody builds that file again)
            let lib = path.parent().unwrap_or(Path::new(""));
            let of = slean_base::layout::library_of(lib, |dir| std::fs::canonicalize(dir).ok());
            let of = of.map_or_else(String::new, |name| format!(" {name}"));
            fail(
                path,
                &format_args!(
                    "{}: `lake clean{of}`, then `lake build`, gets it again",
                    e.what()
                ),
            )
        }
        _ => fail(path, e.what()),
    }
}

/// The error of an import that looks for a module where the pack that may have it can't be read (`slean_pack::held`).
pub(crate) fn unread_package(e: slean_pack::held::Unread) -> IoError {
    unread(e.path(), &e)
}

fn fail(path: &Path, e: &dyn std::fmt::Display) -> IoError {
    crate::env::module_data::user_error(&format!("failed to read '{}': {e}", path.display()))
}

/// Stock Lean's error for a module file that another version wrote.
pub(crate) fn made_by_another(path: &Path) -> IoError {
    crate::env::module_data::user_error(&slean_pack::held::made_by_another(path))
}

/// spec 017 FR73: the error for a module of the search-path directory `dir` that no file this slean reads
/// holds, when a package pack there has another number: the module may be in it.
pub fn in_another_s(dir: &Path) -> Option<IoError> {
    slean_pack::held::another_s_package(dir).map(|p| made_by_another(&p))
}

fn bad(m: String) -> Error {
    Error::Directory(m)
}

impl PackMat {
    /// The pack at `path`: a package's opened once a thread and kept (its modules share the rows they reach; an
    /// import runs on one thread); a module's own, which shares nothing, the caller's alone ([`PackMat::done`]).
    pub fn open(path: &Path) -> Result<Rc<PackMat>, IoError> {
        let pack = open_pack(path)?;
        if pack.profile != Profile::Package as u8 {
            return Ok(Rc::new(Self::of(path, pack, true)?));
        }
        // By which pack it is: the same one linked into several directories (a CDN install's one
        // object for a workspace) is one memo, and a pack replaced at the same path is read again.
        let id = pack.key();
        if let Some(p) = OPEN.with(|o| o.borrow().get(&id).cloned()) {
            return Ok(p);
        }
        let p = Rc::new(Self::of(path, pack, true)?);
        OPEN.with(|o| o.borrow_mut().insert(id, p.clone()));
        Ok(p)
    }

    /// The end of the last handle's use: the tables go. What they hold isn't released, which would look at each
    /// object: it's the parts' (only the rows they reach are built), which are kept persistent.
    fn done(self: Rc<PackMat>) {
        if let Some(p) = Rc::into_inner(self) {
            p.memo.into_inner().forget();
        }
    }

    /// [`PackMat::open`] of `path`, when the pack there is `id`.
    fn open_as(path: &Path, id: Key) -> Option<Rc<PackMat>> {
        let pack = PackMat::open(path).ok();
        pack.filter(|p| p.pack.key() == id)
    }

    /// The pack `pack` of the file `path`, nothing built yet. Package packs share a single
    /// process-wide [`SharedMemo`] so concurrent sessions never duplicate
    /// multi-GiB memo tables; module packs use a short-lived local [`Lazy`] memo. Without `allow_shared`, its memo is this
    /// thread's (cold deferred entry reads in `DEFERRED_OPEN` must not pin a process-wide [`SharedMemo`]).
    fn of(path: &Path, pack: Arc<Pack>, allow_shared: bool) -> Result<PackMat, IoError> {
        Self::with_region(path, pack, allow_shared, Default::default())
    }

    /// [`PackMat::of`], `region` having its constants' terms, if that's known.
    fn with_region(
        path: &Path,
        pack: Arc<Pack>,
        allow_shared: bool,
        region: std::cell::OnceCell<Option<&'static slean_pages::Region>>,
    ) -> Result<PackMat, IoError> {
        let tt = TermTables::of(&pack).map_err(|e| fail(path, &e))?;
        let [n_strs, n_lists, n_nats, n_mdatas, n_syntax] = tt.side_counts();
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
            n_lists as usize,
            n_mdatas as usize,
            n_syntax as usize,
        ];
        // (spec 017 FR54: any pack's while its memo is kept, [`keep_memos`])
        let memo = if allow_shared && (pack.profile == Profile::Package as u8 || keeping_memos()) {
            shared_memo_for(pack.key(), sizes).memo()
        } else {
            Memo::own(sizes)
        };
        Ok(PackMat {
            path: path.to_path_buf(),
            pack,
            memo: std::cell::RefCell::new(memo),
            index: std::cell::OnceCell::new(),
            region,
        })
    }

    /// `f` with a builder over this pack (one at a time), in the persistent heap (spec 010 FR64).
    fn with<T>(&self, f: impl FnOnce(&mut Builder<'_>) -> Result<T, Error>) -> Result<T, Error> {
        let mut memo = self.memo.borrow_mut();
        let mut b = Builder {
            tt: TermTables::of(&self.pack)?,
            tables: (self.pack.values()?, self.pack.consts()?, self.pack.lists()?),
            m: &mut memo,
            of: self,
            scratch: Default::default(),
            built: Vec::new(),
            vscratch: Default::default(),
        };
        slean_rt::alloc::persistent(|| f(&mut b))
    }

    /// Where the terms of its constants are, if they are made when they're read.
    fn region(&self) -> Option<&'static slean_pages::Region> {
        *self
            .region
            .get_or_init(|| region_of(&self.path, &self.pack))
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
                let md = crate::env::module_data::setup_tries(&lean_types::compat::module_data_mk(
                    p.is_module,
                    LArray::from_obj(imports),
                    LArray::from_vec(const_names),
                    LArray::from_vec(constants),
                    LArray::from_vec(extra),
                    LArray::from_obj(entries),
                ));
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
            (V::Num(p, k), N::Num { pre, i }) => match (k.small(), i.to_u64()) {
                (Some(k), Some(i)) => (k.cmp(&i), p, pre),
                (Some(_), None) => return Ok(Less),
                (None, Some(_)) => return Ok(Greater),
                (None, None) => (Nat::from_limbs(&tt.name_number_limbs(k)?).cmp(i), p, pre),
            },
        };
        if order != Equal {
            return Ok(order);
        }
        (id, n) = (prefix.0, pre);
    }
}

/// Where an import with the search path `sp` finds the module `m` (`slean_pack::held`), for a reader that has to read what
/// an import reads (`leanchecker`, spec 017 FR74): the first of its `.olean` files, or where it would be, and where it is.
pub fn find_module(sp: &List<FilePath>, m: &Name) -> Result<(PathBuf, Option<Found>), IoError> {
    find_at(crate::data::util::path::find_olean_on(sp, m)?, m)
}

/// [`find_module`] on the import's own search path.
pub(crate) fn find(m: &Name) -> Result<(PathBuf, Option<Found>), IoError> {
    find_at(crate::data::util::path::find_olean_own(m.clone())?, m)
}

/// The module `m`, whose first `.olean` file would be `olean`.
pub(crate) fn find_at(olean: FilePath, m: &Name) -> Result<(PathBuf, Option<Found>), IoError> {
    let olean = PathBuf::from(olean.to_string().as_str());
    let m = &lean_types::names::kept(m);
    let Some(dir) = slean_base::modname::dir_of(&olean, m) else {
        return Ok((olean, None));
    };
    let mut found = module_in(&crate::env::fs_view::Import, dir, m).map_err(unread_package)?;
    if found.is_none() {
        // (it may have been built since the import began: stock Lean, which asks as it comes to the module, finds it)
        found = module_in(&Now, dir, m).map_err(unread_package)?;
    }
    Ok((olean, found))
}

/// Whether the file at `path` is a pack: a module's, a package's, or another slean's.
pub fn is_pack_file(path: &Path) -> bool {
    crate::env::fs_view::is(path) != Is::None
}

/// Whether the file at `path` is a package's pack.
pub fn is_package_pack(path: &Path) -> bool {
    crate::env::fs_view::is(path) == Is::Package
}

/// spec 017 FR54: the modules that the search-path directory `dir` has in packages' packs, each as the path of its
/// `.olean` under `dir` without the extension (what `findAllWithExt` lists them as).
pub fn package_modules(dir: &Path) -> Result<Vec<String>, IoError> {
    let view = &crate::env::fs_view::Import;
    let mut out = Vec::new();
    for here in packages(view, dir) {
        let here = here.map_err(unread_package)?;
        let modules = here.modules(view).map_err(|e| fail(&here.path, &e))?;
        out.extend(modules.iter().map(slean_base::modname::stem));
    }
    Ok(out)
}

/// spec 017 FR54: the parts of the module that is in the pack `held` (its data parts, or with `ir` its IR parts), the first
/// `limit` of them.
pub fn read(held: &Held, ir: bool, limit: usize) -> Result<Parts, IoError> {
    let (path, row) = match held {
        Held::Own(own) => {
            crate::env::native_slean::note_held(own);
            return read_parts(own, ir, limit);
        }
        Held::Package(path, row) => (path, *row),
    };
    parts_in(&*PackMat::open(path)?, path, row, ir, limit)
}

/// The first `limit` parts of module `row` of `pack` (at `path`): those kept, waited for where another thread builds them, or built now.
fn parts_in(
    pack: &PackMat,
    path: &Path,
    row: u32,
    ir: bool,
    limit: usize,
) -> Result<Parts, IoError> {
    let parts = match claim_or_wait_part((pack.pack.key(), row, ir), limit) {
        Ok(kept) => kept,
        Err(_flight) => extend_kept(pack, row, ir, limit).map_err(|e| fail(path, &e))?,
    };
    Ok(found_at(path, parts))
}

/// spec 017 FR82: `parts` as an import has them that finds their pack at `path`. An earlier one of the process, which they were
/// built for, may have found it by another name (a link to the same file, a directory that is a link); and what the import asks
/// of its modules' files later, it asks at the paths that their regions say.
fn found_at(path: &Path, parts: Parts) -> Parts {
    let path = path.to_string_lossy();
    let there = |p: &Prod<ModuleData, CompactedRegion>| {
        p.snd().file_path().to_string().as_str() == path.as_ref()
    };
    if parts.iter().all(there) {
        return parts;
    }
    let file = FilePath::mk(LString::new(&path));
    let at = |p: &Prod<ModuleData, CompactedRegion>| {
        let region = p.snd().clone().with_file_path(file.clone());
        Prod::new(p.fst().clone(), region)
    };
    LArray::from_vec(parts.iter().map(at).collect())
}

/// The parts of the module's own pack at `path` ([`PackMat::parts_of`] of its one module, [`Pack::open`]).
pub fn read_parts(path: &Path, ir: bool, limit: usize) -> Result<Parts, IoError> {
    read_parts_of(Profile::Module, path, ir, limit)
}

/// spec 017 FR46: the first `count` IR parts of a module, from the pack that `leanir` wrote at `path`, the module's `.ir`
/// (both of them) or its `.ir.sig` (the first): `None` where the file is no pack.
pub fn read_code(path: &Path, count: usize) -> Option<Result<Parts, IoError>> {
    let read = || {
        let parts = read_parts_of(Profile::Code, path, true, count)?;
        if parts.len() != count {
            return Err(fail(
                path,
                &"it has the signatures of the module's code alone",
            ));
        }
        Ok(parts)
    };
    is_pack_file(path).then(read)
}

/// The parts of the one module in the pack at `path`, one of `profile`.
fn read_parts_of(profile: Profile, path: &Path, ir: bool, limit: usize) -> Result<Parts, IoError> {
    let pack = open_pack(path)?;
    if pack.profile != profile as u8 {
        let what = match profile {
            Profile::Code => "a module's own pack, not its code alone",
            _ => "a package's pack, no module's own",
        };
        return Err(fail(path, &what));
    }
    let p_id = pack.key();
    let _flight = match claim_or_wait_part((p_id, 0, ir), limit) {
        Ok(p) => return Ok(found_at(path, p)),
        Err(g) => g,
    };
    let p = Rc::new(PackMat::of(path, pack, true)?);
    let parts = extend_kept(&p, 0, ir, limit);
    p.done();
    Ok(found_at(path, parts.map_err(|e| fail(path, &e))?))
}

/// The little-endian `N`-byte words of `b`, each read by `f` (a scalar array's, a number's limbs).
fn le<const N: usize, T>(b: &[u8], f: fn([u8; N]) -> T) -> Vec<T> {
    b.as_chunks::<N>().0.iter().map(|&c| f(c)).collect()
}

/// Builds the objects of a pack's rows into its memo, each once, children first.
struct Builder<'a> {
    tt: TermTables<'a>,
    tables: (Values<'a>, Consts<'a>, Lists<'a>),
    m: &'a mut Memo,
    /// The pack that it reads.
    of: &'a PackMat,
    /// [`Builder::expr`]'s steps, [`Builder::name`]'s chain: kept across rows.
    scratch: (Vec<ExprJob>, Vec<(u32, slean_term::NameView)>),
    /// The results of [`Builder::expr`]'s steps that no step has taken yet, each with its row.
    built: Vec<(u32, Expr)>,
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

/// The object of the row `row` in the heap (spec 017 FR54), made of its parts' objects. Those of an expression's subterms are the last ones
/// of [`Builder::built`], each with its row.
struct Heap<'b, 'a> {
    b: &'b mut Builder<'a>,
    row: u32,
}

impl Heap<'_, '_> {
    #[cold]
    fn not_built(&self) -> Error {
        bad(format!("row {}: a subterm not built", self.row))
    }
}

impl MakesLevels for Heap<'_, '_> {
    type Field = Obj;
    type Made = Obj;
    type Error = Error;

    #[inline(always)]
    fn hashed_name(&mut self, n: NameId) -> Result<(Obj, u64), Error> {
        let n = self.b.name(n.0)?;
        let hash = c::name_hash(n.as_obj());
        Ok((n.into_obj(), hash))
    }
    #[inline(always)]
    fn level(&mut self, l: LevelId) -> Result<(Obj, u64), Error> {
        let l = self.b.level(l.0)?;
        let word = c::level_data(&l);
        Ok((l.into_obj(), word))
    }
    #[inline(always)]
    fn make<const N: usize>(&mut self, made: Ctor<Obj, N>) -> Obj {
        Obj::of_ctor(made)
    }
    /// (Lean's own constructor ends the process: a pack's row is refused instead.)
    #[cold]
    fn too_big(&mut self, TooBig(why): TooBig) -> Error {
        bad(format!("row {}: {why}", self.row))
    }
}

impl MakesNames for Heap<'_, '_> {
    #[inline(always)]
    fn text(&mut self, s: StrId) -> Result<(Obj, u64), Error> {
        let s = self.b.str(s.0)?;
        let hash = slean_base::hash::string_hash(s.as_bytes());
        Ok((s.into_obj(), hash))
    }
    #[inline(always)]
    fn number(&mut self, n: Number) -> Result<Obj, Error> {
        let n = match n {
            Number::Index(i) => Nat::from_u64(i.into()),
            Number::Name(NameNumber::Small(n)) => Nat::imported(&[n]),
            Number::Name(n) => Nat::imported(&self.b.tt.name_number_limbs(n)?),
            Number::Nat(n) => self.b.nat_value(n)?,
        };
        Ok(n.into_obj())
    }
}

impl MakesExprs for Heap<'_, '_> {
    #[inline(always)]
    fn name(&mut self, n: NameId) -> Result<Obj, Error> {
        Ok(self.b.name(n.0)?.into_obj())
    }
    #[inline(always)]
    fn levels(&mut self, ls: LevelsId) -> Result<(Obj, Levels), Error> {
        let ls = self.b.level_list(ls.0)?;
        let words = ls.iter().map(c::level_data);
        let words = words.fold(Levels::NONE, Levels::and);
        Ok((ls.into_obj(), words))
    }
    #[inline(always)]
    fn expr(&mut self, e: ExprId) -> Result<(Obj, u64), Error> {
        match self.b.built.pop() {
            Some((row, made)) if row == e.0 => {
                let word = made.data();
                Ok((made.into_obj(), word))
            }
            _ => Err(self.not_built()),
        }
    }
    fn literal_hash(&mut self, n: NatId) -> Result<u64, Error> {
        Ok(slean_base::term_data::nat_literal(
            self.b.tt.nat(n.0)?.limbs(),
        ))
    }
    fn mdata(&mut self, m: MDataId) -> Result<Obj, Error> {
        Ok(self.b.mdata(m.0)?.into_obj())
    }
    #[inline(always)]
    fn literal(&mut self, made: Ctor<Obj, 1>) -> Obj {
        Obj::of_ctor(made)
    }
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
        let n = Nat::imported(self.tt.nat(id)?.limbs());
        Ok(self.m.nats.set(id as usize, n))
    }

    fn nat_value(&mut self, v: slean_term::NatValue) -> Result<Nat, Error> {
        Ok(match v {
            slean_term::NatValue::Small(n) => Nat::imported(&[n]),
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
        // (those that are left for later: each one's place in `out`, its extension, and its row with how many it has)
        let (mut at, mut rows) = (Vec::new(), Vec::new());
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
                Some((n, es, len)) => {
                    at.push((out.len(), n));
                    rows.push((es, len));
                    out.push(Obj::boxed(0));
                }
                None => out.push(self.value(pv)?),
            }
        }
        if !rows.is_empty() {
            // (built with the rest, the rows they share once, where nothing may wait; and recorded
            // all the same: [`deferred_source`])
            let arrays = if defers_nothing() {
                let built = rows.iter().map(|&(es, _)| {
                    let array = LArray::<Obj>::from_obj(self.value(es)?);
                    array.as_obj().mark_persistent();
                    Ok(array)
                });
                let built: Vec<_> = built.collect::<Result<_, Error>>()?;
                Deferred::record(path, pack, built.iter().zip(&rows), true);
                built
            } else {
                defer(path, pack, &rows)
            };
            for ((i, n), array) in at.into_iter().zip(arrays) {
                out[i] = Prod::new(self.name(n)?, array).into_obj();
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
        let is = DEFERRED_EXTS.iter().map(|ext| self.tt.is_name(n, ext));
        let d = is.collect::<Result<Vec<bool>, Error>>()?.contains(&true);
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
        let mut last = loop {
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
            // (its prefix is built by now)
            let made = objects::name(&mut Heap { b: self, row: n }, v)?;
            let made = made.map_or_else(c::name_anonymous, Name::from_obj);
            last = self.m.names.set(n as usize, made);
        }
        self.scratch.1 = chain;
        Ok(last)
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
            let made = objects::level(&mut Heap { b: self, row: l }, v)?;
            let made = made.map_or_else(c::level_zero, Level::from_obj);
            self.m.levels.set(l as usize, made);
        }
        self.m
            .levels
            .get(id as usize)
            .ok_or_else(|| bad(format!("level {id} not built")))
    }

    fn level_list(&mut self, id: u32) -> Result<List<Level>, Error> {
        if let Some(l) = self.m.level_lists.get(id as usize) {
            return Ok(l);
        }
        let mut ls = Vec::new();
        for l in self.tt.levels(id)? {
            ls.push(self.level(l.0)?);
        }
        Ok(self.m.level_lists.set(id as usize, List::from_vec(ls)))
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
        if let Some(s) = self.m.syntax.get(id as usize) {
            return Ok(s);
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
        Ok(self.m.syntax.set(id as usize, s))
    }

    fn mdata(&mut self, id: u32) -> Result<KVMap, Error> {
        if let Some(m) = self.m.mdatas.get(id as usize) {
            return Ok(m);
        }
        let kv = self.tt.mdata(id)?;
        let mut entries = Vec::with_capacity(kv.0.len());
        for (k, v) in kv.0 {
            let v = match v {
                slean_term::DataValue::String(s) => DataValue::of_string(self.str(s.0)?),
                slean_term::DataValue::Bool(b) => DataValue::of_bool(b),
                slean_term::DataValue::Name(n) => DataValue::of_name(self.name(n.0)?),
                slean_term::DataValue::Nat(n) => DataValue::of_nat(self.nat_value(n)?),
                slean_term::DataValue::Int { neg, mag } => DataValue::of_int(match mag {
                    slean_term::NatValue::Small(n) => Int::imported(neg, &[n]),
                    slean_term::NatValue::Big(id) => Int::imported(neg, self.tt.nat(id.0)?.limbs()),
                }),
                slean_term::DataValue::Syntax(s) => DataValue::of_syntax(self.syntax(s.0)?),
                slean_term::DataValue::Kept(..) => return Err(bad("metadata".into())),
            };
            entries.push(Prod::new(self.name(k.0)?, v));
        }
        let m = KVMap::mk(List::from_vec(entries));
        Ok(self.m.mdatas.set(id as usize, m))
    }

    /// Expression `id`, its unbuilt subterms first: each node looked up once (built: its object)
    /// or decoded once, its subterms visited, then built from their objects on a result stack.
    fn expr(&mut self, id: u32) -> Result<Expr, Error> {
        use slean_term::ExprView as V;
        if let Some(e) = self.m.exprs.get(id as usize) {
            return Ok(e);
        }
        let mut jobs = std::mem::take(&mut self.scratch.0);
        jobs.push(ExprJob::Visit(id));
        'jobs: while let Some(job) = jobs.pop() {
            let (e, v) = match job {
                ExprJob::Visit(e) => 'leaf: {
                    if let Some(x) = self.m.exprs.get(e as usize) {
                        self.built.push((e, x));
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
            let made = Expr::from_obj(objects::expr(&mut Heap { b: self, row: e }, v)?);
            let made = self.m.exprs.set(e as usize, made);
            self.built.push((e, made));
        }
        self.scratch.0 = jobs;
        let made = self.built.pop().filter(|(row, _)| *row == id);
        made.map(|(_, e)| e)
            .ok_or_else(|| bad(format!("expression {id} not built")))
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
                    let digits = Natural::from_limbs(le(row.scalars, u64::from_le_bytes));
                    Nat::imported_object(&Integer::new(row.tag != 0, digits)).into_obj()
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

    /// Constant row `id`: its name and its `ConstantInfo`.
    fn constant(&mut self, id: u32) -> Result<(Name, ConstantInfo), Error> {
        let row = self.tables.1.get(id)?;
        let name = self.name(row.name)?;
        if let Some(ci) = self.m.consts.get(id as usize) {
            return Ok((name, ci));
        }
        let ci = slean_pack::adapter::const_info(&row, &self.tables.2, &self.tables.0)
            .map_err(|e| bad(e.to_string()))?;
        let built = slean_leanobj::decl::constant_obj(ci.map(&mut OfConstant(self))?);
        // (a term that nobody has read is no object yet: what holds it is marked without a look at it)
        if self.of.region().is_some() {
            built.as_obj().mark_persistent_over_late();
        }
        Ok((name, self.m.consts.set(id as usize, built)))
    }
}

/// What makes a constant of the pack as Lean's objects.
struct OfConstant<'b, 'a>(&'b mut Builder<'a>);

impl decl::Parts<NameId, ExprId, u64> for OfConstant<'_, '_> {
    type Name = Name;
    type Expr = Expr;
    type Count = Nat;
    type Error = Error;
    fn name(&mut self, n: NameId) -> Result<Name, Error> {
        self.0.name(n.0)
    }
    /// spec 017 FR83: a constant's type, its value and a recursor's rules are left to be made when somebody reads them.
    fn expr(&mut self, e: ExprId) -> Result<Expr, Error> {
        if let Some(region) = self.0.of.region()
            && let Some(term) = region.term(e.0)?
        {
            return Ok(Expr::from_obj(term));
        }
        self.0.expr(e.0)
    }
    fn count(&mut self, c: u64, _: &'static str) -> Result<Nat, Error> {
        Ok(Nat::from_u64(c))
    }
}

/// spec 017 FR54, FR58: the parts built from packs in this process, persistent, by pack (as
/// [`PackMat::open`] keeps packs: the one pack a CDN install links into each
/// package's directory is found through whichever link a reader names), module row and chain
/// (data or IR): a later import in the process (a session's, a Lake worker's next module, a REPL's
/// next command) reads them instead of building them again, also after building them ahead
/// ([`preload_imports`]), whose walk finds a module through the first search-path directory
/// holding it where Lake's `--setup` names its package's link (keyed by path, every part
/// `lake build` read missed: 18 s of a 24 s file importing Mathlib).
type Preloaded = HashMap<(Key, u32, bool), (lean_obj::Persistent<Parts>, bool)>;

fn preloaded() -> &'static crate::sync::RwLock<Preloaded> {
    static P: crate::sync::OnceLock<crate::sync::RwLock<Preloaded>> = crate::sync::OnceLock::new();
    P.get_or_init(Default::default)
}

/// [`preloaded`] to be looked at: by all imports at once, each of which asks for every module that it reads. (Whoever holds one doesn't take
/// another: a thread that waits to write is let in before it.)
fn kept() -> crate::sync::RwLockReadGuard<'static, Preloaded> {
    preloaded().read().unwrap_or_else(|e| e.into_inner())
}

/// Which pack is at `path`: what a process's built parts and open packs are kept by, so that a pack replaced since (a
/// rebuilt module, an updated toolchain) is read again.
pub(crate) fn pack_id(path: &Path) -> Option<Key> {
    crate::env::fs_view::pack(path).ok().map(|pack| pack.key())
}

/// The first `limit` of the parts built ahead for module `row` of the pack `id`, if any.
fn preloaded_parts(id: Key, row: u32, ir: bool, limit: usize) -> Option<Parts> {
    let (p, complete) = kept_parts(id, row, ir)?;
    if limit >= p.len() {
        // A chain built only in part (spec 017 FR65) answers only for what it holds.
        return (complete || limit == p.len()).then_some(p);
    }
    Some(LArray::from_vec(p.iter().take(limit).cloned().collect()))
}

/// The parts kept for module `row` of the pack `id` ([`keep_parts`]) and whether they are its
/// whole chain.
fn kept_parts(id: Key, row: u32, ir: bool) -> Option<(Parts, bool)> {
    let kept = kept();
    let its = kept.get(&(id, row, ir))?;
    Some((its.0.to_owned(), its.1))
}

/// spec 017 FR65: the first `limit` parts of module `row`'s chain of `pack`, or all that it has: those kept, and the others built now and
/// kept with them.
fn extend_kept(pack: &PackMat, row: u32, ir: bool, limit: usize) -> Result<Parts, Error> {
    let total = pack.part_count(row, ir);
    let need = limit.min(total);
    let id = pack.pack.key();
    let have = kept_parts(id, row, ir).map(|(p, _)| p);
    let from = have.as_ref().map_or(0, |p| p.len());
    let mut all: Vec<_> = have
        .map(|p| p.iter().cloned().collect())
        .unwrap_or_default();
    if from < need {
        let more = pack.parts_of_range(row, ir, from, need)?;
        all.extend(more.iter().cloned());
    }
    let parts = slean_rt::alloc::persistent(|| LArray::from_vec(all));
    keep_parts(id, row, ir, &parts, parts.len() >= total);
    Ok(parts)
}

/// spec 017 FR82: the first `limit` data parts of the module `m`, of which an import has the first ones, `parts`, from the pack
/// that these came from; `None` where they came from files of its own.
pub fn whole(m: &Name, parts: &Parts, limit: usize) -> Result<Option<Parts>, IoError> {
    let Some(first) = parts.get(0) else {
        return Ok(None);
    };
    let Some(id) = packs_read(&[first.fst().as_obj()])[0] else {
        return Ok(None);
    };
    let path = PathBuf::from(first.snd().file_path().to_string().as_str());
    let pack = PackMat::open(&path)?;
    let row = match pack.pack.profile == Profile::Package as u8 {
        true => slean_pack::held::row_of(&pack.pack, &lean_types::names::kept(m)),
        false => Some(0),
    };
    let Some(row) = row.filter(|_| pack.pack.key() == id) else {
        return Err(crate::env::module_data::replaced(&path));
    };
    let parts = parts_in(&pack, &path, row, false, limit)?;
    pack.done();
    Ok(Some(parts))
}

/// spec 015 FR73: the packs read, each with the number standing for it: its place
/// in the list, given once, never to another.
#[derive(Default)]
struct Numbers {
    of: HashMap<Key, u64>,
    ids: Vec<Key>,
}

static NUMBERS: slean_base::sync::LazyLock<slean_base::sync::Mutex<Numbers>> =
    slean_base::sync::LazyLock::new(Default::default);

/// spec 015 FR73: the number standing for the pack `id` ([`Numbers`]).
fn number_of(id: Key) -> u64 {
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

/// spec 015 FR73: for each of `objects`, a number standing for the pack an import read
/// it from, when it is a module's data or the marker of its deferred entries
/// ([`is_deferred_marker`]); `None` for any other object. A pack holds every part of its modules, so a
/// module read from the pack of one number is the same build of it, whichever parts (public, private, IR)
/// each import read.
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

/// spec 044 FR22: for each of `objects` as in [`pack_numbers`], the pack an import read it from.
pub fn packs_read(objects: &[&Obj]) -> Vec<Option<Key>> {
    let read = pack_numbers(objects);
    let numbers = NUMBERS.lock().unwrap_or_else(|e| e.into_inner());
    let id = |n: u64| numbers.ids.get(n as usize).copied();
    read.into_iter().map(|n| n.and_then(id)).collect()
}

/// spec 044 FR22: notes that the modules of a loaded snapshot's environment, by its regions, were read from
/// the packs the snapshot names, each by its path and which it is ([`packs_read`]). (Their data lies in
/// the snapshot's own region, which is never unmapped: nothing else is ever at its addresses.)
pub fn note_packs_read(regions: &LArray<CompactedRegion>, packs: &[(PathBuf, Key)]) {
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
fn keep_parts(id: Key, row: u32, ir: bool, parts: &Parts, complete: bool) {
    parts.as_obj().mark_persistent();
    let number = number_of(id);
    data_packs()
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .extend(parts.iter().map(|p| (p.fst().as_obj().addr(), number)));
    if let Some(p) = lean_obj::Persistent::of(parts) {
        preloaded()
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .insert((id, row, ir), (p, complete));
    }
}

/// The headers whose imports were built ahead in this process, by a hash of the imports, the search path and the level.
static PRELOADED: crate::sync::Mutex<slean_base::hash::table::FxHashSet<Digest>> =
    crate::sync::Mutex::new(slean_base::hash::table::FxHashSet::with_hasher(
        slean_base::hash::table::FxBuildHasher,
    ));

/// spec 017 FR58: the modules `imports` of an import that asks so, the search path already set: what it reads
/// of their closure's modules that a pack holds, built ahead (a large closure on threads sharing
/// each pack's memo) and kept for it; how many modules were built. (A header's imports
/// hold `Init` unless it is a `prelude`, `headerToImports`, and a `prelude` file importing nothing
/// builds nothing.)
pub fn preload_imports(imports: &[Imported], asks: Asks) -> Result<usize, IoError> {
    // A header whose imports were built ahead already in this process (with the same search
    // path) needs no walk again: the parts are kept by pack, so one replaced since
    // is read by the worker itself.
    let done_key = {
        let mut of = DigestOf::default();
        let flags = |i: &Imported| [i.import_all, i.is_exported, i.is_meta].map(u64::from);
        let mut modules: Vec<&Imported> = imports.iter().collect();
        // order: a digest's; all of an import is compared, so two that are equal give it the same
        modules.sort_by(|a, b| (&a.module, flags(a)).cmp(&(&b.module, flags(b))));
        of.number(modules.len() as u64);
        for i in modules {
            of.name(&i.module);
            flags(i).into_iter().for_each(|flag| of.number(flag));
        }
        let dirs = crate::data::util::path::search_path_dirs();
        dirs.iter().for_each(|dir| of.text(dir));
        // spec 017 FR65: built ahead for a level, the parts it reads.
        of.number(asks.level as u64);
        of.number(asks.signatures.into());
        of.digest()
    };
    if PRELOADED
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .contains(&done_key)
    {
        return Ok(0);
    }
    let there = held_by_packs(imports, Takes::at_first(false), asks, &in_a_pack)?;
    let jobs = jobs_of(&there, asks);
    let n = jobs.len();
    build_all_of(jobs)?;
    PRELOADED
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(done_key);
    Ok(n)
}

/// The pack that an import finds the module `m` in, and its row there.
pub(crate) fn in_a_pack(m: &Name) -> Result<Option<(PathBuf, u32)>, IoError> {
    Ok(match find(m)?.1 {
        Some(Found::Held(held)) => Some((held.path().to_path_buf(), held.row())),
        Some(Found::Other(own)) => return Err(made_by_another(&own)),
        Some(Found::Files(_)) | None => None,
    })
}

/// What's to be built of a module: its pack and its row there, and how many parts of its data and of its code ([`Takes::parts`]).
struct Job {
    path: PathBuf,
    row: u32,
    parts: [usize; 2],
}

/// What of the modules `there` ([`held_by_packs`]) isn't built yet, asked in one look at what is.
fn jobs_of(there: &[(Arc<Walked>, Takes)], asks: Asks) -> Vec<Job> {
    let kept = kept();
    let there = there.iter().map(|(w, takes)| (w, takes.parts(asks)));
    let there = there.filter(|(w, parts)| !is_built(&kept, w.id, w.row, *parts));
    let job = |(w, parts): (&Arc<Walked>, _)| Job {
        path: w.path.clone(),
        row: w.row,
        parts,
    };
    there.map(job).collect()
}

/// Whether so many parts of a module's data and of its code are `kept` ([`preloaded_parts`]).
fn is_built(kept: &Preloaded, id: Key, row: u32, parts: [usize; 2]) -> bool {
    let has = |ir, n| {
        let its = kept.get(&(id, row, ir));
        its.is_some_and(|(p, complete)| *complete || n <= p.get().len())
    };
    let mut each = [false, true].into_iter().zip(parts);
    each.all(|(ir, n)| n == 0 || has(ir, n))
}

/// The modules in packs that an import has gone through ([`build_from`]), with what it takes of each.
pub type Gone = std::cell::RefCell<HashMap<names::Name, Takes>>;

/// spec 017 FR58: the module `m` in the pack `held`, which an import has come to and takes `takes` of, built, and what the import reads
/// of all that it imports, as far as packs have it, as `find` ([`in_a_pack`]) says, unless it is: what a header's imports reach was
/// built ahead ([`preload_imports`]), but not behind a module in `.olean` files, which that doesn't look into. (So Lean's own library
/// was built module after module, on one thread, for each file whose dependencies stock Lake had built: a second more. Dec 23.)
///
/// What the import has `gone` through already it doesn't go through again: that's built, or another import builds it, and whoever reads
/// it waits for that. (Dec 26: of many imports that begin at once each met modules that others were building, and asked for all that
/// each of these imports, one after the other. The lock of what's built took three quarters of a build's time.)
pub fn build_from(
    m: &names::Name,
    held: &Held,
    takes: Takes,
    asks: Asks,
    find: &dyn Fn(&Name) -> Result<Option<(PathBuf, u32)>, IoError>,
    gone: &Gone,
) -> Result<(), IoError> {
    let (path, row, parts) = (held.path(), held.row(), takes.parts(asks));
    // (in which scope a module's names are doesn't change what is read of it)
    let takes = Takes {
        exported: false,
        ..takes
    };
    let before = gone.borrow().get(m).copied();
    if before.is_some_and(|before| before.and(takes) == before) {
        return Ok(());
    }
    let pack = PackMat::open(path)?;
    if is_built(&kept(), pack.pack.key(), row, parts) {
        return Ok(());
    }
    let imports = pack.imports_of(row).map_err(|e| fail(path, &e))?;
    let there = held_by_packs(&imports, takes, asks, find)?;
    let mut jobs = jobs_of(&there, asks);
    let through = there.iter().map(|(w, takes)| (&w.module, *takes));
    for (m, takes) in through.chain([(m, takes)]) {
        let mut gone = gone.borrow_mut();
        let its = gone.entry(m.clone()).or_insert(takes);
        *its = its.and(takes);
    }
    jobs.push(Job {
        path: path.to_path_buf(),
        row,
        parts,
    });
    let t0 = std::time::Instant::now();
    let n = jobs.len();
    build_all_of(jobs)?;
    slean_base::logln!(
        "env-loader",
        "behind .olean files: {n} modules built in {} us",
        t0.elapsed().as_micros()
    );
    Ok(())
}

/// spec 017 FR58: the modules that packs hold of what an import comes to over `imports`, `above` being taken of the module whose imports
/// these are, each with what the import takes of it: `find` names a module's pack and its row there (`None`: not held by a pack, an
/// `.olean`, a store; what it imports is its import's to read).
pub fn held_by_packs(
    imports: &[Imported],
    above: Takes,
    asks: Asks,
    find: &dyn Fn(&Name) -> Result<Option<(PathBuf, u32)>, IoError>,
) -> Result<Vec<(Arc<Walked>, Takes)>, IoError> {
    // (in which scope a module's names are doesn't change what is read of it)
    let above = Takes {
        exported: false,
        ..above
    };
    let below =
        |above: Takes, i: &Imported| Some((i.module.clone(), above.below(How::from(i), asks)?));
    let mut todo: Vec<_> = imports.iter().filter_map(|i| below(above, i)).collect();
    // The modules come to, each with its place in `held` if a pack holds it.
    let mut seen: HashMap<names::Name, Option<usize>> = HashMap::default();
    let mut held: Vec<(Arc<Walked>, Takes)> = Vec::new();
    // Which pack each is, asked once a walk: a module an earlier walk found in a pack replaced
    // since is looked up again.
    let mut ids: HashMap<PathBuf, Option<Key>> = HashMap::default();
    while let Some((m, takes)) = todo.pop() {
        let found = match seen.get(&m) {
            Some(None) => continue,
            // (come to again: what it imports is gone through again only where more of it is taken)
            Some(&Some(at)) => {
                let (found, before) = &mut held[at];
                let now = before.and(takes);
                if now == *before {
                    continue;
                }
                *before = now;
                found.clone()
            }
            None => {
                let Some(found) = walked_of(&m, &mut ids, find)? else {
                    seen.insert(m, None);
                    continue;
                };
                seen.insert(m, Some(held.len()));
                held.push((found.clone(), takes));
                found
            }
        };
        todo.extend(found.imports.iter().filter_map(|i| below(takes, i)));
    }
    Ok(held)
}

/// What a walk learns of the module `m` ([`Walked`]), from an earlier one if that found it in the same pack; `None` where no pack
/// holds it.
fn walked_of(
    m: &names::Name,
    ids: &mut HashMap<PathBuf, Option<Key>>,
    find: &dyn Fn(&Name) -> Result<Option<(PathBuf, u32)>, IoError>,
) -> Result<Option<Arc<Walked>>, IoError> {
    let known = {
        let all = walked().read().unwrap_or_else(|e| e.into_inner());
        all.get(m).cloned()
    };
    let known = known.filter(|w| {
        *ids.entry(w.path.clone())
            .or_insert_with(|| pack_id(&w.path))
            == Some(w.id)
    });
    if known.is_some() {
        return Ok(known);
    }
    let Some((path, row)) = find(&lean_types::names::object(m))? else {
        return Ok(None);
    };
    // Open once a pack, not once a module: a package pack's every module reads its
    // part rows from the one opened.
    let pack = PackMat::open(&path)?;
    let imports = pack.imports_of(row).map_err(|e| fail(&path, &e))?;
    let w = Arc::new(Walked {
        module: m.clone(),
        id: pack.pack.key(),
        path,
        row,
        imports,
    });
    let mut all = walked().write().unwrap_or_else(|e| e.into_inner());
    all.insert(m.clone(), w.clone());
    Ok(Some(w))
}

type PartKey = (Key, u32, bool);

/// spec 017 FR54, FR58: whose turn it is to build a module's parts, so that many imports that start at once over the same package pack
/// don't build them twice (and keep two of each).
static BUILDING: Turns<PartKey> = Turns::new();

/// Who builds a module's parts ([`claim`]).
enum Claim {
    /// They're built.
    Built(Parts),
    /// Another thread, which opens this gate at its end.
    Another(Arc<Gate>),
    /// The caller, as long as it holds this.
    Mine(Turn<PartKey>),
}

/// Whose turn it is to build the first `need` parts of `key`. (A chain kept only in part, by an import that read less of the module, is
/// claimed again, to be extended.)
fn claim(key: PartKey, need: usize) -> Claim {
    let built = || preloaded_parts(key.0, key.1, key.2, need).map(Claim::Built);
    built().unwrap_or_else(|| match BUILDING.begin(key) {
        // (whoever had the turn before may have kept them since)
        Ok(turn) => built().unwrap_or(Claim::Mine(turn)),
        Err(another) => Claim::Another(another),
    })
}

/// The parts of `key` for a read of the first `limit`, waited for where another thread builds them; else whose turn it is, the caller's.
fn claim_or_wait_part(key: PartKey, limit: usize) -> Result<Parts, Turn<PartKey>> {
    loop {
        match claim(key, limit) {
            Claim::Built(parts) => return Ok(parts),
            Claim::Mine(turn) => return Err(turn),
            Claim::Another(gate) => gate.wait(None),
        }
    }
}

/// spec 017 FR58, FR65: the build ahead of module `row` of the package pack at `path`: the first `parts` parts of its data and of its
/// code ([`Takes::parts`]), as many as it has, each chain extended from what is kept already,
/// unless kept that far or built by another thread meanwhile. How many parts it built, of the data
/// chain and of the code's.
pub fn build_ahead(path: &Path, row: u32, parts: [usize; 2]) -> Result<[usize; 2], IoError> {
    let held = PackMat::open(path)?;
    let id = held.pack.key();
    let mut built = [0; 2];
    for (ir, need) in [false, true].into_iter().zip(parts) {
        if need == 0 {
            continue;
        }
        // (what another thread builds is left to it, so that imports share a large closure)
        let Claim::Mine(_flight) = claim((id, row, ir), need) else {
            continue;
        };
        let from = kept_parts(id, row, ir).map_or(0, |(p, _)| p.len());
        let parts = extend_kept(&held, row, ir, need).map_err(|e| fail(path, &e))?;
        built[usize::from(ir)] = parts.len().saturating_sub(from);
    }
    held.done();
    Ok(built)
}

/// Builds the parts of each of the modules `jobs` ([`build_ahead`]).
fn build_all_of(jobs: Vec<Job>) -> Result<(), IoError> {
    let n = jobs.len();
    // A few modules (a request adding a header's own after an earlier one's) are built here,
    // from the packs this thread keeps open across requests: their rows shared with the modules
    // built before are built once, and no thread is started for them.
    if n <= ON_THIS_THREAD {
        for job in &jobs {
            build_ahead(&job.path, job.row, job.parts)?;
        }
    } else {
        // Every `PackMat::open` for a package pack already shares the process-wide `SharedMemo`,
        // and concurrent imports cooperate through [`claim`]; the helpers
        // come from the process's budget (spec 010 FR58), which concurrent imports share.
        // (This thread has each package's open until the import's end: a memo goes with the last thread that has it, and
        // the rows that the next one needs would be built again.)
        let paths: HashSet<&Path> = jobs.iter().map(|job| job.path.as_path()).collect();
        for path in paths.into_iter().filter(|path| is_package_pack(path)) {
            PackMat::open(path)?;
        }
        use std::sync::atomic::Ordering::Relaxed;
        let (next, failed) = (
            std::sync::atomic::AtomicUsize::new(0),
            crate::sync::Mutex::new(None),
        );
        let run_worker = |w: &slean_base::concurrency::Worker<'_, '_>| {
            while let Some(job) = jobs.get(next.fetch_add(1, Relaxed)) {
                if let Err(e) = build_ahead(&job.path, job.row, job.parts) {
                    *failed.lock().unwrap_or_else(|e| e.into_inner()) =
                        Some(format!("{}: {e:?}", job.path.display()));
                }
                w.done();
            }
            if w.is_helper() {
                // This helper's packs, opened for the build, go now: its thread is the pool's.
                release_open();
            }
        };
        slean_base::concurrency::spread_with_mem(n, PRELOAD_WORKER_BYTES, run_worker);
        if let Some(e) = failed.into_inner().unwrap_or_else(|e| e.into_inner()) {
            return Err(crate::env::module_data::user_error(&e));
        }
    }
    Ok(())
}

/// The most modules [`preload_imports`] builds on its own thread; more are built on threads of their
/// own (a first request's whole closure: Mathlib's 9,000 modules in 6 s on 8 threads).
const ON_THIS_THREAD: usize = 32;

/// What a thread building a closure's parts ([`build_all_of`]) holds: its allocator heap and memos,
/// about 11 MiB each on a cold `import Mathlib` (10,499 modules' parts, 8.6 s on one thread):
/// 9.16 GB on 8 threads, 9.41 GB on 32, 9.86 GB on 64. As many build at once as the process's
/// budget lends and its memory's room holds (spec 010 FR58).
const PRELOAD_WORKER_BYTES: u64 = 16 << 20;

/// What a walk of [`preload_imports`] learned of a module held by a pack: the pack, its path and which
/// it was, the module's row and what it imports.
pub struct Walked {
    module: names::Name,
    path: PathBuf,
    id: Key,
    row: u32,
    imports: Vec<Imported>,
}

impl Walked {
    /// The module's row in its pack.
    pub fn row(&self) -> u32 {
        self.row
    }
}

/// spec 017 FR58: the modules earlier walks found in packs, by name: the process's later
/// imports, whatever session makes them, read the imports only of the modules none read yet. Each session
/// read them all again, and let go of the names without freeing them ([`SharedMemo`]): 88 million over a
/// `lake build` of Mathlib, 8 GB.
/// (Of two modules of one name on two sessions' search paths, the one met last: what is built ahead
/// is only read by an import that finds it in the same pack.)
fn walked() -> &'static crate::sync::RwLock<HashMap<names::Name, Arc<Walked>>> {
    static W: crate::sync::OnceLock<crate::sync::RwLock<HashMap<names::Name, Arc<Walked>>>> =
        crate::sync::OnceLock::new();
    W.get_or_init(Default::default)
}

impl PackMat {
    /// What module `row` imports (its first part's `imports`), built alone.
    fn imports_of(&self, row: u32) -> Result<Vec<Imported>, Error> {
        let infos = &self.index()?.0;
        let Some(first) = self.chain(row, false).first().map(|&i| &infos[i as usize]) else {
            return Ok(Vec::new());
        };
        let imports = first.imports;
        self.with(|b| {
            let arr = LArray::<lean_types::lean::setup::Import>::from_obj(b.value(imports)?);
            Ok(arr.iter().map(crate::env::module_data::imported).collect())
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

/// spec 017 FR54: keeps the memos of the packs this process reads from now on (a run saving
/// a snapshot, before its import): every
/// object a pack's row built stays findable by its row ([`snapshot_packs`]'s references), whichever
/// import built it and whenever. Otherwise an import's memos go when it ends ([`release_open`]).
pub fn keep_memos(on: bool) {
    KEEP_MEMOS.store(on, std::sync::atomic::Ordering::Relaxed);
}

/// Whether packs' memos are kept ([`keep_memos`]).
pub fn keeping_memos() -> bool {
    KEEP_MEMOS.load(std::sync::atomic::Ordering::Relaxed)
}

/// The memos [`keep_memos`] keeps, by pack.
fn kept_memos() -> &'static crate::sync::Mutex<HashMap<Key, Arc<SharedMemo>>> {
    static M: crate::sync::OnceLock<crate::sync::Mutex<HashMap<Key, Arc<SharedMemo>>>> =
        crate::sync::OnceLock::new();
    M.get_or_init(Default::default)
}

/// The object row `row` of `mat`'s table `table` (its number, spec 017 FR66) builds (persistent, built once per
/// memo).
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
/// deferred marker again. Each pack is opened (as an import opens it), by its path, and is the one given
/// with it or none.
pub fn snapshot_packs(packs: &[(PathBuf, Key)]) -> SnapshotPacks {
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
/// hold, by address, in [`REF_SHARDS`] shards; and how many packs these are.
struct Refs {
    shards: Vec<slean_base::hash::table::FxHashMap<usize, u64>>,
    packs: usize,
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
/// threads, and its own), by address: `pack_ref(index in packs, table, row)`. A pack that is there by several
/// names is gone through once, by the first.
fn snapshot_refs(packs: &[Option<Rc<PackMat>>]) -> Refs {
    type Job<'a> = Box<dyn FnOnce() -> Vec<Vec<(usize, u64)>> + Send + 'a>;
    let mut seen = slean_base::hash::table::FxHashSet::default();
    let packs = packs.iter().enumerate().filter_map(|(dep, mat)| {
        let (dep, mat) = (u16::try_from(dep).ok()?, mat.as_ref()?);
        seen.insert(mat.pack.key()).then_some((dep, mat))
    });
    let packs: Vec<(u16, &Rc<PackMat>)> = packs.collect();
    let kept: Vec<(u16, Arc<SharedMemo>)> = {
        let memos = kept_memos().lock().unwrap_or_else(|e| e.into_inner());
        let of =
            |&(dep, mat): &(u16, &Rc<PackMat>)| Some((dep, memos.get(&mat.pack.key())?.clone()));
        packs.iter().filter_map(of).collect()
    };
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
    let shards: Vec<slean_base::hash::table::FxHashMap<usize, u64>> =
        slean_base::concurrency::par_map(REF_SHARDS, |i| {
            let n: usize = parts.iter().map(|p| p[i].len()).sum();
            let mut m = slean_base::hash::table::FxHashMap::default();
            m.reserve(n);
            for p in &parts {
                for &(a, w) in &p[i] {
                    m.entry(a).or_insert(w);
                }
            }
            m
        });
    let mut refs = Refs {
        shards,
        packs: packs.len(),
    };
    // The packs' own memos on this thread (a module pack's local one).
    for (dep, mat) in packs {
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
        Some((m.path.clone(), m.pack.key()))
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
    // order: what's built first; no answer depends on it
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
        let open = |p: &Option<(PathBuf, Key)>| {
            let (path, id) = p.as_ref()?;
            PackMat::open_as(path, *id)
        };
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
                .map(|d| (d.pack.key(), d.row));
            if let Some((id, row)) = d {
                let of = |m: &Option<Rc<PackMat>>| m.as_ref().is_some_and(|m| m.pack.key() == id);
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
                refs.packs,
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
fn made_markers() -> &'static crate::sync::Mutex<HashMap<(Key, u32), usize>> {
    static M: crate::sync::OnceLock<crate::sync::Mutex<HashMap<(Key, u32), usize>>> =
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
        let key = (mat.pack.key(), row);
        let mut made = made_markers().lock().unwrap_or_else(|e| e.into_inner());
        if let Some(&a) = made.get(&key) {
            return Ok(a);
        }
        let len = mat.pack.values().and_then(|v| Ok(v.get(row)?.len()));
        let len = len.map_err(|e| format!("{}: {e}", mat.path.display()))?;
        let [array] = &defer(&mat.path, &mat.pack, &[(row, len)])[..] else {
            return Err("one row has one array".into());
        };
        let a = array.as_obj().addr();
        // (persistent: the table holds it)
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
/// that hold them (kept for the process's later imports), and their mappings. What this thread built of packs is
/// read-only from now on (spec 003 FR33).
pub fn release_open() {
    OPEN.with(|o| o.borrow_mut().drain().for_each(|(_, p)| p.done()));
    // (released, not forgotten: a build that failed leaves rows that nothing holds)
    DEFERRED_OPEN.with(|o| o.borrow_mut().clear());
    prune_shared_memos();
    slean_rt::alloc::close_persistent();
}
