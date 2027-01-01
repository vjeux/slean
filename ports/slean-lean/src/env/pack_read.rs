//! spec 017 DEC-9 (P1): a pack's modules as Lean objects built from its rows. `lean`'s import of a
//! module held in a pack (its own `.slean` written as a module pack, or a package pack holding it)
//! reads no `.olean` bytes and maps no region: each row an import reaches is built once a process,
//! on demand, children first (a row refers only to earlier rows of its table, checked where it is
//! read), and kept persistent ([`PackMat`]): names, levels and expressions through lean-types'
//! constructors, which compute Lean's cached hashes and data words as Lean does; the other values
//! as the objects they were (`Obj::new_ctor_from`); each part's `ModuleData` from the pack's part
//! rows, with a region of no bytes (nothing to map, nothing to free). The modules of one pack share
//! every row they both reach.

use lean_obj::{Int, LArray, LString, Nat, Obj, Value};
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
use slean_base::mem::for_the_process;
use slean_base::names::NameLit;
use slean_base::number::{Integer, Natural};
use slean_base::shares::Shares;
use slean_base::term_data::{Levels, TooBig};
use slean_base::term_objects::Ctor;
use slean_pack::format::{Profile, Ref, value_kind};
use slean_pack::held::{Found, Held, Is, Now, module_in, packages};
use slean_pack::raw::{Consts, Error, Key, Lists, Pack, ValueView, Values};
use slean_pack::terms::TermTables;
use slean_rt::containers::id_memo::{IdMemo, id_memoized};
use slean_rt::containers::walked::Unsure;
use slean_rt::making::{Of, closed_of, closed_of_each};
use slean_rt::turns::{Turn, Turns};
use slean_term::objects::{self, MakesExprs, MakesLevels, MakesNames, Number};
use slean_term::{ExprId, LevelId, LevelsId, MDataId, NameId, NameNumber, NatId, StrId, decl};
use std::cell::RefCell;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

pub(crate) mod by_name;
mod by_place;

/// The first parts of a module, each with the region it's in.
pub type Parts = LArray<Prod<ModuleData, CompactedRegion>>;

/// A pack open in this process and what was built of it: its rows' objects, persistent, by id.
pub struct PackMat {
    /// Its file: what its parts' regions are named after (spec 011 FR32's kept imports check
    /// that it is the file they were built from).
    path: PathBuf,
    pack: Arc<Pack>,
    /// Its number ([`number_of`]): asked once, as each module that's built of it is noted with that.
    number: u64,
    memo: std::cell::RefCell<Memo>,
    /// spec 017 FR58, FR65: its part rows and each module's chains, the process's ([`part_index`]).
    index: std::cell::OnceCell<Result<std::sync::Arc<PartIndex>, String>>,
    /// spec 017 FR83: where its constants' terms are, which are made when somebody reads them ([`region_of`]): asked for with the first
    /// constant that has one there, so that an import that reads none of them opens nothing.
    region: std::cell::OnceCell<Option<&'static slean_pages::Region>>,
    /// So many of its expressions, the first ones, are made with their constants all the same ([`made_at_the_import`]).
    at_import: u32,
    /// Whether it's a thread's own ([`own_pack`]), and not an import's.
    is_own: bool,
    /// Whether its objects are those of the run that reads it, as if that had made them itself: a program may write into them, and nobody closes them.
    is_the_runs: bool,
}

/// spec 017 FR83: the region of the pack at `path`, the process's one. `None`: its terms are all made at the import, and the log says why.
/// (`at_import`: [`made_at_the_import`])
fn region_of(
    path: &Path,
    pack: &Arc<Pack>,
    at_import: u32,
) -> Option<&'static slean_pages::Region> {
    let which = match at_import {
        0 => "types and values",
        _ => "proofs, and what importers don't see,",
    };
    slean_pages::the_one_of(path, pack, which, || beside(path, pack))
}

/// spec 017 FR83: how many expressions of `pack`, the first ones, are made with their constants. Of a module's own file these are what everybody sees who imports it, in a process
/// that builds one module after the other: somebody there reads nearly all of them, and as objects of their own they take 35 bytes each on average, where a region has 56 for each
/// and needs the file in memory for the pages that nobody has read. (Dec 29, 2026, `lake build` of Mathlib, 9,117 modules on 176 processors: 24,108 MB in Lake's process at most,
/// 26,405 with these late as well, 24,683 with every term made at the import.)
fn made_at_the_import(pack: &Pack, terms: &TermTables<'_>) -> u32 {
    match pack.profile == Profile::Module as u8 && slean_rt::session::enabled() {
        true => terms.exprs_of_the_first_group(),
        false => 0,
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
    Some(slean_pages::says_when(&path, &pack, || {
        beside(&path, &pack)
    }))
}

/// The objects that the terms of the region of `pack` refer to and that aren't in it ([`slean_pages::Beside`]).
fn beside(path: &Path, pack: &Arc<Pack>) -> Option<slean_pages::Beside> {
    // (none is asked for while one is opened)
    let all = PackMat::with_region(path, pack.clone(), false, None.into()).ok()?;
    let [_, _, nats, mdatas, _] = TermTables::of(pack).ok()?.side_counts();
    // (each is kept for good, and nothing it holds is in the region)
    let made = all.with(|b| {
        let nats = (0..nats).map(|i| Ok(b.big_nat(i)?.as_obj().addr()));
        let nats = nats.collect::<Result<_, Error>>()?;
        let mdatas = (0..mdatas).map(|i| Ok(b.mdata(i)?.as_obj().addr()));
        let mdatas = mdatas.collect::<Result<_, Error>>()?;
        Ok(slean_pages::Beside { nats, mdatas })
    });
    made.ok()
}

/// A pack's part rows (its parts' headers) and each module's data and IR chain among them: scanned
/// once a module, an import was quadratic; read on each thread building ahead, 3.4% of `lean`.
pub(crate) type PartIndex = (Vec<slean_pack::adapter::PartInfo>, Chains);
type Chains = HashMap<(u32, bool), Vec<u32>>;

/// The process's [`PartIndex`] of `pack`, read now if nobody holds it. It goes with the last who does: who asks for one module after another
/// holds it meanwhile.
pub(crate) fn part_index(pack: &Pack) -> Result<std::sync::Arc<PartIndex>, String> {
    use slean_base::sync::{Arc, LazyLock, Mutex, Weak};
    static HELD: LazyLock<Mutex<HashMap<Key, Weak<PartIndex>>>> = LazyLock::new(Default::default);
    let index = || -> Result<PartIndex, String> {
        let parts = slean_pack::adapter::part_infos(pack).map_err(|e| e.to_string())?;
        let mut chains = Chains::default();
        for (i, p) in parts.iter().enumerate() {
            let chain: &mut Vec<u32> = chains.entry((p.module, p.level >= 3)).or_default();
            chain.push(i as u32);
        }
        Ok((parts, chains))
    };
    // (a module's own has a few: whoever asks goes through them himself, and waits for nobody)
    if pack.profile != Profile::Package as u8 {
        return index().map(Arc::new);
    }
    let mut held = HELD.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(i) = held.get(&pack.key()).and_then(Weak::upgrade) {
        return Ok(i);
    }
    held.retain(|_, w| w.strong_count() > 0);
    let index = for_the_process(|| index().map(Arc::new))?;
    slean_base::logln!("env-loader", "pack: {} parts gone through", index.0.len());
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
    /// What an extension's entries are where they wait, by the id of its name ([`Builder::waits`]).
    waits: HashMap<u32, Option<WaitAs>>,
    /// Keeps the process-wide [`SharedMemo`] alive in [`SHARED_MEMOS`] while this memo is open;
    /// dropped automatically on [`release_open`].
    _shared_owner: Option<Arc<SharedMemo>>,
}

/// The entries of an extension that wait, by their row and their module's.
type WaitAs = fn(u32, u32) -> What;

/// How many rows a pack has of each table of a [`Memo`], in their order there.
type Sizes = [usize; 10];
/// The place of the values among them.
const VALUES: usize = 5;

impl Memo {
    /// One whose objects are the run's own, for a pack with so many rows.
    fn of_the_run(sizes: Sizes) -> Memo {
        fn table<T: Value>(len: usize) -> Table<T> {
            Table::Run(Lazy::new(len))
        }
        Memo {
            strs: table(sizes[0]),
            nats: table(sizes[1]),
            names: table(sizes[2]),
            levels: table(sizes[3]),
            exprs: table(sizes[4]),
            values: table(sizes[VALUES]),
            consts: table(sizes[6]),
            level_lists: table(sizes[7]),
            mdatas: table(sizes[8]),
            syntax: table(sizes[9]),
            ..Memo::default()
        }
    }

    /// Empties it, and lets go of every reference that it held without releasing it.
    fn clear(&mut self) {
        self.strs.clear();
        self.nats.clear();
        self.names.clear();
        self.levels.clear();
        self.exprs.clear();
        self.values.clear();
        self.consts.clear();
        self.level_lists.clear();
        self.mdatas.clear();
        self.syntax.clear();
    }

    /// [`Memo::clear`], for good.
    fn forget(mut self) {
        self.clear();
    }
}

/// spec 017 FR59: the extensions whose entries the import looks at, by the hashes of their names, each since it was registered: those whose
/// function does ([`looks_at_entries`]), and two of which the import itself asks each module, for its initializers and its package. A pack-held
/// module's entries of these are built with it. All others wait until somebody reads them (of an empty file's imports: 516 MB of the 606 MB
/// that Lean's own library has of them, 445 of the 677 MB of Mathlib's closure). It's no more than when they're made: an extension that gets
/// one of those names later, or whose function looks at entries that wait, has them all the same ([`imported_state`]).
///
/// [`looks_at_entries`]: crate::env::env_extension::looks_at_entries
/// [`imported_state`]: crate::env::env_extension::imported_state
static LOOKED_AT: Shares<u64, ()> = Shares::new();

/// The extension `ext` was registered.
pub fn registered(ext: &lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>) {
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    let by_the_import = [
        name!("Lean.regularInitAttr"),
        name!("_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt"),
    ];
    let is = |n: &NameLit| lean_types::names::is(ext.name(), *n);
    if by_the_import.iter().any(is) || crate::env::env_extension::looks_at_entries(ext) {
        LOOKED_AT.insert(lean_types::computed::name_hash(ext.name().as_obj()), ());
    }
}

/// What a deferred array has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum What {
    /// A module's entries of one extension: the elements of the value row.
    Entries(u32),
    /// Its functions with their code, the elements of the value row, and which of the pack's modules it is.
    Code(u32, u32),
    /// The names of the constants from the one row to the other, a module's `constNames`.
    ConstNames(u32, u32),
    /// These constants themselves, its `constants`.
    Constants(u32, u32),
    /// The names in this list, its `extraConstNames`.
    Names(u32),
}

impl What {
    /// The row of the entries, if it has these.
    fn entries(self) -> Option<u32> {
        match self {
            What::Entries(row) | What::Code(row, _) => Some(row),
            _ => None,
        }
    }

    /// How a snapshot says it (spec 017 FR54, [`slean_olean_abi::live::pack_ref`]): a table past those that [`build_row`] makes objects of, and a row. Constants are said by the first
    /// one: a module has some where they wait, and how many it has follows from that.
    fn in_a_snapshot(self) -> (u8, u32) {
        match self {
            What::Entries(row) | What::Code(row, _) => (WAITS, row),
            What::ConstNames(from, _) => (WAITS + 1, from),
            What::Constants(from, _) => (WAITS + 2, from),
            What::Names(list) => (WAITS + 3, list),
        }
    }

    /// What a snapshot over `pack` says so, and how many there are.
    fn of_a_snapshot(pack: &Pack, table: u8, row: u32) -> Result<(What, usize), Error> {
        let constants = |what: fn(u32, u32) -> What| {
            let module = pack.modules()?.get(pack.consts()?.get(row)?.module)?;
            let its = module
                .consts
                .into_iter()
                .find(|(from, to)| *from == row && from < to);
            let (from, to) =
                its.ok_or_else(|| bad(format!("constant {row} is no module's first")))?;
            Ok((what(from, to), (to - from) as usize))
        };
        match table - WAITS {
            0 => Ok((What::Entries(row), pack.values()?.get(row)?.len())),
            1 => constants(What::ConstNames),
            2 => constants(What::Constants),
            3 => Ok((What::Names(row), pack.lists()?.get(row)?.count())),
            _ => Err(bad(format!("a row of table {table}"))),
        }
    }
}

/// A module's deferred entries of one extension: the array an import put where they belong, which gets
/// them when they are built, the pack (its path as the import found it, its content id then) and the
/// row of the entries array. (Or its constants: spec 012 FR45.)
struct Deferred {
    array: lean_obj::Persistent<LArray<Obj>>,
    path: Arc<Path>,
    /// The pack as the import opened it: an environment keeps its declarations when a build
    /// replaces the file, as stock Lean's mapped `.olean` does. Its directory is not read again
    /// from the mapping: Lake writes a built module's records into its pack in place.
    pack: Arc<Pack>,
    /// The number of the pack's content id ([`number_of`]).
    number: u64,
    what: What,
    /// How many there are.
    len: usize,
    /// What's known of each at its place, since somebody asked for one of them by its name.
    places: crate::sync::OnceLock<Box<[slean_rt::containers::sorted::Place]>>,
    /// Set once `array` has them, or with why they cannot be read.
    built: crate::sync::OnceLock<Result<(), String>>,
}

/// The deferred entries, by their array's address. (None is ever taken out.)
static DEFERRED: Shares<usize, &Deferred> = Shares::new();

/// Whether this process deferred any entries: a process importing no pack never looks.
static ANY_DEFERRED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// How many arrays have no entries yet.
static WAITING: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Defers the entries of some rows of the pack `from`, each a row and how many it has: the arrays that stand for them, empty
/// until [`Deferred::build`] fills them. In a process with native code that may read them (spec 017
/// FR72), they are built now.
fn defer(from: &PackMat, rows: &[(What, usize)]) -> Vec<LArray<Obj>> {
    let room: Vec<usize> = rows.iter().map(|&(_, len)| len).collect();
    let arrays = LArray::<Obj>::all_to_fill(&room);
    // Who copies an array without knowing what it is, or writes it into a file (an `--incr-save` snapshot), has the entries.
    slean_rt::object::set_entries_of(build_at);
    // (`SeqCst`, as `foreign_code`'s: this sees the code, or the code's note sees this)
    WAITING.fetch_add(arrays.len(), std::sync::atomic::Ordering::SeqCst);
    let deferred = record_all(from, &arrays, rows, false);
    // (asked once the table has them: `build_all`, run once there is such code, finds them there, or this
    // finds the code)
    if defers_nothing() {
        // (nobody has these arrays before whoever asked for them has seen to it that all in them is closed: this may be in the middle of making more)
        for d in deferred {
            if let Err(e) = d.gets(d.elements_alone(false)) {
                d.unreadable(&e);
            }
        }
    }
    arrays
}

/// [`Deferred::record`] of arrays that are there, all persistent.
fn record_all(
    from: &PackMat,
    arrays: &[LArray<Obj>],
    rows: &[(What, usize)],
    built: bool,
) -> &'static [Deferred] {
    let of = |its| lean_obj::Persistent::of(its).expect("a persistent array");
    let arrays: Vec<_> = arrays.iter().map(of).collect();
    for_the_process(|| Deferred::record(from, arrays.iter().zip(rows), built))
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

/// The deferred entries whose array is `entries`, not built yet, or one that's made when somebody reads it ([`Builder::in_place`]): whoever looks for one entry asks the file. `None` for any other array.
fn unbuilt(entries: &LArray<Obj>) -> Option<&'static Deferred> {
    if !ANY_DEFERRED.load(std::sync::atomic::Ordering::Acquire) {
        return None;
    }
    let addr = entries.as_obj().addr();
    (slean_os::late::is_late(addr) || entries.may_wait()).then(|| deferred_at(addr))?
}

use by_place::deferred_at;

/// spec 017 FR59: whether `entries` (an imported entries array, empty) stands for a pack-held
/// module's deferred entries, not built yet.
pub fn is_deferred_marker(entries: &LArray<Obj>) -> bool {
    unbuilt(entries).is_some_and(|d| d.built.get().is_none())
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
        if with_own(&d.path, &d.pack, |own| d.build_with(own)).is_none() {
            d.build_for_lean_code();
        }
    }
}

/// Whether each module's array among an extension's imported `entries` is one that a pack's reader made, or has none: these are never freed. (Others lie in a module's own `.olean` file, whose region
/// a program may free.)
pub fn are_of_packs(entries: &LArray<LArray<Obj>>) -> bool {
    let is_of_a_pack =
        |its: &LArray<Obj>| its.stays_empty() || deferred_at(its.as_obj().addr()).is_some();
    entries.iter().all(is_of_a_pack)
}

/// spec 017 FR59: builds the entries every deferred array of `arrays` stands for.
pub fn build_each<'a>(arrays: impl Iterator<Item = &'a LArray<Obj>>) {
    let waits = |d: &&Deferred| d.built.get().is_none();
    build_many(arrays.filter_map(unbuilt).filter(waits).collect());
}

/// A module's entries as imported, by the rows of their file, whose terms have their places in the process: so whoever goes through all entries of an import reads none of their objects, and none is made.
pub(crate) struct InPlace {
    its: slean_pack::entries::Named<'static>,
    len: usize,
    region: &'static slean_pages::Region,
    of: &'static Deferred,
}

/// `entries` as imported as [`InPlace`]. `None`: they're there as objects, or [`build_each`] makes them. (A module's own file would be kept open for that alone. Not where somebody has it open.)
pub(crate) fn in_place(entries: &LArray<Obj>) -> Option<InPlace> {
    let of = unbuilt(entries)?;
    let is_open = slean_os::late::is_late(entries.as_obj().addr());
    if !is_open && of.pack.profile != Profile::Package as u8 {
        return None;
    }
    let its = of.named().ok()?;
    let at_import = made_at_the_import(&of.pack, &its.names);
    Some(InPlace {
        its,
        len: of.len,
        region: region_of(&of.path, &of.pack, at_import)?,
        of,
    })
}

impl InPlace {
    /// Of each entry, a structure of an expression and a name, the two objects, and whether the expression is a projection. `None` where nothing is left any more to be made when it's read.
    pub(crate) fn exprs_and_names(
        &self,
    ) -> Option<Vec<(lean_obj::Persistent<Expr>, lean_obj::Persistent<Name>, bool)>> {
        let one = |at| -> Result<Option<_>, Error> {
            let (e, n) = self.its.expr_and_name(at)?;
            let is_projection = matches!(self.its.names.expr(e)?, slean_term::ExprView::Proj(..));
            let object = |r| self.region.reference(r);
            let (Some(e), Some(n)) = (object(Ref::Expr(e))?, object(n)?) else {
                return Ok(None);
            };
            Ok(Some((e.cast(), n.cast(), is_projection)))
        };
        let all = (0..self.len).map(one).collect::<Result<Option<_>, _>>();
        all.unwrap_or_else(|e| self.of.unreadable(&e.to_string()))
    }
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
    let pairs = LArray::<Obj>::cast_ref(entries).there().iter();
    let waiting = pairs.map_while(of_pair).filter_map(unbuilt);
    let waiting: Vec<_> = waiting.filter(|d| d.built.get().is_none()).collect();
    if waiting.is_empty() {
        return;
    }
    if goes_through_the_modules() {
        build_all();
    } else {
        // (a few arrays, from the pack that this thread keeps open: tables that threads share have a place for each row of all modules)
        waiting.iter().for_each(|d| d.build_for_lean_code());
    }
}

/// Whether Lean code that reads what waits of a module goes through them all: it comes here module after module, so after some, all that
/// wait are built at once, on threads (one by one, `import Lean`'s entries took 14 s).
fn goes_through_the_modules() -> bool {
    static CAME: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    CAME.fetch_add(1, std::sync::atomic::Ordering::Relaxed) >= 32
}

/// spec 012 FR45: Lean code reads `array` where a module has its `constNames`, its `constants` or its `extraConstNames`, or where another
/// structure of that shape has anything else. If it's an array that waits it's built, and once such code goes through the modules, those of
/// all others that have the same.
pub fn build_array(array: &Obj) {
    let Some(d) = an_array(array).and_then(unbuilt) else {
        return;
    };
    if goes_through_the_modules() {
        let kind = |d: &Deferred| std::mem::discriminant(&d.what);
        let same = waiting(|other| kind(other) == kind(&d));
        slean_base::logln!(
            "deferred-entries",
            "slean: the {} modules' arrays that have such as {:?} built",
            same.len(),
            d.what
        );
        build_many(same);
    } else {
        d.build_for_lean_code();
    }
}

/// Builds the arrays of the constants of `data`, modules' parts, and those of the names that `code` says besides, where they wait (spec 012 FR45).
pub(crate) fn build_constants<'a>(data: impl Iterator<Item = &'a ModuleData>, code: &[ModuleData]) {
    use lean_types::lean::environment::ModuleDataApi as _;
    let of = |d: &'a ModuleData| [d.const_names().as_obj(), d.constants().as_obj()];
    let extra = code.iter().map(|d| d.extra_const_names().as_obj());
    build_each(data.flat_map(of).chain(extra).map(LArray::cast_ref));
}

/// spec 017 FR59: builds every entry this process deferred: what native code that may read any of them needs
/// ([`slean_base::natives::before_foreign_code`]), and code that takes the extensions' states from the environment's own array
/// ([`build_in_states`]).
pub fn build_all() {
    if WAITING.load(std::sync::atomic::Ordering::SeqCst) == 0 {
        return lean_obj::later::make_all();
    }
    let waiting = waiting(|_| true);
    slean_base::logln!(
        "deferred-entries",
        "slean: all {} deferred arrays of entries built",
        waiting.len()
    );
    build_many(waiting);
    // (after the entries, which some are made of)
    lean_obj::later::make_all();
}

/// spec 017 FR101: where a map can wait in what an extension keeps in an environment: the imported one of a staged map (`SMap`) that a
/// `SimplePersistentEnvExtension` has made of the entries, beside the list of the file's own.
fn map_in(state: &Obj) -> Option<&Obj> {
    let staged = second_of(second_of(state)?)?.ctor()?;
    staged.has_shape(2, 1).then(|| staged.field(0))
}

/// The second field of a structure that has two and nothing else: what an extension has made of its entries, of its state.
fn second_of(x: &Obj) -> Option<&Obj> {
    Some(x.ctor().filter(|c| c.has_shape(2, 0))?.field(1))
}

/// The entries of `state`'s extension, if they are what it has made of them itself: `exportedAxiomsExt`'s, whose function only hands them on.
fn handed_on_in(state: &Obj) -> Option<&LArray<Obj>> {
    let made = second_of(state)?;
    imported_in(state).filter(|entries| entries.as_obj().ptr_eq(made))
}

/// Those of the arrays that wait which are such.
fn waiting(is: impl Fn(&Deferred) -> bool) -> Vec<&'static Deferred> {
    let mut waiting = vec![];
    // (one that comes meanwhile is built by who put it there: [`defer`])
    // order: each is built by itself
    DEFERRED.for_each(|_, d| {
        let waits = d.built.get().is_none() && is(d);
        waiting.extend(waits.then_some(*d));
    });
    waiting
}

thread_local! {
    /// The arrays of all modules' entries that this thread has looked through ([`build_in_state`]).
    static LOOKED_THROUGH: RefCell<IdMemo<()>> = const { RefCell::new(IdMemo::new()) };
}

/// spec 017 FR72: Lean code is given `state`, what an extension keeps in an environment, or, where it's not the `whole`, what the extension has made of its entries, and not these. What waits in that is
/// built: a map that's made of the entries, and all modules' entries. One look at the array that has these is enough: what's built never waits again, and nobody changes an array that somebody else has,
/// too (proofs/StatesMadeWhenAsked.lean, `same_with_one_look`).
pub fn build_in_state(state: &Obj, whole: bool) {
    if let Some(map) = map_in(state) {
        lean_obj::later::made(map);
    }
    let entries = [handed_on_in, imported_in][usize::from(whole)](state);
    let entries = entries.filter(|_| WAITING.load(std::sync::atomic::Ordering::Acquire) != 0);
    let Some(entries) = entries else { return };
    let look = || build_each(entries.there().iter().map_while(an_array));
    // (one that nobody else has can be changed in its place, so it stays alone and is looked through each time)
    match entries.as_obj().is_exclusive() || entries.may_wait() {
        true => look(),
        false => id_memoized(&LOOKED_THROUGH, &Obj::boxed(0), entries.as_obj(), look),
    }
}

/// [`build_in_state`], for the function `f`, which is about to be given what was made. (Not for slean's own, which asks for what waits: a copy of a function is added to the copies that a file has
/// without a look at those of its imports.)
pub fn build_what_it_made_for(f: &Obj, state: &Obj) {
    let map_waits = || map_in(state).is_some_and(|map| !lean_obj::later::is_made(map));
    if (map_waits() || handed_on_in(state).is_some()) && !lean_obj::states::is_own_through(f) {
        build_in_state(state, false);
    }
}

/// spec 017 FR72: Lean code reads `states` where an environment has the states of its extensions, or where another structure of that shape
/// has anything else. If entries wait in it they're built, and all others that wait with them: such code comes again, and finds out only
/// once.
pub fn build_in_states(states: &Obj) {
    let any =
        WAITING.load(std::sync::atomic::Ordering::Acquire) != 0 || lean_obj::later::any_waits();
    if any && entries_wait_in(states, indices) {
        build_all();
    }
}

/// The places that an environment's extensions with imported entries have in its states.
fn indices() -> Vec<usize> {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let registered = crate::env::module_data::persistent_env_extensions();
    let of = registered.iter().map(|d| d.to_env_extension().idx());
    of.filter_map(Nat::to_small).collect()
}

/// Whether entries that wait to be built are in `states`, an environment's states of its extensions or anything else, by those of the
/// extensions that have these indices ([`imported_in`]); or a map that's made of them ([`map_in`]).
pub fn entries_wait_in(states: &Obj, indices: impl FnOnce() -> Vec<usize>) -> bool {
    let waits = |entries: &LArray<Obj>| {
        let mut its = entries.there().iter().map_while(an_array);
        its.any(is_deferred_marker)
    };
    let mut of = states_in(states, indices);
    of.any(|state| {
        let map_waits = || map_in(state).is_some_and(|map| !lean_obj::later::is_made(map));
        imported_in(state).is_some_and(waits) || map_waits()
    })
}

/// Whether `states` can be an environment's states of its extensions: one of those that have imported entries has a state in it.
pub(crate) fn can_be_states(states: &Obj) -> bool {
    let mut of = states_in(states, indices);
    of.any(|state| imported_in(state).is_some())
}

/// What's at these places of `states`, if it's an array.
fn states_in(states: &Obj, indices: impl FnOnce() -> Vec<usize>) -> impl Iterator<Item = &Obj> {
    let states = an_array(states);
    let indices = states.map_or_else(Vec::new, |_| indices());
    indices
        .into_iter()
        .filter_map(move |i| states?.there().get(i))
}

/// The imported entries, module by module, where `state` is the state of an extension that has such. Nobody says what it is, so each step
/// asks. (A state has its imported entries and what the extension made of them.)
fn imported_in(state: &Obj) -> Option<&LArray<Obj>> {
    let state = state.ctor().filter(|c| c.has_shape(2, 0))?;
    an_array(state.field(0))
}

fn an_array(x: &Obj) -> Option<&LArray<Obj>> {
    x.is_array().then(|| LArray::cast_ref(x))
}

/// Builds `waiting` on several threads, the rows they share once. (Once and for all: whoever makes a step again in which they were built finds them there, spec 027 FR75.)
fn build_many(waiting: Vec<&'static Deferred>) {
    // Each package's tables, held until all is built: they go with the last thread that has them.
    let of_packages = waiting
        .iter()
        .filter(|d| d.pack.profile == Profile::Package as u8);
    let of_packages: HashMap<Key, &Deferred> = of_packages.map(|d| (d.pack.key(), *d)).collect();
    let open = |d: &&Deferred| PackMat::of(&d.path, d.pack.clone(), true).ok();
    let held_by_this: Vec<PackMat> = of_packages.values().filter_map(open).collect();
    /// The packs that a thread has open for this.
    #[derive(Default)]
    struct Packs(HashMap<Key, Option<PackMat>>, slean_rt::making::Making);
    impl Drop for Packs {
        fn drop(&mut self) {
            for held in self.0.drain().filter_map(|(_, held)| held) {
                held.memo.into_inner().forget();
            }
        }
    }
    let build = |packs: &mut Packs, i: usize| {
        let d = &waiting[i];
        let held = packs
            .0
            .entry(d.pack.key())
            .or_insert_with(|| PackMat::of(&d.path, d.pack.clone(), true).ok());
        let held = held.as_ref().ok_or(NO_TABLES.to_string());
        d.built
            .get()
            .is_none()
            .then(|| outside_heartbeats(|| d.elements(held?)))
    };
    slean_base::step::beside(|| {
        let made = slean_base::desks::each_with(waiting.len(), Packs::default, build);
        // (a thread that waits for another one's array waits for nothing that's made: so they're given what they have after all of it is there)
        closed_of_each(waiting.iter().map(|d| made_of(&d.pack.key())));
        for (d, its) in waiting.iter().zip(made) {
            if let Err(e) = its.map_or(Ok(()), |its| d.gets(its)) {
                d.unreadable(&e);
            }
        }
    });
    drop(held_by_this);
}

impl Deferred {
    /// Whether they're a module's functions in the order of their names' hashes, each above the one before: then no two have one name.
    fn is_in_order(&self) -> bool {
        matches!(self.what, What::Code(_, m) if slean_pack::index::is_in_order(&self.pack, m) == Some(true))
    }

    /// The value row of the entry named `name`: `Some(None)`, there's none; `None`, these aren't a module's entries of an extension.
    fn row_of(&self, name: &Name) -> Result<Option<Option<u32>>, Error> {
        if self.what.entries().is_none() {
            return Ok(None);
        }
        let row = |at| self.named()?.row(at);
        self.place_of(name)?.map(row).transpose().map(Some)
    }

    /// The records of `arrays`, persistent, each with its row of the pack `from` and how many entries that has; `built`: they have
    /// them. All that one part of a module has go into the table before anybody has one of them.
    fn record<'a>(
        from: &PackMat,
        arrays: impl Iterator<Item = (&'a lean_obj::Persistent<LArray<Obj>>, &'a (What, usize))>,
        built: bool,
    ) -> &'static [Deferred] {
        let (path, number) = (Arc::<Path>::from(&*from.path), from.number);
        let of = |(array, &(what, len)): (&lean_obj::Persistent<_>, &(What, usize))| Deferred {
            array: array.clone(),
            path: path.clone(),
            number,
            pack: from.pack.clone(),
            what,
            len,
            places: Default::default(),
            built: match built {
                true => crate::sync::OnceLock::from(Ok(())),
                false => Default::default(),
            },
        };
        // (they stay as long as the arrays, which are never freed. So nobody counts who has one: all threads of a build come to the same)
        let all: &'static [Deferred] = arrays.map(of).collect::<Vec<_>>().leak();
        ANY_DEFERRED.store(true, std::sync::atomic::Ordering::Release);
        let of_array = all.iter().map(|d| (d.array.get().as_obj().addr(), d));
        DEFERRED.extend(of_array);
        all
    }

    /// Builds the entries in their array, once, with `held`, the pack with a memo that later builds
    /// share, or with this thread's own, whose tables are let go of (kept, they held 180 MB of slots
    /// after an `import Lean`'s first `#eval`; let go of after each of a compactor's thousands of
    /// builds, they made an `--incr-save` of `import Lean` time out). The memo's objects are the
    /// entries', persistent.
    fn build(&self, held: Option<&PackMat>) -> Result<(), String> {
        if let Some(done) = self.built.get() {
            return done.clone();
        }
        let its = match held {
            Some(held) => outside_heartbeats(|| self.elements(held)),
            None => self.elements_alone(true),
        };
        closed_of(made_of(&self.pack.key()));
        self.gets(its)
    }

    /// What its array is to have, by `mat`.
    fn elements(&self, mat: &PackMat) -> Result<Vec<lean_obj::Persistent<Obj>>, String> {
        mat.with(|b| b.elements(self.what))
            .map_err(|e| e.to_string())
    }

    /// The same by this thread's own pack; `whole`: somebody has asked for it, and the log says so.
    fn elements_alone(&self, whole: bool) -> Result<Vec<lean_obj::Persistent<Obj>>, String> {
        if whole {
            slean_base::logln!(
                "deferred-entries",
                "slean: a module's {} deferred entries ({:?} of {}) built whole",
                self.len,
                self.what,
                self.path.display()
            );
        }
        let own = own_pack(&self.path, &self.pack).ok_or(NO_TABLES)?;
        let its = outside_heartbeats(|| self.elements(&own));
        own.memo.borrow_mut().clear();
        its
    }

    /// Its array has `its` from now on, if it hasn't had them before. They're closed, or nobody has the array yet (spec 003 FR33).
    fn gets(&self, its: Result<Vec<lean_obj::Persistent<Obj>>, String>) -> Result<(), String> {
        let done = self.built.get_or_init(|| {
            self.array.get().fill(&its?);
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

    /// What the file says beside `name` ([`names_beside`]).
    fn names_beside(&self, name: &Name) -> Result<Option<LArray<Name>>, Error> {
        let Some(entry) = self.row_of(name)?.flatten() else {
            return Ok(None);
        };
        let (names, values) = (TermTables::of(&self.pack)?, self.pack.values()?);
        let Ref::Value(its) = values.get(entry)?.field(1)? else {
            return Err(bad("an entry without names beside its own".to_string()));
        };
        let its = values.get(its)?;
        let name = |its: Result<Ref, Error>| match its? {
            Ref::Name(id) => Ok(lean_types::names::object(&names.kept_name(id)?)),
            Ref::Scalar(0) => Ok(c::name_anonymous()),
            _ => Err(bad("no name among an entry's names".to_string())),
        };
        let all: Result<Vec<Name>, Error> = its.fields().map(name).collect();
        all.map(|all| Some(LArray::from_vec(all)))
    }

    fn unreadable(&self, e: &str) -> ! {
        slean_rt::object::damaged(&self.path, e)
    }
}

/// What `f` makes of the pack `pack`, at `path`, by this thread's own [`PackMat`] of it, for who asks after an import, whose heartbeats it isn't: closed by then (spec 003 FR33). `None` where its tables can't be read.
fn with_own<T>(path: &Path, pack: &Arc<Pack>, f: impl FnOnce(&PackMat) -> T) -> Option<T> {
    let own = own_pack(path, pack)?;
    let made = outside_heartbeats(|| f(&own));
    closed_of(made_of(&pack.key()));
    Some(made)
}

/// Why nothing can be made of a pack.
const NO_TABLES: &str = "its tables cannot be read";

/// The pack for what's built after an import, not the importing thread's (its build may be under way), opened
/// once a thread (a compactor builds thousands of arrays).
fn own_pack(path: &Path, pack: &Arc<Pack>) -> Option<Rc<PackMat>> {
    DEFERRED_OPEN.with(|o| {
        if let Some(p) = o.borrow().get(&pack.key()) {
            return Some(p.clone());
        }
        let p = Rc::new(PackMat::of(path, pack.clone(), false).ok()?);
        o.borrow_mut().insert(pack.key(), p.clone());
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

/// spec 015 FR74: the pack that holds the entries of `entries`, an imported entries array of a
/// [`DEFERRED_EXTS`] extension, built or not: its path as the import found it, and which pack it is.
pub fn deferred_source(entries: &LArray<Obj>) -> Option<(Arc<Path>, Key)> {
    let d = deferred_at(entries.as_obj().addr())?;
    Some((d.path.clone(), d.pack.key()))
}

/// spec 015 FR92: how many of a module's `entries` as imported have the name `name`. Deferred ones are read in their pack, and none is built. Those that are there are sorted by `Name.quickCmp`, so those of
/// one name stand side by side, and the first is found by halves: the compiler asks for each name that it makes, and a module can have hundreds of functions.
pub fn count_named(entries: LArray<Obj>, name: &Name) -> usize {
    use slean_rt::containers::name::{hash_of, quick_cmp};
    let deferred = |d: &Deferred| -> Result<usize, Error> {
        if d.is_in_order() {
            return Ok(d.row_of(name)?.flatten().iter().len());
        }
        let hash = hash_of(name.as_obj());
        let is = |at| Ok(d.hash(at)? == hash && d.parts(at, name)?.is_eq());
        let all: Result<Vec<bool>, Error> = (0..d.len).map(is).collect();
        Ok(all?.into_iter().filter(|is| *is).count())
    };
    if let Some(Ok(n)) = unbuilt(&entries).map(deferred) {
        return n;
    }
    let entries = built(entries);
    let order = |e: &Obj| name_of_entry(e).map(|its| quick_cmp(its, name));
    let from = (entries.as_slice()).partition_point(|e| order(e).is_some_and(|o| o.is_lt()));
    let its = entries.iter().skip(from);
    its.take_while(|e| order(e).is_some_and(|o| o.is_eq()))
        .count()
}

/// spec 015 FR92: whether two of a module's `entries` as imported have one name, or names of one hash ([`count_named`]).
pub fn names_one_twice(entries: LArray<Obj>) -> bool {
    use slean_rt::containers::Key as _;
    let deferred = |d: &Deferred| match d.is_in_order() {
        true => Ok(false),
        false => {
            let hashes = (0..d.len).map(|at| d.hash(at));
            let hashes = hashes.collect::<Result<Vec<_>, _>>();
            hashes.map(|its| its.windows(2).any(|two| two[0] == two[1]))
        }
    };
    if let Some(Ok(is)) = unbuilt(&entries).map(deferred) {
        return is;
    }
    let entries = built(entries);
    let names = entries.iter().filter_map(name_of_entry);
    let hashes: Vec<u64> = names.map(|n| n.key_hash()).collect();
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
/// entry's value row, found building no name ([`Deferred::row_of`]). `None` when `entries` is not a
/// deferred marker, its entries were built already (read them), or its pack cannot be read;
/// `Some(None)` when no entry has the name.
pub fn find_deferred(entries: &LArray<Obj>, name: &Name) -> Option<Option<RowIn>> {
    let d = unbuilt(entries)?;
    let found = d.row_of(name).ok()??;
    Some(found.map(|row| (d.path.clone(), d.pack.key(), row)))
}

/// spec 017 FR59: the entry named `name` of the entries the deferred marker `entries` stands for
/// ([`find_deferred`]), built alone: the interpreter's lookup of one declaration built every
/// declaration of its module. Who asks for it again gets it without a search. `None` and `Some(None)` as [`find_deferred`].
pub fn deferred_entry(entries: &LArray<Obj>, name: &Name) -> Option<Option<Obj>> {
    unbuilt(entries)?.entry(name)
}

/// spec 017 FR59: whether a module's `entries` as imported have `name`. They're names, sorted by `Name.quickCmp`, and where they wait it's asked of the pack's, so that none is built.
pub fn has_name(entries: &LArray<Obj>, name: &Name) -> bool {
    use slean_rt::containers::name::quick_cmp;
    if let Some(Ok(has)) = unbuilt(entries).map(|d| d.has(name)) {
        return has;
    }
    let entries = built(entries.clone());
    let order = |at| {
        let its = entries.get(at).expect("in bounds");
        Ok::<_, std::convert::Infallible>(quick_cmp(Name::cast_ref(its), name))
    };
    let Ok(at) = slean_rt::containers::sorted::bin_search_at(entries.len(), order);
    at.is_some()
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

/// spec 017 FR59: the entry named `name` of a module's `entries` as imported, whose name is their first field and which are sorted by it ([`module_entry`]).
pub fn named_entry(entries: LArray<Obj>, name: &Name) -> Option<Obj> {
    use slean_rt::containers::name::quick_cmp;
    module_entry(entries, name, |all| {
        let order = |at| {
            let its = all.get(at).and_then(name_of_entry);
            its.ok_or(()).map(|its| quick_cmp(its, name))
        };
        match slean_rt::containers::sorted::bin_search_at(all.len(), order) {
            Ok(at) => all.get(at?).cloned(),
            Err(()) => None,
        }
    })
}

/// What a module's `entries` as imported have for `name`: pairs of a name and something else ([`named_entry`]).
pub fn module_pair(entries: LArray<Obj>, name: &Name) -> Option<Obj> {
    let its = named_entry(entries, name)?;
    Some(Prod::<Name, Obj>::cast_ref(&its).snd().clone())
}

/// The names that a module says beside `name` among its `entries` as imported, pairs of a name and an array of names, sorted by the first ones (`exportedAxiomsExt`'s).
///
/// Of a pack whose entries waited they're read in the file and made anew, each time, also once somebody has had them built. What's built when somebody asks for it can be written by a program (spec 003
/// FR33), and what a constant rests on is what its module's file says (spec 014 FR99).
pub fn names_beside(entries: LArray<Obj>, name: &Name) -> Option<LArray<Name>> {
    let Some(d) = deferred_at(entries.as_obj().addr()) else {
        return module_pair(entries, name).map(LArray::from_obj);
    };
    match outside_heartbeats(|| d.names_beside(name)) {
        Ok(its) => its,
        Err(e) => d.unreadable(&e.to_string()),
    }
}

/// spec 027 FR75: what [`Looked::were_there`](slean_rt::containers::walked::Looked::were_there) asks for the numbers that the names `prefix.n` have in entries that wait: they're read in the files, and
/// none is built.
pub fn numbers_in_files(
    prefix: &Name,
) -> impl FnMut(&LArray<Obj>, &mut usize, &mut std::collections::BTreeSet<u64>) -> Result<(), Unsure>
{
    let prefix = lean_types::names::kept(prefix);
    let mut below = slean_pack::below::Below::default();
    move |entries, left, to| {
        // (any other array without elements that has room for some)
        let Some(d) = deferred_at(entries.as_obj().addr()) else {
            return Ok(());
        };
        let row = d.what.entries().ok_or(Unsure::Closed)?;
        match below.numbers(&d.pack, row, &prefix, left, to) {
            Ok(true) => Ok(()),
            Ok(false) => Err(Unsure::TooMany),
            // (what's wrong with the file is said to whoever needs the entries)
            Err(_) => Err(Unsure::Closed),
        }
    }
}

/// spec 017 FR59: the first of a module's `entries` as imported, its only one where an extension keeps a value for each module. Most often that's a number to Lean's code, such as `none` for a module that isn't
/// deprecated: the file says it, and nothing is built.
pub fn first_entry(entries: LArray<Obj>) -> Option<Obj> {
    let in_file = |d: &Deferred| d.named()?.entry(0);
    match unbuilt(&entries).map(in_file) {
        Some(Ok(Ref::Scalar(v))) => Some(Obj::boxed(v as usize)),
        _ => built(entries).get(0).cloned(),
    }
}

/// A memo table: this thread's own ([`Lazy`]), or shared by the threads building a large closure
/// ahead ([`Shared`]).
enum Table<T: lean_obj::Value> {
    Local(Lazy<T>),
    Shared(Arc<Shared<T>>),
    /// The run's own ([`PackMat::is_the_runs`]): its objects stay in the memory where they were made.
    Run(Lazy<T>),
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
            Table::Local(l) | Table::Run(l) => l.get(i).and_then(|s| s.as_ref()).cloned(),
            Table::Shared(s) => s.get(i),
        }
    }

    #[inline(always)]
    fn has(&self, i: usize) -> bool {
        match self {
            Table::Local(l) | Table::Run(l) => l.get(i).is_some_and(Option::is_some),
            Table::Shared(s) => s.0.get(i).is_some(),
        }
    }

    /// Row `i`'s object `v` stored, persistent: the object the row holds now (a shared table's row another
    /// thread stored first keeps that thread's).
    fn set(&mut self, i: usize, v: T) -> T {
        let (l, v) = match self {
            Table::Local(l) => (l, T::from_obj(v.into_obj().kept())),
            Table::Shared(s) => return s.set(i, v),
            Table::Run(l) => {
                v.as_obj().mark_persistent();
                (l, v)
            }
        };
        if let Some(slot) = l.get_mut(i) {
            *slot = Some(v.clone());
        }
        v
    }

    /// `f(row, address)` for each row whose object it holds (spec 017 FR54).
    fn for_each_built(&self, f: impl FnMut(usize, usize)) {
        match self {
            Table::Local(l) | Table::Run(l) => l.for_each_built(f),
            Table::Shared(s) => s.built_in(0..s.0.chunks(), f),
        }
    }

    /// ([`Lazy::clear`]; a shared one is for whoever has it still.)
    fn clear(&mut self) {
        if let Table::Local(l) | Table::Run(l) = self {
            l.clear();
        }
    }
}

/// spec 017 FR58: a memo table the threads building a closure ahead share, so a row the modules of several
/// threads reach is built once (each thread's own memo built Mathlib's shared rows once a thread:
/// its parts took 23.5 GB on 8 threads, 7.9 GB on one). Its objects are persistent, which threads
/// share without counting references; a row two threads build at once keeps the first one's. Every table that a
/// row's object can be reached by is shared so: how much the objects of an import share doesn't depend on which
/// thread built which of them.
/// A cell a row ([`lean_obj::PersistentTable`]).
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
        slean_rt::making::stores();
        let v = T::from_obj(v.into_obj().kept());
        match lean_obj::Persistent::of(&v).and_then(|p| self.0.set(i, p)) {
            Some(s) if s.get().as_obj().addr() != v.as_obj().addr() => s.to_owned(),
            _ => v,
        }
    }
}

/// The memo tables of a pack that threads share ([`Shared`]): its [`Constants`], which stay, and its values, which are most of what an import makes, and are found again only as long as one is at work.
struct SharedMemo {
    its: Constants,
    values: Arc<Shared<Obj>>,
}

impl SharedMemo {
    /// A memo over these tables, keeping `self` alive in [`SHARED_MEMOS`] until the memo is released.
    fn memo(self: &Arc<Self>) -> Memo {
        Memo {
            _shared_owner: Some(self.clone()),
            ..self.its.clone().memo(Table::Shared(self.values.clone()))
        }
    }
}

/// spec 017 FR54, FR58: process-wide weak registry of live [`SharedMemo`] tables by package
/// pack. Concurrent imports across sessions share ONE memo table (with 8-byte
/// [`PersistentCell`] slots, in chunks of 64 to 512) instead of each thread allocating its own
/// multi-GiB `Lazy` memo; once the last concurrent import calls [`release_open`], the last
/// `Arc<SharedMemo>` drops and all chunk tables are freed immediately.
fn shared_memos() -> &'static crate::sync::Mutex<HashMap<Key, std::sync::Weak<SharedMemo>>> {
    static M: crate::sync::OnceLock<crate::sync::Mutex<HashMap<Key, std::sync::Weak<SharedMemo>>>> =
        crate::sync::OnceLock::new();
    M.get_or_init(Default::default)
}

fn shared_memo_for(pack: &Pack) -> Result<Arc<SharedMemo>, Error> {
    let (id, its, sizes) = (pack.key(), Constants::of(pack)?, sizes_of(pack)?);
    let mut map = shared_memos().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(existing) = map.get(&id).and_then(std::sync::Weak::upgrade) {
        return Ok(existing);
    }
    map.retain(|_, w| w.strong_count() > 0);
    let values = Arc::new(Shared(lean_obj::PersistentTable::new(sizes[VALUES])));
    let fresh = Arc::new(SharedMemo { its, values });
    map.insert(id, Arc::downgrade(&fresh));
    // spec 017 FR54: kept for the process's snapshots.
    if keeping_memos() {
        kept_memos()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(id, fresh.clone());
    }
    Ok(fresh)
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
    /// Those that are there.
    made: Vec<usize>,
    /// The slot of a row no chunk holds yet.
    empty: Option<T>,
}

/// The slots of a [`Lazy`]'s chunk: a page of them, keeping sparse imports compact.
const CHUNK: usize = 512;

impl<T> Lazy<T> {
    fn new(len: usize) -> Lazy<T> {
        Lazy {
            len,
            chunks: std::iter::repeat_with(|| None)
                .take(len.div_ceil(CHUNK))
                .collect(),
            made: Vec::new(),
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
        let c = self.chunks[i / CHUNK].get_or_insert_with(|| {
            self.made.push(i / CHUNK);
            std::iter::repeat_with(|| None).take(CHUNK).collect()
        });
        Some(&mut c[i % CHUNK])
    }

    /// Empties it, and lets go of what it held without releasing it. (By the chunks that were made: a memo that builds a few objects of a
    /// large pack is emptied after each time.)
    fn clear(&mut self) {
        let made = self.made.drain(..).filter_map(|i| self.chunks[i].take());
        made.flat_map(Vec::from).for_each(std::mem::forget);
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
}

thread_local! {
    /// The packs this thread opened and keeps ([`PackMat::open`]).
    static OPEN: std::cell::RefCell<HashMap<Key, Rc<PackMat>>> = Default::default();
    /// The packs this thread builds deferred entries from ([`own_pack`]).
    static DEFERRED_OPEN: std::cell::RefCell<HashMap<Key, Rc<PackMat>>> = Default::default();
}

/// The pack at `path` as an import opens it ([`crate::env::fs_view::pack`]), or why it cannot be read: one of another
/// number (spec 017 FR73) in the words stock Lean has for an `.olean` that another version wrote. All that's needed of a module's own file is read with that, and the file isn't open from
/// then on, whoever asks: a process may have thousands of them (spec 017 FR83).
pub fn open_pack(path: &Path) -> Result<Arc<Pack>, IoError> {
    let pack = crate::env::fs_view::pack(path).map_err(|e| unread(path, &e))?;
    pack.hold().map_err(|e| fail(path, &e))?;
    Ok(pack)
}

/// The pack that `--setup` names at `path` for a module (spec 017 FR44): the module's own, or a package's (spec 035 FR22).
pub(crate) fn open_named(path: &Path) -> Result<Arc<Pack>, IoError> {
    open_pack(path).map_err(|e| match crate::env::fs_view::is(path) {
        Is::None => fail(path, &"not a slean pack"),
        _ => e,
    })
}

/// That the pack at `path` is a module's own, with its data.
pub(crate) fn is_a_module_s(path: &Path, pack: &Pack) -> Result<(), IoError> {
    match pack.profile == Profile::Module as u8 {
        true => Ok(()),
        false => Err(fail(path, &"a package's pack, no module's own")),
    }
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

pub(crate) fn fail(path: &Path, e: &dyn std::fmt::Display) -> IoError {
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

/// What's made of the pack `key` ([`slean_rt::making`]).
fn made_of(key: &Key) -> Of {
    let [a, b, c, d, e, f, g, h, ..] = key.content_id();
    Of::file(u64::from_le_bytes([a, b, c, d, e, f, g, h]))
}

/// The constants that the process has made of the rows of a pack, whoever asked for them first, and all that such a one is made of (spec 017 FR58). They're never freed, and neither is this: so whoever
/// asks for a constant of a file gets the same object, whichever import they ask, and from a module's arrays, too; and how much two constants share doesn't depend on which threads made them.
#[derive(Clone)]
struct Constants {
    strs: Arc<Shared<LString>>,
    nats: Arc<Shared<Nat>>,
    names: Arc<Shared<Name>>,
    levels: Arc<Shared<Level>>,
    exprs: Arc<Shared<Expr>>,
    consts: Arc<Shared<ConstantInfo>>,
    level_lists: Arc<Shared<List<Level>>>,
    mdatas: Arc<Shared<KVMap>>,
    syntax: Arc<Shared<Syntax>>,
    /// A bit for each constant that somebody was given by its name: whoever asks next needn't see to it that it's closed.
    given: Arc<[std::sync::atomic::AtomicU64]>,
}

impl Constants {
    /// Those of `pack`.
    fn of(pack: &Pack) -> Result<Constants, Error> {
        static ALL: Shares<Key, Constants> = Shares::new();
        if let Some(there) = ALL.get(&pack.key()) {
            return Ok(there);
        }
        fn table<T: Value>(len: usize) -> Arc<Shared<T>> {
            Arc::new(Shared(lean_obj::PersistentTable::new(len)))
        }
        let sizes = sizes_of(pack)?;
        let new = for_the_process(|| Constants {
            strs: table(sizes[0]),
            nats: table(sizes[1]),
            names: table(sizes[2]),
            levels: table(sizes[3]),
            exprs: table(sizes[4]),
            consts: table(sizes[6]),
            level_lists: table(sizes[7]),
            mdatas: table(sizes[8]),
            syntax: table(sizes[9]),
            given: (0..sizes[6].div_ceil(64))
                .map(|_| Default::default())
                .collect(),
        });
        // (another thread may have been first)
        Ok(ALL.change(pack.key(), |place| place.or_insert(new).clone()))
    }

    /// A memo whose values are the caller's own: `values` has them.
    fn memo(self, values: Table<Obj>) -> Memo {
        Memo {
            strs: Table::Shared(self.strs),
            nats: Table::Shared(self.nats),
            names: Table::Shared(self.names),
            levels: Table::Shared(self.levels),
            exprs: Table::Shared(self.exprs),
            values,
            consts: Table::Shared(self.consts),
            level_lists: Table::Shared(self.level_lists),
            mdatas: Table::Shared(self.mdatas),
            syntax: Table::Shared(self.syntax),
            ..Memo::default()
        }
    }

    /// The constant of the row `row`, if it was made. (Whoever looks into it has it given, [`Constants::is_given`]: another thread may store it once more until then, and none after that, [`slean_rt::making`].)
    #[inline]
    fn get(&self, row: u32) -> Option<&ConstantInfo> {
        (self.consts.0.stored(row as usize)).map(lean_obj::Persistent::get)
    }

    /// Whether anybody may have the constant of the row `row`, which was made: nobody can write into it.
    #[inline]
    fn is_given(&self, row: u32) -> bool {
        let word = self.given.get(row as usize / 64);
        word.is_some_and(|word| {
            word.load(std::sync::atomic::Ordering::Acquire) >> (row % 64) & 1 != 0
        })
    }

    /// That's so from now on.
    fn give(&self, row: u32) {
        if let Some(word) = self.given.get(row as usize / 64) {
            word.fetch_or(1 << (row % 64), std::sync::atomic::Ordering::Release);
        }
    }
}

/// How many rows `pack` has of each table of a [`Memo`].
fn sizes_of(pack: &Pack) -> Result<Sizes, Error> {
    let tt = TermTables::of(pack)?;
    let [n_strs, n_lists, n_nats, n_mdatas, n_syntax] = tt.side_counts();
    let (n_values, n_consts) = (pack.values()?.len(), pack.consts()?.len());
    let sizes = [
        n_strs,
        n_nats,
        tt.n_names,
        tt.n_levels,
        tt.n_exprs,
        n_values,
        n_consts,
        n_lists,
        n_mdatas,
        n_syntax,
    ];
    Ok(sizes.map(|n| n as usize))
}

/// Makes the constant of the row `row`, if nobody has made it. It's what the kernel goes by, so nobody writes there from now on (spec 003 FR33): nobody has it before.
fn constant_at(path: &Path, pack: &Arc<Pack>, row: u32) -> Result<(), Error> {
    let made = with_own(path, pack, |own| own.with(|b| b.constant(row).map(drop)));
    made.unwrap_or_else(|| Err(bad("its tables".to_string())))
}

impl PackMat {
    /// The pack at `path`: a package's opened once a thread and kept (its modules share the rows they reach; an
    /// import runs on one thread); a module's own, which shares nothing, the caller's alone ([`PackMat::done`]).
    pub fn open(path: &Path) -> Result<Rc<PackMat>, IoError> {
        PackMat::opened(path, open_pack(path)?)
    }

    /// [`PackMat::open`] of `pack`, which was found at `path`.
    fn opened(path: &Path, pack: Arc<Pack>) -> Result<Rc<PackMat>, IoError> {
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
        let at_import =
            made_at_the_import(&pack, &TermTables::of(&pack).map_err(|e| fail(path, &e))?);
        // (spec 017 FR54: any pack's while its memo is kept, [`keep_memos`])
        let is_package = pack.profile == Profile::Package as u8;
        let memo = || -> Result<Memo, Error> {
            Ok(match allow_shared && (is_package || keeping_memos()) {
                true => shared_memo_for(&pack)?.memo(),
                false => {
                    Constants::of(&pack)?.memo(Table::Local(Lazy::new(sizes_of(&pack)?[VALUES])))
                }
            })
        };
        let memo = memo().map_err(|e| fail(path, &e))?;
        Ok(PackMat {
            path: path.to_path_buf(),
            number: number_of(pack.key()),
            pack,
            memo: std::cell::RefCell::new(memo),
            index: std::cell::OnceCell::new(),
            region,
            at_import,
            is_own: !allow_shared,
            is_the_runs: false,
        })
    }

    /// `f` with a builder over this pack (one at a time), in the persistent heap (spec 010 FR64), or, by a thread's own, with each row at its place for good ([`slean_rt::for_good`]). Who hands out a row waits for `f`.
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
        if self.is_the_runs {
            return f(&mut b);
        }
        let of = made_of(&self.pack.key());
        if self.is_own && slean_rt::for_good::is_there() {
            return slean_rt::making::makes(of, || f(&mut b));
        }
        slean_rt::alloc::persistent(of, || f(&mut b))
    }

    /// Where the expression `e` is, a constant's type or its value, if that's made when it's read.
    fn region_with(&self, e: ExprId) -> Option<&'static slean_pages::Region> {
        (e.0 >= self.at_import).then(|| self.region())?
    }

    /// Where the terms of its constants are that are made when they're read.
    fn region(&self) -> Option<&'static slean_pages::Region> {
        *self
            .region
            .get_or_init(|| region_of(&self.path, &self.pack, self.at_import))
    }

    /// The pack's [`PartIndex`].
    fn index(&self) -> Result<&PartIndex, Error> {
        let i = self.index.get_or_init(|| part_index(&self.pack));
        i.as_deref().map_err(|e| bad(e.clone()))
    }

    /// The rows of module `module`'s data chain (or with `ir` its IR chain) in its part rows.
    fn chain(&self, module: u32, ir: bool) -> Result<&[u32], Error> {
        let chain = self.index()?.1.get(&(module, ir));
        Ok(chain.map_or(&[], |v| v))
    }

    /// The parts of module `module` of the pack (its data parts, or with `ir` its IR parts, the
    /// first `limit`), each region named after the pack's file.
    pub fn parts_of(&self, module: u32, ir: bool, limit: usize) -> Result<Parts, Error> {
        self.parts_of_range(module, ir, 0, limit)
    }

    /// The number of parts of module `module`'s data chain (or with `ir` its IR chain).
    pub fn part_count(&self, module: u32, ir: bool) -> Result<usize, Error> {
        Ok(self.chain(module, ir)?.len())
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
            .chain(module, ir)?
            .iter()
            .take(limit)
            .skip(from)
            .map(|&i| &infos[i as usize])
            .collect();
        self.with(|b| {
            let mut parts = LArray::new();
            for p in chosen.iter().copied() {
                let [const_names, constants, extra] = b.arrays(p)?;
                // (whoever gets the object goes by its type)
                slean_pack::adapter::each_import(&self.pack, p.imports, |_, _| Ok(()))
                    .map_err(of_pack)?;
                let imports = b.value(p.imports)?;
                let entries = b.entries(p.entries, p.module)?;
                let md = lean_types::compat::module_data_mk(
                    p.is_module,
                    LArray::from_obj(imports),
                    const_names.assume_elems(),
                    constants.assume_elems(),
                    extra.assume_elems(),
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
            parts.as_obj().mark_persistent();
            Ok(parts)
        })
    }
}

/// What's wrong with a pack, as its reader says it.
fn of_pack(e: slean_pack::adapter::Error) -> Error {
    match e {
        slean_pack::adapter::Error::Pack(e) => e,
        e => bad(e.to_string()),
    }
}

/// `Name.quickCmpAux` of name row `id` of a pack and the name `m` (slean-rt's `quick_cmp_aux`):
/// component by component from the last one, anonymous first, numbers before strings.
pub(crate) fn cmp_name(
    tt: &TermTables<'_>,
    mut id: u32,
    m: &Name,
) -> Result<std::cmp::Ordering, Error> {
    use lean_types::init::prelude::NameView as N;
    use slean_term::NameView as V;
    use std::cmp::Ordering::{Equal, Greater, Less};
    let mut n = m;
    loop {
        let (order, prefix, pre) = match (tt.name(id)?, n.view()) {
            (V::Anonymous, N::Anonymous) => return Ok(Equal),
            (V::Anonymous, _) | (V::Num(..), N::Str { .. }) => return Ok(Less),
            (_, N::Anonymous) | (V::Str(..), N::Num { .. }) => return Ok(Greater),
            (V::Str(p, s), N::Str { pre, str }) => {
                (tt.str(s.0)?.as_bytes().cmp(str.as_bytes()), p, pre)
            }
            (V::Num(p, k), N::Num { pre, i }) => match (k.small(), i.to_small()) {
                (Some(k), Some(i)) => (k.cmp(&(i as u64)), p, pre),
                // (an object that `unsafe` code made isn't the number that its digits say: [`slean_base::number::NatForm`])
                _ => (Nat::from_limbs(&tt.name_number_limbs(k)?).cmp(i), p, pre),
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
        // (it may have been built since the import began: stock Lean, which asks as it comes to the module, finds it. From here on nothing counts that was asked before: spec 044 FR22)
        found = module_in(&Now, dir, m).map_err(unread_package)?;
        slean_olean_abi::reader::takes(slean_olean_abi::reader::saw_a_file());
    }
    Ok((olean, found))
}

/// Whether the file at `path` is a pack: a module's, a package's, or another slean's.
pub fn is_pack_file(path: &Path) -> bool {
    crate::env::fs_view::is(path) != Is::None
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

/// The rows of the parts of module `row` in a pack's `index`: of its data's, and of its code's.
pub(crate) fn part_rows(
    index: &PartIndex,
    row: u32,
) -> [impl Iterator<Item = &slean_pack::adapter::PartInfo>; 2] {
    [false, true].map(|ir| {
        let rows = index.1.get(&(row, ir)).into_iter().flatten();
        rows.map(|&i| &index.0[i as usize])
    })
}

/// [`parts_in`] of `pack`, which was found at `path`.
pub(crate) fn parts_of(
    pack: &Arc<Pack>,
    path: &Path,
    row: u32,
    ir: bool,
    limit: usize,
) -> Result<Parts, IoError> {
    let pack = PackMat::opened(path, pack.clone())?;
    let parts = parts_in(&pack, path, row, ir, limit);
    pack.done();
    parts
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
    closed_of(made_of(&pack.pack.key()));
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

/// spec 043 FR39: what `slean_olean_abi::externs::beside_a_module` made `pack` of.
pub fn beside_a_module(pack: Pack) -> Result<ModuleData, Error> {
    let pack = Arc::new(pack);
    // (it's in no file of its own, and its terms are all made now, in the run's own memory: nobody could write into pages that are made when somebody reads them, or where a pack's
    // rows go for good)
    let mat = PackMat::with_region(Path::new(""), pack, false, None.into());
    let mut mat = mat.map_err(|e| {
        let why = slean_init::system::init::system::io_error::to_string(e);
        bad(why.as_str().to_owned())
    })?;
    mat.is_the_runs = true;
    mat.memo = std::cell::RefCell::new(Memo::of_the_run(sizes_of(&mat.pack)?));
    let parts = mat.parts_of(0, false, 1);
    Rc::new(mat).done();
    let parts = parts?;
    let first = parts
        .get(0)
        .ok_or_else(|| bad("nothing is kept there".into()))?;
    Ok(first.fst().clone())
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
    let flight = match claim_or_wait_part((p_id, 0, ir), limit) {
        Ok(p) => {
            closed_of(made_of(&p_id));
            return Ok(found_at(path, p));
        }
        Err(g) => g,
    };
    let p = Rc::new(PackMat::of(path, pack, true)?);
    let parts = extend_kept(&p, 0, ir, limit);
    p.done();
    drop(flight);
    closed_of(made_of(&p_id));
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
    fn text(&mut self, id: StrId) -> Result<(Obj, u64), Error> {
        let s = self.b.str(id.0)?;
        let hash = self.b.tt.str_hash(id.0)?;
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
    fn lowest_digit(&mut self, n: NatId) -> Result<u64, Error> {
        Ok(self.b.big_nat(n.0)?.low_u64())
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
    /// but the entries that wait ([`LOOKED_AT`]): an array that gets them when they are first
    /// read ([`defer`]).
    fn entries(&mut self, row: u32, module: u32) -> Result<Obj, Error> {
        let mut out = Vec::new();
        // (those that are left for later: each one's place in `out`, its extension, and its row with how many it has)
        let (mut at, mut rows) = (Vec::new(), Vec::new());
        // (whoever gets the object goes by its type)
        let lists = slean_pack::adapter::each_list(&self.of.pack, row, Ok).map_err(of_pack)?;
        for its in lists {
            let (n, es) = (its.name, its.list);
            let len = self.tables.0.get(es)?.len();
            let waits = (len > 0).then(|| self.waits(n)).transpose()?;
            if let Some(what) = waits.flatten() {
                at.push((out.len(), n));
                rows.push((what(es, module), len));
                out.push(Obj::boxed(0));
            } else {
                // (the pairs without an entry are one for all modules)
                out.push(self.value(its.pair)?);
            }
        }
        if !rows.is_empty() {
            // (built with the rest, the rows they share once, where nothing may wait; and recorded
            // all the same: [`deferred_source`])
            let arrays = if let Some(its) = self.in_place(&rows)? {
                its
            } else if defers_nothing() {
                let built = rows
                    .iter()
                    .filter_map(|&(what, _)| what.entries())
                    .map(|es| {
                        let array = LArray::<Obj>::from_obj(self.value(es)?);
                        array.as_obj().mark_persistent();
                        Ok(array)
                    });
                let built: Vec<_> = built.collect::<Result<_, Error>>()?;
                record_all(self.of, &built, &rows, true);
                built
            } else {
                defer(self.of, &rows)
            };
            for ((i, n), array) in at.into_iter().zip(arrays) {
                out[i] = Prod::new(self.name(n)?, array).into_obj();
            }
        }
        Ok(LArray::from_vec(out).into_obj())
    }

    /// What the file refers to by `r`, for a process with native code, which reads objects without telling (spec 017 FR72): at its place in the file's region, where it's made
    /// when somebody reads it. `None` in any other process, and where there's no such place ([`slean_pages::Region::reference`]).
    fn for_native_code(&self, r: Ref) -> Result<Option<lean_obj::Persistent<Obj>>, Error> {
        let region = slean_base::natives::foreign_code().then(|| self.of.region());
        let region = region.flatten();
        Ok(region
            .map(|region| region.reference(r))
            .transpose()?
            .flatten())
    }

    /// The arrays of these rows at their places in the file's region, in a process with native code ([`Builder::for_native_code`]). They're recorded as those that wait are: slean's own code asks the
    /// file for one entry of them, and reads none ([`unbuilt`]).
    fn in_place(&self, rows: &[(What, usize)]) -> Result<Option<Vec<LArray<Obj>>>, Error> {
        let mut arrays = Vec::with_capacity(rows.len());
        for row in rows.iter().filter_map(|(what, _)| what.entries()) {
            let Some(its) = self.for_native_code(Ref::Value(row))? else {
                return Ok(None);
            };
            arrays.push(its);
        }
        let of = |its: &lean_obj::Persistent<Obj>| its.cast::<LArray<Obj>>();
        let arrays: Vec<_> = arrays.iter().map(of).collect();
        for_the_process(|| Deferred::record(self.of, arrays.iter().zip(rows), true));
        Ok(Some(arrays.iter().map(|its| its.to_owned()).collect()))
    }

    /// The elements of a deferred array, persistent. Where the file's values have their places in the process ([`slean_pages::Region::reference`]) an element is no object
    /// before somebody reads it, but for texts and constants: so nobody has to tell that he reads one, and C code finds what it reads (spec 017 FR72).
    fn elements(&mut self, what: What) -> Result<Vec<lean_obj::Persistent<Obj>>, Error> {
        let mut out = Vec::new();
        let mut has = |b: &mut Self, r: Ref| -> Result<(), Error> {
            out.push(match b.for_native_code(r)? {
                Some(its) => its,
                None => {
                    let its = b.obj(r)?;
                    its.mark_persistent();
                    lean_obj::Persistent::of(&its).expect("marked")
                }
            });
            Ok(())
        };
        match what {
            What::Entries(row) | What::Code(row, _) => {
                let values = self.tables.0;
                for f in values.get(row)?.fields() {
                    has(self, f?)?;
                }
            }
            What::ConstNames(from, to) => {
                for i in from..to {
                    let name = self.tables.1.get(i)?.name;
                    has(self, Ref::Name(name))?;
                }
            }
            // (one that's kept is persistent, with terms that nobody has read)
            What::Constants(from, to) => {
                for i in from..to {
                    out.extend(lean_obj::Persistent::of(self.constant(i)?.1.as_obj()));
                }
            }
            What::Names(list) => {
                let lists = self.tables.2;
                for n in lists.get(list)? {
                    has(self, Ref::Name(n))?;
                }
            }
        }
        Ok(out)
    }

    /// The arrays of a module's part that say its constants and its functions: `constNames`, `constants` and `extraConstNames`. Where an import finds these by their
    /// names ([`by_name`]) they wait until somebody reads them.
    fn arrays(&mut self, p: &slean_pack::adapter::PartInfo) -> Result<[LArray<Obj>; 3], Error> {
        let (from, to) = p.consts;
        let n = (to - from) as usize;
        let extra = self.tables.2.get(p.extra)?.count();
        let all = [
            (What::ConstNames(from, to), n),
            (What::Constants(from, to), n),
            (What::Names(p.extra), extra),
        ];
        if !by_name::is_asked_so(&self.of.pack) || defers_nothing() {
            let mut its = all.iter().map(|(what, _)| self.elements(*what));
            let mut its = || {
                Ok::<_, Error>(LArray::from_vec(
                    its.next()
                        .expect("three")?
                        .iter()
                        .map(|x| x.to_owned())
                        .collect(),
                ))
            };
            return Ok([its()?, its()?, its()?]);
        }
        let some: Vec<_> = all.iter().filter(|(_, n)| *n != 0).copied().collect();
        let mut made = defer(self.of, &some).into_iter();
        Ok(all.map(|(_, n)| match n {
            0 => LArray::new(),
            _ => made.next().expect("one for each"),
        }))
    }

    /// Whether the entries of the extension that name `n` of the pack names wait ([`LOOKED_AT`]), and as what. Every module has some of most extensions: it's worked out once.
    fn waits(&mut self, n: u32) -> Result<Option<WaitAs>, Error> {
        if self.of.is_the_runs {
            // (another builder would make them, for whoever reads them)
            return Ok(None);
        }
        if let Some(&waits) = self.m.waits.get(&n) {
            return Ok(waits);
        }
        let hash = self.tt.name_hash(n)?;
        let what: WaitAs = match self.tt.is_name(n, &CodeExt::Functions.name().into())? {
            true => What::Code,
            false => |row, _| What::Entries(row),
        };
        let waits = LOOKED_AT.look(&hash, |its| its.is_none().then_some(what));
        self.m.waits.insert(n, waits);
        Ok(waits)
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
            match self.tt.name(n)? {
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
                value_kind::SARRAY => Obj::new_sarray_from(row.tag, row.scalars),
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
        if slean_rt::alloc::is_persistent_here() {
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
        if let Some(region) = self.0.of.region_with(e)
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
/// ([`build_all_of`]). (Keyed by path, every part `lake build` read missed: 18 s of a 24 s file importing Mathlib.)
static KEPT: Shares<PartKey, (lean_obj::Persistent<Parts>, bool)> = Shares::new();

/// Which pack is at `path`: what a process's built parts and open packs are kept by, so that a pack replaced since (a
/// rebuilt module, an updated toolchain) is read again.
pub fn pack_id(path: &Path) -> Option<Key> {
    crate::env::fs_view::pack(path).ok().map(|pack| pack.key())
}

/// The first `limit` of the parts built ahead for module `row` of the pack `id`, if any.
fn preloaded_parts(id: Key, row: u32, ir: bool, limit: usize) -> Option<Parts> {
    first_of(kept_parts(id, row, ir)?, limit)
}

/// The first `limit` of these parts, of which it's known whether they are all that there are.
fn first_of((p, complete): (Parts, bool), limit: usize) -> Option<Parts> {
    if limit >= p.len() {
        // A chain built only in part (spec 017 FR65) answers only for what it holds.
        return (complete || limit == p.len()).then_some(p);
    }
    Some(LArray::from_vec(p.iter().take(limit).cloned().collect()))
}

/// [`preloaded_parts`] of each of these, as an import has them that found its pack at its path ([`found_at`]).
pub(crate) fn kept_all<'a>(
    of: impl Iterator<Item = (&'a Path, Key, u32, bool, usize)>,
) -> Vec<Option<Parts>> {
    let mut files = Vec::new();
    let its = |(path, id, row, ir, limit): (_, _, _, _, _)| {
        files.push(made_of(&id));
        Some(found_at(path, preloaded_parts(id, row, ir, limit)?))
    };
    let all = of.map(its).collect();
    closed_of_each(files.into_iter());
    all
}

/// The parts kept for module `row` of the pack `id` ([`keep_parts`]) and whether they are its
/// whole chain.
fn kept_parts(id: Key, row: u32, ir: bool) -> Option<(Parts, bool)> {
    let its = |its: &(lean_obj::Persistent<Parts>, bool)| (its.0.to_owned(), its.1);
    KEPT.look(&(id, row, ir), |kept| kept.map(its))
}

/// spec 017 FR65: the first `limit` parts of module `row`'s chain of `pack`, or all that it has: those kept, and the others built now and
/// kept with them.
fn extend_kept(pack: &PackMat, row: u32, ir: bool, limit: usize) -> Result<Parts, Error> {
    let total = pack.part_count(row, ir)?;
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
    let parts = slean_rt::alloc::persistent(made_of(&id), || {
        let parts = LArray::from_vec(all);
        parts.as_obj().mark_persistent();
        parts
    });
    for_the_process(|| keep_parts(pack, row, ir, &parts, parts.len() >= total));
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
        true => slean_pack::held::row_of(&pack.pack, &lean_types::names::kept(m))
            .map_err(|e| fail(&path, &e))?,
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
static DATA_PACKS: Shares<usize, u64> = Shares::new();

/// spec 015 FR73: for each of `objects`, a number standing for the pack an import read
/// it from, when it is a module's data or the marker of its deferred entries
/// ([`is_deferred_marker`]); `None` for any other object. A pack holds every part of its modules, so a
/// module read from the pack of one number is the same build of it, whichever parts (public, private, IR)
/// each import read.
/// (Each is there before anybody has the object, and stays: so it's asked for each by itself.)
pub fn pack_numbers(objects: &[&Obj]) -> Vec<Option<u64>> {
    let number = |o: &&Obj| {
        let of_deferred = || DEFERRED.look(&o.addr(), |d| d.map(|d| d.number));
        DATA_PACKS.get(&o.addr()).or_else(of_deferred)
    };
    objects.iter().map(number).collect()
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
    DATA_PACKS.extend(regions.iter().filter_map(of_pack));
}

/// Keeps `parts` (the chain of `from`'s module `row`, `complete` when it is all of it) for later imports,
/// persistent.
fn keep_parts(from: &PackMat, row: u32, ir: bool, parts: &Parts, complete: bool) {
    // (before anybody finds them)
    DATA_PACKS.extend(parts.iter().map(|p| (p.fst().as_obj().addr(), from.number)));
    if let Some(p) = lean_obj::Persistent::of(parts) {
        KEPT.insert((from.pack.key(), row, ir), (p, complete));
    }
}

/// What's to be built of a module of a pack: how many parts of its data, and of its code.
pub struct Job {
    pub pack: Arc<Pack>,
    pub path: Arc<Path>,
    pub row: u32,
    pub parts: [usize; 2],
}

impl Job {
    /// Whether that's among what's kept ([`preloaded_parts`]).
    fn is_built(&self) -> bool {
        let has = |(ir, n)| {
            let is_enough = |(p, complete): &(lean_obj::Persistent<Parts>, bool)| {
                *complete || n <= p.get().len()
            };
            n == 0
                || KEPT.look(&(self.pack.key(), self.row, ir), |its| {
                    its.is_some_and(is_enough)
                })
        };
        [false, true].into_iter().zip(self.parts).all(has)
    }
}

/// Those of `jobs` that aren't built yet.
pub(crate) fn not_built(jobs: impl Iterator<Item = Job>) -> Vec<Job> {
    jobs.filter(|job| !job.is_built()).collect()
}

type PartKey = (Key, u32, bool);

/// spec 017 FR54, FR58: whose turn it is to build a module's parts, so that many imports that start at once over the same package pack
/// don't build them twice (and keep two of each).
static BUILDING: Turns<PartKey> = Turns::new();

/// The caller's turn to build the first `need` parts of `key`, where they aren't built and nobody is at it. (A chain kept only in part, by an import that read less of the
/// module, is claimed again, to be extended.)
fn claim(key: PartKey, need: usize) -> Option<Turn<PartKey>> {
    let is_built = || preloaded_parts(key.0, key.1, key.2, need).is_some();
    if is_built() {
        return None;
    }
    // (whoever had the turn before may have kept them since)
    BUILDING.begin(key).ok().filter(|_| !is_built())
}

/// The parts of `key` for a read of the first `limit`, waited for where another thread builds them; else whose turn it is, the caller's.
fn claim_or_wait_part(key: PartKey, limit: usize) -> Result<Parts, Turn<PartKey>> {
    let there = || preloaded_parts(key.0, key.1, key.2, limit);
    if let Some(parts) = there() {
        return Ok(parts);
    }
    // (nobody has to wait for this thread while it waits for another one: spec 003 FR33)
    slean_rt::alloc::close();
    BUILDING.there_or_turn(key, there)
}

/// spec 017 FR58, FR65: the build ahead of what `job` says, as many parts as the module has, extended from what is kept already, unless it's
/// kept that far or built by another thread meanwhile. How many parts it built.
pub fn build_ahead(job: &Job) -> Result<usize, IoError> {
    let pack = PackMat::opened(&job.path, job.pack.clone())?;
    let mut built = 0;
    for (ir, limit) in [false, true].into_iter().zip(job.parts) {
        let key = (job.pack.key(), job.row, ir);
        if limit == 0 {
            continue;
        }
        // (what another thread builds is left to it, so that imports share a large closure)
        let Some(_flight) = claim(key, limit) else {
            continue;
        };
        let from = kept_parts(key.0, key.1, key.2).map_or(0, |(p, _)| p.len());
        let parts = extend_kept(&pack, job.row, ir, limit).map_err(|e| fail(&job.path, &e))?;
        built += parts.len().saturating_sub(from);
    }
    pack.done();
    Ok(built)
}

/// Builds the parts of each of the modules `jobs` ([`build_ahead`]).
pub(crate) fn build_all_of(jobs: Vec<Job>) -> Result<(), IoError> {
    // Every `PackMat::open` for a package pack already shares the process-wide `SharedMemo`, and concurrent imports cooperate through
    // [`claim`].
    // (This thread has each package's open until the import's end: a memo goes with the last thread that has it, and
    // the rows that the next one needs would be built again.)
    // (And where its constants' terms are: whoever reads the first constant opens that, for some milliseconds, and all others who do would wait for it, each
    // at a place where another one could work.)
    let is_package = |job: &&Job| job.pack.profile == Profile::Package as u8;
    let mut opened: HashSet<Key> = HashSet::default();
    for job in jobs.iter().filter(is_package) {
        if opened.insert(job.pack.key()) {
            PackMat::opened(&job.path, job.pack.clone())?.region();
        }
    }
    let me = std::thread::current().id();
    let build = |_: &mut Helps, i: usize| {
        let built = build_ahead(&jobs[i]);
        // (an error of Lean's stays on its thread, and what it says goes on)
        let says = lean_types::externs::init::system::io_error::to_string;
        built.map_err(|e| says(e).as_str().to_owned())
    };
    let built = slean_base::desks::each_with(jobs.len(), || Helps::of(me), build);
    let all: Result<Vec<_>, String> = built.into_iter().collect();
    all.map_err(|e| crate::env::module_data::user_error(&e))?;
    Ok(())
}

/// A thread that opens packs for another one's work: they go when it's done, as it's at something else next.
struct Helps(bool, #[allow(dead_code)] slean_rt::making::Making);

impl Helps {
    /// The work is the thread `maker`'s, which keeps its own open.
    fn of(maker: std::thread::ThreadId) -> Helps {
        Helps(
            std::thread::current().id() != maker,
            slean_rt::making::making(),
        )
    }
}

impl Drop for Helps {
    fn drop(&mut self) {
        if self.0 {
            release_open();
        }
    }
}

/// The first of the tables of a snapshot's references to what waits (spec 017 FR59's marker, [`What::in_a_snapshot`]): none of them is a table of the pack. The loader makes the marker
/// again, and what it stands for is built when a read first needs that, as after an import.
const WAITS: u8 = 7;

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
    type Job<'a> = Box<dyn Fn() -> Vec<Vec<(usize, u64)>> + Send + Sync + 'a>;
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
        let n = t.0.chunks();
        let mut at = 0;
        while at < n {
            let end = (at + SPAN).min(n);
            jobs.push(Box::new(move || shared_refs(t, at..end, dep, table)));
            at = end;
        }
    }
    for (dep, k) in &kept {
        add_jobs(&mut jobs, &k.its.strs, *dep, 0);
        add_jobs(&mut jobs, &k.its.nats, *dep, 1);
        add_jobs(&mut jobs, &k.its.names, *dep, 2);
        add_jobs(&mut jobs, &k.its.levels, *dep, 3);
        add_jobs(&mut jobs, &k.its.exprs, *dep, 4);
        add_jobs(&mut jobs, &k.values, *dep, 5);
        add_jobs(&mut jobs, &k.its.consts, *dep, 6);
    }
    let parts: Vec<Vec<Vec<(usize, u64)>>> = slean_base::desks::each(jobs.len(), |i| jobs[i]());
    // Each shard's map from every job's part of it, on threads.
    let shards: Vec<slean_base::hash::table::FxHashMap<usize, u64>> =
        slean_base::desks::each(REF_SHARDS, |i| {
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
            .is_some_and(|(dep, t, _)| (dep as usize) < packs.len() && t < WAITS)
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
    // (each thread opens the packs itself)
    let me = std::thread::current().id();
    let open = || {
        let open = |p: &Option<(PathBuf, Key)>| {
            let (path, id) = p.as_ref()?;
            PackMat::open_as(path, *id)
        };
        let mats: Vec<Option<Rc<PackMat>>> = packs.iter().map(open).collect();
        (mats, Helps::of(me))
    };
    slean_base::desks::each_with(refs.len(), open, |(mats, _), i| {
        let Some((dep, table, row)) = slean_olean_abi::live::pack_ref_parts(refs[i]) else {
            return;
        };
        if let Some(Some(mat)) = mats.get(dep as usize)
            && built_row(mat, table, row).is_none()
            && let Ok(o) = build_row(mat, table, row)
        {
            // (persistent: the memo holds it)
            std::mem::forget(o);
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
/// for a deferred marker (spec 017 FR59) what it stands for.
fn snapshot_ref(addr: usize) -> Option<u64> {
    SNAPSHOT.with(|s| {
        let mut s = s.borrow_mut();
        let st = s.as_mut()?;
        if ANY_DEFERRED.load(std::sync::atomic::Ordering::Acquire) {
            let d = DEFERRED.look(&addr, |d| d.map(|d| (d.pack.key(), d.what.in_a_snapshot())));
            if let Some((id, (table, row))) = d {
                let of = |m: &Option<Rc<PackMat>>| m.as_ref().is_some_and(|m| m.pack.key() == id);
                let dep = st.packs.iter().position(of)?;
                st.markers += 1;
                return Some(slean_olean_abi::live::pack_ref(
                    u16::try_from(dep).ok()?,
                    table,
                    row,
                ));
            }
        }
        if slean_os::late::is_late(addr) {
            let (key, row) = slean_pages::Region::row_at(addr)?;
            let (table, row) = match row {
                Ref::Name(row) => (2, row),
                Ref::Level(row) => (3, row),
                Ref::Expr(row) => (4, row),
                Ref::Value(row) => (5, row),
                Ref::Scalar(_) | Ref::Str(_) | Ref::Nat(_) => return None,
            };
            let of = |m: &Option<Rc<PackMat>>| m.as_ref().is_some_and(|m| m.pack.key() == key);
            let dep = u16::try_from(st.packs.iter().position(of)?).ok()?;
            st.rows += 1;
            return Some(slean_olean_abi::live::pack_ref(dep, table, row));
        }
        if st.refs.is_none() {
            let t = std::time::Instant::now();
            // (what the maps have that wait is made of rows, too. Made as the compactor comes to them, after this, it'd be known by none, and written whole.)
            lean_obj::later::make_all();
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

/// A deferred marker, by its pack and what it stands for ([`What::in_a_snapshot`]).
type Marker = (Key, u8, u32);

/// The deferred markers a load made ([`snapshot_resolve`]): a
/// snapshot refers to one marker from each place that held it.
fn made_markers() -> &'static crate::sync::Mutex<HashMap<Marker, usize>> {
    static M: crate::sync::OnceLock<crate::sync::Mutex<HashMap<Marker, usize>>> =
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
    if table >= WAITS {
        let key = (mat.pack.key(), table, row);
        let mut made = made_markers().lock().unwrap_or_else(|e| e.into_inner());
        if let Some(&a) = made.get(&key) {
            return Ok(a);
        }
        let what = What::of_a_snapshot(&mat.pack, table, row);
        let what = what.map_err(|e| format!("{}: {e}", mat.path.display()))?;
        let [array] = &defer(&mat, &[what])[..] else {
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

/// Nobody can write any more into what was made of these packs by now (spec 003 FR33).
pub fn packs_closed(packs: &[(PathBuf, Key)]) {
    closed_of_each(packs.iter().map(|(_, id)| made_of(id)));
}

/// How many packs this thread holds open ([`PackMat::open`]'s).
pub fn open_packs() -> usize {
    OPEN.with(|o| o.borrow().len())
}

/// spec 017 FR54: drops this thread's open packs (an import that has read every part, a thread
/// building a closure ahead at its end): their memos, whose objects stay alive through the parts
/// that hold them (kept for the process's later imports), and their mappings.
pub fn release_open() {
    OPEN.with(|o| o.borrow_mut().drain().for_each(|(_, p)| p.done()));
    // (released, not forgotten: a build that failed leaves rows that nothing holds)
    DEFERRED_OPEN.with(|o| o.borrow_mut().clear());
    prune_shared_memos();
}
