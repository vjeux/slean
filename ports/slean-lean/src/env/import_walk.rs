//! `importModulesCore` (Lean/Environment.lean): which modules an import has, in which order, and what it takes of each, as one walk over the
//! modules' numbers (spec 012 FR2).
//!
//! A module has a number from when the process first meets its name, and what a pack says of it (which modules each of its parts imports, and
//! how) is read once for each version of the pack ([`Record`]). The walk goes in the order of Lean's own `go`, asks each module's file once
//! which one it is, and builds nothing of a pack on the way. What's to be built is known when it ends, and is built then, by many threads
//! where it's much ([`pack_read::build_all_of`]). Then `moduleNames`, `moduleNameMap` and what the kernel keeps are made of the walk's list, once.
//!
//! An error ends the walk where it ends Lean's, with the state that Lean's leaves. But where something can't be built, Lean's walk ended there
//! already: then it's gone once more, and each module is built where Lean reads it.
//!
//! Modules in `.olean` files are read where the walk comes to them, as Lean reads them.
//!
//! That the state is the one that Lean's walk leaves is proved in proofs/WalkOfAnImport.lean.

use crate::env::import_needs::{Asks, How, Takes};
use crate::env::module_data::{
    Said, art, code_files_of, import_artifacts_ir_parts, import_artifacts_olean_parts,
    no_object_file, read_ir_files, read_module_data_parts_own, read_parts, said_by, user_error,
};
use crate::env::pack_read::{self, Job, PartIndex, Parts};
use lean_obj::{LArray, Obj, Persistent, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compacted_region::CompactedRegionApi as _;
use lean_types::lean::environment::{
    EffectiveImport, EffectiveImportApi as _, ImportState, ImportStateApi as _, ImportedModule,
    ImportedModuleApi as _, ModuleDataApi as _, OLeanLevel,
};
use lean_types::lean::setup::{IRPhases, Import, ImportApi as _};
use lean_types::{OptionApi as _, ProdApi as _};
use slean_base::hash::table::FxHashMap;
use slean_base::mem::for_the_process;
use slean_base::names;
use slean_base::shares::Shares;
use slean_base::slots::Slots;
use slean_base::sync::{Mutex, OnceLock};
use slean_olean::prevalidate::{self, Ahead};
use slean_olean_abi::reader::WentBy;
use slean_pack::held::{Found, Held, SearchPath};
use slean_pack::raw::{Key, Pack};
use slean_pack::terms::TermTables;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};

/// A module's name, as the process has met it.
struct Named {
    kept: names::Name,
    object: OnceLock<Persistent<Name>>,
    /// What the pack says that had it last.
    record: Mutex<Option<Arc<Record>>>,
}

impl Named {
    /// The process's own object of it, which is never freed: made when somebody first asks for it.
    fn object(&self) -> Persistent<Name> {
        *self.object.get_or_init(|| {
            let object = slean_rt::alloc::persistent(|| {
                let object = lean_types::names::object(&self.kept);
                object.as_obj().mark_persistent();
                object
            });
            Persistent::of(&object).expect("it was marked")
        })
    }
}

static NAMED: Slots<OnceLock<Named>> = Slots::new();

/// The number of `name`, given to it when it has none. It's the name's for good. (In shares, spec 010 FR117: a walk over `.olean` files asks for each import that stands in one of them.)
fn number(name: &names::Name) -> u32 {
    static NUMBERS: Shares<names::Name, u32> = Shares::new();
    static GIVEN: AtomicU32 = AtomicU32::new(0);
    let new = |kept| {
        let n = GIVEN.fetch_add(1, Ordering::Relaxed);
        // (there before its number is told)
        NAMED.slot(n).get_or_init(|| Named {
            kept,
            object: OnceLock::new(),
            record: Mutex::new(None),
        });
        n
    };
    // (who has none makes one where nobody else looks for this name meanwhile)
    let give = |k: names::Name| NUMBERS.change(k.clone(), |its| *its.or_insert_with(|| new(k)));
    let known = NUMBERS.get(name);
    known.unwrap_or_else(|| for_the_process(|| give(name.for_the_process())))
}

/// The process's own object of the name `name`, which is never freed.
pub(crate) fn object_of(name: &Name) -> Persistent<Name> {
    named(number(&lean_types::names::kept(name))).object()
}

fn named(n: u32) -> &'static Named {
    let its = NAMED.get(n).and_then(OnceLock::get);
    its.expect("a number is a name's")
}

/// What a part of a module says of it.
#[derive(Clone)]
struct Says {
    is_module: bool,
    imports: Arc<[(u32, How)]>,
    /// Whether it lists a constant.
    has_constants: bool,
    /// In a pack: the list of its `extraConstNames`.
    extra: u32,
}

/// What an import has of a package's pack: its parts, which it goes through once, and the numbers of modules ([`number`]) by the rows that the pack has their names in, and
/// one more: 0 while nobody has asked. (An import of Mathlib comes to each name six times.)
struct OfPack {
    parts: Arc<PartIndex>,
    numbers: Box<[AtomicU32]>,
}

/// What a pack says of a module that's in it.
pub(crate) struct Record {
    path: Arc<Path>,
    key: Key,
    row: u32,
    /// Of each of its data parts, and of its code's.
    parts: [Vec<Says>; 2],
    /// Whether an import has the module by now: who only reads its file ahead of others ([`read_ahead`]) has not.
    is_taken: AtomicBool,
}

impl Record {
    /// What `pack`, found at `path`, says of its module `row`, whose parts are these. `number_of`: the number of the module whose name is at a row of it.
    fn read(
        path: &Path,
        pack: &Pack,
        row: u32,
        parts: &PartIndex,
        number_of: impl Fn(u32) -> Result<u32, slean_pack::raw::Error>,
    ) -> Result<Record, IoError> {
        let mut last: Option<(u32, Arc<[(u32, How)]>)> = None;
        let mut says = |p: &slean_pack::adapter::PartInfo| {
            // (a module's parts nearly always have one list)
            let imports = match &last {
                Some((row, imports)) if *row == p.imports => imports.clone(),
                _ => {
                    let of = |name, [all, exported, meta]: [bool; 3]| {
                        let how = How {
                            all,
                            exported,
                            meta,
                        };
                        Ok((number_of(name)?, how))
                    };
                    let all = slean_pack::adapter::each_import(pack, p.imports, of);
                    let imports: Arc<[_]> = all.map_err(|e| pack_read::fail(path, &e))?.into();
                    last = Some((p.imports, imports.clone()));
                    imports
                }
            };
            Ok::<_, IoError>(Says {
                is_module: p.is_module,
                imports,
                has_constants: p.consts.0 != p.consts.1,
                extra: p.extra,
            })
        };
        let [data, code] = pack_read::part_rows(parts, row);
        let data = data.map(&mut says).collect::<Result<_, _>>()?;
        let code = code.map(&mut says).collect::<Result<_, _>>()?;
        Ok(Record {
            path: path.into(),
            key: pack.key(),
            row,
            parts: [data, code],
            is_taken: AtomicBool::new(false),
        })
    }

    /// The one that the process has of the module `n`, if it's of `pack`, found at `path`.
    fn there(n: u32, path: &Path, pack: &Pack) -> Option<Arc<Record>> {
        let its = named(n).record.lock().unwrap_or_else(|e| e.into_inner());
        let is_it =
            |r: &&Arc<Record>| r.key == pack.key() && r.path.as_os_str() == path.as_os_str();
        its.as_ref().filter(is_it).cloned()
    }

    /// The process has it of the module `n` from now on.
    fn put(self, n: u32) -> Arc<Record> {
        let new = Arc::new(self);
        *named(n).record.lock().unwrap_or_else(|e| e.into_inner()) = Some(new.clone());
        new
    }

    /// What `pack`, found at `path`, says of the module `n`, whose own it is. All that an import needs of the file is read with it, and the file isn't open from then on.
    fn of_its_own(n: u32, path: &Path, pack: &Pack) -> Result<Arc<Record>, IoError> {
        if let Some(known) = Record::there(n, path, pack) {
            return Ok(known);
        }
        pack_read::is_a_module_s(path, pack)?;
        let unread = |e: &dyn std::fmt::Display| pack_read::fail(path, e);
        pack.hold().map_err(|e| unread(&e))?;
        let parts = pack_read::part_index(pack).map_err(|e| unread(&e))?;
        let names = TermTables::of(pack).map_err(|e| unread(&e))?;
        let number_of = |name| Ok(number(&names.kept_name(name)?));
        Ok(Record::read(path, pack, 0, &parts, number_of)?.put(n))
    }

    /// spec 017 FR27: whether `mainModule?` of the module, of which this is taken, is in the module system, and the imports `goRec` walks for it.
    fn main(&self, takes: Takes) -> Option<&Says> {
        let [data, code] = &self.parts;
        let public = data.get(OLeanLevel::Exported as usize);
        match takes {
            Takes { data: false, .. } => code.last(),
            Takes { all: true, .. } if public?.is_module => data.get(OLeanLevel::Private as usize),
            _ => public,
        }
    }
}

/// What the import has of a module's data, or of its code.
enum Has {
    Nothing,
    /// The parts, and what the walk goes by of the first ones (spec 017 FR27).
    Files(Parts, Said),
    /// The first `limit` parts that this pack has. It's this very pack that they're built from, whatever is at its path by then (spec 017 FR82).
    Held {
        pack: Arc<Pack>,
        record: Arc<Record>,
        limit: usize,
    },
}

impl Has {
    /// How many parts it is.
    fn len(&self, ir: bool) -> usize {
        match self {
            Has::Nothing => 0,
            Has::Files(parts, _) => parts.len(),
            Has::Held { record, limit, .. } => record.parts[usize::from(ir)].len().min(*limit),
        }
    }

    /// What part `i` says.
    fn says(&self, ir: bool, i: usize) -> Option<Says> {
        match self {
            Has::Nothing => None,
            Has::Files(parts, said) => {
                let part = parts.get(i)?;
                let by = |s: &WentBy| Says {
                    is_module: s.is_module,
                    imports: (s.imports.iter().map(|i| (number(&i.module), How::from(i))))
                        .collect(),
                    has_constants: false,
                    extra: 0,
                };
                let part = part.fst();
                Some(match said.get(i).and_then(Option::as_deref) {
                    Some(said) => by(said),
                    None => Says {
                        is_module: part.is_module(),
                        imports: numbered(part.imports()),
                        has_constants: !part.constants().is_empty(),
                        extra: 0,
                    },
                })
            }
            Has::Held { record, .. } => {
                let there = i < self.len(ir);
                there.then(|| record.parts[usize::from(ir)][i].clone())
            }
        }
    }
}

fn numbered(imports: &LArray<Import>) -> Arc<[(u32, How)]> {
    let of = |i: &Import| (number(&lean_types::names::kept(i.module())), How::from(i));
    imports.iter().map(of).collect()
}

/// A module that the walk has come to.
struct Met {
    number: u32,
    /// Its name as a statement of the file itself has it, or the state that the walk began with. Else it's the process's own ([`Named`]).
    name: Option<Name>,
    /// Whether that state had it.
    had: bool,
    takes: Takes,
    ir_phases: IRPhases,
    /// Of the first import that led to it.
    is_meta: bool,
    data: Has,
    code: Has,
    /// What `--setup` names for it, once that was looked up.
    arts: Option<Option<Obj>>,
    /// Where it was found by its name, once that was asked.
    found: Option<Rc<(PathBuf, Option<Found>)>>,
    /// The pack that holds it, once one was opened: its code comes from the one that its data came from.
    pack: Option<(Arc<Pack>, Arc<Record>)>,
    /// Whether its code lies in files of its own (`leanir`'s, of a module compiled later), whatever holds its data.
    has_code_apart: bool,
}

impl Met {
    /// Whether it's in files that no earlier process had validated ([`prevalidate::was_new`]).
    fn is_new(&self) -> bool {
        let is_new = |has: &Has| match has {
            Has::Files(parts, _) => {
                let first = parts.get(0).map(|part| part.snd().file_path().to_string());
                first.map(|f| prevalidate::was_new(f.as_str()))
            }
            Has::Nothing | Has::Held { .. } => None,
        };
        is_new(&self.data)
            .or_else(|| is_new(&self.code))
            .unwrap_or(false)
    }

    /// What of it a pack holds, of its data and then of its code (`true`): the pack, what that says of it, and how many parts are taken.
    fn held(&self) -> impl Iterator<Item = (&Arc<Pack>, &Arc<Record>, bool, usize)> {
        let both = [(&self.data, false), (&self.code, true)];
        both.into_iter().filter_map(|(has, ir)| match has {
            Has::Held {
                pack,
                record,
                limit,
            } => Some((pack, record, ir, *limit)),
            _ => None,
        })
    }

    /// That, to be built: in one piece where one pack holds both.
    fn jobs(&self) -> impl Iterator<Item = Job> {
        let mut jobs: [Option<Job>; 2] = [None, None];
        for (pack, record, ir, limit) in self.held() {
            let is_its = |job: &Job| job.pack.key() == pack.key() && job.row == record.row;
            let its = jobs.iter_mut().find(|j| j.as_ref().is_none_or(is_its));
            let job = its
                .expect("it's in two packs at most")
                .get_or_insert_with(|| Job {
                    pack: pack.clone(),
                    path: record.path.clone(),
                    row: record.row,
                    parts: [0; 2],
                });
            job.parts[usize::from(ir)] = limit;
        }
        jobs.into_iter().flatten()
    }
}

/// What `arts`, `--setup`'s map, names for the module `n`.
fn named_for(arts: &Obj, n: u32) -> Option<Obj> {
    let m = named(n).object();
    let its = crate::data::data::name_map::basic::name_map_find_q(arts, m.get());
    its.get().cloned()
}

/// No module: in [`Walk::at`].
const NONE: u32 = u32::MAX;

/// The walk of an import.
pub(crate) struct Walk<'a> {
    asks: Asks,
    /// Whether what it takes of a pack is built at once, where Lean reads it.
    at_once: bool,
    arts: &'a Obj,
    /// By a module's number, its place in `met` once it's in the closure.
    at: Vec<u32>,
    /// By a module's number, whether the walk has come to it ([`slean_olean_abi::reader::going_round`]).
    entered: Vec<bool>,
    met: Vec<Met>,
    /// How many of these a program's own state had.
    began: usize,
    /// What comes into `moduleNames`: the modules' places in `met`.
    order: Vec<u32>,
    /// The packages' packs that it read something of.
    parts: FxHashMap<Key, Arc<OfPack>>,
    /// Which one is at each path.
    packages: FxHashMap<OsString, Key>,
    /// It ended where it came to another version of a package's pack than it has modules of already: these may import others of the new one, and what both prove together may be false.
    /// So it doesn't count, and another walk follows (spec 044 FR22).
    has_two_versions: bool,
    loads: usize,
    /// The files that others validate ahead of it (spec 017 FR28).
    ahead: Ahead,
    /// The error that it ended with, if one.
    ended: Result<(), IoError>,
}

/// Reads the modules' own files that the walk from `imports` on is about to come to, on all threads that are free: those that nobody in the process has read yet, and what these import. The packs.
///
/// It does what another import of the process would that asks for the same files now. The walk asks for each file where it comes to it, all the same, and mostly finds that it's still the one that was
/// read here (proofs/MomentsOfAnImport.lean). So whatever is wrong here is the walk's to find.
fn read_ahead(imports: &[(u32, How)], above: Takes, asks: Asks, arts: &Obj) -> Vec<Arc<Pack>> {
    let below = |imports: &[(u32, How)], above: Takes| {
        let its = imports
            .iter()
            .map(move |&(n, how)| Some((n, above.below(how, asks)?)));
        its.flatten().collect::<Vec<_>>()
    };
    let is_read = |n: u32| {
        named(n)
            .record
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .is_some()
    };
    let (mut left, mut packs) = (below(imports, above), Vec::new());
    left.retain(|(n, _)| !is_read(*n));
    if left.is_empty() {
        return packs;
    }
    let dirs = crate::data::util::path::search_path_dirs();
    let dirs: Vec<PathBuf> = dirs.into_iter().map(PathBuf::from).collect();
    let arts = lean_obj::Shared::new(arts.clone());
    let read = |n: u32| {
        let its = named(n);
        let path = match named_for(arts.get(), n) {
            Some(arts) => crate::env::native_slean::setup_slean(art(&arts, 0, 0).as_ref())?,
            None => {
                let at = crate::env::fs_view::package(&dirs, its.kept.parts().next()?).ok()??;
                match slean_pack::held::module_in(
                    &crate::env::fs_view::Import,
                    &dirs[at],
                    &its.kept,
                )
                .ok()??
                {
                    Found::Held(Held::Own(path)) => path,
                    _ => return None,
                }
            }
        };
        let pack = pack_read::open_pack(&path).ok()?;
        let record = for_the_process(|| Record::of_its_own(n, &path, &pack)).ok()?;
        Some((pack, record))
    };
    // What's taken of each that was read here, and what it says.
    let mut met = FxHashMap::<u32, (Takes, Option<Arc<Record>>)>::default();
    let mut rounds = 0;
    while !left.is_empty() && slean_base::desks::is_anybody_free() {
        rounds += 1;
        let (mut new, mut next) = (Vec::new(), Vec::new());
        for (n, takes) in left {
            match met.get_mut(&n) {
                Some((had, record)) => {
                    let now = had.and(takes);
                    if std::mem::replace(had, now) != now
                        && let Some(main) = record.as_ref().and_then(|record| record.main(takes))
                    {
                        next.extend(below(&main.imports, takes));
                    }
                }
                None => {
                    met.insert(n, (takes, None));
                    if !is_read(n) {
                        new.push((n, takes));
                    }
                }
            }
        }
        let its = slean_base::desks::each(new.len(), |i| read(new[i].0));
        for ((n, takes), its) in new.into_iter().zip(its) {
            let Some((pack, record)) = its else { continue };
            if let Some(main) = record.main(takes) {
                next.extend(below(&main.imports, takes));
            }
            met.insert(n, (takes, Some(record)));
            packs.push(pack);
        }
        left = next;
    }
    slean_base::logln!(
        "env-loader",
        "walk: {} modules' own files read ahead, in {rounds} rounds",
        packs.len()
    );
    packs
}

/// What `importModulesCore imports` makes of the state `from`, and the error that it ends with, if one.
pub(crate) fn walk(
    imports: &LArray<Import>,
    above: Takes,
    asks: Asks,
    arts: &Obj,
    from: &ImportState,
) -> (Left, Result<(), IoError>) {
    // (packs are built once it's known which walk counts)
    let go = |at_once| {
        let walk = || Walk::of(imports, above, asks, arts, from, at_once);
        // (another one follows only where a build has put a package's pack there again meanwhile)
        loop {
            let walk = crate::env::fs_view::reading(walk);
            if !walk.has_two_versions {
                return walk;
            }
        }
    };
    let mut first = go(false);
    let built = first.build().is_ok(); // not a Lean exception: the walk below comes to it, or to one before it
    if built {
        return first.left();
    }
    let mut again = go(true);
    // (all that it has was built on the way)
    let built = again.build();
    let (left, ended) = again.left();
    (left, ended.and(built))
}

impl<'a> Walk<'a> {
    /// `importModulesCore imports` from the state `from`: the walk.
    fn of(
        imports: &LArray<Import>,
        above: Takes,
        asks: Asks,
        arts: &'a Obj,
        from: &ImportState,
        at_once: bool,
    ) -> Walk<'a> {
        // (both dropped after all that was handed in for the walk is over: `Walk::ahead`)
        let _record = slean_olean::valid_cache::Walk::begin();
        // (the modules' names, a few bytes each)
        let _making = slean_rt::making::making();
        struct Ends;
        impl Drop for Ends {
            fn drop(&mut self) {
                slean_olean_abi::reader::import_ended();
            }
        }
        let _ends = Ends;
        let mut walk = Walk {
            asks,
            at_once,
            arts,
            at: Vec::new(),
            entered: Vec::new(),
            met: Vec::new(),
            began: 0,
            order: Vec::new(),
            parts: FxHashMap::default(),
            packages: FxHashMap::default(),
            has_two_versions: false,
            loads: 0,
            ahead: Default::default(),
            ended: Ok(()),
        };
        walk.begin(from);
        let statements = imports;
        let imports = numbered(statements);
        // (they stay open as long as the walk may ask for them)
        let _packs = read_ahead(&imports, above, asks, arts);
        walk.ended = walk.go(&imports, above, None).and_then(|()| {
            if asks.level as u8 == OLeanLevel::Private as u8 {
                return Ok(());
            }
            let is_module = |n: u32| {
                let m = walk.at(n).map(|at| &walk.met[at as usize]);
                m.and_then(main_of).is_none_or(|says| says.is_module)
            };
            match imports.iter().find(|(n, _)| !is_module(*n)) {
                Some((n, _)) => Err(user_error(&format!(
                    "cannot import non-`module` {} from `module`",
                    named(*n).object().get()
                ))),
                None => Ok(()),
            }
        });
        for (&(n, _), i) in imports.iter().zip(statements.iter()) {
            if let Some(at) = walk.at(n) {
                let name = &mut walk.met[at as usize].name;
                name.get_or_insert_with(|| i.module().clone());
            }
        }
        // (nobody reads a file of its any more)
        drop(std::mem::take(&mut walk.ahead));
        walk
    }

    /// The modules that a program's own state has already: those of its map, which is all that Lean asks.
    fn begin(&mut self, from: &ImportState) {
        use slean_rt::containers::HashMapExt as _;
        from.module_name_map().fold((), |(), name, m| {
            let e = m.to_effective_import();
            let i = e.to_import();
            let n = number(&lean_types::names::kept(name));
            *slot(&mut self.at, n, NONE) = self.met.len() as u32;
            self.met.push(Met {
                number: n,
                name: Some(i.module().clone()),
                had: true,
                takes: Takes {
                    all: i.import_all(),
                    exported: i.is_exported(),
                    data: e.has_data(),
                    code_below: m.needs_ir_trans(),
                },
                ir_phases: e.ir_phases(),
                is_meta: i.is_meta(),
                data: Has::Files(m.parts().clone(), Vec::new()),
                code: Has::Files(m.ir_parts().clone(), Vec::new()),
                arts: None,
                found: None,
                pack: None,
                has_code_apart: false,
            });
        });
        self.began = self.met.len();
    }

    fn at(&self, n: u32) -> Option<u32> {
        let at = self.at.get(n as usize).copied();
        at.filter(|&at| at != NONE)
    }

    /// `importModulesCore.go`, `above` being taken of the module whose imports these are, the one at `of` (none: what's to be imported itself).
    fn go(&mut self, imports: &[(u32, How)], above: Takes, of: Option<u32>) -> Result<(), IoError> {
        // spec 017 FR28: where no earlier process had validated that module's files, those of the modules about to be read are handed in, to be validated ahead of
        // this walk, which then finds them recorded.
        if of.is_some_and(|at| self.met[at as usize].is_new()) {
            self.validate_ahead(imports);
        }
        let asks = self.asks;
        for &(n, how) in imports {
            slean_rt::making::breathes();
            let Some(takes) = above.below(how, asks) else {
                continue;
            };
            let ir_phases = if takes.all {
                IRPhases::All
            } else if takes.code_below {
                IRPhases::Comptime
            } else {
                IRPhases::Runtime
            };
            if let Some(at) = self.at(n) {
                self.again(at, takes, ir_phases)?;
                continue;
            }
            // (it's in the closure once its imports are)
            let entered = slot(&mut self.entered, n, false);
            if std::mem::replace(entered, true) && slean_olean_abi::reader::going_round() {
                continue;
            }
            let at = self.met.len() as u32;
            self.met.push(Met {
                number: n,
                name: None,
                had: false,
                takes,
                ir_phases,
                is_meta: how.meta,
                data: Has::Nothing,
                code: Has::Nothing,
                arts: None,
                found: None,
                pack: None,
                has_code_apart: false,
            });
            if takes.data {
                self.met[at as usize].data = self.take(at, false, takes)?;
            }
            if takes.code_at_first(asks) {
                self.met[at as usize].code = self.take(at, true, takes)?;
            }
            self.goes_by_code(at)?;
            if let Some(says) = main_of(&self.met[at as usize]) {
                self.go(&says.imports, takes, Some(at))?;
            }
            *slot(&mut self.at, n, NONE) = at;
            self.order.push(at);
        }
        Ok(())
    }

    /// The module at `at` is imported once more: its flags are raised, and with them those of all below it.
    fn again(&mut self, at: u32, takes: Takes, ir_phases: IRPhases) -> Result<(), IoError> {
        let m = &self.met[at as usize];
        let (before, now) = (m.takes, m.takes.and(takes));
        let ir_phases = if ir_phases == m.ir_phases {
            ir_phases
        } else {
            IRPhases::All
        };
        let no_data = now.data && m.data.len(false) == 0;
        let no_code = now.code_again(self.asks) && m.code.len(true) == 0;
        if now == before && ir_phases == m.ir_phases {
            // (Lean asks again for what it has nothing of, a module's code that isn't there. That changes nothing, and this walk has asked: but
            // for a module that it began with, whose files can be none that Lean would read.)
            if m.had && no_data {
                built(&self.load_data(at, now)?, false)?;
            }
            if self.met[at as usize].had && no_code {
                built(&self.load_ir(at)?, true)?;
            }
            return Ok(());
        }
        // (it stays as it was until all that it lacks is there)
        let data = match (no_data, now.all && !before.all) {
            (true, _) => Some(self.take(at, false, now)?),
            (false, true) => Some(self.whole(at)?),
            (false, false) => None,
        };
        let code = no_code.then(|| self.take(at, true, now)).transpose()?;
        // what's below it is gone through from the module as it was, with what this import of it takes
        self.goes_by_code(at)?;
        let m = &mut self.met[at as usize];
        let main = main_of(m);
        (m.takes, m.ir_phases) = (now, ir_phases);
        if let Some(data) = data {
            m.data = data;
        }
        if let Some(code) = code {
            m.code = code;
        }
        main.map_or(Ok(()), |says| self.go(&says.imports, takes, Some(at)))
    }

    /// What `--setup` names for the module at `at`.
    fn arts_of(&mut self, at: u32) -> Option<Obj> {
        let m = &mut self.met[at as usize];
        let its = m.arts.get_or_insert_with(|| named_for(self.arts, m.number));
        its.clone()
    }

    fn in_server(&self) -> bool {
        self.asks.level as u8 >= OLeanLevel::Server as u8
    }

    /// `loadData`, or `loadIR`, of the module at `at`, as much as `takes` says.
    fn take(&mut self, at: u32, ir: bool, takes: Takes) -> Result<Has, IoError> {
        self.loads += 1;
        let has = match ir {
            false => self.load_data(at, takes)?,
            true => self.load_ir(at)?,
        };
        if self.at_once {
            built(&has, ir)?;
        }
        Ok(has)
    }

    /// Where the module at `at` is by its name.
    fn found(&mut self, at: u32) -> Result<Rc<(PathBuf, Option<Found>)>, IoError> {
        let m = &mut self.met[at as usize];
        if let Some(found) = &m.found {
            return Ok(found.clone());
        }
        let found = Rc::new(pack_read::find(named(m.number).object().get())?);
        m.found = Some(found.clone());
        Ok(found)
    }

    /// The first `limit` parts of the module at `at` in the pack at `path`, at `row`, or where its name says if that's not known.
    fn in_pack(
        &mut self,
        at: u32,
        path: &Path,
        row: Option<u32>,
        limit: usize,
    ) -> Result<Has, IoError> {
        let n = self.met[at as usize].number;
        let is_it = |(_, r): &&(Arc<Pack>, Arc<Record>)| r.path.as_os_str() == path.as_os_str();
        if let Some((pack, record)) = self.met[at as usize].pack.as_ref().filter(is_it) {
            return Ok(Has::Held {
                pack: pack.clone(),
                record: record.clone(),
                limit,
            });
        }
        let pack = match row {
            Some(_) => pack_read::open_pack(path)?,
            None => pack_read::open_named(path)?,
        };
        if pack.profile == slean_pack::format::Profile::Package as u8 {
            let key = pack.key();
            let first = self.packages.get(path.as_os_str()).copied();
            if first.is_some_and(|first| first != key) {
                self.has_two_versions = true;
                let what = "replaced while it was read";
                return Err(user_error(&format!("{}: {what}", path.display())));
            }
            if first.is_none() {
                self.packages.insert(path.into(), key);
            }
        }
        let record = self.record(n, path, &pack, row)?;
        self.met[at as usize].pack = Some((pack.clone(), record.clone()));
        Ok(Has::Held {
            pack,
            record,
            limit,
        })
    }

    /// What `pack`, found at `path`, says of the module `n`, which was found at `row`, if that's known: read once.
    fn record(
        &mut self,
        n: u32,
        path: &Path,
        pack: &Arc<Pack>,
        row: Option<u32>,
    ) -> Result<Arc<Record>, IoError> {
        let is_package = pack.profile == slean_pack::format::Profile::Package as u8;
        if !is_package {
            let its = for_the_process(|| Record::of_its_own(n, path, pack))?;
            // spec 017 FR48: a module's own pack may have proofs
            if !its.is_taken.load(Ordering::Relaxed) && !its.is_taken.swap(true, Ordering::Relaxed)
            {
                crate::env::native_slean::note_held(path);
            }
            return Ok(its);
        }
        if let Some(known) = Record::there(n, path, pack) {
            return Ok(known);
        }
        let unread = |e: &dyn std::fmt::Display| pack_read::fail(path, e);
        // (in this very pack: there may be another one by now than where it was looked for)
        let row = slean_pack::held::row_at(pack, &named(n).kept, row);
        let row = row.map_err(|e| unread(&e))?.ok_or_else(|| {
            let m = named(n).object();
            user_error(&format!("{}: no module {}", path.display(), m.get()))
        })?;
        let names = TermTables::of(pack).map_err(|e| unread(&e))?;
        let of_pack = match self.parts.get(&pack.key()) {
            Some(known) => known.clone(),
            None => {
                let parts = pack_read::part_index(pack).map_err(|e| unread(&e))?;
                let numbers = (0..names.n_names).map(|_| AtomicU32::new(0)).collect();
                let new = Arc::new(OfPack { parts, numbers });
                self.parts.insert(pack.key(), new.clone());
                new
            }
        };
        let number_of = |name: u32| {
            let known = of_pack.numbers.get(name as usize);
            if let Some(n) = known.and_then(|n| n.load(Ordering::Relaxed).checked_sub(1)) {
                return Ok(n);
            }
            let n = number(&names.kept_name(name)?);
            if let Some(known) = known {
                known.store(n + 1, Ordering::Relaxed);
            }
            Ok(n)
        };
        for_the_process(|| Ok(Record::read(path, pack, row, &of_pack.parts, number_of)?.put(n)))
    }

    fn load_data(&mut self, at: u32, takes: Takes) -> Result<Has, IoError> {
        let n = self.met[at as usize].number;
        // spec 017 FR65: the parts `getData` reads: the exported part, the server's in the server, and
        // the private part only for an import of it `all` (or at the importer's private level). A pack
        // gives these alone. Of a module's own files each is opened, as `loadData` does: one that is
        // missing or no part of a module is refused, whatever the import reads of it.
        let reads = takes.parts(self.asks)[0];
        if let Some(arts) = self.arts_of(at) {
            let files = import_artifacts_olean_parts(self.in_server(), &arts);
            // spec 017 FR44: `--setup` naming the module's `.slean`: as many parts as the lists name.
            if let Some(slean) = crate::env::native_slean::setup_slean(art(&arts, 0, 0).as_ref()) {
                return self.in_pack(at, &slean, None, reads.min(files.len()));
            }
            let parts = read_module_data_parts_own(&files)?;
            let read = files.iter().zip(parts.iter()).take(reads.min(files.len()));
            let said = read.map(|(f, p)| said_by(f, p)).collect::<Result<_, _>>()?;
            return Ok(Has::Files(parts, said));
        }
        let found = self.found(at)?;
        match &found.1 {
            Some(Found::Files(_)) => {
                let olean = FilePath::mk(lean_obj::LString::new(&found.0.to_string_lossy()));
                let (parts, said) = read_parts(&olean, reads.min(3))?;
                Ok(Has::Files(parts, said))
            }
            // spec 017 DEC-9, FR54: a module in a pack, its own or its package's.
            Some(Found::Held(held)) => {
                self.in_pack(at, held.path(), Some(held.row()), reads.min(3))
            }
            Some(Found::Other(own)) => Err(pack_read::made_by_another(own)),
            None => Err(no_object_file(&found.0, named(n).object().get())),
        }
    }

    fn load_ir(&mut self, at: u32) -> Result<Has, IoError> {
        let has = if let Some(arts) = self.arts_of(at) {
            let ir = import_artifacts_ir_parts(&arts);
            if ir.is_empty() {
                return Ok(Has::Nothing);
            }
            // spec 017 FR44, FR45: the IR in the `.slean` its list names; `leanir`'s own files for a
            // module compiled later (`compiler.postponeCompile`), whatever holds its data.
            match crate::env::native_slean::setup_slean(ir.get(0)) {
                Some(slean) => self.in_pack(at, &slean, None, ir.len())?,
                None => Has::Files(read_ir_files(&ir)?, Said::new()),
            }
        } else {
            let found = self.found(at)?;
            let files = code_files_of(&found.0);
            match &found.1 {
                // spec 017 FR54, DEC-9: a module in its package's pack, which holds all of it, or in its own `.slean`, but for one whose
                // code `leanir` wrote apart.
                Some(Found::Held(held)) if matches!(held, Held::Package(..)) || files.is_none() => {
                    self.in_pack(at, held.path(), Some(held.row()), usize::MAX)?
                }
                Some(Found::Other(own)) => return Err(pack_read::made_by_another(own)),
                _ => match files {
                    Some(files) => Has::Files(read_ir_files(&files)?, Said::new()),
                    None => return Ok(Has::Nothing),
                },
            }
        };
        self.met[at as usize].has_code_apart = matches!(has, Has::Files(..));
        // spec 014 FR90: a module's code holds no constant.
        let last = has.len(true).checked_sub(1);
        let (holds, file) = match (&has, last) {
            (Has::Files(parts, _), Some(last)) => {
                let code = parts.get(last).expect("the last one");
                let file = code.snd().file_path().to_string();
                (!code.fst().constants().is_empty(), file.as_str().to_owned())
            }
            (Has::Held { record, .. }, Some(last)) => (
                record.parts[1][last].has_constants,
                record.path.to_string_lossy().into_owned(),
            ),
            _ => (false, String::new()),
        };
        match holds {
            true => Err(user_error(&format!(
                "failed to read file '{file}': the module's code holds a constant"
            ))),
            false => Ok(has),
        }
    }

    /// spec 017 FR27: asks what the walk goes by of the module at `at` where nothing is taken of its data and its code is in files ([`main_of`]).
    fn goes_by_code(&mut self, at: u32) -> Result<(), IoError> {
        let m = &mut self.met[at as usize];
        if !m.takes.data
            && let Has::Files(parts, said) = &mut m.code
            && said.is_empty()
            && let Some(code) = parts.iter().last()
        {
            said.resize(parts.len() - 1, None);
            said.push(said_by(code.snd().file_path(), code)?);
        }
        Ok(())
    }

    /// spec 017 FR82: the module at `at`, which the import has come to again, is taken as `all` now: with the parts of its data that weren't
    /// read, of the same version. (Read again from the files that were there by then, a module that a build had replaced meanwhile stood over
    /// the modules below it that the import had before.)
    fn whole(&mut self, at: u32) -> Result<Has, IoError> {
        let n = self.met[at as usize].number;
        let arts = self.arts_of(at);
        let named_parts = arts.map(|a| import_artifacts_olean_parts(self.in_server(), &a).len());
        let named_parts = named_parts.unwrap_or(usize::MAX);
        let has = match &self.met[at as usize].data {
            Has::Nothing => Has::Nothing,
            Has::Held { pack, record, .. } => Has::Held {
                pack: pack.clone(),
                record: record.clone(),
                limit: named_parts,
            },
            Has::Files(parts, said) => {
                // (one that the import began with can be a pack's)
                match pack_read::whole(named(n).object().get(), parts, named_parts)? {
                    Some(all) => Has::Files(all, Said::new()),
                    // (its own files were all read where the import came to it first)
                    None => {
                        let mut said = said.clone();
                        for part in parts.iter().skip(said.len()) {
                            said.push(said_by(part.snd().file_path(), part)?);
                        }
                        Has::Files(parts.clone(), said)
                    }
                }
            }
        };
        if self.at_once {
            built(&has, false)?;
        }
        Ok(has)
    }

    /// spec 017 FR28: hands in the region files of the modules that `imports` names and the walk hasn't come to.
    fn validate_ahead(&self, imports: &[(u32, How)]) {
        let finder = || {
            let dirs = crate::data::util::path::search_path_dirs();
            let path = SearchPath::new(&slean_pack::held::Now, dirs);
            move |m: &names::Name| path.module(m).ok()??.files()
        };
        let new = imports.iter().filter(|(n, _)| self.at(*n).is_none());
        let chains = new.flat_map(|(n, _)| {
            let m = named(*n).object();
            crate::env::module_data::part_chains(
                m.get(),
                named_for(self.arts, *n),
                self.in_server(),
            )
        });
        self.ahead.submit(chains.collect(), finder);
    }

    /// Builds what packs hold of the modules and isn't built yet. (Which one of those comes first that can't be isn't known here.)
    fn build(&mut self) -> Result<(), IoError> {
        let t0 = std::time::Instant::now();
        let jobs = pack_read::not_built(self.met.iter().flat_map(Met::jobs));
        let n = jobs.len();
        pack_read::build_all_of(jobs)?;
        let held = self.met.iter().flat_map(Met::held);
        let mut kept =
            pack_read::kept_all(held.map(|(pack, record, ir, limit)| {
                (&*record.path, pack.key(), record.row, ir, limit)
            }))
            .into_iter();
        for m in &mut self.met {
            for (has, ir) in [(&mut m.data, false), (&mut m.code, true)] {
                let Has::Held {
                    pack,
                    record,
                    limit,
                } = &*has
                else {
                    continue;
                };
                // (none: another import builds it, and this one waits for that)
                let parts = match kept.next().expect("one for each that a pack holds") {
                    Some(parts) => parts,
                    None => pack_read::parts_of(pack, &record.path, record.row, ir, *limit)?,
                };
                *has = Has::Files(parts, Said::new());
            }
        }
        slean_base::logln!(
            "env-loader",
            "walk: {} modules, {} loads, {n} built in {} us",
            self.order.len(),
            self.loads,
            t0.elapsed().as_micros()
        );
        Ok(())
    }

    /// The modules that it has come to, with what is built of them, and the error that it ended with, if one.
    fn left(mut self) -> (Left, Result<(), IoError>) {
        let ended = std::mem::replace(&mut self.ended, Ok(()));
        let whole = |&at: &u32| {
            // (one that files import in a circle can be there twice: Lean has it so, both times as it was last)
            let m = &self.met[self.at(self.met[at as usize].number).unwrap_or(at) as usize];
            let parts = |has: &Has| match has {
                Has::Files(parts, _) => parts.clone(),
                Has::Nothing | Has::Held { .. } => LArray::new(),
            };
            let (n, t) = (named(m.number), m.takes);
            let object = n.object();
            let name = m.name.clone().unwrap_or_else(|| object.to_owned());
            let import = Import::mk(name, t.all, t.exported, m.is_meta);
            let import = EffectiveImport::mk(import, m.ir_phases, t.data);
            Whole {
                name: n.kept.clone(),
                object,
                module: ImportedModule::mk(import, parts(&m.data), parts(&m.code), t.code_below),
                // (whose data's file knows nothing of functions that lie apart from it)
                held: m.pack.clone().filter(|_| !m.has_code_apart),
            }
        };
        let left = Left {
            had: (0..self.began as u32).map(|at| whole(&at)).collect(),
            came: self.order.iter().map(whole).collect(),
        };
        // (another import may have made some of the names, and be in the middle of making more: spec 003 FR33)
        slean_rt::making::closed_of(slean_rt::making::Of::NO_FILE);
        (left, ended)
    }
}

/// That what a pack holds of `has`, a module's data or with `ir` its code, can be built.
fn built(has: &Has, ir: bool) -> Result<(), IoError> {
    if let Has::Held {
        pack,
        record,
        limit,
    } = has
    {
        pack_read::parts_of(pack, &record.path, record.row, ir, *limit)?;
    }
    Ok(())
}

/// What a walk leaves.
pub(crate) struct Left {
    /// The modules that it began with, as they are now.
    had: Vec<Whole>,
    /// Those that came into `moduleNames`, in that order.
    pub(crate) came: Vec<Whole>,
}

/// A module of an import, with all its parts.
pub(crate) struct Whole {
    pub(crate) name: names::Name,
    pub(crate) object: Persistent<Name>,
    pub(crate) module: ImportedModule,
    /// The pack that holds all of it, and what that says of it.
    held: Option<(Arc<Pack>, Arc<Record>)>,
}

impl Whole {
    /// Where it is, for who finds its constants by their names, and what an import has of it: with an importing `module`, which shows some of them, or without one.
    pub(crate) fn by_name(
        &self,
        is_module: bool,
    ) -> Option<crate::env::pack_read::by_name::Module> {
        use slean_pack::together::Functions;
        let (pack, its) = self.held.as_ref()?;
        let levels = crate::env::module_data::levels_of(&self.module, is_module);
        let main = crate::env::module_data::main_module(&self.module)?;
        let functions = match (main.is_module(), levels[0]) {
            (false, _) => Functions::Others,
            (true, Some(level)) if self.module.ir_parts().is_empty() => {
                Functions::Listed(its.parts[0].get(usize::from(level))?.extra)
            }
            (true, _) => Functions::All,
        };
        Some(crate::env::pack_read::by_name::Module {
            name: number(&self.name),
            path: its.path.clone(),
            pack: pack.clone(),
            row: its.row,
            levels,
            functions,
        })
    }
}

/// The state that Lean's walk leaves, which began with `from`. Lean puts a module into the map where it comes into `moduleNames`, and again, in
/// its place there, where its flags are raised. So each is put there once, as it was last.
pub(crate) fn state(from: ImportState, left: &Left) -> ImportState {
    use slean_rt::containers::HashMapExt as _;
    let (mut map, mut names) = (from.module_name_map().clone(), from.module_names().clone());
    drop(from);
    for m in left.had.iter().chain(&left.came) {
        map = map.insert(m.object.to_owned(), m.module.clone());
    }
    for m in &left.came {
        names = names.push(m.object.to_owned());
    }
    ImportState::mk(map, names)
}

/// spec 017 FR27: whether `m`'s `mainModule?` is in the module system, and the imports `goRec` walks for it.
fn main_of(m: &Met) -> Option<Says> {
    if !m.takes.data {
        return m.code.says(true, m.code.len(true).checked_sub(1)?);
    }
    // `mainModule?` = `getData? (if importAll then .private else .exported)`, whose level is
    // `.exported` outside the module system: the part at that index, if there is one.
    let public = m.data.says(false, OLeanLevel::Exported as usize)?;
    if public.is_module && m.takes.all {
        return m.data.says(false, OLeanLevel::Private as usize);
    }
    Some(public)
}

/// `all[n]`, `all` made as long as it takes with `none`.
fn slot<T: Clone>(all: &mut Vec<T>, n: u32, none: T) -> &mut T {
    let n = n as usize;
    if n >= all.len() {
        all.resize((n + 1).next_power_of_two(), none);
    }
    &mut all[n]
}
