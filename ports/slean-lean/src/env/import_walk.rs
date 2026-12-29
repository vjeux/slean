//! `importModulesCore` (Lean/Environment.lean): which modules an import has, in which order, and what it takes of each, as one walk over the modules' numbers (spec 012 FR2).
//!
//! A module has a number from when the process first meets its name, and what a pack says of it (which modules each of its parts imports, and how) is read once for each
//! version of the pack ([`Record`]). The walk goes in the order of Lean's own `go`, asks each module's file once which one it is, and builds nothing of a pack on the way.
//! What's to be built is known when it ends, and is built then, by many threads where it's much ([`pack_read::build_all_of`]). Then `moduleNames`, `moduleNameMap` and what
//! the kernel keeps are made of the walk's list, once. Who has nothing else to do reads the modules' files ahead of the walk, as the walk would ([`Reads::ahead`]). That counts
//! if an import that began once it's over would find the same ([`Walk::is_as_now`]): so it was where the walk came there.
//!
//! An error ends the walk where it ends Lean's, with the state that Lean's leaves. But where something can't be built, Lean's walk ended there already: then it's gone once
//! more, and each module is built where Lean reads it. That the state is the one that Lean's walk leaves is proved in proofs/WalkOfAnImport.lean.

use crate::env::import_needs::{Asks, How, Takes};
use crate::env::module_data::{
    Said, art, code_files_of, import_artifacts_ir_parts, import_artifacts_olean_parts, imported,
    no_object_file, read_ir_files, read_module_data_parts_own, read_parts, said_by, user_error,
};
use crate::env::pack_read::{self, Job, PartIndex, Parts};
use lean_obj::{LArray, Obj, Persistent, Shared, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compacted_region::{CompactedRegion, CompactedRegionApi as _};
use lean_types::lean::environment::{
    EffectiveImport, EffectiveImportApi as _, ImportState, ImportStateApi as _, ImportedModule,
    ImportedModuleApi as _, ModuleDataApi as _, OLeanLevel,
};
use lean_types::lean::setup::{IRPhases, Import, ImportApi as _};
use lean_types::{OptionApi as _, ProdApi as _};
use slean_base::ahead::{Ahead, Things};
use slean_base::desks;
use slean_base::hash::table::FxHashMap;
use slean_base::names;
use slean_base::shares::Shares;
use slean_base::slots::Slots;
use slean_base::sync::{Mutex, OnceLock, lock};
use slean_leanobj::abi;
use slean_olean_abi::reader::WentBy;
use slean_pack::held::{Found, Held};
use slean_pack::raw::{Key, Pack};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};

/// A module's name, as the process has met it.
struct Named {
    kept: names::Name,
    object: Persistent<Name>,
    /// What the pack says that had it last.
    record: Mutex<Option<Arc<Record>>>,
}

static NAMED: Slots<OnceLock<Named>> = Slots::new();

/// The number of `name`, given to it when it has none. It's the name's for good. (In shares, spec 010 FR117: a walk over `.olean` files asks for each import that stands in one of them.)
fn number(name: &names::Name) -> u32 {
    static NUMBERS: Shares<names::Name, u32> = Shares::new();
    static GIVEN: AtomicU32 = AtomicU32::new(0);
    let new = || {
        let n = GIVEN.fetch_add(1, Ordering::Relaxed);
        let object = slean_rt::alloc::persistent(|| lean_types::names::object(name));
        object.as_obj().mark_persistent();
        let object = Persistent::of(&object).expect("it was marked");
        // (there before its number is told)
        NAMED.slot(n).get_or_init(|| Named {
            kept: name.clone(),
            object,
            record: Mutex::new(None),
        });
        n
    };
    // (who has none makes one where nobody else looks for this name meanwhile)
    let give = || NUMBERS.change(name.clone(), |its| *its.or_insert_with(new));
    NUMBERS.get(name).unwrap_or_else(give)
}

/// The process's own object of the name `name`, which is never freed.
pub(crate) fn object_of(name: &Name) -> Persistent<Name> {
    named(number(&lean_types::names::kept(name))).object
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
}

/// What a pack says of a module that's in it.
struct Record {
    path: Arc<Path>,
    key: Key,
    row: u32,
    /// Of each of its data parts, and of its code's.
    parts: [Vec<Says>; 2],
}

/// The parts of a module that lie in files, or were built.
struct Files {
    parts: Shared<Parts>,
    /// What the walk goes by of the first ones (spec 017 FR27).
    said: Said,
    /// What each says, once that was asked.
    says: Vec<OnceLock<Says>>,
}

/// What the import has of a module's data, or of its code.
#[derive(Clone, Default)]
enum Has {
    #[default]
    Nothing,
    Files(Arc<Files>),
    Held(InPack),
}

/// The first `limit` parts that a pack has. It's this very pack that they're built from, whatever is at its path by then (spec 017 FR82).
#[derive(Clone)]
struct InPack {
    pack: Arc<Pack>,
    record: Arc<Record>,
    limit: usize,
}

impl InPack {
    fn built(&self, ir: bool) -> Result<Parts, IoError> {
        let record = &self.record;
        pack_read::parts_of(&self.pack, &record.path, record.row, ir, self.limit)
    }
}

impl Has {
    fn files(parts: Parts, said: Said) -> Has {
        let says = (0..parts.len()).map(|_| OnceLock::new()).collect();
        let parts = Shared::new(parts);
        Has::Files(Arc::new(Files { parts, said, says }))
    }

    /// Whether an import that began now would find the same files.
    fn is_as_now(&self) -> bool {
        let is_it = |part: &lean_types::Prod<_, CompactedRegion>| {
            let (path, root) = (part.snd().file_path().to_string(), part.snd().root());
            let (path, root) = (path.as_str(), Value::as_obj(root));
            // (`leanir`'s own pack)
            let is_pack = || {
                let was = pack_read::packs_read(&[root])[0];
                was.is_some() && pack_read::pack_id(path.as_ref()) == was
            };
            slean_olean_abi::reader::is_still_at(path, root.addr()).unwrap_or_else(is_pack)
        };
        match self {
            Has::Nothing => true,
            Has::Files(files) => files.parts.get().iter().all(is_it),
            Has::Held(its) => pack_read::pack_id(&its.record.path) == Some(its.pack.key()),
        }
    }

    /// How many parts it is.
    fn len(&self, ir: bool) -> usize {
        match self {
            Has::Nothing => 0,
            Has::Files(files) => files.says.len(),
            Has::Held(its) => its.record.parts[usize::from(ir)].len().min(its.limit),
        }
    }

    /// What part `i` says.
    fn says(&self, ir: bool, i: usize) -> Option<Says> {
        match self {
            Has::Nothing => None,
            Has::Files(files) => {
                let part = files.parts.get().get(i)?.fst();
                let said = || match files.said.get(i).and_then(Option::as_deref) {
                    Some(WentBy { is_module, imports }) => Says {
                        is_module: *is_module,
                        imports: numbered(imports.iter().cloned()),
                        has_constants: false,
                    },
                    None => Says {
                        is_module: part.is_module(),
                        imports: numbered(part.imports().iter().map(imported)),
                        has_constants: !part.constants().is_empty(),
                    },
                };
                Some(files.says[i].get_or_init(said).clone())
            }
            Has::Held(its) => {
                let there = i < self.len(ir);
                there.then(|| its.record.parts[usize::from(ir)][i].clone())
            }
        }
    }
}

fn numbered(imports: impl Iterator<Item = (names::Name, [bool; 3])>) -> Arc<[(u32, How)]> {
    imports.map(|(m, how)| (number(&m), how.into())).collect()
}

/// A module that the walk has come to.
struct Met {
    number: u32,
    /// Its name as a statement of the file itself has it, or the state that the walk began with. Else it's the process's own ([`Named`]).
    name: Option<Name>,
    takes: Takes,
    ir_phases: IRPhases,
    /// Of the first import that led to it.
    is_meta: bool,
    its: Its,
}

/// What the import has of a module, and where that is, as far as it was asked.
#[derive(Clone, Default)]
struct Its {
    data: Has,
    code: Has,
    /// What `--setup` names for it, once that was looked up.
    arts: Option<Option<Shared<Obj>>>,
    /// Where it was found by its name, once that was asked.
    found: Option<Arc<(PathBuf, Option<Found>)>>,
    /// The pack that holds it, once one was opened: its code comes from the one that its data came from.
    pack: Option<InPack>,
}

impl Its {
    /// spec 017 FR27: whether `mainModule?` of a module of which `takes` was taken is in the module system, and the imports `goRec` walks for it.
    fn main(&self, takes: Takes) -> Option<Says> {
        if !takes.data {
            return self.code.says(true, self.code.len(true).checked_sub(1)?);
        }
        // `mainModule?` = `getData? (if importAll then .private else .exported)`, whose level is
        // `.exported` outside the module system: the part at that index, if there is one.
        let public = self.data.says(false, OLeanLevel::Exported as usize)?;
        if public.is_module && takes.all {
            return self.data.says(false, OLeanLevel::Private as usize);
        }
        Some(public)
    }

    /// What of it a pack holds, of its data and then of its code (`true`).
    fn held(&self) -> impl Iterator<Item = (&InPack, bool)> {
        let both = [(&self.data, false), (&self.code, true)];
        both.into_iter().filter_map(|(has, ir)| match has {
            Has::Held(its) => Some((its, ir)),
            _ => None,
        })
    }

    /// That, to be built: in one piece where one pack holds both.
    fn jobs(&self) -> impl Iterator<Item = Job> {
        let mut jobs: [Option<Job>; 2] = [None, None];
        for (held, ir) in self.held() {
            let (pack, record) = (&held.pack, &held.record);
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
            job.parts[usize::from(ir)] = held.limit;
        }
        jobs.into_iter().flatten()
    }
}

/// No module: in [`Walk::at`].
const NONE: u32 = u32::MAX;

/// The walk of an import.
pub(crate) struct Walk {
    asks: Asks,
    /// Whether what it takes of a pack is built at once, where Lean reads it.
    at_once: bool,
    reads: Arc<Reads>,
    /// The modules that others read ahead of it, each with what was to be taken of it. `None`: something is wrong with it, and that's the walk's to find.
    ahead: Ahead<Option<(Takes, Its)>>,
    /// By a module's number, its place in `met` once it's in the closure.
    at: Vec<u32>,
    /// By a module's number, whether the walk has come to it ([`slean_olean_abi::reader::going_round`]).
    entered: Vec<bool>,
    met: Vec<Met>,
    /// How many of these a program's own state had.
    began: usize,
    /// What comes into `moduleNames`: the modules' places in `met`.
    order: Vec<u32>,
    /// The error that it ended with, if one.
    ended: Result<(), IoError>,
}

/// What `importModulesCore imports` makes of the state `from`, and the error that it ends with, if one.
pub(crate) fn walk(
    imports: &LArray<Import>,
    above: Takes,
    asks: Asks,
    arts: &Obj,
    from: &ImportState,
) -> (Left, Result<(), IoError>) {
    let of = |is_alone, at_once| Walk::of(imports, above, asks, arts, from, is_alone, at_once);
    // (another one follows only where a build has put a package's pack there again meanwhile)
    let alone = |at_once| loop {
        let since = crate::env::fs_view::epoch().unwrap_or(0);
        let walk = slean_olean_abi::reader::reading_once(since, || of(true, at_once));
        if !walk.reads.has_two_versions() {
            return walk;
        }
    };
    // (whether others have read something for the walk that counts, before it came there. If not, it has read everything itself: `Things::get`)
    let mut was_helped = false;
    let mut first = crate::env::fs_view::reading(|| {
        let walk = of(false, false);
        was_helped = walk.ahead.is_any();
        walk
    });
    if first.reads.has_two_versions() || was_helped && !first.is_as_now() {
        // (a build has put a module there, maybe between the two)
        crate::env::fs_view::begin_again();
        first = alone(false);
    }
    // (packs are built once it's known which walk counts)
    let built = first.build().is_ok(); // not a Lean exception: the walk below comes to it, or to one before it
    if built {
        return first.left();
    }
    let mut again = alone(true);
    // (all that it has was built on the way)
    let built = again.build();
    let (left, ended) = again.left();
    (left, ended.and(built))
}

impl Walk {
    /// `importModulesCore imports` from the state `from`: the walk, ahead of which others read what they can, unless it `is_alone`.
    fn of(
        imports: &LArray<Import>,
        above: Takes,
        asks: Asks,
        arts: &Obj,
        from: &ImportState,
        is_alone: bool,
        at_once: bool,
    ) -> Walk {
        // (both dropped after all that was handed in for the walk is over: `Walk::ahead`)
        let _record = slean_olean::valid_cache::Walk::begin();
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
            reads: Arc::new(Reads {
                asks,
                arts: Shared::new(arts.clone()),
                since: crate::env::fs_view::epoch().filter(|_| !is_alone),
                parts: Mutex::default(),
                packages: Mutex::default(),
                has_two_versions: AtomicBool::new(false),
            }),
            ahead: Ahead::new(slean_olean::archive::is_crowded),
            at: Vec::new(),
            entered: Vec::new(),
            met: Vec::new(),
            began: 0,
            order: Vec::new(),
            ended: Ok(()),
        };
        walk.begin(from);
        let statements = imports;
        let imports = numbered(statements.iter().map(imported));
        walk.ended = walk.go(&imports, above).and_then(|()| {
            if asks.level as u8 == OLeanLevel::Private as u8 {
                return Ok(());
            }
            let is_module = |n: u32| {
                let m = walk.at(n).map(|at| &walk.met[at as usize]);
                m.and_then(|m| m.its.main(m.takes))
                    .is_none_or(|says| says.is_module)
            };
            match imports.iter().find(|(n, _)| !is_module(*n)) {
                Some((n, _)) => Err(user_error(&format!(
                    "cannot import non-`module` {} from `module`",
                    named(*n).object.get()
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
        walk.ahead.ends();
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
                takes: Takes {
                    all: i.import_all(),
                    exported: i.is_exported(),
                    data: e.has_data(),
                    code_below: m.needs_ir_trans(),
                },
                ir_phases: e.ir_phases(),
                is_meta: i.is_meta(),
                its: Its {
                    data: Has::files(m.parts().clone(), Vec::new()),
                    code: Has::files(m.ir_parts().clone(), Vec::new()),
                    ..Its::default()
                },
            });
        });
        self.began = self.met.len();
    }

    fn at(&self, n: u32) -> Option<u32> {
        let at = self.at.get(n as usize).copied();
        at.filter(|&at| at != NONE)
    }

    /// `importModulesCore.go`, `above` being taken of the module whose imports these are.
    fn go(&mut self, imports: &[(u32, How)], above: Takes) -> Result<(), IoError> {
        self.reads.ahead(&self.ahead, imports, above);
        let asks = self.asks;
        for &(n, how) in imports {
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
            let is_it = |ahead: &(Takes, Its)| ahead.0.parts(asks) == takes.parts(asks);
            let is_it = |ahead: &Option<_>| ahead.as_ref().is_some_and(is_it);
            let ahead = self.ahead.get(n, is_it).and_then(Option::as_ref);
            let ahead = ahead.map(|(_, its)| its.clone());
            let is_new = ahead.is_none();
            self.met.push(Met {
                number: n,
                name: None,
                takes,
                ir_phases,
                is_meta: how.meta,
                its: ahead.unwrap_or_default(),
            });
            let m = &mut self.met[at as usize];
            if is_new {
                self.reads.reads(n, takes, self.at_once, &mut m.its)?;
            }
            if let Some(says) = m.its.main(takes) {
                self.go(&says.imports, takes)?;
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
        let is_same = ir_phases == m.ir_phases;
        let ir_phases = if is_same { ir_phases } else { IRPhases::All };
        let no_data = now.data && m.its.data.len(false) == 0;
        let not_all = now.all && !before.all && m.its.data.len(false) != 0;
        let no_code = now.code_again(self.asks) && m.its.code.len(true) == 0;
        let (n, had) = (m.number, (at as usize) < self.began);
        if now == before && ir_phases == m.ir_phases {
            // (Lean asks again for what it has nothing of, a module's code that isn't there. That changes nothing, and this walk has asked: but
            // for a module that it began with, whose files can be none that Lean would read.)
            let m = &mut self.met[at as usize];
            if had && no_data {
                built(&self.reads.data(n, &mut m.its, now)?, false)?;
            }
            if had && no_code {
                built(&self.reads.code(n, &mut m.its, now)?, true)?;
            }
            return Ok(());
        }
        // (it stays as it was until all that it lacks is there)
        let mut its = m.its.clone();
        if no_data {
            its.data = self.reads.data(n, &mut its, now)?;
        } else if not_all {
            its.data = self.reads.whole(n, &mut its)?;
        }
        if self.at_once {
            built(&its.data, false)?;
        }
        if no_code {
            its.code = self.reads.code(n, &mut its, now)?;
        }
        if self.at_once {
            built(&its.code, true)?;
        }
        // what's below it is gone through from the module as it was, with what this import of it takes
        let m = &mut self.met[at as usize];
        if had && !m.takes.data {
            m.its.code = goes_by(&m.its.code)?;
        }
        let main = m.its.main(m.takes);
        (m.takes, m.ir_phases, m.its) = (now, ir_phases, its);
        main.map_or(Ok(()), |says| self.go(&says.imports, takes))
    }

    /// spec 017 FR28: whether an import that begins now, when the walk is over, finds each of its modules where this one did, and the same files there. Then whatever anybody has asked of
    /// them since this one began, it was so when the walk came there.
    fn is_as_now(&self) -> bool {
        crate::env::fs_view::begin_again();
        let (reads, heartbeats) = (&self.reads, abi::heartbeats());
        let all = Vec::from_iter(self.met.iter().map(|m| (m.number, m.takes, &m.its)));
        let is = desks::each(all.len(), |i| reads.is_as_now(all[i]));
        // (which only an import has that others helped)
        abi::set_heartbeats(heartbeats);
        is.into_iter().all(|is| is)
    }

    /// Builds what packs hold of the modules and isn't built yet. (Which one of those comes first that can't be isn't known here.)
    fn build(&mut self) -> Result<(), IoError> {
        let t0 = std::time::Instant::now();
        let its = || self.met.iter().map(|m| &m.its);
        let jobs = pack_read::not_built(its().flat_map(Its::jobs));
        let n = jobs.len();
        pack_read::build_all_of(jobs)?;
        let held = its().flat_map(Its::held);
        let held = held.map(|(h, ir)| (&*h.record.path, h.pack.key(), h.record.row, ir, h.limit));
        let mut kept = pack_read::kept_all(held).into_iter();
        for m in &mut self.met {
            for (has, ir) in [(&mut m.its.data, false), (&mut m.its.code, true)] {
                if let Has::Held(its) = &*has {
                    // (none: another import builds it, and this one waits for that)
                    let kept = kept.next().expect("one for each that a pack holds");
                    *has = Has::files(kept.map_or_else(|| its.built(ir), Ok)?, Said::new());
                }
            }
        }
        slean_base::logln!(
            "env-loader",
            "walk: {} modules, {n} built in {} us",
            self.order.len(),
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
                Has::Files(files) => files.parts.get().clone(),
                Has::Nothing | Has::Held(_) => LArray::new(),
            };
            let (n, t) = (named(m.number), m.takes);
            let name = m.name.clone().unwrap_or_else(|| n.object.to_owned());
            let import = Import::mk(name, t.all, t.exported, m.is_meta);
            let import = EffectiveImport::mk(import, m.ir_phases, t.data);
            Whole {
                name: n.kept.clone(),
                object: n.object,
                module: ImportedModule::mk(
                    import,
                    parts(&m.its.data),
                    parts(&m.its.code),
                    t.code_below,
                ),
            }
        };
        let left = Left {
            had: (0..self.began as u32).map(|at| whole(&at)).collect(),
            came: self.order.iter().map(whole).collect(),
        };
        (left, ended)
    }
}

/// Finds the modules of one import and reads them, on any thread.
struct Reads {
    asks: Asks,
    /// `--setup`'s map.
    arts: Shared<Obj>,
    /// When the import began ([`crate::env::fs_view::epoch`]).
    since: Option<u64>,
    /// The packages' packs that it read something of, each with its parts, which it goes through once.
    parts: Mutex<FxHashMap<Key, Arc<PartIndex>>>,
    /// Which one is at each path.
    packages: Mutex<FxHashMap<OsString, Key>>,
    /// Somebody came to another version of a package's pack than the import has modules of already: these may import others of the new one, and what both prove together may be false.
    /// So the walk doesn't count, and another one follows (spec 044 FR22).
    has_two_versions: AtomicBool,
}

impl Reads {
    fn has_two_versions(&self) -> bool {
        self.has_two_versions.load(Ordering::Acquire)
    }

    /// What `--setup` names for the module `n`.
    fn arts_of(&self, n: u32, its: &mut Its) -> Option<Obj> {
        use crate::data::data::name_map::basic::name_map_find_q as find;
        let named = || find(self.arts.get(), named(n).object.get()).get().cloned();
        let named = its.arts.get_or_insert_with(|| named().map(Shared::new));
        named.as_ref().map(|arts| arts.get().clone())
    }

    fn in_server(&self) -> bool {
        self.asks.level as u8 >= OLeanLevel::Server as u8
    }

    /// Where the module `n` is by its name.
    fn found(&self, n: u32, its: &mut Its) -> Result<Arc<(PathBuf, Option<Found>)>, IoError> {
        if its.found.is_none() {
            its.found = Some(Arc::new(pack_read::find(named(n).object.get())?));
        }
        Ok(its.found.clone().expect("it was just found"))
    }

    /// The first `limit` parts of the module `n` in the pack at `path`, at `row`, or where its name says if that's not known.
    fn in_pack(
        &self,
        n: u32,
        its: &mut Its,
        path: &Path,
        row: Option<u32>,
        limit: usize,
    ) -> Result<Has, IoError> {
        let is_it = |held: &&InPack| held.record.path.as_os_str() == path.as_os_str();
        if let Some(held) = its.pack.as_ref().filter(is_it) {
            let held = held.clone();
            return Ok(Has::Held(InPack { limit, ..held }));
        }
        let pack = match row {
            Some(_) => pack_read::open_pack(path)?,
            None => pack_read::open_named(path)?,
        };
        if pack.profile == slean_pack::format::Profile::Package as u8 {
            let (at, key) = (OsString::from(path), pack.key());
            if *lock(&self.packages).entry(at).or_insert(key) != key {
                self.has_two_versions.store(true, Ordering::Release);
                let what = "replaced while it was read";
                return Err(user_error(&format!("{}: {what}", path.display())));
            }
        }
        let record = self.record(n, path, &pack, row)?;
        let held = InPack {
            pack,
            record,
            limit,
        };
        its.pack = Some(held.clone());
        Ok(Has::Held(held))
    }

    /// What `pack`, found at `path`, says of the module `n`, which was found at `row`, if that's known: read once.
    fn record(
        &self,
        n: u32,
        path: &Path,
        pack: &Arc<Pack>,
        row: Option<u32>,
    ) -> Result<Arc<Record>, IoError> {
        let its = &named(n).record;
        let known = lock(its).clone();
        let is_it = |r: &Arc<Record>| r.key == pack.key() && r.path.as_os_str() == path.as_os_str();
        if let Some(known) = known.filter(is_it) {
            return Ok(known);
        }
        // (in this very pack: there may be another one by now than where it was looked for)
        let row = match pack.profile == slean_pack::format::Profile::Package as u8 {
            true => slean_pack::held::row_at(pack, &named(n).kept, row).ok_or_else(|| {
                let m = named(n).object.get();
                user_error(&format!("{}: no module {m}", path.display()))
            })?,
            false => pack_read::is_a_module_s(path, pack).map(|()| 0)?,
        };
        let mut last: Option<(u32, Arc<[(u32, How)]>)> = None;
        let mut says = |p: &slean_pack::adapter::PartInfo| {
            // (a module's parts nearly always have one list)
            let imports = match &last {
                Some((row, imports)) if *row == p.imports => imports.clone(),
                _ => {
                    let all = slean_pack::adapter::imports_in(pack, p.imports)
                        .map_err(|e| pack_read::fail(path, &e))?;
                    let imports = numbered(all.into_iter());
                    last = Some((p.imports, imports.clone()));
                    imports
                }
            };
            Ok::<_, IoError>(Says {
                is_module: p.is_module,
                imports,
                has_constants: p.consts.0 != p.consts.1,
            })
        };
        let is_package = pack.profile == slean_pack::format::Profile::Package as u8;
        let known = lock(&self.parts).get(&pack.key()).cloned();
        let parts = match known {
            Some(parts) => parts,
            None => pack_read::part_index(pack).map_err(|e| pack_read::fail(path, &e))?,
        };
        if is_package {
            lock(&self.parts).insert(pack.key(), parts.clone());
        }
        let [data, code] = pack_read::part_rows(&parts, row);
        let data = data.iter().map(&mut says).collect::<Result<_, _>>()?;
        let code = code.iter().map(&mut says).collect::<Result<_, _>>()?;
        let new = Arc::new(Record {
            path: path.into(),
            key: pack.key(),
            row,
            parts: [data, code],
        });
        // spec 017 FR48: a module's own pack may have proofs
        if !is_package {
            crate::env::native_slean::note_held(path);
        }
        *lock(its) = Some(new.clone());
        Ok(new)
    }

    /// `loadData` of the module `n`, as much as `takes` says.
    fn data(&self, n: u32, its: &mut Its, takes: Takes) -> Result<Has, IoError> {
        // spec 017 FR65: the parts `getData` reads: the exported part, the server's in the server, and
        // the private part only for an import of it `all` (or at the importer's private level). A pack
        // gives these alone. Of a module's own files each is opened, as `loadData` does: one that is
        // missing or no part of a module is refused, whatever the import reads of it.
        let reads = takes.parts(self.asks)[0];
        if let Some(arts) = self.arts_of(n, its) {
            let files = import_artifacts_olean_parts(self.in_server(), &arts);
            // spec 017 FR44: `--setup` naming the module's `.slean`: as many parts as the lists name.
            if let Some(slean) = crate::env::native_slean::setup_slean(art(&arts, 0, 0).as_ref()) {
                return self.in_pack(n, its, &slean, None, reads.min(files.len()));
            }
            let parts = read_module_data_parts_own(&files)?;
            let read = files.iter().zip(parts.iter()).take(reads.min(files.len()));
            let said = read.map(|(f, p)| said_by(f, p)).collect::<Result<_, _>>()?;
            return Ok(Has::files(parts, said));
        }
        let found = self.found(n, its)?;
        match &found.1 {
            Some(Found::Files(_)) => {
                let olean = FilePath::mk(lean_obj::LString::new(&found.0.to_string_lossy()));
                let (parts, said) = read_parts(&olean, reads.min(3))?;
                Ok(Has::files(parts, said))
            }
            // spec 017 DEC-9, FR54: a module in a pack, its own or its package's.
            Some(Found::Held(held)) => {
                self.in_pack(n, its, held.path(), Some(held.row()), reads.min(3))
            }
            Some(Found::Other(own)) => Err(pack_read::made_by_another(own)),
            None => Err(no_object_file(&found.0, named(n).object.get())),
        }
    }

    /// `loadIR` of the module `n`, of which `takes` is taken.
    fn code(&self, n: u32, its: &mut Its, takes: Takes) -> Result<Has, IoError> {
        let has = if let Some(arts) = self.arts_of(n, its) {
            let ir = import_artifacts_ir_parts(&arts);
            if ir.is_empty() {
                return Ok(Has::Nothing);
            }
            // spec 017 FR44, FR45: the IR in the `.slean` its list names; `leanir`'s own files for a
            // module compiled later (`compiler.postponeCompile`), whatever holds its data.
            match crate::env::native_slean::setup_slean(ir.get(0)) {
                Some(slean) => self.in_pack(n, its, &slean, None, ir.len())?,
                None => Has::files(read_ir_files(&ir)?, Said::new()),
            }
        } else {
            let found = self.found(n, its)?;
            let files = code_files_of(&found.0);
            match &found.1 {
                // spec 017 FR54, DEC-9: a module in its package's pack, which holds all of it, or in its own `.slean`, but for one whose
                // code `leanir` wrote apart.
                Some(Found::Held(held)) if matches!(held, Held::Package(..)) || files.is_none() => {
                    self.in_pack(n, its, held.path(), Some(held.row()), usize::MAX)?
                }
                Some(Found::Other(own)) => return Err(pack_read::made_by_another(own)),
                _ => match files {
                    Some(files) => Has::files(read_ir_files(&files)?, Said::new()),
                    None => return Ok(Has::Nothing),
                },
            }
        };
        // spec 014 FR90: a module's code holds no constant.
        let holds_one = match &has {
            Has::Nothing => None,
            Has::Files(files) => {
                let last = files.parts.get().iter().last();
                let last = last.filter(|p| !p.fst().constants().is_empty());
                last.map(|p| p.snd().file_path().to_string().as_str().to_owned())
            }
            Has::Held(its) => {
                let last = its.record.parts[1][..has.len(true)].last();
                let last = last.filter(|says| says.has_constants);
                last.map(|_| its.record.path.to_string_lossy().into_owned())
            }
        };
        match holds_one {
            Some(file) => Err(user_error(&format!(
                "failed to read file '{file}': the module's code holds a constant"
            ))),
            None if takes.data => Ok(has),
            None => goes_by(&has),
        }
    }

    /// spec 017 FR82: the module `n`, which the import has come to again, is taken as `all` now: with the parts of its data that weren't
    /// read, of the same version. (Read again from the files that were there by then, a module that a build had replaced meanwhile stood over
    /// the modules below it that the import had before.)
    fn whole(&self, n: u32, its: &mut Its) -> Result<Has, IoError> {
        let arts = self.arts_of(n, its);
        let named_parts = arts.map(|a| import_artifacts_olean_parts(self.in_server(), &a).len());
        let named_parts = named_parts.unwrap_or(usize::MAX);
        Ok(match &its.data {
            Has::Nothing => Has::Nothing,
            Has::Held(held) => Has::Held(InPack {
                limit: named_parts,
                ..held.clone()
            }),
            Has::Files(files) => {
                let parts = files.parts.get();
                // (one that the import began with can be a pack's)
                match pack_read::whole(named(n).object.get(), parts, named_parts)? {
                    Some(all) => Has::files(all, Said::new()),
                    // (its own files were all read where the import came to it first)
                    None => {
                        let mut said = files.said.clone();
                        for part in parts.iter().skip(said.len()) {
                            said.push(said_by(part.snd().file_path(), part)?);
                        }
                        Has::files(parts.clone(), said)
                    }
                }
            }
        })
    }

    /// spec 017 FR28: asks for the modules that `imports` names, which are of a module that the import takes `above` of, to be read ahead of its walk; and as one is read,
    /// for those that it imports.
    fn ahead(
        self: &Arc<Reads>,
        ahead: &Arc<Things<Option<(Takes, Its)>>>,
        imports: &[(u32, How)],
        above: Takes,
    ) {
        let Some(since) = self.since else { return };
        // (the walk comes to the first of them next)
        for &(n, how) in imports.iter().rev() {
            if let Some(takes) = above.below(how, self.asks) {
                let reads = self.clone();
                ahead.asks(n, move |ahead| {
                    let mut its = Its::default();
                    let read = || reads.reads(n, takes, false, &mut its);
                    slean_olean_abi::reader::reading_once(since, read).ok()?;
                    if let Some(says) = its.main(takes) {
                        reads.ahead(ahead, &says.imports, takes);
                    }
                    Some((takes, its))
                });
            }
        }
    }

    /// `loadData` and `loadIR` of the module `n`, as much as `takes` says, and `at_once` with what a pack holds of them built.
    fn reads(&self, n: u32, takes: Takes, at_once: bool, its: &mut Its) -> Result<(), IoError> {
        if takes.data {
            its.data = self.data(n, its, takes)?;
            if at_once {
                built(&its.data, false)?;
            }
        }
        if takes.code_at_first(self.asks) {
            its.code = self.code(n, its, takes)?;
            if at_once {
                built(&its.code, true)?;
            }
        }
        Ok(())
    }

    /// Whether an import that began now would have `its` of the module `n`, of which `takes` was taken.
    fn is_as_now(&self, (n, takes, its): (u32, Takes, &Its)) -> bool {
        let is_there = |was: &Arc<(PathBuf, Option<Found>)>| {
            // (its package's pack has a module's code, too)
            let has_code_apart = || {
                !takes.code_at_first(self.asks)
                    || matches!(&was.1, Some(Found::Held(Held::Package(..))))
                    || code_files_of(&was.0).is_some() == matches!(its.code, Has::Files(_))
            };
            let now = pack_read::module_at(&was.0, &named(n).kept);
            now.is_ok_and(|now| now == was.1) && has_code_apart()
        };
        its.found.as_ref().is_none_or(is_there) && its.data.is_as_now() && its.code.is_as_now()
    }
}

/// spec 017 FR27: the code of a module of whose data nothing is taken: its last part is asked what the walk goes by, where it's in files.
fn goes_by(code: &Has) -> Result<Has, IoError> {
    if let Has::Files(files) = code
        && files.said.is_empty()
        && let Some(last) = files.parts.get().iter().last()
    {
        let mut said = vec![None; files.says.len() - 1];
        said.push(said_by(last.snd().file_path(), last)?);
        return Ok(Has::files(files.parts.get().clone(), said));
    }
    Ok(code.clone())
}

/// That what a pack holds of `has`, a module's data or with `ir` its code, can be built.
fn built(has: &Has, ir: bool) -> Result<(), IoError> {
    match has {
        Has::Held(its) => its.built(ir).map(drop),
        _ => Ok(()),
    }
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

/// `all[n]`, `all` made as long as it takes with `none`.
fn slot<T: Clone>(all: &mut Vec<T>, n: u32, none: T) -> &mut T {
    let n = n as usize;
    if n >= all.len() {
        all.resize((n + 1).next_power_of_two(), none);
    }
    &mut all[n]
}
