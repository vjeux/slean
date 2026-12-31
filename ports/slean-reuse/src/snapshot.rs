//! spec 043 FR25: a snapshot of `--incr-save` (Lean v4.37.0's `IncrSnapshot`, `src/Lean/Elab/Frontend.lean`), which is
//! Lean's two files: `F`, the region, and `F.deps`, the modules it was saved over. The region is read without a walk, on
//! the word of the seal at its end (spec 017 FR22), so that says all that its pointers lead to: the modules again, what
//! their files held, the packs whose rows it refers to (spec 017 FR54), and the precompiled libraries that its run loaded,
//! whose functions its closures can be over (spec 015 FR77). One rename puts all of it in place. [`load`] is the one way
//! to it. The region also holds which names several of the modules have ([`with_names_taken`]), as an import notes them.

use lean_obj::session::SessionLocal;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compacted_region::CompactedRegion;
use lean_types::lean::elab::frontend::{IncrSnapshot, IncrSnapshotApi};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::language::lean::types::HeaderParsedSnapshot;
use lean_types::lean::setup::ModuleArtifacts;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashSet;
use slean_base::json::Tree;
use slean_base::sync::Mutex;
use slean_lean::elab::frontend::{
    bases, header_env, read_module_artifact_regions, regions_to_module_artifacts,
};
use slean_lean::env::const_trie::Taken;
use slean_lean::reuse::batch::{BesideIt, not_read};
use slean_olean::seal;
use slean_olean_abi::reader;

mod region_imports {
    lean_obj::import! {
        /// spec 043 FR25: a snapshot's region saved at `fname`, over `dep_regions`, its seal saying `also` too, one thing a
        /// line: the compactor.
        pub fn snapshot_region_save(fname: &lean_types::init::system::file_path::FilePath, key: &lean_types::init::prelude::Name, data: &lean_obj::Obj, dep_regions: &lean_obj::LArray<lean_types::lean::compacted_region::CompactedRegion>, also: &lean_obj::LString) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "slean_snapshot_region_save";
        /// spec 014 FR105: whether that can be, or the error that it ends with. Nothing is written.
        pub fn snapshot_region_is_data(fname: &lean_types::init::system::file_path::FilePath, key: &lean_types::init::prelude::Name, data: &lean_obj::Obj, dep_regions: &lean_obj::LArray<lean_types::lean::compacted_region::CompactedRegion>) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "slean_snapshot_region_is_data";
        /// `CompactedRegion.read fname depRegions` of the snapshot with the seal `seal`.
        pub fn snapshot_region_read(fname: &lean_types::init::system::file_path::FilePath, dep_regions: &lean_obj::LArray<lean_types::lean::compacted_region::CompactedRegion>, seal: &lean_obj::LString) -> core::result::Result<lean_types::Prod<lean_obj::Obj, lean_types::lean::compacted_region::CompactedRegion>, lean_types::init::system::io_error::Error> = "slean_snapshot_region_read";
    }
}

/// What the seal of a snapshot says besides what its region holds.
#[derive(Default)]
struct Said {
    /// The modules it was saved over, as `F.deps` says them. (That file can be another save's: one that has yet to put its
    /// region there, or was killed before it did.)
    deps: String,
    modules: Vec<ModuleFile>,
    /// The packs, in order: their content ids in hexadecimal, and their paths.
    packs: Vec<(String, String)>,
    libraries: Vec<String>,
}

/// A module file that a snapshot was saved over.
struct ModuleFile {
    path: String,
    /// The digest of its bytes; empty where it was another file already by the time of the save.
    holds: String,
    /// Its identity where that tells of every change (spec 011 FR32), else empty.
    id: String,
}

/// A line of a seal: what it's of, what's known of that, and its text, which has no line of its own.
fn line(of: &str, known: &str, text: &str) -> String {
    format!("{of}\t{known}\t{}", slean_base::json::quoted(text))
}

impl Said {
    /// Of the lines of a seal ([`line`]). `None` for one that no save writes.
    fn of(lines: &[String]) -> Option<Said> {
        let mut said = Said::default();
        for line in lines {
            let mut parts = line.splitn(3, '\t');
            let (of, known) = (parts.next()?, parts.next()?.to_string());
            let text = Tree::of(parts.next()?).ok()?.as_str()?.to_string();
            match of {
                "deps" => said.deps = text,
                "module" => {
                    let (holds, id) = known.split_once(' ')?;
                    said.modules.push(ModuleFile {
                        path: text,
                        holds: holds.to_string(),
                        id: id.to_string(),
                    });
                }
                "pack" => said.packs.push((known, text)),
                "library" => said.libraries.push(text),
                _ => return None,
            }
        }
        Some(said)
    }
}

/// The tag of a snapshot region's root that holds the recordings ([`wrap_root`]).
const ROOT_TAG: &str = "slean-incr-recordings-2";

/// The root a snapshot region is saved with: Lean's `IncrSnapshot` `snapshot` and, when there are
/// any, the recordings `bytes` ([`encode`]), beside it.
pub fn wrap_root(snapshot: Obj, bytes: Option<Vec<u8>>) -> Obj {
    match bytes {
        None => snapshot,
        Some(b) => beside_root(
            snapshot,
            ROOT_TAG,
            lean_obj::LByteArray::from_slice(&b).into_obj(),
        ),
    }
}

/// The `IncrSnapshot` of a snapshot region's root, its recordings kept for [`arm`] when it has
/// any ([`wrap_root`]).
pub fn unwrap_root(root: Obj) -> Obj {
    match split_root(&root, ROOT_TAG) {
        Some((snapshot, bytes)) => {
            let b = lean_obj::LByteArray::cast_ref(&bytes).as_slice().to_vec();
            *LOADED.get().lock().unwrap_or_else(|e| e.into_inner()) = Some(b);
            snapshot
        }
        None => root,
    }
}

/// The root `(root, (tag, more))`: `more` beside a snapshot region's `root`.
pub fn beside_root(root: Obj, tag: &str, more: Obj) -> Obj {
    let more = lean_types::Prod::<lean_obj::LString, Obj>::new(lean_obj::LString::new(tag), more);
    lean_types::Prod::<Obj, Obj>::new(root, more.into_obj()).into_obj()
}

/// The root and what [`beside_root`] put beside it under `tag`; `None` where nothing is. An `IncrSnapshot`'s second field
/// is an array of numbers, never a pair whose first field is a string.
pub fn split_root(root: &Obj, tag: &str) -> Option<(Obj, Obj)> {
    let c = root.ctor()?;
    let [inner, more] = c.fields() else {
        return None;
    };
    let c = more.ctor()?;
    let [its, more] = c.fields() else {
        return None;
    };
    let is = its.is_string() && lean_obj::LString::cast_ref(its).as_str() == tag;
    is.then(|| (inner.clone(), more.clone()))
}

/// The recordings of the snapshot `--incr-load` read ([`unwrap_root`]).
static LOADED: SessionLocal<Mutex<Option<Vec<u8>>>> = SessionLocal::new();

/// These, for whoever arms the cut-off: nobody else gets them.
pub fn loaded() -> Option<Vec<u8>> {
    LOADED
        .get()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()
}

/// The tag of what [`with_names_taken`] puts beside a region's root.
const NAMES_TAKEN: &str = "slean-names-taken-1";

/// A name of the module at the first place that the environment finds in the module at the second ([`Taken`]).
type TakenName = Prod<Nat, Prod<Nat, Name>>;

/// spec 015 FR73, FR78: the root `root` of a region with the names beside it that several modules have which `env` imports,
/// where there are any. An import notes them, and the environment itself doesn't say.
fn with_names_taken(root: &Obj, env: &LeanEnvironment) -> Obj {
    let taken = slean_lean::env::environment::names_taken(env);
    if taken.is_empty() {
        return root.clone();
    }
    let name = |t: &Taken| lean_types::names::object(&t.name);
    let place = |i: u32| Nat::small(i as usize);
    let of = |t: &Taken| TakenName::new(place(t.module), Prod::new(place(t.by), name(t)));
    let taken: Vec<TakenName> = taken.iter().map(of).collect();
    beside_root(
        root.clone(),
        NAMES_TAKEN,
        LArray::from_vec(taken).into_obj(),
    )
}

/// The tag of what [`with_environments`] puts beside a region's root.
const ENVIRONMENTS: &str = "slean-environments-1";

/// spec 014 FR98: the root `root` of a region with what the kernel says of the environments in it
/// ([`slean_kernel_lean::environment::taken_over`]), a run's after each command and within a proof among them.
pub(crate) fn with_environments(root: Obj, said: &[u8]) -> Obj {
    let said = lean_obj::LByteArray::from_slice(said);
    beside_root(root, ENVIRONMENTS, said.into_obj())
}

/// The root and the names that [`with_names_taken`] made one of.
fn split_names_taken(root: Obj) -> (Obj, Vec<Taken>) {
    let Some((root, taken)) = split_root(&root, NAMES_TAKEN) else {
        return (root, Vec::new());
    };
    let place = |i: &Nat| i.to_u64().and_then(|i| u32::try_from(i).ok());
    let of = |t: &TakenName| {
        let (module, by) = (place(t.fst())?, place(t.snd().fst())?);
        let name = lean_types::names::kept(t.snd().snd());
        Some(Taken { module, by, name })
    };
    let taken = LArray::<TakenName>::from_obj(taken);
    (root, taken.iter().filter_map(of).collect())
}

fn deps_file(path: &FilePath) -> FilePath {
    slean_init::system::init::system::file_path::add_extension(path.clone(), &LString::new("deps"))
}

/// The module files that `regions` were read of, each with its region's root: those built from a pack's rows left out,
/// which the seal says apart.
fn files_of(regions: &LArray<CompactedRegion>) -> Vec<(String, usize)> {
    let read = slean_lean::elab::import::read_from(regions).into_iter();
    read.filter(|(.., pack)| pack.is_none())
        .map(|(path, root, _)| (path, root))
        .collect()
}

/// Saves `snapshot`, the state that a run over `env` leaves, at `path`, with what's `beside` it. `F.deps` is there first: until the region is too, a load
/// finds the snapshot that was there before.
pub(crate) fn save(
    path: &FilePath,
    env: &LeanEnvironment,
    snapshot: &IncrSnapshot,
    beside: BesideIt<'_>,
) -> Result<(), IoError> {
    let root = wrap_root(snapshot.clone().into_obj(), beside.recordings);
    let root = &with_environments(root, beside.environments);
    let header = slean_lean::env::environment::header(env);
    let (regions, packs) = (header.regions(), packs_of(env));
    let deps = slean_lean::data::data::json_from_to::array_to_json(
        ::lean_obj::retype(
            slean_lean::lean_globals::lean::setup::INST_TO_JSON_MODULE_ARTIFACTS
                .get()
                .clone(),
        ),
        ::lean_obj::retype(regions_to_module_artifacts(regions)),
    );
    let deps = slean_lean::data::data::json::compress(deps);
    let mut said = vec![line("deps", "", deps.as_str())];
    said.extend(modules_said(regions));
    said.extend(
        packs
            .iter()
            .map(|(p, id)| line("pack", &content_id(id), &p.to_string_lossy())),
    );
    let libraries = slean_lean::compiler_ir::compiler::init_attr::load_lists();
    said.extend(libraries.iter().map(|l| line("library", "", l)));

    write_deps(&deps_file(path), &deps)?;
    // (the objects built from the packs are referred to by their rows)
    let _packs = slean_lean::env::pack_read::snapshot_packs(&packs);
    let (root, said) = (with_names_taken(root, env), LString::new(&said.join("\n")));
    let compactor = region_imports::snapshot_region_save(path, &key(), &root, regions, &said)?;
    lean_types::externs::init::system::io::forget(compactor);
    Ok(())
}

/// By which name a snapshot's region has its place.
fn key() -> Name {
    Name::str(Name::anonymous(), LString::new("_snap"))
}

/// Whether Lean could save `snapshot`, which a run over `env` has left, at `path`; an error with its words where it can't. (What Lean v4.37's `importModules` makes has a cache for whatever it's asked, unless it's told
/// that nobody frees it, and that cache is no data. So a file has no snapshot that a program has had go on in such an import: spec 014 FR105.)
pub(crate) fn is_data(
    path: &FilePath,
    env: &LeanEnvironment,
    snapshot: &HeaderParsedSnapshot,
) -> Result<(), IoError> {
    let header = slean_lean::env::environment::header(env);
    let _packs = slean_lean::env::pack_read::snapshot_packs(&packs_of(env));
    let (root, regions) = (snapshot.clone().into_obj(), header.regions());
    region_imports::snapshot_region_is_data(path, &key(), &root, regions).map(drop)
}

/// `text` written as the file `path`, whole: a load that comes meanwhile finds this one or the one before.
fn write_deps(path: &FilePath, text: &LString) -> Result<(), IoError> {
    let file = path.to_string();
    let may = slean_rt::runs::asks_to_write(file.as_str().as_ref());
    may.map_err(|why| slean_lean::env::module_data::user_error(&why))?;
    let written = slean_base::replace::New::at(file.as_str().as_ref()).and_then(|mut new| {
        std::io::Write::write_all(&mut *new, text.as_bytes())?;
        new.put()
    });
    // (Lean's own way to write it says what is wrong, in its words, or writes what can't be replaced)
    written.or_else(|_| slean_init::system::init::system::io::write_file(path, text))
}

/// What a snapshot's seal says of the module files that `regions` were read of.
fn modules_said(regions: &LArray<CompactedRegion>) -> Vec<String> {
    let files = files_of(regions);
    slean_base::desks::each(files.len(), |i| {
        let (path, root) = &files[i];
        let holds = reader::bytes_of(path, *root).map(|of| seal::holds(&of));
        let id = reader::told_identity(path, *root).map(|id| id.to_string());
        let known = [holds, id].map(Option::unwrap_or_default).join(" ");
        line("module", &known, path)
    })
}

/// Why a snapshot isn't read, and whether a file was replaced as it was read: then it's worth another try.
struct No(IoError, bool);

impl From<IoError> for No {
    fn from(why: IoError) -> No {
        No(why, false)
    }
}

/// The snapshot at `path`, for a run that has the precompiled libraries `lists` in memory, `None` where it loads a shared
/// one: `None` where such a run starts from nothing, as it was saved by a run with others (spec 015 FR77). An error where
/// Lean's `loadIncrSnapshot` has one, in its words, and where it isn't what this user's slean saved, or its modules or packs
/// aren't what they were.
pub(crate) fn load(
    path: &FilePath,
    lists: Option<&[String]>,
) -> Result<Option<IncrSnapshot>, IoError> {
    let mut tries = 1..=8;
    loop {
        let deps = deps_file(path);
        let text = slean_init::system::init::system::io::read_file(&deps)?;
        let named = modules_named(&deps, text.clone())?;
        let file = path.to_string();
        let of = || reader::seal_of(file.as_str());
        let (seal, lines) = match of() {
            Ok(sealed) => sealed,
            Err(why) => {
                // (Lean reads the modules first, and says what is wrong with those)
                read_modules(named)?;
                return Err(IoError::user_error(LString::new(&why)));
            }
        };
        let of_its = Said::of(&lines[1..]);
        let said = of_its.ok_or_else(|| not_read(path, reader::OF_NO_SAVE))?;
        let mut regions = read_modules(named)?;
        if text.as_str() != said.deps {
            // (another save's: its region isn't there yet, or never came)
            regions = read_modules(modules_named(&deps, LString::new(&said.deps))?)?;
        }
        match read(path, &seal, &said, regions, lists) {
            Ok(snapshot) => return Ok(snapshot),
            Err(No(why, replaced)) => {
                let replaced = replaced || of().is_ok_and(|(now, _)| now != seal);
                if !replaced || tries.next().is_none() {
                    return Err(why);
                }
            }
        }
    }
}

/// The snapshot at `path` with the seal `seal`, which says `said`, mapped back in after `regions`, those of the modules it
/// was saved over; `None` where the run's libraries `lists` are others.
fn read(
    path: &FilePath,
    seal: &str,
    said: &Said,
    regions: LArray<CompactedRegion>,
    lists: Option<&[String]>,
) -> Result<Option<IncrSnapshot>, No> {
    check_modules(path, said, &regions)?;
    let packs = read_packs(path, said)?;
    if Some(&*said.libraries) != lists {
        slean_base::logln!(
            "incr",
            "slean incr: the snapshot was saved with other precompiled libraries than this run's: no cut-off"
        );
        return Ok(None);
    }
    let _packs = slean_lean::env::pack_read::snapshot_packs(&packs);
    let r = {
        let _making = slean_rt::making::making();
        region_imports::snapshot_region_read(path, &regions, &LString::new(seal))
    };
    // (what it refers to is made of rows that others may be making as well)
    slean_lean::env::pack_read::packs_closed(&packs);
    let r = r?;
    let (root, taken) = split_names_taken(r.fst().clone());
    let (root, environments) = match split_root(&root, ENVIRONMENTS) {
        Some((root, said)) => (root, lean_obj::LByteArray::from_obj(said)),
        None => (root, lean_obj::LByteArray::from_slice(&[])),
    };
    // spec 043 FR4: a slean snapshot's root also holds its commands' recordings.
    let incr: IncrSnapshot = Value::from_obj(unwrap_root(root));
    // Its environment's modules were read from those packs: a snapshot saved after it names them.
    if let Some(env) = header_env(incr.snap()) {
        // (spec 014 FR98, FR105: an environment after a later command can have other imported constants than the header's)
        let said = environments.as_slice();
        let header = slean_lean::env::environment::header(&env);
        let read = std::sync::Arc::new(slean_kernel_lean::headers::ImportRead::by(&header));
        slean_kernel_lean::environment::note_snapshot(&bases(&env), &read, said);
        slean_lean::env::environment::note_names_taken(&env, taken);
        slean_lean::env::pack_read::note_packs_read(header.regions(), &packs);
    }
    Ok(Some(incr))
}

/// An error unless each module file that the snapshot at `path` was saved over, as it `said`, is among those that `regions`
/// were just read of: its pointers lead into them. A file is known by its identity, or by what it holds: written again with
/// the same bytes, or moved, it's the same.
fn check_modules(
    path: &FilePath,
    said: &Said,
    regions: &LArray<CompactedRegion>,
) -> Result<(), No> {
    let its: FxHashSet<&str> = said.modules.iter().map(|m| &*m.id).collect();
    let files = files_of(regions);
    let now = slean_base::desks::each(files.len(), |i| {
        let (file, root) = &files[i];
        let id = reader::file_of(file, *root);
        let by_id = id.map(|id| id.to_string()).filter(|id| its.contains(&**id));
        // (whether it was replaced since it was read, if its bytes aren't known)
        by_id.map(Ok).unwrap_or_else(|| {
            let holds = reader::bytes_of(file, *root).map(|of| seal::holds(&of));
            holds.ok_or_else(|| slean_base::observe::file_id(file) != id)
        })
    });
    let there: FxHashSet<&String> = now.iter().flatten().collect();
    let is = |m: &ModuleFile| there.contains(&m.id) || there.contains(&m.holds);
    match said.modules.iter().find(|m| !is(m)) {
        None => Ok(()),
        Some(gone) => {
            let why = not_read(path, format!("'{}' changed since it was saved", gone.path));
            Err(No(why, now.contains(&Err(true))))
        }
    }
}

/// The modules that `text`, the snapshot's file `deps`, names (Lean's `loadIncrSnapshot`).
fn modules_named(deps: &FilePath, text: LString) -> Result<LArray<ModuleArtifacts>, IoError> {
    use lean_types::init::prelude::{Except, ExceptView};
    let parsed = match slean_lean::data::data::json_parse::parse(text).view() {
        ExceptView::Ok { a0 } => slean_lean::data::data::json_from_to::array_from_json_q_as(
            slean_lean::lean_globals::lean::setup::INST_FROM_JSON_MODULE_ARTIFACTS
                .get()
                .clone(),
            a0.clone(),
        ),
        ExceptView::Error { a0 } => Except::error(a0.clone()),
        ExceptView::_Phantom(n, _) => match n {},
    };
    match parsed.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(IoError::user_error(LString::new(&format!(
            "failed to parse snapshot deps file {}: {}",
            deps.to_string().as_str(),
            a0.as_str()
        )))),
        ExceptView::_Phantom(n, _) => match n {},
    }
}

/// The regions of the modules `module_arts`, read by striped worker tasks as Lean's `loadIncrSnapshot` does.
fn read_modules(module_arts: LArray<ModuleArtifacts>) -> Result<LArray<CompactedRegion>, IoError> {
    let default_num_workers = std::cmp::min(
        lean_types::externs::init::system::platform::get_hardware_concurrency(Obj::boxed(0))
            as usize,
        4,
    );
    let env_workers =
        lean_types::externs::init::system::io::get_env(&LString::new("LEAN_IMPORT_WORKERS"))
            .get()
            .and_then(|s| {
                slean_init::core_data::init::data::string::slice::str_to_nat_q(s.as_str())
            })
            .and_then(|n| n.to_u64());
    let num_workers = std::cmp::max(1, env_workers.map_or(default_num_workers, |n| n as usize));
    let mut chunk_tasks = Vec::with_capacity(num_workers);
    for w in 0..num_workers {
        let act = lean_obj::closure::Closure::from_fn_with(
            vec![
                module_arts.clone().into_obj(),
                Obj::boxed(w),
                Obj::boxed(num_workers),
            ],
            1,
            |caps, _| {
                let arts = LArray::<ModuleArtifacts>::cast_ref(&caps[0]);
                let (w, n) = (caps[1].unbox().unwrap_or(0), caps[2].unbox().unwrap_or(1));
                let r: Result<LArray<CompactedRegion>, IoError> = (|| {
                    let mut regions: Vec<CompactedRegion> = Vec::new();
                    let mut i = w;
                    while i < arts.len() {
                        regions.extend(
                            read_module_artifact_regions(
                                arts.iter().nth(i).cloned().expect("in bounds"),
                            )?
                            .iter()
                            .cloned(),
                        );
                        i += n;
                    }
                    Ok(LArray::from_vec(regions))
                })();
                lean_obj::closure::est_out(r.map(|a| a.into_obj()).map_err(|e| e.into_obj()))
            },
        );
        chunk_tasks.push(::lean_obj::retype::<
            _,
            lean_types::Task<lean_types::init::prelude::Except<IoError, LArray<CompactedRegion>>>,
        >(slean_init::system::init::system::io::io_as_task(
            act.into_obj(),
            Nat::small(0),
        )));
    }
    let mut dep_regions = Vec::with_capacity(module_arts.len() * 4);
    for t in chunk_tasks {
        match t.get().view() {
            lean_types::init::prelude::ExceptView::Ok { a0 } => {
                dep_regions.extend(a0.iter().cloned())
            }
            lean_types::init::prelude::ExceptView::Error { a0 } => return Err(a0.clone()),
            lean_types::init::prelude::ExceptView::_Phantom(n, _) => match n {},
        }
    }
    Ok(LArray::from_vec(dep_regions))
}

/// spec 017 FR54: the packs a snapshot of `env` may refer to the rows of: those its modules were read
/// from, in order, each by its path and which the import read (one replaced since
/// is another: a load of the snapshot is refused, [`read_packs`]). One that several packages have as theirs (the CDN's
/// for a workspace: links to one file) is there once for each path, as each can come to be another.
fn packs_of(env: &LeanEnvironment) -> Vec<(std::path::PathBuf, slean_pack::raw::Key)> {
    let mut seen = slean_base::hash::table::FxHashSet::default();
    let regions = slean_lean::env::environment::header(env).regions().clone();
    let read = slean_lean::elab::import::module_files(env);
    let pack = |(r, read): (&CompactedRegion, _)| match read {
        Some(slean_pack::made_of::ReadFrom::Pack(id)) => {
            let path = r.file_path().to_string();
            Some((std::path::PathBuf::from(path.as_str()), id))
        }
        _ => None,
    };
    let packs = regions.iter().zip(read).filter_map(pack);
    packs.filter(|p| seen.insert(p.clone())).collect()
}

/// Which pack `id` is, in hexadecimal.
fn content_id(id: &slean_pack::raw::Key) -> String {
    let id = id.content_id();
    id.iter().map(|b| format!("{b:02x}")).collect()
}

/// spec 017 FR54: the packs that the snapshot at `path` refers to the rows of, as it `said`, in its order, each checked to
/// be the pack it was saved over (its content id).
fn read_packs(
    path: &FilePath,
    said: &Said,
) -> Result<Vec<(std::path::PathBuf, slean_pack::raw::Key)>, IoError> {
    let pack = |(id, pack): &(String, String)| {
        let now = slean_lean::env::pack_read::pack_id(pack.as_ref());
        let now = now.filter(|now| content_id(now) == *id);
        let changed = || not_read(path, format!("'{pack}' changed since it was saved"));
        Ok((pack.into(), now.ok_or_else(changed)?))
    };
    said.packs.iter().map(pack).collect()
}
