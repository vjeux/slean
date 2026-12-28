//! spec 044 FR17-FR21: shared import bases. A session's import is kept as a base that a later
//! session's same import takes, and that a later import whose first modules it holds extends
//! (spec 011 FR31), instead of importing again: the environment's constant maps, module data,
//! extension states and the lazy states a session forced (instances, simp lemmas) shared by every
//! session that takes it (an import of Data/Matrix/Basic's 2,802 modules: 290 ms and 75 MB of heap
//! a session cold, 60 ms and none taken; the module's elaboration 5.1 s cold, 4.3 s on a base).
//! A base is multi-threaded, reference counted: the least recently used goes past
//! `SLEAN_TUNE=session-bases`, freed once no session holds it.
//!
//! What a session keeps of its own, a base cannot hold:
//! - The effects of its imports' initializers (FR5): a taking session runs the base's modules'
//!   initializers itself, while importing ([`take`]), and its registries must then be the base
//!   maker's, index for index ([`registry`]), or it imports cold (FR18).
//! - Mutable state an extension's state holds: a reference cell, promise or unfinished task a
//!   session made (a global cell is every session's own already, FR3). [`facts`] finds the slots
//!   that reach one when a session first takes the base; a taking session gives those slots their
//!   initial state again (`mkInitial`), as a fresh process starts with (FR19): Mathlib's
//!   `LibraryRewrite` cache (`registerEnvExtension (IO.mkRef none)`) is the one such slot of
//!   Data/Matrix/Basic's imports.

use crate::env::digest_of::{Digest, DigestOf};
use crate::env::environment::header;
use crate::env::parallel_import::Tables;
use lean_obj::finish::Walk;
use lean_obj::graph::{Node, node};
use lean_obj::{LArray, Obj, Value};
use lean_types::lean::environment::EnvironmentHeaderApi as _;
use lean_types::lean::environment::LeanEnvironment;
use slean_rt::containers::asked;
use slean_rt::turns::{Turn, Turns};
use std::collections::{BTreeMap, HashSet};

type IoError = lean_types::init::system::io_error::Error;

/// A base: the environment of an import, its key ([`crate::elab::import::import_key`]), the files
/// its modules were read from (a changed file is another import), its maker's registries, and
/// its walk ([`Lazy`]).
struct Base {
    key: Digest,
    env: lean_obj::Shared<LeanEnvironment>,
    files: std::sync::Arc<Vec<Option<crate::elab::import::ReadFrom>>>,
    registry: Digest,
    /// What the tables held in its maker's session that its extensions began with.
    tables: Tables,
    /// What its import asked in vain (spec 043 FR34): so has every session that takes it.
    asked: std::sync::Arc<slean_base::in_vain::Record>,
    /// What [`facts`] needs, read in the maker session, and its result once a session first
    /// takes the base (a base never taken costs no walk).
    lazy: std::sync::Arc<Lazy>,
    /// When it was last made or taken ([`TICK`]): the least recent goes first.
    used: u64,
    /// Where its import's walk ended, for one that begins as it does ([`start_for`]).
    start: Option<Start>,
}

/// spec 044 FR26: where a base's import ended: its walk's state (`ImportState`), the header's import statements, the import's level and
/// artifacts (`importArts`). An import whose statements begin with the header's walks on from that state: only the modules after the base's
/// are read.
#[derive(Clone)]
pub(crate) struct Start {
    pub(crate) state: lean_obj::Shared<Obj>,
    /// What the walk read, which the state says ([`Start::is_as_it_was`]): asked for by the header's statements.
    read: std::sync::Arc<slean_kernel_lean::headers::ImportRead>,
    level: u8,
    arts: lean_obj::Shared<Obj>,
    /// The base's modules (the state's).
    pub(crate) modules: usize,
}

impl Start {
    /// spec 014 FR105: whether the state says still what the walk read. Its names are those of the environments made of it, and the code
    /// of a file that had one can have written over them.
    fn is_as_it_was(&self) -> bool {
        let state = lean_types::lean::environment::ImportState::from_obj(self.state.get().clone());
        let says = crate::env::module_data::read_by_walk(&state);
        says.is_ok_and(|(modules, files)| modules == self.read.modules && files == self.read.files)
    }

    /// Whether an import with the artifacts `arts`, walked from this start, is the cold import's: they name the files that the start's modules
    /// were read from. Otherwise why not.
    pub(crate) fn holds(&self, arts: &Obj) -> Result<(), String> {
        use lean_types::lean::environment::ImportStateApi as _;

        // (what's written over while the walk goes on: the import's own statements are found again by these names)
        if !self.is_as_it_was() {
            return Err("its modules have other names".into());
        }
        let start = lean_types::lean::environment::ImportState::from_obj(self.state.get().clone());
        if let Some(n) = start
            .module_names()
            .iter()
            .find(|n| !crate::env::module_data::same_arts(arts, self.arts.get(), n))
        {
            return Err(format!("{}'s artifacts are other files", n));
        }
        Ok(())
    }
}

/// spec 044 FR26: the start of a base for an import of `imports` at `level`: one whose header's
/// statements begin `imports`, its files unchanged.
pub(crate) fn start_for(
    imports: &LArray<lean_types::lean::setup::Import>,
    level: u8,
) -> Option<Start> {
    if !lean_obj::session::bound() {
        return None;
    }
    // Snapshot matching candidates under `BASES`, then run `stale_file` disk/fs_view checks
    // outside the global mutex so concurrent sessions never serialize behind one import's scan.
    let candidates: Vec<_> = {
        let bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
        let of = |b: &Base| {
            let start = b.start.as_ref()?;
            let begins = start.level == level && start.read.begins(imports);
            begins.then(|| (b.env.get().clone(), b.files.clone(), start.clone()))
        };
        bases.iter().filter_map(of).collect()
    };
    candidates.into_iter().find_map(|(env, files, start)| {
        (crate::compiler_ir::compiler::init_attr::same_libraries(&env)
            && start.is_as_it_was()
            && crate::elab::import::stale_file(&env, &files, start.arts.get()).is_none())
        .then_some(start)
    })
}

/// spec 044 FR26: the bound session's import ended with the state `s`, which says that its walk `read` this, at
/// `level` with the artifacts `arts`: the start its base keeps, if it makes one ([`Start`]).
pub(crate) fn note_start(
    s: &lean_types::lean::environment::ImportState,
    read: std::sync::Arc<slean_kernel_lean::headers::ImportRead>,
    level: u8,
    arts: &Obj,
) {
    use lean_types::lean::environment::ImportStateApi as _;
    if !lean_obj::session::bound() {
        return;
    }
    let start = Start {
        state: lean_obj::Shared::new(s.clone().into_obj()),
        read,
        level,
        arts: lean_obj::Shared::new(arts.clone()),
        modules: s.module_names().len(),
    };
    STARTED.with(|s| *s.lock().unwrap_or_else(|e| e.into_inner()) = Some(start));
}

/// Where the bound session's import ended ([`note_start`]), for its base.
static STARTED: lean_obj::session::SessionLocal<crate::sync::Mutex<Option<Start>>> =
    lean_obj::session::SessionLocal::new();

/// The module the bound session elaborates (`runFrontend`'s main module, [`set_importer`]),
/// named at the end of env-loader's lines about its import (`SLEAN_LOG=env-loader`): a build's
/// log then says which module took, extended or declined which base.
static IMPORTER: lean_obj::session::SessionLocal<crate::sync::Mutex<String>> =
    lean_obj::session::SessionLocal::new();

/// The bound session elaborates `module` ([`IMPORTER`]).
pub fn set_importer(module: String) {
    IMPORTER.with(|m| *m.lock().unwrap_or_else(|e| e.into_inner()) = module);
}

/// " [module]" for env-loader's lines, the bound session's [`IMPORTER`]; empty when unknown.
pub(crate) fn importer() -> String {
    IMPORTER.with(|m| {
        let m = m.lock().unwrap_or_else(|e| e.into_inner());
        if m.is_empty() {
            String::new()
        } else {
            format!(" [{m}]")
        }
    })
}

/// A base's walk ([`facts`]), done by the first session that takes it.
struct Lazy {
    registries: Registries,
    facts: crate::sync::OnceLock<Result<Vec<usize>, String>>,
}

/// The clock of [`Base::used`].
static TICK: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn tick() -> u64 {
    TICK.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

static BASES: crate::sync::Mutex<Vec<Base>> = crate::sync::Mutex::new(Vec::new());

/// FR17: how many bases a process keeps unless told: none. A cold build's sessions each import
/// another header, so a whole base is almost never taken, and the prefixes extended and the bases
/// declined cost more than they saved (a cold Mathlib cone's 936 modules, 8 sessions a worker: 171 s
/// with none against 184 s with 8; 136 s against 215 s on another machine).
static DEFAULT_BASES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// FR17: the process offers an import as a base only once another session made the same import
/// before ([`offer_repeated_imports`]).
static REPEATED_ONLY: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// How many sessions of the process made each import, by key, while [`REPEATED_ONLY`].
static SEEN: crate::sync::LazyLock<crate::sync::Mutex<std::collections::HashMap<Digest, u32>>> =
    crate::sync::LazyLock::new(Default::default);

/// FR17: the process keeps `n` bases, each an import that at least two of its sessions made: the
/// second session making an import offers it, and the later ones take it. For Lake building a
/// package's modules in-process, whose modules often share a header (a package's 552 modules made
/// 337 imports, two of them 190 times between them) where each made its own environment, while the
/// modules of a cone each make another import, which then costs nothing more (a base of every
/// import cost a cold Mathlib cone 8% to 58%, [`DEFAULT_BASES`]).
pub fn offer_repeated_imports(n: usize) {
    REPEATED_ONLY.store(true, std::sync::atomic::Ordering::Relaxed);
    DEFAULT_BASES.store(n, std::sync::atomic::Ordering::Relaxed);
}

thread_local! {
    /// Whether an initializer or an extension's function did what each file's import does itself, in the import
    /// this thread makes ([`begin_import`], [`note_acted`]).
    static ACTED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { acted: cell(ACTED) }
}

/// This thread begins an import.
pub(crate) fn begin_import() {
    ACTED.set(false);
}

/// FR17: `f`, a function of an extension that an import calls (`mkInitial`, `addImportedFn`). A session that takes a
/// base doesn't call it, so an import for which one reached outside Lean (it printed, say) or made a task
/// is no base ([`offer`]). `whose` names it for the log.
pub(crate) fn extension_function<R>(whose: impl Fn() -> String, f: impl FnOnce() -> R) -> R {
    let (r, acted) = acting(f);
    if acted {
        note_acted(whose);
    }
    r
}

/// `f`, and whether it reached outside Lean or made a task.
pub(crate) fn acting<R>(f: impl FnOnce() -> R) -> (R, bool) {
    let before = lean_obj::session::acts();
    let r = f();
    (r, lean_obj::session::acts() != before)
}

/// The import this thread makes is no base for what `whose` did: an extension's function
/// ([`extension_function`]; one that a worker ran for the import), or a module's initializer, whose values
/// those functions read (a session that takes a base runs the initializers itself, and gets others).
pub(crate) fn note_acted(whose: impl Fn() -> String) {
    if !ACTED.replace(true) {
        slean_base::logln!("env-loader", "no base: {} acts in each file", whose());
    }
}

/// Whether the import `key` the bound session made is to be offered as a base under
/// [`offer_repeated_imports`]: another session made it before.
fn repeated(key: Digest) -> bool {
    if !REPEATED_ONLY.load(std::sync::atomic::Ordering::Relaxed) {
        return true;
    }
    let mut seen = SEEN.lock().unwrap_or_else(|e| e.into_inner());
    let n = seen.entry(key).or_insert(0);
    *n += 1;
    *n >= 2
}

/// FR17: how many bases a process keeps (`SLEAN_TUNE=session-bases`, else
/// [`offer_repeated_imports`]'s, else none): past it, the least recently made or taken goes, freed once no session holds it.
fn max_bases() -> usize {
    slean_base::env::tune::<usize>("session-bases")
        .unwrap_or_else(|| DEFAULT_BASES.load(std::sync::atomic::Ordering::Relaxed))
}

/// FR17: the fewest modules an import must have to be offered as a base
/// (`SLEAN_TUNE=session-base-min-modules`, default 500): making a base walks and freezes the whole
/// environment (about a second for 2,800 modules), which only an import that a cold one costs
/// more than pays back.
fn min_modules() -> usize {
    slean_base::env::tune::<usize>("session-base-min-modules").unwrap_or(500)
}

/// FR18: a fingerprint of the registries a module's initializers fill, in the bound session: the
/// environment extensions (each carries its name) and the persistent ones, by index. A base's
/// extension states are indexed so; a taking session whose initializers registered another
/// extension at an index the base uses would read another extension's state there.
pub fn registry() -> Digest {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let mut d = DigestOf::default();
    let extensions = crate::env::environment::registered_extensions();
    d.number(extensions.len() as u64);
    extensions.iter().for_each(|e| d.value(e.name().as_obj()));
    for e in crate::env::module_data::persistent_env_extensions().iter() {
        d.value(e.name().as_obj());
        d.value(e.to_env_extension().idx().as_obj());
    }
    d.digest()
}

/// The bound session's extensions, as [`facts`] names and classes the slots: every extension's
/// name by index, and the indices of the persistent ones.
pub struct Registries {
    names: Vec<String>,
    persistent: HashSet<usize>,
}

/// [`Registries`] of the bound session.
pub fn registries() -> Registries {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    Registries {
        names: crate::env::environment::registered_extensions()
            .iter()
            .map(|e| e.name().to_string())
            .collect(),
        persistent: crate::env::module_data::persistent_env_extensions()
            .iter()
            .filter_map(|d| d.to_env_extension().idx().to_u64().map(|i| i as usize))
            .collect(),
    }
}

/// What a base holds that a session must not share ([`facts`]).
pub struct Facts {
    /// The extension slots a taking session gives their initial state again.
    pub refresh: Vec<usize>,
    /// How many objects the walk read to say so.
    pub read: usize,
}

/// FR19: the slots of `env`'s extension states a taking session refreshes ([`slots_to_refresh`]),
/// its objects in mapped module files not walked (a region holds no cell), nor what a pack's reader made (FR54).
pub fn facts(env: &LeanEnvironment, registries: &Registries) -> Result<Facts, String> {
    use lean_types::lean::environment::{
        KernelEnvironmentApi as _, LeanEnvironmentApi as _, VisibilityMapApi as _,
    };
    let (names, persistent) = (&registries.names, &registries.persistent);
    let mut files = crate::env::import_census::mapped_file_ranges();
    files.sort_unstable();
    let mapped = |o: &Obj| {
        let a = o.addr();
        let i = files.partition_point(|&(lo, _)| lo <= a);
        i > 0 && a < files[i - 1].1
    };
    // FR54: (nor does what a pack's reader made, proofs/WalkOfABase.lean)
    let past = |o: &Obj| mapped(o) || o.was_made_persistent();
    let shared = without_cells(env);
    // (the public view keeps the states that the extensions began with, where the import gave the private one others)
    let states = |kenv: &lean_types::lean::environment::KernelEnvironment| -> Vec<Obj> {
        kenv.extensions().iter().cloned().collect()
    };
    let (private, public) = (env.base().private(), env.base().public());
    let is_one = private
        .extensions()
        .as_obj()
        .ptr_eq(public.extensions().as_obj());
    let (private, public) = (
        states(private),
        (!is_one).then(|| states(public)).unwrap_or_default(),
    );
    let paths = slean_base::debug("base-paths");
    let walk = |past| slots_to_refresh(&[&private, &public], &shared, past, paths);
    let (found, read) = walk(&past);
    if slean_base::env::rechecking() {
        assert_eq!(found, walk(&mapped).0, "what a base's walk passed over");
    }
    for &(idx, what) in &found {
        let name = names.get(idx).cloned().unwrap_or_else(|| format!("#{idx}"));
        // a persistent extension's state is made again from its imported entries, by the taking
        // session's own registration (`attributeExtension`'s attributes capture the cells their
        // modules' initializers made: 30-36 prepares a build had no base)
        slean_base::logln!(
            "env-loader",
            "base: {name}'s state ({what}) is each session's{}{}",
            if persistent.contains(&idx) {
                " (its imported entries added again)"
            } else {
                ""
            },
            importer()
        );
    }
    Ok(Facts {
        refresh: found.into_iter().map(|(idx, _)| idx).collect(),
        read,
    })
}

/// What of `env` holds no cell and is most of what it reaches: its constant maps and its header, which an environment
/// that a state captured shares with it. The walk does not enter them.
///
/// Since v4.37 a map keyed by declarations (`DeclKeyedMap`) holds the imported constants by themselves, and 55 states
/// have such a map: their tree is in the list too (through it the walk read every constant of every module that the
/// process had read by then, 117 million objects over Mathlib). Their cache isn't: it is an external object, for which
/// those states stay each session's. (So does what's merged only when it's asked for: thunks without a value, in the
/// tree and in the discrimination trees of `simp`'s and the instances' states, which have such a map, too.)
pub fn without_cells(env: &LeanEnvironment) -> Vec<usize> {
    use lean_types::lean::environment::{
        KernelEnvironmentApi as _, LeanEnvironmentApi as _, VisibilityMapApi as _,
    };
    use slean_rt::containers::const_map::ConstMapExt as _;
    let mut out = Vec::new();
    for kenv in [env.base().private(), env.base().public()] {
        let constants = kenv.constants_unrecorded();
        let extra = kenv.imported_extra_consts().as_obj();
        out.push(constants.as_obj().addr());
        out.push(extra.addr());
        out.push(kenv.header().as_obj().addr());
        // `ImportedConsts`: `cache?` and `tree`
        let trees = [constants.imported_obj(), extra].map(|c| Some(c.ctor()?.field(1).addr()));
        out.extend(trees.into_iter().flatten());
    }
    out
}

/// FR19: the slots of the extension states `states` that a taking session refreshes, each with
/// what makes it the session's own: a slot whose state is a cell the maker made (a cache an
/// extension keeps per environment: Mathlib's `LibraryRewrite`'s `IO.mkRef none`), and a slot whose
/// state leads to what no session may share ([`lean_obj::finish`]), a cell also where it's another slot's. `views`: the states of the private view and, where they're others, of the public
/// one: a slot is found if either of its states is such. Objects in `shared` (which hold none: the constant
/// maps, the header) and those that are `past` are not walked. With `paths`, the path to each such object
/// is logged (`SLEAN_DEBUG=base-paths`). The walk borrows what it reads: no reference count moves. How many objects it
/// read comes with them.
pub fn slots_to_refresh(
    views: &[&[Obj]],
    shared: &[usize],
    past: &dyn Fn(&Obj) -> bool,
    paths: bool,
) -> (Vec<(usize, &'static str)>, usize) {
    let slots = || views.iter().flat_map(|states| states.iter().enumerate());
    let mut found = BTreeMap::new();
    let mut slot_cells: HashSet<usize> = HashSet::new();
    for (idx, st) in slots() {
        if matches!(node(st), Node::Ref(_)) && !lean_obj::graph::is_global_cell(st) {
            found.insert(idx, "a reference cell");
            slot_cells.insert(st.addr());
        }
    }
    let a_slots = |o: &Obj| {
        let is_one = slot_cells.contains(&o.addr());
        is_one.then_some("another slot's reference cell")
    };
    let mut walk = Walk::new(past, &a_slots, shared.iter().copied());
    walk.expects(1 << 20);
    let known = walk.read();
    for (idx, state) in slots() {
        if slot_cells.contains(&state.addr()) {
            continue;
        }
        let mut logs = |what: &'static str, path: &str| {
            slean_base::logln!("env-loader", "base: slot {idx}: {what} at {path}");
        };
        let logs: Option<&mut dyn FnMut(&'static str, &str)> = match paths {
            true => Some(&mut logs),
            false => None,
        };
        if let Some(what) = walk.finds(state, logs) {
            found.entry(idx).or_insert(what);
        }
    }
    (found.into_iter().collect(), walk.read() - known)
}

/// FR17: offers `env`, the import `key` the bound session just made, as a base for the later
/// sessions, unless it has fewer than [`min_modules`] modules, or a base holds nine tenths of it
/// already (extending that one again costs less than a base), or a function of an extension did for it
/// what each file's import does ([`extension_function`]). The environment is made
/// multi-threaded (`Runtime.markMultiThreaded`, a few milliseconds) and kept, the least recently
/// used base going past [`max_bases`]; its states are walked ([`facts`], under a second for 2,800
/// modules) before the session goes on with it. `tables` is what its extensions began with.
pub fn offer(key: Digest, env: LeanEnvironment, tables: Tables) -> LeanEnvironment {
    let modules = header(&env).module_names().len();
    if modules < min_modules() || max_bases() == 0 || !repeated(key) {
        return env;
    }
    if ACTED.get() {
        return env;
    }
    {
        let bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
        if bases.iter().any(|b| b.key == key) {
            return env;
        }
        let names = header(&env).module_names().clone();
        let covered = bases
            .iter()
            .map(|b| header(b.env.get()).module_names().clone())
            .filter(|bn| {
                bn.len() <= names.len() && bn.iter().zip(names.iter()).all(|(a, n)| a == n)
            })
            .map(|bn| bn.len())
            .max()
            .unwrap_or(0);
        if covered * 10 >= modules * 9 {
            return env;
        }
    }
    // What only the bound session can read: its registries and what its files were.
    let registry = registry();
    let registries = registries();
    let files = crate::elab::import::module_files(&env);
    // Shared from now on: every reference count it reaches is atomic, so that the sessions taking
    // it may hold its objects on their threads; freed once no session or base holds it.
    let env = LeanEnvironment::from_obj(mark_mt(env.into_obj()));
    let mut bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
    if bases.iter().any(|b| b.key == key) {
        return env;
    }
    while bases.len() >= max_bases() {
        // order: which goes; no answer depends on it
        match (0..bases.len()).min_by_key(|&i| bases[i].used) {
            Some(i) => drop(bases.remove(i)),
            None => break,
        }
    }
    slean_base::logln!("env-loader", "base {modules}{}", importer());
    let lazy = std::sync::Arc::new(Lazy {
        registries,
        facts: crate::sync::OnceLock::new(),
    });
    bases.push(Base {
        key,
        env: lean_obj::Shared::new(env.clone()),
        files: std::sync::Arc::new(files),
        registry,
        tables,
        asked: std::sync::Arc::new(asked::so_far()),
        lazy: lazy.clone(),
        used: tick(),
        start: STARTED.with(|s| s.lock().unwrap_or_else(|e| e.into_inner()).take()),
    });
    drop(bases);
    // FR19: the walk is done now, on the thread that made the import, before its session goes on
    // with it: walked later, by the first session taking it, it raced the maker's own use of the
    // environment (a cell written, a thunk forced while the walk read it).
    let _ = walked(key, &env, &lazy);
    env
}

/// The slots a taking session refreshes, the base's walk done once ([`facts`]); an error when the
/// base holds what no session may share (the base is then dropped).
fn walked(key: Digest, env: &LeanEnvironment, lazy: &Lazy) -> Result<Vec<usize>, String> {
    lazy.facts
        .get_or_init(|| {
            let t0 = std::time::Instant::now();
            let r = facts(env, &lazy.registries);
            match &r {
                Ok(facts) => slean_base::logln!(
                    "env-loader",
                    "base walked in {:?} ({} slots each session's, {} objects read)",
                    t0.elapsed(),
                    facts.refresh.len(),
                    facts.read
                ),
                Err(why) => {
                    slean_base::logln!("env-loader", "no base: {why}{}", importer());
                    BASES
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .retain(|b| b.key != key);
                }
            }
            r.map(|f| f.refresh)
        })
        .clone()
}

/// FR17: the import a session of the process is making now (under [`offer_repeated_imports`]),
/// which the sessions making the same import meanwhile wait for ([`take`]): its waiters wake when
/// it drops, once the import was offered as a base or failed, once the session was stopped (FR10),
/// whose thread never comes to that, and if the evaluation that was making it is left for good
/// (spec 015 FR90), whose guards never drop.
pub struct Making(#[expect(dead_code)] Option<Turn<Digest>>);

/// The imports sessions are making now, by key ([`Making`]).
static IN_FLIGHT: Turns<Digest> = Turns::new();

/// The longest a session waits for another session making the same import ([`take`]) before
/// making it itself.
const MAKER_WAIT: std::time::Duration = std::time::Duration::from_secs(300);

/// FR17, FR18: the base of the import `key`, taken by the bound session (as [`take_base`]), or the
/// [`Making`] of the import the session is to make cold. Under [`offer_repeated_imports`], a
/// session making an import another session is making now waits for that one, which it then
/// takes: the import is a repeated one, which the other offers as a base (Lake's modules starting
/// together, 8 at once, each made the header they share cold).
pub fn take(
    key: Digest,
    opts: &lean_types::lean::data::options::Options,
    arts: &Obj,
) -> Result<Result<LeanEnvironment, Making>, IoError> {
    match take_base(key, opts, arts)? {
        Took::Env(env) => return Ok(Ok(env)),
        Took::Declined => return Ok(Err(Making(None))),
        Took::NoBase => {}
    }
    if !REPEATED_ONLY.load(std::sync::atomic::Ordering::Relaxed) {
        return Ok(Err(Making(None)));
    }
    let maker = match IN_FLIGHT.begin(key) {
        Ok(turn) => return Ok(Err(Making(Some(turn)))),
        Err(others) => others,
    };
    // a second session making the import: its maker offers it ([`repeated`])
    *SEEN
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .entry(key)
        .or_insert(0) += 1;
    slean_base::concurrency::resting(|| maker.wait(Some(MAKER_WAIT)));
    Ok(match take_base(key, opts, arts)? {
        Took::Env(env) => Ok(env),
        Took::NoBase | Took::Declined => Err(Making(None)),
    })
}

/// What [`take_base`] found.
enum Took {
    /// The base, taken.
    Env(LeanEnvironment),
    /// No base holds the import (or a file it read changed since): nothing ran.
    NoBase,
    /// A base holds it but cannot be taken: what it holds no session may share, or, after the base's
    /// initializers ran in the session, the registries differ or one reached outside Lean.
    Declined,
}

/// FR17, FR18: the base of the import `key`, taken by the bound session: the base's modules'
/// initializers run in it while importing, as an import runs them; its registries must then be the
/// base maker's; the slots [`facts`] found get their initial state again; a new realization
/// context. [`Took::NoBase`] when no base holds the import (or a file changed since),
/// [`Took::Declined`] when the registries differ (the import is then made cold, its initializers
/// already run in the session).
fn take_base(
    key: Digest,
    opts: &lean_types::lean::data::options::Options,
    arts: &Obj,
) -> Result<Took, IoError> {
    let (env, files, refresh, registry_then, tables, had_asked) = {
        let bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
        let Some(b) = bases.iter().find(|b| b.key == key) else {
            return Ok(Took::NoBase);
        };
        (
            b.env.get().clone(),
            b.files.clone(),
            b.lazy.clone(),
            b.registry,
            b.tables.clone(),
            b.asked.clone(),
        )
    };
    // Check `stale_file` outside `BASES` so concurrent sessions never serialize on file checks.
    let stale = crate::elab::import::stale_file(&env, &files, arts);
    {
        let mut bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((p, had_id)) = stale {
            slean_base::logln!(
                "env-loader",
                "base stale: {p} ({})",
                if had_id { "changed" } else { "no identity" }
            );
            // The process keeps its objects (persistent); a later import of the new files can
            // be a base again.
            bases.retain(|b| !(b.key == key && std::sync::Arc::ptr_eq(&b.files, &files)));
            return Ok(Took::NoBase);
        }
        let is_it = |b: &&mut Base| b.key == key && std::sync::Arc::ptr_eq(&b.files, &files);
        let Some(b) = bases.iter_mut().find(is_it) else {
            // Another thread took it out while we checked.
            return Ok(Took::NoBase);
        };
        b.used = tick();
    }
    let Ok(refresh) = walked(key, &env, &refresh) else {
        return Ok(Took::Declined);
    };
    let t0 = std::time::Instant::now();
    // `withImporting`: options and extensions register only while importing.
    let act = lean_obj::closure::Closure::from_fn_with(
        vec![env.clone().into_obj(), opts.clone().into_obj()],
        1,
        |caps, _| {
            let r = crate::compiler_ir::compiler::init_attr::run_init_attrs(
                LeanEnvironment::cast_ref(&caps[0]).clone(),
                lean_types::lean::data::options::Options::cast_ref(&caps[1]).clone(),
            );
            lean_obj::closure::est_out(r.map(|()| Obj::boxed(0)).map_err(Value::into_obj))
        },
    );
    crate::data::util::importing_flag::with_importing(act.into_obj())?;
    crate::data::util::importing_flag::enable_initializers_execution();
    if ACTED.get() {
        return Ok(Took::Declined);
    }
    if registry() != registry_then {
        slean_base::logln!(
            "env-loader",
            "base declined: the session's registries are not its maker's"
        );
        return Ok(Took::Declined);
    }
    // (an initializer of the base's modules wrote into one: the state made of it has another session's objects)
    if !tables.hold() {
        slean_base::logln!(
            "env-loader",
            "base declined: an initializer writes into a table of Lean's own"
        );
        return Ok(Took::Declined);
    }
    let env = refreshed(env, &refresh, opts)?;
    asked::as_well(&had_asked);
    slean_base::logln!(
        "env-loader",
        "base taken {} (initializers and slots {} ms){}",
        header(&env).module_names().len(),
        t0.elapsed().as_millis(),
        importer()
    );
    Ok(Took::Env(crate::elab::import::fresh_realizations(env)))
}

/// `env` with the extension slots `slots` given the bound session's initial states again (their
/// extensions' `mkInitial`, as a fresh process makes them), and the others copies of their own (FR52).
fn refreshed(
    env: LeanEnvironment,
    slots: &[usize],
    opts: &lean_types::lean::data::options::Options,
) -> Result<LeanEnvironment, IoError> {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, KernelEnvironmentApi as _, LeanEnvironmentApi as _,
        VisibilityMapApi as _,
    };
    let registered = crate::env::environment::registered_extensions();
    let kenv = env.base().private().clone();
    let public = env.base().public().clone();
    let shared = public
        .extensions()
        .as_obj()
        .ptr_eq(kenv.extensions().as_obj());
    let private_states: Vec<Obj> = kenv.extensions().iter().cloned().collect();
    let public_states: Vec<Obj> = if shared {
        Vec::new()
    } else {
        public.extensions().iter().cloned().collect()
    };
    let (exts, public_exts) = refreshed_states(
        &private_states,
        (!shared).then_some(&public_states[..]),
        slots,
        |idx| {
            // a persistent extension's: its imported entries added again (`addImportedFn`)
            if let Some(state) = crate::env::module_data::imported_state_again(&env, opts, idx)? {
                return Ok(Some(state));
            }
            registered
                .get(idx)
                .map(|ext| crate::env::environment::run_io_closure(ext.mk_initial()))
                .transpose()
        },
    )?;
    let exts = LArray::from_vec(exts);
    let public_exts = public_exts.map_or_else(|| exts.clone(), LArray::from_vec);
    let env = env.update_base(|base| base.with_public(public.with_extensions(public_exts.clone())));
    Ok(crate::env::environment::set_checked_sync(
        env,
        kenv.with_extensions(exts),
    ))
}

/// FR19: the extension states of a taken base's private view, and of its public view when it has
/// an array of its own (`None`: it shares the private view's, refreshed with it), with `fresh`'s
/// state for each slot of `slots` it gives one in place of the maker's, in both views: the public
/// view kept the maker's states, and a taking session exporting read its cells. The others are copies
/// of the maker's, so that each session writes counts of its own (FR52).
pub fn refreshed_states<E>(
    private: &[Obj],
    public: Option<&[Obj]>,
    slots: &[usize],
    mut fresh: impl FnMut(usize) -> Result<Option<Obj>, E>,
) -> Result<(Vec<Obj>, Option<Vec<Obj>>), E> {
    let mut private: Vec<Obj> = private.iter().map(Obj::own_copy).collect();
    let mut public = public.map(|p| p.iter().map(Obj::own_copy).collect::<Vec<Obj>>());
    for &idx in slots {
        let Some(state) = fresh(idx)? else {
            continue;
        };
        if let Some(slot) = public.as_mut().and_then(|p| p.get_mut(idx)) {
            *slot = state.clone();
        }
        if let Some(slot) = private.get_mut(idx) {
            *slot = state;
        }
    }
    Ok((private, public))
}

/// FR21: a base a session's import extends (spec 011 FR31): its modules the import's first, in
/// its order, read from the same regions; with what a taking session needs of it ([`take`]).
pub struct Prefix {
    pub env: LeanEnvironment,
    pub modules: usize,
    key: Digest,
    lazy: std::sync::Arc<Lazy>,
    registry: Digest,
    pub(crate) tables: Tables,
    asked: std::sync::Arc<slean_base::in_vain::Record>,
}

/// FR21: the base with the most modules that are the first of the import `s`'s, in its order,
/// read from the same regions (an unchanged file is read once per process), if any.
pub fn prefix(s: &lean_types::lean::environment::ImportState) -> Option<Prefix> {
    use lean_types::lean::compacted_region::{CompactedRegion, CompactedRegionApi as _};
    use lean_types::lean::environment::ImportStateApi as _;
    let names = s.module_names();
    let mut bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
    let mut best: Option<(usize, Prefix)> = None;
    for (i, b) in bases.iter().enumerate() {
        let env = b.env.get();
        let header = header(env);
        let bnames = header.module_names();
        let nb = bnames.len();
        if nb == 0 || nb > names.len() || best.as_ref().is_some_and(|(_, p)| p.modules >= nb) {
            continue;
        }
        if bnames.iter().zip(names.iter()).any(|(a, n)| a != n) {
            continue;
        }
        let regions = crate::elab::import::first_regions(s, nb);
        let bregions = header.regions();
        let same = |(x, y): (&_, &_)| {
            let (x, y): (&CompactedRegion, &CompactedRegion) = (x, y);
            x.root().as_obj().ptr_eq(y.root().as_obj())
        };
        if regions.len() != bregions.len() || !regions.iter().zip(bregions.iter()).all(same) {
            continue;
        }
        // spec 015 FR77
        if crate::compiler_ir::compiler::init_attr::same_libraries(env) {
            best = Some((
                i,
                Prefix {
                    env: env.clone(),
                    modules: nb,
                    key: b.key,
                    lazy: b.lazy.clone(),
                    registry: b.registry,
                    tables: b.tables.clone(),
                    asked: b.asked.clone(),
                },
            ));
        }
    }
    let (i, p) = best?;
    bases[i].used = tick();
    Some(p)
}

/// FR18 for an import that extends the base `p` (FR21), inside the import (its importing flag
/// set): the base's modules' initializers run in the bound session; `false` when its registries
/// are not then the base maker's (the import is then made cold).
pub fn run_base_initializers(
    p: &Prefix,
    opts: &lean_types::lean::data::options::Options,
) -> Result<bool, IoError> {
    if walked(p.key, &p.env, &p.lazy).is_err() {
        return Ok(false);
    }
    let t0 = std::time::Instant::now();
    crate::compiler_ir::compiler::init_attr::run_init_attrs(p.env.clone(), opts.clone())?;
    slean_base::logln!(
        "env-loader",
        "base initializers {} ms",
        t0.elapsed().as_millis()
    );
    if registry() != p.registry {
        slean_base::logln!(
            "env-loader",
            "base declined: the session's registries are not its maker's"
        );
        return Ok(false);
    }
    Ok(true)
}

/// FR19 for an import that extended the base `p`: the slots the base's walk found get the bound
/// session's initial states.
pub fn refresh_extended(
    env: LeanEnvironment,
    p: &Prefix,
    opts: &lean_types::lean::data::options::Options,
) -> Result<LeanEnvironment, IoError> {
    let slots = walked(p.key, &p.env, &p.lazy).unwrap_or_default();
    asked::as_well(&p.asked);
    refreshed(env, &slots, opts)
}

lean_obj::import! {
    /// `Runtime.markMultiThreaded a`: `a` and what it reaches made multi-threaded.
    fn mark_mt(a: Obj) -> Obj = "lean_runtime_mark_multi_threaded";
}
