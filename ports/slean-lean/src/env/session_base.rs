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
use lean_obj::graph::{Node, node};
use lean_obj::{LArray, Obj, Value};
use lean_types::lean::environment::EnvironmentHeaderApi as _;
use lean_types::lean::environment::LeanEnvironment;
use std::collections::HashSet;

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
    /// The cells its slots held when it was made, and those of the bases it extends ([`facts`]).
    cells: Vec<usize>,
    /// What [`facts`] needs, read in the maker session, and its result once a session first
    /// takes the base (a base never taken costs no walk).
    lazy: std::sync::Arc<Lazy>,
    /// When it was last made or taken ([`TICK`]): the least recent goes first.
    used: u64,
    /// spec 044 FR26: a base a `prepare` request made for one later session (its walk done
    /// already), outside the least-recently-used bound: when it was made; it goes once a session
    /// took or extended it, or [`PIN_TTL`] after it was made.
    pinned: Option<std::time::Instant>,
    /// spec 044 FR26: made with a stub ([`set_prepare_stub`]): it lacks the stubbed module, so no
    /// import may take it whole for its key (the prepare's header can name the same imports as
    /// the module it is for), only extend it.
    stubbed: bool,
    /// spec 044 FR26: where a stubbed base's import ended, for the import of the module it was
    /// made for to begin there ([`start_for`]).
    start: Option<Start>,
}

/// spec 044 FR26: where a base's import ended: its walk's state (`ImportState`: for a stubbed
/// pinned base, the closure up to the stub), the header's import statements (the stub's last),
/// the stub's own statements (a stubbed base's), the import's level and artifacts (`importArts`).
/// An import whose statements begin with the header's walks on from that state: only the modules
/// after the base's are read, and the stubbed module (a 2,801-module closure read again was 55 of
/// an extension's 132 ms; for an unstubbed base, 41-46 of 120-128).
#[derive(Clone)]
pub(crate) struct Start {
    pub(crate) state: lean_obj::Shared<Obj>,
    /// What the walk read, which the state says ([`Start::is_as_it_was`]): asked for by the header's statements.
    read: std::sync::Arc<slean_kernel_lean::headers::ImportRead>,
    stub_imports: Option<lean_obj::Shared<LArray<lean_types::lean::setup::Import>>>,
    level: u8,
    arts: lean_obj::Shared<Obj>,
    /// The base's modules (the state's).
    pub(crate) modules: usize,
}

/// Import statements `a` and `b` are the same statement: the module and its flags.
fn same_import(a: &lean_types::lean::setup::Import, b: &lean_types::lean::setup::Import) -> bool {
    use lean_types::lean::setup::ImportApi as _;
    a.module() == b.module()
        && a.import_all() == b.import_all()
        && a.is_exported() == b.is_exported()
        && a.is_meta() == b.is_meta()
}

impl Start {
    /// spec 014 FR105: whether the state says still what the walk read. Its names are those of the environments made of it, and the code
    /// of a file that had one can have written over them.
    fn is_as_it_was(&self) -> bool {
        let state = lean_types::lean::environment::ImportState::from_obj(self.state.get().clone());
        let says = crate::env::module_data::read_by_walk(&state);
        says.is_ok_and(|(modules, files, _)| {
            modules == self.read.modules && files == self.read.files
        })
    }

    /// Whether the import `s`, walked from this start with the artifacts `arts`, is the cold
    /// import's: the stubbed module's own statements (read now) are the stub's, for a stubbed
    /// base, and `arts` names the files the start's modules were read from. Otherwise why not.
    pub(crate) fn holds(
        &self,
        s: &lean_types::lean::environment::ImportState,
        arts: &Obj,
    ) -> Result<(), String> {
        use lean_types::lean::environment::ImportStateApi as _;

        // (what's written over while the walk goes on: the import's own statements are found again by these names)
        if !self.is_as_it_was() {
            return Err("its modules have other names".into());
        }
        if let Some(want) = &self.stub_imports {
            self.stub_holds(s, want.get())?;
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

    /// Whether the stubbed module's own statements, read by the import `s`, are the stub's
    /// (`want`). Otherwise why not.
    fn stub_holds(
        &self,
        s: &lean_types::lean::environment::ImportState,
        want: &LArray<lean_types::lean::setup::Import>,
    ) -> Result<(), String> {
        use lean_types::OptionApi as _;
        use lean_types::lean::environment::{ImportStateApi as _, ModuleDataApi as _};
        use lean_types::lean::setup::ImportApi as _;
        use slean_rt::containers::HashMapExt as _;
        let stub = self.read.itself.imports.last().ok_or("an empty header")?;
        let stub = lean_types::names::object(&stub.0);
        let m = s
            .module_name_map()
            .get(&stub)
            .cloned()
            .ok_or("the stubbed module is not imported")?;
        let recorded = crate::env::module_data::main_module_q(&m)
            .get()
            .cloned()
            .ok_or("the stubbed module has no data")?;
        let have = recorded.imports();
        if have.len() != want.len() || !have.iter().zip(want.iter()).all(|(a, b)| same_import(a, b))
        {
            let show = |i: &lean_types::lean::setup::Import| {
                format!(
                    "{}{}{}{}",
                    if i.is_exported() { "public " } else { "" },
                    if i.is_meta() { "meta " } else { "" },
                    if i.import_all() { "all " } else { "" },
                    i.module()
                )
            };
            let list = |l: &LArray<lean_types::lean::setup::Import>| {
                l.iter().map(show).collect::<Vec<_>>().join(", ")
            };
            return Err(format!(
                "{}'s import statements [{}] are not the stub's [{}]",
                stub,
                list(have),
                list(want)
            ));
        }
        Ok(())
    }
}

/// spec 044 FR26: the start of a base for an import of `imports` at `level`: one whose header's
/// statements begin `imports`, its files unchanged (the stubbed bases' first: theirs is the walk
/// of the module they were made for).
pub(crate) fn start_for(
    imports: &LArray<lean_types::lean::setup::Import>,
    level: u8,
) -> Option<Start> {
    if !lean_obj::session::bound() {
        return None;
    }
    // Snapshot matching candidates under `BASES`, then run `stale_file` disk/fs_view checks
    // outside the global mutex so concurrent sessions never serialize behind one import's scan.
    let candidates: Vec<(
        bool,
        LeanEnvironment,
        std::sync::Arc<Vec<Option<crate::elab::import::ReadFrom>>>,
        Start,
    )> = {
        let mut bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
        expire_pins(&mut bases);
        let mut matched: Vec<_> = bases
            .iter()
            .filter_map(|b| {
                let start = b.start.as_ref()?;
                let begins = start.level == level && start.read.begins(imports);
                begins.then(|| {
                    (
                        b.stubbed,
                        b.env.get().clone(),
                        b.files.clone(),
                        start.clone(),
                    )
                })
            })
            .collect();
        // order: any that matches does
        matched.sort_by_key(|(stubbed, _, _, _)| !*stubbed);
        matched
    };
    candidates.into_iter().find_map(|(_, env, files, start)| {
        (crate::compiler_ir::compiler::init_attr::same_libraries(&env)
            && start.is_as_it_was()
            && crate::elab::import::stale_file(&env, &files, start.arts.get()).is_none())
        .then_some(start)
    })
}

/// spec 044 FR26: the bound session's import ended with the state `s`, which says that its walk `read` this, at
/// `level` with the artifacts `arts`: the start its base keeps, if it makes one ([`Start`]; a
/// `prepare` request's with a stub keeps the stub's statements too).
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
        stub_imports: prepare_stub().map(|(_, imports)| lean_obj::Shared::new(imports)),
        level,
        arts: lean_obj::Shared::new(arts.clone()),
        modules: s.module_names().len(),
    };
    PIN.with(|p| *p.start.lock().unwrap_or_else(|e| e.into_inner()) = Some(start));
}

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

/// spec 044 FR26: how long a pinned base waits for the session it was made for.
const PIN_TTL: std::time::Duration = std::time::Duration::from_secs(60);

/// spec 044 FR26: whether the bound session's import is to be a pinned base (a `prepare` request,
/// [`pin_imports`]), and the modules of the base it made ([`pinned_modules`]).
#[derive(Default)]
struct Pin {
    on: std::sync::atomic::AtomicBool,
    modules: std::sync::atomic::AtomicUsize,
    /// The module the import takes as a stub ([`set_prepare_stub`]): its name and its own
    /// imports (module, `public`, `all`, `meta`).
    stub: crate::sync::Mutex<Option<(String, Vec<(String, bool, bool, bool)>)>>,
    /// Where its import ended ([`note_start`]), for its base.
    start: crate::sync::Mutex<Option<Start>>,
}

static PIN: lean_obj::session::SessionLocal<Pin> = lean_obj::session::SessionLocal::new();

/// spec 044 FR26: the bound session's import is kept as a pinned base, walked before the session
/// ends (a `prepare` request: Lake's scheduler asks for the import of a module's first modules
/// while the last of its imports compiles, and sends the module to the same worker).
pub fn pin_imports() {
    PIN.with(|p| p.on.store(true, std::sync::atomic::Ordering::Relaxed));
}

/// spec 044 FR26: the modules of the pinned base the bound session made, if it made one.
pub fn pinned_modules() -> Option<usize> {
    PIN.with(
        |p| match p.modules.load(std::sync::atomic::Ordering::Relaxed) {
            0 => None,
            n => Some(n),
        },
    )
}

/// spec 044 FR26: the bound session's import takes `module` (the last import of the module the
/// base is for, not built yet) as a stub: `imports`, its own import statements (module, `public`,
/// `all`, `meta`), are imported as that module imports them, so that the modules they bring get
/// the flags they have in the module's own import, and the module itself is left out. Its header
/// is then the module's import statements up to that one.
pub fn set_prepare_stub(module: String, imports: Vec<(String, bool, bool, bool)>) {
    PIN.with(|p| *p.stub.lock().unwrap_or_else(|e| e.into_inner()) = Some((module, imports)));
}

/// spec 044 FR26: the bound session's import stub ([`set_prepare_stub`]), as Lean values.
pub(crate) fn prepare_stub() -> Option<(
    lean_types::init::prelude::Name,
    LArray<lean_types::lean::setup::Import>,
)> {
    if !lean_obj::session::bound() {
        return None;
    }
    let stub = PIN.with(|p| p.stub.lock().unwrap_or_else(|e| e.into_inner()).clone())?;
    use lean_types::lean::setup::ImportApi as _;
    let name = |s: &str| {
        slean_init::core_data::init::meta::defs::string_to_name(lean_obj::LString::new(s))
    };
    let imports = stub
        .1
        .iter()
        .map(|(m, public, all, meta)| {
            lean_types::lean::setup::Import::mk(name(m), *all, *public, *meta)
        })
        .collect::<Vec<_>>();
    Some((name(&stub.0), LArray::from_vec(imports)))
}

/// spec 044 FR26: the pinned bases no session took within [`PIN_TTL`] go.
fn expire_pins(bases: &mut Vec<Base>) {
    bases.retain(|b| b.pinned.is_none_or(|t| t.elapsed() < PIN_TTL));
}

/// spec 044 FR26: the pinned bases a process keeps at once (`SLEAN_TUNE=session-pins`, default 16):
/// a process running every module of a build in sessions (Lake's in-process sessions, spec 044
/// DEC-8) held a pin for each module whose last import was compiling, 200 and more, and their
/// environments took it past its memory budget. The oldest goes first.
fn max_pins() -> usize {
    slean_base::env::tune::<usize>("session-pins").unwrap_or(16)
}

/// spec 044 FR26: the pinned base `p` was made for the import that found it, which declined to
/// extend it: it goes now rather than [`PIN_TTL`] later.
pub fn release_pin(p: &Prefix) {
    use lean_obj::Value as _;
    if !p.pinned {
        return;
    }
    BASES
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .retain(|b| !b.env.get().as_obj().ptr_eq(p.env.as_obj()));
}

/// A base's walk ([`facts`]), done by the first session that takes it.
struct Lazy {
    registries: Registries,
    inherited: HashSet<usize>,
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
pub fn facts(
    env: &LeanEnvironment,
    registries: &Registries,
    inherited: &HashSet<usize>,
) -> Result<Facts, String> {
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
    let states: Vec<Obj> = env.base().private().extensions().iter().cloned().collect();
    let paths = slean_base::debug("base-paths");
    let walk = |past| slots_to_refresh(&states, inherited, &shared, past, paths);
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
/// those states stay each session's.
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
/// state reaches what no session may share ([`step`]: a cell, also another slot's or one of
/// `inherited`, the slot cells of the bases this environment extends; an unfinished task, a
/// promise, an external object), by any path the Lean code reading it can follow: an interpreter
/// stub's context is not one ([`received`]). Objects in `shared` (which hold none: the constant
/// maps, the header) and those that are `past` are not walked. With `paths`, the path to each such object
/// is logged (`SLEAN_DEBUG=base-paths`). The walk borrows what it reads: no reference count moves. How many objects it
/// read comes with them.
pub fn slots_to_refresh(
    states: &[Obj],
    inherited: &HashSet<usize>,
    shared: &[usize],
    past: &dyn Fn(&Obj) -> bool,
    paths: bool,
) -> (Vec<(usize, &'static str)>, usize) {
    let mut walk = Walk::default();
    walk.seen.reserve(1 << 20);
    walk.seen.extend(shared.iter().copied());
    let known = walk.seen.len();
    let mut found = Vec::new();
    let mut slot_cells: HashSet<usize> = inherited.clone();
    for (idx, st) in states.iter().enumerate() {
        if matches!(node(st), Node::Ref(_)) && !lean_obj::graph::is_global_cell(st) {
            found.push((idx, "a reference cell"));
            slot_cells.insert(st.addr());
        }
    }
    for (idx, state) in states.iter().enumerate() {
        if slot_cells.contains(&state.addr()) {
            continue;
        }
        if let Some(what) = mutable_in(state, past, &mut walk, &slot_cells, paths.then_some(idx)) {
            found.push((idx, what));
        }
    }
    // order: an extension's index is its own
    found.sort_by_key(|&(idx, _)| idx);
    (found, walk.seen.len() - known)
}

/// What [`facts`]'s walks read, across a base's slots: each object once, and, of those read, the
/// ones that reach what no session may share, with what. A slot whose walk reaches an object
/// another slot's walk read already is marked as that object is: one shared `seen` alone passed it
/// over, and a second slot reaching the maker's cell through it was left sharing it (spec 044 FR19).
#[derive(Default)]
struct Walk {
    seen: slean_base::hash::table::FxHashSet<usize>,
    /// The objects whose walk has not ended: one reached again before its walk ends closes a cycle
    /// (only through a cell or a lazy value, which a walk does not enter; counted as mutable).
    open: slean_base::hash::table::FxHashSet<usize>,
    found: slean_base::hash::table::FxHashMap<usize, &'static str>,
}

/// Whether a closure's function is an interpreter stub's, whose first [`STUB_CONTEXT`] fixed
/// arguments are the interpreter's context: the environment and options it runs on and the
/// declaration (slean-ir's `stub_closure`), which the Lean code it runs never receives. Set by the
/// interpreter's crate ([`set_stub_test`]).
static STUB_TEST: crate::sync::OnceLock<fn(usize) -> bool> = crate::sync::OnceLock::new();

/// The fixed arguments of an interpreter stub's closure that are its context ([`STUB_TEST`]).
const STUB_CONTEXT: usize = 3;

/// spec 044 FR19: registers how [`facts`] tells an interpreter stub's closure ([`STUB_TEST`]).
pub fn set_stub_test(test: fn(usize) -> bool) {
    let _ = STUB_TEST.set(test);
}

/// The fixed arguments of the closure of `fun` that its code receives: all of them, but an
/// interpreter stub's context ([`STUB_TEST`]): the environment a stub closure captured is the one
/// its declaration is looked up in, whose extension states no Lean code reads through it.
pub(crate) fn received(fun: usize, fixed: &[Obj]) -> &[Obj] {
    if STUB_TEST.get().is_some_and(|t| t(fun)) {
        fixed.get(STUB_CONTEXT..).unwrap_or_default()
    } else {
        fixed
    }
}

/// The objects the walk goes on to from one it read ([`step`]).
enum Next<'a> {
    None,
    One(&'a Obj),
    Many(&'a [Obj]),
}

impl<'a> Next<'a> {
    fn iter(&self) -> impl Iterator<Item = &'a Obj> + use<'a> {
        let (one, many): (Option<&'a Obj>, &'a [Obj]) = match *self {
            Next::None => (None, &[]),
            Next::One(o) => (Some(o), &[]),
            Next::Many(m) => (None, m),
        };
        one.into_iter().chain(many.iter())
    }
}

/// What the object `o` is that no session may share ([`mutable_in`]), and the objects the walk goes
/// on to: a constructor's and an array's fields, the arguments a closure's code receives, a
/// computed thunk's value or the closure an uncomputed one runs, a finished task's value. An imported parser that
/// nobody has used yet holds the environment it is made in (since v4.37), whose extension states have cells: it is
/// each session's, and the walk does not go through that environment, compiled code and all, to find so. A cell that is neither a global cell nor a slot's own (the slots whose state it is
/// are refreshed: a second slot reaching it would keep the maker's), an unfinished task, a promise
/// and an external object (a mutex, a channel, `RealizeParts`, which hold what their code changes;
/// not a Rust closure's function, `lean_obj::closure::is_function_box`) are such.
fn step<'a>(o: &'a Obj, slot_cells: &HashSet<usize>) -> (Option<&'static str>, Next<'a>) {
    use slean_rt::lean::{LeanExternal, LeanPromise, LeanTask};
    match node(o) {
        Node::Ctor { fields, .. } | Node::Array(fields) => (None, Next::Many(fields)),
        Node::Closure { fun, fixed, .. } => (None, Next::Many(received(fun, fixed))),
        Node::Thunk(Some(v)) => (None, Next::One(v)),
        Node::Thunk(None) => match lean_obj::graph::thunk_closure(o) {
            Some(c) if crate::parser::safe::extension::is_unused_parser(c) => {
                (Some("a parser not used yet"), Next::None)
            }
            Some(c) => (None, Next::One(c)),
            None => (None, Next::None),
        },
        Node::Ref(_) if lean_obj::graph::is_global_cell(o) => (None, Next::None),
        Node::Ref(_) if slot_cells.contains(&o.addr()) => {
            (Some("another slot's reference cell"), Next::None)
        }
        Node::Ref(_) => (Some("a reference cell"), Next::None),
        Node::Opaque(t) if t == LeanTask as u8 => {
            match lean_obj::LTask::<Obj>::cast_ref(o).try_get() {
                Some(v) => (None, Next::One(v)),
                None => (Some("an unfinished task"), Next::None),
            }
        }
        Node::Opaque(t) if t == LeanPromise as u8 => (Some("a promise"), Next::None),
        Node::Opaque(t) if t == LeanExternal as u8 && !lean_obj::closure::is_function_box(o) => {
            (Some("an external object"), Next::None)
        }
        _ => (None, Next::None),
    }
}

/// What [`facts`]'s walk of one slot's state finds that no other session may share ([`step`]),
/// through any object it reaches, also one an earlier slot's walk read ([`Walk`]). Scalars and
/// objects that are `past` aren't walked. It borrows what
/// it reads: no reference count moves. With `paths` (a slot's index: `SLEAN_DEBUG=base-paths`), it
/// logs the path to each such object.
fn mutable_in<'a>(
    root: &'a Obj,
    past: &dyn Fn(&Obj) -> bool,
    walk: &mut Walk,
    slot_cells: &HashSet<usize>,
    paths: Option<usize>,
) -> Option<&'static str> {
    // depth first, each object left once every object it reaches was: what they reach is its
    enum Visit<'a> {
        Enter(&'a Obj, String),
        Leave(&'a Obj),
    }
    let mut todo = vec![Visit::Enter(root, String::new())];
    while let Some(v) = todo.pop() {
        match v {
            Visit::Enter(o, path) => {
                if o.is_scalar() || past(o) || !walk.seen.insert(o.addr()) {
                    continue;
                }
                let (what, next) = step(o, slot_cells);
                if let Some(what) = what {
                    if let Some(idx) = paths {
                        slean_base::logln!("env-loader", "base: slot {idx}: {what} at {path}");
                    }
                    walk.found.insert(o.addr(), what);
                    continue;
                }
                walk.open.insert(o.addr());
                todo.push(Visit::Leave(o));
                for (i, n) in next.iter().enumerate() {
                    let at = if paths.is_some() {
                        format!("{path}/{}.{i}", o.tag().unwrap_or(0))
                    } else {
                        String::new()
                    };
                    todo.push(Visit::Enter(n, at));
                }
            }
            Visit::Leave(o) => {
                walk.open.remove(&o.addr());
                let (_, next) = step(o, slot_cells);
                let what = next.iter().find_map(|n| {
                    walk.found
                        .get(&n.addr())
                        .copied()
                        .or_else(|| walk.open.contains(&n.addr()).then_some("a cycle"))
                });
                if let Some(what) = what {
                    walk.found.insert(o.addr(), what);
                }
            }
        }
    }
    walk.found.get(&root.addr()).copied()
}

/// FR17: offers `env`, the import `key` the bound session just made, as a base for the later
/// sessions, unless it has fewer than [`min_modules`] modules, or a base holds nine tenths of it
/// already (extending that one again costs less than a base), or a function of an extension did for it
/// what each file's import does ([`extension_function`]). The environment is made
/// multi-threaded (`Runtime.markMultiThreaded`, a few milliseconds) and kept, the least recently
/// used base going past [`max_bases`]; its states are walked ([`facts`], under a second for 2,800
/// modules) before the session goes on with it. `tables` is what its extensions began with.
pub fn offer(key: Digest, env: LeanEnvironment, tables: Tables) -> LeanEnvironment {
    use lean_types::lean::environment::{
        KernelEnvironmentApi as _, LeanEnvironmentApi as _, VisibilityMapApi as _,
    };
    let modules = header(&env).module_names().len();
    let pinned =
        lean_obj::session::bound() && PIN.with(|p| p.on.load(std::sync::atomic::Ordering::Relaxed));
    let stubbed =
        pinned && PIN.with(|p| p.stub.lock().unwrap_or_else(|e| e.into_inner()).is_some());
    if !pinned && (modules < min_modules() || max_bases() == 0 || !repeated(key)) {
        return env;
    }
    if ACTED.get() {
        return env;
    }
    let inherited: HashSet<usize> = {
        let bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
        if bases.iter().any(|b| b.key == key && b.stubbed == stubbed) {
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
        if !pinned && covered * 10 >= modules * 9 {
            return env;
        }
        bases.iter().flat_map(|b| b.cells.iter().copied()).collect()
    };
    // What only the bound session can read: its registries and what its files were.
    let registry = registry();
    let registries = registries();
    let files = crate::elab::import::module_files(&env);
    // Shared from now on: every reference count it reaches is atomic, so that the sessions taking
    // it may hold its objects on their threads; freed once no session or base holds it.
    let env = LeanEnvironment::from_obj(mark_mt(env.into_obj()));
    // The cells its slots hold (no walk: a slot's own state).
    let cells: Vec<usize> = env
        .base()
        .private()
        .extensions()
        .iter()
        .filter(|st| matches!(node(st), Node::Ref(_)) && !lean_obj::graph::is_global_cell(st))
        .map(|st| st.addr())
        .chain(inherited.iter().copied())
        .collect();
    let mut bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
    if bases.iter().any(|b| b.key == key && b.stubbed == stubbed) {
        return env;
    }
    expire_pins(&mut bases);
    if !pinned {
        while bases.iter().filter(|b| b.pinned.is_none()).count() >= max_bases() {
            // order: which goes; no answer depends on it
            match (0..bases.len())
                .filter(|&i| bases[i].pinned.is_none())
                .min_by_key(|&i| bases[i].used)
            {
                Some(i) => drop(bases.remove(i)),
                None => break,
            }
        }
    } else {
        // the oldest pins go first past the process's bound
        while bases.iter().filter(|b| b.pinned.is_some()).count() >= max_pins() {
            // order: which goes; no answer depends on it
            match (0..bases.len())
                .filter(|&i| bases[i].pinned.is_some())
                .min_by_key(|&i| bases[i].pinned)
            {
                Some(i) => drop(bases.remove(i)),
                None => break,
            }
        }
    }
    slean_base::logln!(
        "env-loader",
        "base {modules}{}{}",
        if pinned { " pinned" } else { "" },
        importer()
    );
    let lazy = std::sync::Arc::new(Lazy {
        registries,
        inherited,
        facts: crate::sync::OnceLock::new(),
    });
    bases.push(Base {
        key,
        env: lean_obj::Shared::new(env.clone()),
        files: std::sync::Arc::new(files),
        registry,
        tables,
        cells,
        lazy: lazy.clone(),
        used: tick(),
        pinned: pinned.then(std::time::Instant::now),
        stubbed,
        start: PIN.with(|p| p.start.lock().unwrap_or_else(|e| e.into_inner()).take()),
    });
    drop(bases);
    // FR19: the walk is done now, on the thread that made the import, before its session goes on
    // with it: walked later, by the first session taking it, it raced the maker's own use of the
    // environment (a cell written, a thunk forced while the walk read it).
    if walked(key, &env, &lazy).is_ok() && pinned {
        PIN.with(|p| {
            p.modules
                .store(modules, std::sync::atomic::Ordering::Relaxed)
        });
    }
    env
}

/// The slots a taking session refreshes, the base's walk done once ([`facts`]); an error when the
/// base holds what no session may share (the base is then dropped).
fn walked(key: Digest, env: &LeanEnvironment, lazy: &Lazy) -> Result<Vec<usize>, String> {
    lazy.facts
        .get_or_init(|| {
            let t0 = std::time::Instant::now();
            let r = facts(env, &lazy.registries, &lazy.inherited);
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
pub struct Making(Option<(Digest, std::sync::Arc<InFlight>, slean_base::scoped::IfLeft)>);

impl Making {
    /// The import `key`, which the bound session makes from now on and no other does.
    fn new(
        key: Digest,
        others: &mut std::collections::HashMap<Digest, std::sync::Arc<InFlight>>,
    ) -> Making {
        let import = std::sync::Arc::<InFlight>::default();
        others.insert(key, import.clone());
        if let Some(s) = lean_obj::session::current() {
            let import = import.clone();
            s.if_stopped(move || import.over(key));
        }
        let left = {
            let import = import.clone();
            slean_base::scoped::if_left(move || import.over(key))
        };
        Making(Some((key, import, left)))
    }
}

impl Drop for Making {
    fn drop(&mut self) {
        if let Some((key, import, _)) = &self.0 {
            import.over(*key);
        }
    }
}

/// An import a session is making ([`Making`]): whether it ended, and its waiters' wake-up.
#[derive(Default)]
struct InFlight {
    done: crate::sync::Mutex<bool>,
    woken: slean_base::sync::Condvar,
}

impl InFlight {
    /// The import `key`, this one, was made or never will be.
    fn over(self: &std::sync::Arc<Self>, key: Digest) {
        let mut making = IN_FLIGHT.lock().unwrap_or_else(|e| e.into_inner());
        if making
            .get(&key)
            .is_some_and(|m| std::sync::Arc::ptr_eq(m, self))
        {
            making.remove(&key);
        }
        drop(making);
        *self.done.lock().unwrap_or_else(|e| e.into_inner()) = true;
        self.woken.notify_all();
    }
}

/// The imports sessions are making now, by key ([`Making`]).
static IN_FLIGHT: crate::sync::LazyLock<
    crate::sync::Mutex<std::collections::HashMap<Digest, std::sync::Arc<InFlight>>>,
> = crate::sync::LazyLock::new(Default::default);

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
    let maker = {
        let mut m = IN_FLIGHT.lock().unwrap_or_else(|e| e.into_inner());
        match m.get(&key) {
            Some(f) => f.clone(),
            None => return Ok(Err(Making::new(key, &mut m))),
        }
    };
    // a second session making the import: its maker offers it ([`repeated`])
    *SEEN
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .entry(key)
        .or_insert(0) += 1;
    slean_base::concurrency::resting(|| {
        let done = maker.done.lock().unwrap_or_else(|e| e.into_inner());
        drop((maker.woken).wait_timeout_while(done, MAKER_WAIT, |done| !*done));
    });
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
    let (env, files, refresh, registry_then, tables) = {
        let mut bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
        expire_pins(&mut bases);
        let Some(k) = bases.iter().position(|b| b.key == key && !b.stubbed) else {
            return Ok(Took::NoBase);
        };
        let b = &bases[k];
        (
            b.env.get().clone(),
            b.files.clone(),
            b.lazy.clone(),
            b.registry,
            b.tables.clone(),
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
            if let Some(k) = bases.iter().position(|b| {
                b.key == key && !b.stubbed && std::sync::Arc::ptr_eq(&b.files, &files)
            }) {
                bases.remove(k);
            }
            return Ok(Took::NoBase);
        }
        let Some(k) = bases
            .iter()
            .position(|b| b.key == key && !b.stubbed && std::sync::Arc::ptr_eq(&b.files, &files))
        else {
            // Another thread already consumed this pinned base or evicted it while we checked.
            return Ok(Took::NoBase);
        };
        bases[k].used = tick();
        // spec 044 FR26: a pinned base is the one session's it was made for
        if bases[k].pinned.is_some() {
            bases.remove(k);
        }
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
    /// spec 044 FR26: a pinned base, which goes once the import extended it.
    pinned: bool,
}

/// FR21: the base with the most modules that are the first of the import `s`'s, in its order,
/// read from the same regions (an unchanged file is read once per process), if any.
pub fn prefix(s: &lean_types::lean::environment::ImportState) -> Option<Prefix> {
    use lean_types::lean::compacted_region::CompactedRegionApi as _;
    use lean_types::lean::environment::ImportStateApi as _;
    let names = s.module_names();
    let mut bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
    expire_pins(&mut bases);
    let mut best: Option<(usize, Prefix)> = None;
    for (i, b) in bases.iter().enumerate() {
        let env = b.env.get();
        let header = header(env);
        let bnames = header.module_names();
        let nb = bnames.len();
        if nb == 0 || nb > names.len() || best.as_ref().is_some_and(|(_, p)| p.modules >= nb) {
            continue;
        }
        if let Some((k, (a, n))) = bnames
            .iter()
            .zip(names.iter())
            .enumerate()
            .find(|(_, (a, n))| a != n)
        {
            // spec 044 FR26: why a pinned base, made for this module, does not serve it
            if b.pinned.is_some() {
                slean_base::logln!(
                    "env-loader",
                    "pinned base {nb}: module {k} is {} where the import has {}{}",
                    a.to_string(),
                    n.to_string(),
                    importer()
                );
            }
            continue;
        }
        let regions = crate::elab::import::first_regions(s, nb);
        let bregions = header.regions();
        let differ = (regions.len() != bregions.len())
            .then_some(regions.len().min(nb))
            .or_else(|| {
                regions
                    .iter()
                    .zip(bregions.iter())
                    .position(|(x, y)| !x.root().as_obj().ptr_eq(y.root().as_obj()))
            });
        if let Some(k) = differ {
            if b.pinned.is_some() {
                use lean_types::lean::environment::{
                    EffectiveImportApi as _, EnvironmentHeaderApi as _, ImportedModuleApi as _,
                };
                use lean_types::lean::setup::ImportApi as _;
                use slean_rt::containers::HashMapExt as _;
                // the first module the import brings with other flags than the base has it
                let flags = |i: &lean_types::lean::environment::EffectiveImport| {
                    let m = i.to_import();
                    (
                        m.import_all(),
                        m.is_exported(),
                        m.is_meta(),
                        i.has_data(),
                        i.ir_phases() as u8,
                    )
                };
                let other = header
                    .modules()
                    .iter()
                    .zip(names.iter())
                    .enumerate()
                    .find_map(|(j, (bm, n))| {
                        let im = s.module_name_map().get(n)?.to_effective_import();
                        let (fb, fi) = (flags(bm), flags(&im));
                        (fb != fi).then(|| {
                            format!(
                                "module {j} ({}) as (all, public, meta, data, IR phases) {fb:?} in the base, {fi:?} in the import",
                                n
                            )
                        })
                    });
                slean_base::logln!(
                    "env-loader",
                    "pinned base {nb}: its {} regions, the import's first modules' {} (at {k}); {}{}",
                    bregions.len(),
                    regions.len(),
                    other.unwrap_or_else(|| "the same flags".into()),
                    importer()
                );
            }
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
                    pinned: b.pinned.is_some(),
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
    if p.pinned {
        use lean_obj::Value as _;
        BASES
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .retain(|b| !b.env.get().as_obj().ptr_eq(p.env.as_obj()));
    }
    refreshed(env, &slots, opts)
}

lean_obj::import! {
    /// `Runtime.markMultiThreaded a`: `a` and what it reaches made multi-threaded.
    fn mark_mt(a: Obj) -> Obj = "lean_runtime_mark_multi_threaded";
}
