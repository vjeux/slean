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

use crate::env::environment::header;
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
    key: u64,
    env: lean_obj::Shared<LeanEnvironment>,
    files: std::sync::Arc<Vec<Option<slean_olean::archive::FileId>>>,
    registry: u64,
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
    /// spec 043 FR13: what the maker's import read of the imports' state, when it sank its reads
    /// (`None` otherwise): a session taking the base depends on it as on its own import.
    reads: Option<std::sync::Arc<slean_record::import_reads::ImportReads>>,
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
    header: lean_obj::Shared<LArray<lean_types::lean::setup::Import>>,
    stub_imports: Option<lean_obj::Shared<LArray<lean_types::lean::setup::Import>>>,
    level: u8,
    arts: lean_obj::Shared<Obj>,
    /// The base's modules (the state's).
    pub(crate) modules: usize,
}

/// Import statements `a` and `b` are the same statement: the module and its flags.
fn same_import(a: &lean_types::lean::setup::Import, b: &lean_types::lean::setup::Import) -> bool {
    use lean_types::lean::setup::ImportApi as _;
    lean_types::externs::init::prelude::name_beq(a.module(), b.module())
        && a.import_all() == b.import_all()
        && a.is_exported() == b.is_exported()
        && a.is_meta() == b.is_meta()
}

impl Start {
    /// Whether the import `s`, walked from this start with the artifacts `arts`, is the cold
    /// import's: the stubbed module's own statements (read now) are the stub's, for a stubbed
    /// base, and `arts` names the files the start's modules were read from. Otherwise why not.
    pub(crate) fn holds(
        &self,
        s: &lean_types::lean::environment::ImportState,
        arts: &Obj,
    ) -> Result<(), String> {
        use lean_types::OptionApi as _;
        use lean_types::lean::environment::{ImportStateApi as _, ModuleDataApi as _};
        use lean_types::lean::setup::ImportApi as _;
        use slean_rt::containers::HashMapExt as _;
        if let Some(want) = &self.stub_imports {
            self.stub_holds(s, want.get())?;
        }
        let start = lean_types::lean::environment::ImportState::from_obj(self.state.get().clone());
        if let Some(n) = start
            .module_names()
            .iter()
            .find(|n| !crate::env::module_data::same_arts(arts, self.arts.get(), n))
        {
            return Err(format!(
                "{}'s artifacts are other files",
                crate::env::module_data::name_string(n)
            ));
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
        let header = self.header.get();
        let stub = header
            .iter()
            .last()
            .ok_or("an empty header")?
            .module()
            .clone();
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
                    crate::env::module_data::name_string(i.module())
                )
            };
            let list = |l: &LArray<lean_types::lean::setup::Import>| {
                l.iter().map(show).collect::<Vec<_>>().join(", ")
            };
            return Err(format!(
                "{}'s import statements [{}] are not the stub's [{}]",
                crate::env::module_data::name_string(&stub),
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
        std::sync::Arc<Vec<Option<slean_olean::archive::FileId>>>,
        Start,
    )> = {
        let mut bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
        expire_pins(&mut bases);
        let mut matched: Vec<_> = bases
            .iter()
            .filter_map(|b| {
                let start = b.start.as_ref()?;
                let header = start.header.get();
                let begins = start.level == level
                    && header.len() <= imports.len()
                    && header
                        .iter()
                        .zip(imports.iter())
                        .all(|(a, b)| same_import(a, b));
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
        matched.sort_by_key(|(stubbed, _, _, _)| !*stubbed);
        matched
    };
    candidates.into_iter().find_map(|(_, env, files, start)| {
        crate::elab::import::stale_file(&env, &files)
            .is_none()
            .then_some(start)
    })
}

/// spec 044 FR26: the bound session's import ended with the state `s`, walked from `header` at
/// `level` with the artifacts `arts`: the start its base keeps, if it makes one ([`Start`]; a
/// `prepare` request's with a stub keeps the stub's statements too).
pub(crate) fn note_start(
    s: &lean_types::lean::environment::ImportState,
    header: &LArray<lean_types::lean::setup::Import>,
    level: u8,
    arts: &Obj,
) {
    use lean_types::lean::environment::ImportStateApi as _;
    if !lean_obj::session::bound() {
        return;
    }
    let start = Start {
        state: lean_obj::Shared::new(s.clone().into_obj()),
        header: lean_obj::Shared::new(header.clone()),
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
static IMPORTER: lean_obj::session::SessionLocal<std::sync::Mutex<String>> =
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
    stub: std::sync::Mutex<Option<(String, Vec<(String, bool, bool, bool)>)>>,
    /// Where its import ended ([`note_start`]), for its base.
    start: std::sync::Mutex<Option<Start>>,
}

static PIN: lean_obj::session::SessionLocal<Pin> = lean_obj::session::SessionLocal::new();

/// spec 044 FR17, FR23: what the bound session did with bases: whether its import is to be walked
/// once offered ([`walk_at_offer`]), and whether it took one ([`took_base`]).
#[derive(Default)]
struct Use {
    walk: std::sync::atomic::AtomicBool,
    took: std::sync::atomic::AtomicBool,
}

static USE: lean_obj::session::SessionLocal<Use> = lean_obj::session::SessionLocal::new();

/// spec 044 FR23: the bound session's import, once offered as a base, is walked before the session
/// ends rather than by the first session that takes it: a session server's warm-up, whose base
/// the next run takes with nothing left to do.
pub fn walk_at_offer() {
    USE.with(|u| u.walk.store(true, std::sync::atomic::Ordering::Relaxed));
}

/// spec 044 FR17: whether the bound session's import took a base ([`take`]).
pub fn took_base() -> bool {
    lean_obj::session::bound() && USE.with(|u| u.took.load(std::sync::atomic::Ordering::Relaxed))
}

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
    facts: std::sync::OnceLock<Result<Vec<usize>, String>>,
}

/// The clock of [`Base::used`].
static TICK: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn tick() -> u64 {
    TICK.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

static BASES: std::sync::Mutex<Vec<Base>> = std::sync::Mutex::new(Vec::new());

/// FR17: how many bases a process keeps unless told: none. A cold build's sessions each import
/// another header, so a whole base is almost never taken, and the prefixes extended and the bases
/// declined cost more than they saved (a cold Mathlib cone's 936 modules, 8 sessions a worker: 171 s
/// with none against 184 s with 8; 136 s against 215 s on another machine). A server whose sessions
/// import the same headers again (the language server's file workers, the command line's runs)
/// asks for some ([`keep_bases`]).
static DEFAULT_BASES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// FR17: the process keeps `n` bases unless `SLEAN_TUNE=session-bases` says otherwise: for a
/// server whose sessions import the same headers again.
pub fn keep_bases(n: usize) {
    DEFAULT_BASES.store(n, std::sync::atomic::Ordering::Relaxed);
}

/// FR17: the process offers an import as a base only once another session made the same import
/// before ([`offer_repeated_imports`]).
static REPEATED_ONLY: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// How many sessions of the process made each import, by key, while [`REPEATED_ONLY`].
static SEEN: std::sync::LazyLock<std::sync::Mutex<std::collections::HashMap<u64, u32>>> =
    std::sync::LazyLock::new(Default::default);

/// FR17: the process keeps `n` bases, each an import that at least two of its sessions made: the
/// second session making an import offers it, and the later ones take it. For Lake building a
/// package's modules in-process, whose modules often share a header (a package's 552 modules made
/// 337 imports, two of them 190 times between them) where each made its own environment, while the
/// modules of a cone each make another import, which then costs nothing more (a base of every
/// import cost a cold Mathlib cone 8% to 58%, [`DEFAULT_BASES`]).
pub fn offer_repeated_imports(n: usize) {
    REPEATED_ONLY.store(true, std::sync::atomic::Ordering::Relaxed);
    keep_bases(n);
}

/// Whether the import `key` the bound session made is to be offered as a base under
/// [`offer_repeated_imports`]: another session made it before.
fn repeated(key: u64) -> bool {
    if !REPEATED_ONLY.load(std::sync::atomic::Ordering::Relaxed) {
        return true;
    }
    let mut seen = SEEN.lock().unwrap_or_else(|e| e.into_inner());
    let n = seen.entry(key).or_insert(0);
    *n += 1;
    *n >= 2
}

/// FR17: how many bases a process keeps (`SLEAN_TUNE=session-bases`, else [`keep_bases`]'s, else
/// none): past it, the least recently made or taken goes, freed once no session holds it.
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
pub fn registry() -> u64 {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use std::hash::{Hash as _, Hasher as _};
    // within one process (the fingerprints compared are this process's): fixed keys
    let mut h = std::collections::hash_map::DefaultHasher::new();
    for e in crate::env::environment::registered_extensions() {
        crate::env::module_data::name_string(&lean_types::compat::env_ext_name(&e)).hash(&mut h);
    }
    1u8.hash(&mut h);
    for d in crate::env::module_data::persistent_env_extensions().iter() {
        crate::env::module_data::name_string(d.name()).hash(&mut h);
        d.to_env_extension().idx().to_u64().hash(&mut h);
    }
    h.finish()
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
            .map(|e| crate::env::module_data::name_string(&lean_types::compat::env_ext_name(&e)))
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
}

/// FR19: the slots of `env`'s extension states that reach a reference cell, promise or
/// unfinished task a session made (its objects in mapped module files excluded: a region holds
/// none); an error naming the first one that belongs to a persistent extension, whose state
/// cannot be made again from its initial state alone. A computed lazy state is walked; one not
/// computed yet is pure by construction (spec 017 FR23).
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
    let mapped = |a: usize| {
        let i = files.partition_point(|&(lo, _)| lo <= a);
        i > 0 && a < files[i - 1].1
    };
    // The constant maps and the header hold no cell: an environment a state captured shares them
    // with this one, and is not walked through them again (most of the walk's objects otherwise).
    let mut seen: rustc_hash::FxHashSet<usize> =
        rustc_hash::FxHashSet::with_capacity_and_hasher(1 << 20, Default::default());
    let debug_paths = slean_base::debug("base-paths");
    for kenv in [env.base().private(), env.base().public()] {
        seen.insert(kenv.constants().as_obj().addr());
        seen.insert(kenv.const2_mod_idx().as_obj().addr());
        seen.insert(kenv.header().as_obj().addr());
    }
    let mut refresh = Vec::new();
    let exts = env.base().private().extensions().clone();
    // A slot whose state is a cell the maker made (a cache an extension keeps per environment:
    // Mathlib's `LibraryRewrite`'s `IO.mkRef none`) gets its initial state again in each taking
    // session. The same cell reached from elsewhere is an environment some state captured whole
    // (an interpreted closure's, a delaborator's): code reads an extension's state from the
    // environment it is given, not from one a closure captured, so that copy is left as it is.
    // The cells of the bases this environment extends are such caches too, refreshed in it.
    let mut slot_cells: HashSet<usize> = inherited.clone();
    for (idx, st) in exts.iter().enumerate() {
        if matches!(node(st), Node::Ref(_)) && !lean_obj::graph::is_global_cell(st) {
            refresh.push(idx);
            slot_cells.insert(st.addr());
        }
    }
    for (idx, state) in exts.iter().enumerate() {
        if slot_cells.contains(&state.addr()) {
            let name = names.get(idx).cloned().unwrap_or_else(|| format!("#{idx}"));
            slean_base::logln!(
                "env-loader",
                "base: {name}'s state (a reference cell) is each session's{}",
                importer()
            );
            continue;
        }
        // The walk borrows what it reads: no reference count moves and no path is built (with
        // them, a Mathlib-sized base's walk took most of a second); `SLEAN_DEBUG=base-paths`
        // walks with the paths, for the log.
        let mutable = if debug_paths {
            mutable_with_paths(idx, state, &mapped, &mut seen, &slot_cells)
        } else {
            mutable_in(state, &mapped, &mut seen, &slot_cells)
        };
        if let Some(what) = mutable {
            let name = names.get(idx).cloned().unwrap_or_else(|| format!("#{idx}"));
            // a persistent extension's state is made again from its imported entries, by the
            // taking session's own registration (`attributeExtension`'s attributes capture the
            // cells their modules' initializers made: 30-36 prepares a build had no base)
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
            refresh.push(idx);
        }
    }
    Ok(Facts { refresh })
}

/// What [`facts`]'s walk of one slot's state finds that no other session may share: a reference
/// cell a session made (neither a global cell nor a slot's own), an unfinished task or a promise;
/// the last one found. Scalars, objects in mapped regions and objects `seen` already are not
/// walked. It borrows what it reads: no reference count moves.
fn mutable_in<'a>(
    root: &'a Obj,
    mapped: &dyn Fn(usize) -> bool,
    seen: &mut rustc_hash::FxHashSet<usize>,
    slot_cells: &HashSet<usize>,
) -> Option<&'static str> {
    let mut mutable = None;
    let mut todo: Vec<&'a Obj> = vec![root];
    while let Some(o) = todo.pop() {
        if o.tag().is_none() || mapped(o.addr()) || !seen.insert(o.addr()) {
            continue;
        }
        match node(o) {
            Node::Ctor { fields, .. } => todo.extend(fields),
            Node::Array(fields) => todo.extend(fields),
            Node::Closure { fixed, .. } => todo.extend(fixed),
            Node::Thunk(Some(v)) => todo.push(v),
            Node::Ref(_) if lean_obj::graph::is_global_cell(o) => {}
            Node::Ref(_) if slot_cells.contains(&o.addr()) => {}
            Node::Ref(_) => mutable = Some("a reference cell"),
            Node::Opaque(t) if t == slean_rt::lean::LeanTask as u8 => {
                match lean_obj::LTask::<Obj>::cast_ref(o).try_get() {
                    Some(v) => todo.push(v),
                    None => mutable = Some("an unfinished task"),
                }
            }
            Node::Opaque(t) if t == slean_rt::lean::LeanPromise as u8 => {
                mutable = Some("a promise")
            }
            _ => {}
        }
    }
    mutable
}

/// [`mutable_in`], logging the path to each local cell it finds (`SLEAN_DEBUG=base-paths`).
fn mutable_with_paths(
    idx: usize,
    state: &Obj,
    mapped: &dyn Fn(usize) -> bool,
    seen: &mut rustc_hash::FxHashSet<usize>,
    slot_cells: &HashSet<usize>,
) -> Option<&'static str> {
    let mut todo = vec![(state, String::new())];
    let mut mutable = None;
    while let Some((o, path)) = todo.pop() {
        if o.tag().is_none() || mapped(o.addr()) || !seen.insert(o.addr()) {
            continue;
        }
        let at = |kind: String, i: usize| format!("{path}/{kind}.{i}");
        match node(o) {
            Node::Ctor { tag, fields, .. } => todo.extend(
                fields
                    .iter()
                    .enumerate()
                    .map(|(i, f)| (f, at(format!("c{tag}"), i))),
            ),
            Node::Array(fields) => todo.extend(
                fields
                    .iter()
                    .enumerate()
                    .map(|(i, f)| (f, at("a".into(), i))),
            ),
            Node::Closure { fun, fixed, .. } => todo.extend(
                fixed
                    .iter()
                    .enumerate()
                    .map(|(i, f)| (f, at(format!("f{fun:#x}"), i))),
            ),
            Node::Thunk(Some(v)) => todo.push((v, at("t".into(), 0))),
            Node::Ref(_) if lean_obj::graph::is_global_cell(o) => {}
            Node::Ref(_) if slot_cells.contains(&o.addr()) => {}
            Node::Ref(_) => {
                slean_base::logln!("env-loader", "base: slot {idx}: a local cell at {path}");
                mutable = Some("a reference cell")
            }
            Node::Opaque(t) if t == slean_rt::lean::LeanTask as u8 => {
                match lean_obj::LTask::<Obj>::cast_ref(o).try_get() {
                    Some(v) => todo.push((v, at("task".into(), 0))),
                    None => mutable = Some("an unfinished task"),
                }
            }
            Node::Opaque(t) if t == slean_rt::lean::LeanPromise as u8 => {
                mutable = Some("a promise")
            }
            _ => {}
        }
    }
    mutable
}

/// FR17: offers `env`, the import `key` the bound session just made, as a base for the later
/// sessions, unless it has fewer than [`min_modules`] modules or a base holds nine tenths of it
/// already (extending that one again costs less than a base). The environment is made
/// multi-threaded (`Runtime.markMultiThreaded`, a few milliseconds) and kept, the least recently
/// used base going past [`max_bases`]; the walk of its states ([`facts`], under a second for
/// 2,800 modules) waits for the first session that takes it.
pub fn offer(key: u64, env: LeanEnvironment) -> LeanEnvironment {
    use lean_types::lean::environment::{
        KernelEnvironmentApi as _, LeanEnvironmentApi as _, VisibilityMapApi as _,
    };
    let modules = lean_types::compat::env_header_module_names(&header(&env)).len();
    let pinned =
        lean_obj::session::bound() && PIN.with(|p| p.on.load(std::sync::atomic::Ordering::Relaxed));
    let stubbed =
        pinned && PIN.with(|p| p.stub.lock().unwrap_or_else(|e| e.into_inner()).is_some());
    if !pinned && (modules < min_modules() || max_bases() == 0 || !repeated(key)) {
        return env;
    }
    let inherited: HashSet<usize> = {
        let bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
        if bases.iter().any(|b| b.key == key && b.stubbed == stubbed) {
            return env;
        }
        let names = lean_types::compat::env_header_module_names(&header(&env));
        let covered = bases
            .iter()
            .map(|b| lean_types::compat::env_header_module_names(&header(b.env.get())))
            .filter(|bn| {
                bn.len() <= names.len()
                    && bn
                        .iter()
                        .zip(names.iter())
                        .all(|(a, n)| lean_types::externs::init::prelude::name_beq(a, n))
            })
            .map(|bn| bn.len())
            .max()
            .unwrap_or(0);
        if !pinned && covered * 10 >= modules * 9 {
            return env;
        }
        bases.iter().flat_map(|b| b.cells.iter().copied()).collect()
    };
    // What only the bound session can read: its registries and the files' identities.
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
        facts: std::sync::OnceLock::new(),
    });
    bases.push(Base {
        key,
        env: lean_obj::Shared::new(env.clone()),
        files: std::sync::Arc::new(files),
        registry,
        cells,
        lazy: lazy.clone(),
        used: tick(),
        pinned: pinned.then(std::time::Instant::now),
        stubbed,
        start: PIN.with(|p| p.start.lock().unwrap_or_else(|e| e.into_inner()).take()),
        reads: slean_record::import_reads::snapshot().map(std::sync::Arc::new),
    });
    drop(bases);
    // A pinned base's walk is done now, before the session it is made for asks for it, and so is
    // a warm-up's ([`walk_at_offer`]).
    let eager = lean_obj::session::bound()
        && USE.with(|u| u.walk.load(std::sync::atomic::Ordering::Relaxed));
    if (pinned || eager) && walked(key, &env, &lazy).is_ok() && pinned {
        PIN.with(|p| {
            p.modules
                .store(modules, std::sync::atomic::Ordering::Relaxed)
        });
    }
    env
}

/// The slots a taking session refreshes, the base's walk done once ([`facts`]); an error when the
/// base holds what no session may share (the base is then dropped).
fn walked(key: u64, env: &LeanEnvironment, lazy: &Lazy) -> Result<Vec<usize>, String> {
    lazy.facts
        .get_or_init(|| {
            let t0 = std::time::Instant::now();
            let r = facts(env, &lazy.registries, &lazy.inherited).map(|f| f.refresh);
            match &r {
                Ok(slots) => slean_base::logln!(
                    "env-loader",
                    "base walked in {:?} ({} slots each session's)",
                    t0.elapsed(),
                    slots.len()
                ),
                Err(why) => {
                    slean_base::logln!("env-loader", "no base: {why}{}", importer());
                    BASES
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .retain(|b| b.key != key);
                }
            }
            r
        })
        .clone()
}

/// FR17: the import a session of the process is making now (under [`offer_repeated_imports`]),
/// which the sessions making the same import meanwhile wait for ([`take`]): its waiters wake when
/// it drops, once the import was offered as a base or failed.
pub struct Making(Option<u64>);

impl Drop for Making {
    fn drop(&mut self) {
        let Some(key) = self.0 else {
            return;
        };
        let made = IN_FLIGHT
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&key);
        if let Some(m) = made {
            *m.done.lock().unwrap_or_else(|e| e.into_inner()) = true;
            m.woken.notify_all();
        }
    }
}

/// An import a session is making ([`Making`]): whether it ended, and its waiters' wake-up.
#[derive(Default)]
struct InFlight {
    done: std::sync::Mutex<bool>,
    woken: std::sync::Condvar,
}

/// The imports sessions are making now, by key ([`Making`]).
static IN_FLIGHT: std::sync::LazyLock<
    std::sync::Mutex<std::collections::HashMap<u64, std::sync::Arc<InFlight>>>,
> = std::sync::LazyLock::new(Default::default);

/// The longest a session waits for another session making the same import ([`take`]) before
/// making it itself.
const MAKER_WAIT: std::time::Duration = std::time::Duration::from_secs(300);

/// FR17, FR18: the base of the import `key`, taken by the bound session (as [`take_base`]), or the
/// [`Making`] of the import the session is to make cold. Under [`offer_repeated_imports`], a
/// session making an import another session is making now waits for that one, which it then
/// takes: the import is a repeated one, which the other offers as a base (Lake's modules starting
/// together, 8 at once, each made the header they share cold).
pub fn take(
    key: u64,
    opts: &lean_types::lean::data::options::Options,
) -> Result<Result<LeanEnvironment, Making>, IoError> {
    match take_base(key, opts)? {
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
            None => {
                m.insert(key, Default::default());
                return Ok(Err(Making(Some(key))));
            }
        }
    };
    // a second session making the import: its maker offers it ([`repeated`])
    *SEEN
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .entry(key)
        .or_insert(0) += 1;
    let deadline = std::time::Instant::now() + MAKER_WAIT;
    let mut done = maker.done.lock().unwrap_or_else(|e| e.into_inner());
    while !*done {
        let left = deadline.saturating_duration_since(std::time::Instant::now());
        if left.is_zero() {
            break;
        }
        done = maker
            .woken
            .wait_timeout(done, left)
            .unwrap_or_else(|e| e.into_inner())
            .0;
    }
    drop(done);
    Ok(match take_base(key, opts)? {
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
    /// A base holds it but cannot be taken: what it holds no session may share, or the
    /// registries differ after the base's initializers ran in the session.
    Declined,
}

/// FR17, FR18: the base of the import `key`, taken by the bound session: the base's modules'
/// initializers run in it while importing, as an import runs them; its registries must then be the
/// base maker's; the slots [`facts`] found get their initial state again; a new realization
/// context. [`Took::NoBase`] when no base holds the import (or a file changed since),
/// [`Took::Declined`] when the registries differ (the import is then made cold, its initializers
/// already run in the session).
fn take_base(key: u64, opts: &lean_types::lean::data::options::Options) -> Result<Took, IoError> {
    let (env, files, refresh, registry_then, reads) = {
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
            b.reads.clone(),
        )
    };
    // Check `stale_file` outside `BASES` so concurrent sessions never serialize on file checks.
    let stale = crate::elab::import::stale_file(&env, &files);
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
    if registry() != registry_then {
        slean_base::logln!(
            "env-loader",
            "base declined: the session's registries are not its maker's"
        );
        return Ok(Took::Declined);
    }
    let env = refreshed(env, &refresh, opts)?;
    slean_base::logln!(
        "env-loader",
        "base taken {} (initializers and slots {} ms){}",
        lean_types::compat::env_header_module_names(&header(&env)).len(),
        t0.elapsed().as_millis(),
        importer()
    );
    USE.with(|u| u.took.store(true, std::sync::atomic::Ordering::Relaxed));
    // spec 043 FR13: the base's import is the session's: so are its reads.
    if slean_record::import_reads::on() {
        slean_record::import_reads::merge(reads.as_deref());
    }
    Ok(Took::Env(crate::elab::import::fresh_realizations(env)))
}

/// `env` with the extension slots `slots` given the bound session's initial states again (their
/// extensions' `mkInitial`, as a fresh process makes them).
fn refreshed(
    env: LeanEnvironment,
    slots: &[usize],
    opts: &lean_types::lean::data::options::Options,
) -> Result<LeanEnvironment, IoError> {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, KernelEnvironmentApi as _, LeanEnvironmentApi as _,
        VisibilityMapApi as _,
    };
    if slots.is_empty() {
        return Ok(env);
    }
    let registered = crate::env::environment::registered_extensions();
    let kenv = env.base().private().clone();
    let mut exts: Vec<Obj> = kenv.extensions().iter().cloned().collect();
    for &idx in slots {
        // a persistent extension's: its imported entries added again (`addImportedFn`)
        if let Some(state) = crate::env::module_data::imported_state_again(&env, opts, idx)? {
            exts[idx] = state;
            continue;
        }
        let (Some(ext), Some(slot)) = (registered.get(idx), exts.get_mut(idx)) else {
            continue;
        };
        *slot = crate::env::environment::run_io_closure(ext.mk_initial())?;
    }
    Ok(crate::env::environment::set_checked_sync(
        env,
        kenv.with_extensions(LArray::from_vec(exts)),
    ))
}

/// FR21: a base a session's import extends (spec 011 FR31): its modules the import's first, in
/// its order, read from the same regions; with what a taking session needs of it ([`take`]).
pub struct Prefix {
    pub env: LeanEnvironment,
    pub modules: usize,
    key: u64,
    lazy: std::sync::Arc<Lazy>,
    registry: u64,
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
        let bnames = lean_types::compat::env_header_module_names(&header);
        let nb = bnames.len();
        if nb == 0 || nb > names.len() || best.as_ref().is_some_and(|(_, p)| p.modules >= nb) {
            continue;
        }
        if let Some((k, (a, n))) = bnames
            .iter()
            .zip(names.iter())
            .enumerate()
            .find(|(_, (a, n))| !lean_types::externs::init::prelude::name_beq(a, n))
        {
            // spec 044 FR26: why a pinned base, made for this module, does not serve it
            if b.pinned.is_some() {
                slean_base::logln!(
                    "env-loader",
                    "pinned base {nb}: module {k} is {} where the import has {}{}",
                    crate::env::module_data::name_string(a),
                    crate::env::module_data::name_string(n),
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
                                crate::env::module_data::name_string(n)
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
        {
            best = Some((
                i,
                Prefix {
                    env: env.clone(),
                    modules: nb,
                    key: b.key,
                    lazy: b.lazy.clone(),
                    registry: b.registry,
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
