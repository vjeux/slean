//! spec 044 FR17-FR21: shared import bases. A session's import is kept as a base that a later
//! session's same import goes by ([`import_again`](crate::env::module_data::import_again)), and one that has more modules behind the same ones
//! (spec 011 FR31), instead of reading and building it again. The process's own imports are kept in the same way (spec 011 FR32).
//!
//! What's handed on ([`Kept`]) follows from the modules' data: the constants, the header, the modules' entries, and the states that functions of Lean's own made of these, where all
//! that they went by is known and is the same now ([`made_of`](crate::env::made_of)). **Nothing that a user's code made is:** a parser, a macro or an elaborator that's more than data
//! is what an `initialize`d value, a reference, the clock or the count of heartbeats made it then. Each session makes its own, where Lean's import does, and runs the modules'
//! initializers itself (FR18).
//!
//! A base is multi-threaded, reference counted: the least recently used goes past
//! `SLEAN_TUNE=session-bases`, freed once no session holds it.

use crate::env::digest_of::{Digest, DigestOf};
use crate::env::environment::header;
use crate::env::fs_view::Begun;
use crate::env::made_of::MadeOf;
use lean_obj::{Obj, Shared, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::{
    EnvironmentHeaderApi as _, KernelEnvironmentApi as _, LeanEnvironment, LeanEnvironmentApi as _,
    PersistentEnvExtensionApi as _, VisibilityMapApi as _,
};
use slean_rt::containers::asked;
use slean_rt::turns::{Turn, Turns};
use std::cell::OnceCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

/// How a state was made that another import can have.
pub(crate) struct Made {
    /// Of what, beside the modules' data.
    pub of: MadeOf,
    /// The entries of another extension that it goes by as well as by its own: their summaries ([`Step::Summed`](crate::env::parallel_import::Step::Summed)).
    pub summaries: Option<Shared<Obj>>,
    /// The heartbeats that it took.
    pub heartbeats: u64,
}

/// What an import notes of its extensions as it's made, each by its index, for those that go by it once it's kept ([`Kept`]).
#[derive(Default)]
pub(crate) struct Notes {
    /// Those whose states another import of the same modules would make alike, as long as what they were made of is the same ([`Made`]): Lean's own functions made them of the
    /// entries that they have, and did nothing else ([`goes_by`](crate::env::parallel_import::goes_by)).
    alike: HashMap<usize, Arc<Made>>,
    /// The name under which each one got the modules' entries, which a module's initializer can have changed since. `None` where it got none, or not the same each time.
    names: BTreeMap<usize, Option<Shared<Name>>>,
    /// The options that it has.
    options: Option<Shared<Options>>,
    /// See [`Notes::tables`], once somebody asked.
    tables: OnceCell<Option<Digest>>,
    began: Began,
}

/// How many regions had been freed as an import began ([`slean_base::regions::generation`]).
struct Began(u64);

impl Default for Began {
    fn default() -> Began {
        Began(slean_base::regions::generation())
    }
}

impl Notes {
    /// The import has the options `opts`.
    pub fn has(&mut self, opts: &Options) {
        self.options = Some(Shared::new(opts.clone()));
        self.tables = OnceCell::new();
    }

    /// What stands for the options, and for the names under which the extensions that Lean registers itself got the modules' entries: what an import evaluates is looked up in these,
    /// the code and what an initializer sets. (A program can give one of them another name, or its name to another one, or take it off the list.) `None` where one got none.
    fn tables(&self) -> Option<Digest> {
        let digest = || {
            let mut d = DigestOf::default();
            d.value(self.options.as_ref()?.get().as_obj());
            let is_leans = |(i, _): &(&usize, _)| crate::env::environment::is_leans_own(**i);
            for (idx, name) in self.names.iter().filter(is_leans) {
                d.number(*idx as u64);
                d.value(name.as_ref()?.get().as_obj());
            }
            Some(d.digest())
        };
        *self.tables.get_or_init(digest)
    }

    /// The extension with the index `idx` gets a state, in place of the one that it had: a program can have it in the list twice, the second time with a function of its own.
    /// `alike`: how, if another import of the same modules could have the same.
    pub fn is_made(&mut self, idx: usize, alike: Option<Arc<Made>>) {
        match alike {
            Some(made) => self.alike.insert(idx, made),
            None => self.alike.remove(&idx),
        };
    }

    /// The extension with the index `idx` gets the entries that the modules have under `name`, or none at all, in place of those that it had, of which its state was made.
    pub fn gets(&mut self, idx: usize, name: Option<&Name>) {
        self.alike.remove(&idx);
        self.tables = OnceCell::new();
        let now = || name.map(|name| Shared::new(name.clone()));
        let had = self.names.entry(idx).or_insert_with(now);
        if had.as_ref().map(|had| had.get()) != name {
            *had = None;
        }
    }
}

/// An import that's kept, with what others need of it.
pub(crate) struct Kept {
    /// All of it leads to its modules' files, whose objects' counts are read as it's let go of. Once a program has freed one of them since the import began, it's forgotten
    /// instead (spec 003 FR17).
    had: slean_base::regions::Kept<Had>,
    /// See [`Notes::tables`].
    tables: Option<Digest>,
}

/// An import's environment, and how its extensions had their states.
struct Had {
    env: Shared<LeanEnvironment>,
    /// See [`Notes::alike`].
    alike: HashMap<usize, Arc<Made>>,
    /// The index of the first persistent extension that got the modules' entries under each name, by the name's hash.
    names: HashMap<u64, Vec<(Shared<Name>, usize)>>,
}

impl Kept {
    /// `env`, an import that has just been made, with its `notes`.
    pub fn of(env: &LeanEnvironment, notes: Notes) -> Kept {
        use slean_rt::containers::Key as _;
        let tables = notes.tables();
        let mut names: HashMap<u64, Vec<_>> = HashMap::new();
        for (idx, name) in notes.names {
            if let Some(name) = name {
                let of_hash = names.entry(name.get().key_hash()).or_default();
                of_hash.push((name, idx));
            }
        }
        let had = Had {
            env: Shared::new(env.clone()),
            alike: notes.alike,
            names,
        };
        Kept {
            had: slean_base::regions::Kept::since(notes.began.0, had),
            tables,
        }
    }

    pub fn env(&self) -> &LeanEnvironment {
        self.had().env.get()
    }

    /// (Whoever asks has found the files as they were, and goes on with this import whatever is freed.)
    fn had(&self) -> &Had {
        self.had.held().expect("kept as long as this")
    }

    /// The index of the persistent extension that got its modules' entries under this name.
    pub fn index_of(&self, name: &Name) -> Option<usize> {
        use slean_rt::containers::Key as _;
        let of_hash = self.had().names.get(&name.key_hash())?;
        let found = of_hash.iter().find(|(n, _)| name.key_eq(n.get()));
        found.map(|(_, index)| *index)
    }

    /// How the state was made that it has of the extension with the index `idx`, if an import of the same modules would make the same now.
    pub fn has_state_of(&self, idx: usize) -> Option<&Arc<Made>> {
        let made = self.had().alike.get(&idx);
        made.filter(|made| made.of.is_the_same_now(self.env()))
    }

    /// Whether the functions of Lean's own extensions find in the import that `notes` are of what they found here, where the modules are the same ([`Notes::tables`]).
    pub fn is_alike(&self, notes: &Notes) -> bool {
        self.tables.is_some() && self.tables == notes.tables()
    }

    /// Whether it has the modules' entries of all extensions that are registered now, wherever an import has some: of one that its own modules registered it has none
    /// for the interpreter (`irBaseExts`), as in Lean, where only those that are there from the start get them. (One that's registered twice, as a program can have it, gets
    /// the entries of both its names.)
    pub fn has_all_entries(&self) -> bool {
        let began_with = self.env().base().private().ir_base_exts().len();
        let outside = crate::env::environment::defined_outside(header(self.env()).modules());
        let registered = crate::env::module_data::persistent_env_extensions();
        let mut its = registered.iter().filter(|ext| !outside(ext));
        let mut met = HashSet::new();
        its.all(|ext| {
            met.insert(crate::env::environment::extension_index(ext))
                && self.index_of(ext.name()).is_some_and(|i| i < began_with)
        })
    }
}

/// A base: an import that's kept for other sessions, its key ([`crate::elab::import::import_key`]), and the files
/// its modules were read from (a changed file is another import).
struct Base {
    key: Digest,
    kept: Arc<Kept>,
    files: Arc<Vec<Option<crate::elab::import::ReadFrom>>>,
    /// What its import asked (spec 043 FR34): so has every session that goes by it.
    asked: Arc<asked::SoFar>,
    /// When it was last made or taken ([`TICK`]): the least recent goes first.
    used: u64,
    /// What the import saw that found last that its files are as they were.
    found_so: Option<FoundSo>,
}

/// spec 044 FR22: an import has asked whether each file of a base is still as it was, and where each module lies now ([`crate::elab::import::stale_file`]). All is as it was.
struct FoundSo {
    /// When it began, by the clock of all imports ([`crate::env::fs_view::epoch`]): all was asked after that.
    since: u64,
    /// From where it asked ([`asks_from`]).
    from: Option<Digest>,
    /// Where it found each package ([`crate::data::util::path::roots_found`]).
    roots: Shared<Obj>,
}

/// What a session's question where a module lies goes by beside the search path, which is part of an import's key: its working directory, and where it has found packages before.
/// `None` where it has to ask itself: its directory is gone, or it's a command of Lake's own that's recorded, which notes each file that it asks for (spec 031 FR106).
fn asks_from() -> Option<Digest> {
    if slean_base::observe::on() && !lean_obj::session::shares_process() {
        return None;
    }
    let mut d = DigestOf::default();
    let dir = lean_obj::session::getcwd().ok()?;
    d.text(dir.as_os_str().as_encoded_bytes());
    d.value(&crate::data::util::path::roots_found());
    Some(d.digest())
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

/// `f`, a function that an import calls, and whether it did more than give a value: it reached outside Lean (it printed, say), made a task, or wrote into a
/// reference that it didn't make itself. (It runs at each import: what it writes comes again there, and nobody counts it among an initializer's writes.)
pub(crate) fn acting<R>(f: impl FnOnce() -> R) -> (R, bool) {
    let before = lean_obj::session::acts();
    let (r, did) = lean_obj::init_watch::at_each_import(f);
    let writes = did.wrote || did.registered;
    (r, writes || lean_obj::session::acts() != before)
}

/// Whether the import `key` the bound session made is to be offered as a base under
/// [`offer_repeated_imports`]: another session made it before.
fn repeated(key: Digest) -> bool {
    if !REPEATED_ONLY.load(std::sync::atomic::Ordering::Relaxed) {
        return true;
    }
    let mut seen = SEEN.lock().unwrap_or_else(|e| e.into_inner());
    let n = slean_base::mem::for_the_process(|| seen.entry(key).or_insert(0));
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
/// (`SLEAN_TUNE=session-base-min-modules`, default 500): making a base freezes the whole
/// environment, which only an import that a cold one costs more than pays back.
fn min_modules() -> usize {
    slean_base::env::tune::<usize>("session-base-min-modules").unwrap_or(500)
}

/// FR17: offers `env`, the import `key` the bound session just made, as a base for the later
/// sessions, unless it has fewer than [`min_modules`] modules, or a base holds nine tenths of it
/// already (extending that one again costs less than a base). The environment is made
/// multi-threaded (`Runtime.markMultiThreaded`, a few milliseconds) and kept, the least recently
/// used base going past [`max_bases`], with its `notes`.
pub(crate) fn offer(key: Digest, env: LeanEnvironment, notes: Notes) -> LeanEnvironment {
    let modules = header(&env).module_names().len();
    if modules < min_modules() || max_bases() == 0 || !repeated(key) {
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
            .map(|b| header(b.kept.env()).module_names().clone())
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
    // What only the bound session can read: what its files were.
    let files = Arc::new(crate::elab::import::module_files(&env));
    // Shared from now on: every reference count it reaches is atomic, so that the sessions taking
    // it may hold its objects on their threads; freed once no session or base holds it.
    let kept = Arc::new(Kept::of(&env, notes));
    let asked = Arc::new(asked::so_far());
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
    let used = tick();
    bases.push(Base {
        key,
        kept,
        files,
        asked,
        used,
        found_so: None,
    });
    env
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

/// FR17: the base of the import `key`, for the bound session, or the
/// [`Making`] of the import the session is to make cold. Under [`offer_repeated_imports`], a
/// session making an import another session is making now waits for that one, which it then
/// takes: the import is a repeated one, which the other offers as a base (Lake's modules starting
/// together, 8 at once, each made the header they share cold).
pub(crate) fn take(key: Digest, arts: &Obj, begun: Begun) -> Result<Arc<Kept>, Making> {
    if let Some(kept) = base_of(key, arts, begun) {
        return Ok(kept);
    }
    if !REPEATED_ONLY.load(std::sync::atomic::Ordering::Relaxed) {
        return Err(Making(None));
    }
    let maker = match IN_FLIGHT.begin(key) {
        Ok(turn) => return Err(Making(Some(turn))),
        Err(others) => others,
    };
    // a second session making the import: its maker offers it ([`repeated`])
    *SEEN
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .entry(key)
        .or_insert(0) += 1;
    slean_base::desks::rests(|| maker.wait(Some(MAKER_WAIT)));
    base_of(key, arts, begun).ok_or(Making(None))
}

/// The bases whose files an import asks for now, by their keys ([`base_of`]).
static ASKING: Turns<Digest> = Turns::new();

/// The base of the import `key`, unless a file that it read has changed since.
///
/// spec 044 FR22: all of its files have to be asked since this import began, by whichever import. One at a time asks for them, for all that have begun by then: so each waits for
/// one that is at it already, and at most for the next one. (`import Mathlib` has 55,625 files. 176 modules with that header each asked for all of them at the same moment.)
fn base_of(key: Digest, arts: &Obj, begun: Begun) -> Option<Arc<Kept>> {
    let bases = || BASES.lock().unwrap_or_else(|e| e.into_inner());
    let from = asks_from();
    // The base, if its files were asked for since this import began; or that there's none any more.
    let found = || {
        let since = crate::env::fs_view::epoch()?;
        let mut bases = bases();
        let Some(b) = bases.iter_mut().find(|b| b.key == key) else {
            return Some(None);
        };
        let so = b
            .found_so
            .as_ref()
            .filter(|so| so.since >= since && so.from == from && from.is_some())?;
        b.used = tick();
        Some(Some((b.kept.clone(), b.asked.clone(), so.roots.clone())))
    };
    let (kept, had_asked) = match ASKING.there_or_turn(key, found) {
        Ok(its) => {
            let (kept, had_asked, roots) = its?;
            crate::data::util::path::finds_roots(roots.into_inner());
            (kept, had_asked)
        }
        Err(_turn) => {
            let (kept, files, had_asked) = {
                let bases = bases();
                let b = bases.iter().find(|b| b.key == key)?;
                (b.kept.clone(), b.files.clone(), b.asked.clone())
            };
            // It has read nothing so far, and begins once more: what's asked from here on counts for all that wait.
            crate::env::fs_view::begins_once_more(begun);
            let since = crate::env::fs_view::epoch();
            // (nobody counts the heartbeats of this: they'd be those of whichever import comes first)
            let beats = slean_rt::alloc::get_num_heartbeats();
            let stale = crate::elab::import::stale_file(kept.env(), &files, arts);
            slean_rt::alloc::set_heartbeats(beats);
            let is_it = |b: &Base| b.key == key && Arc::ptr_eq(&b.kept, &kept);
            if let Some((p, had_id)) = stale {
                slean_base::logln!(
                    "env-loader",
                    "base stale: {p} ({})",
                    if had_id { "changed" } else { "no identity" }
                );
                // A later import of the new files can be a base again.
                bases().retain(|b| !is_it(b));
                return None;
            }
            let roots = Shared::new(crate::data::util::path::roots_found());
            if let Some(b) = bases().iter_mut().find(|b| is_it(b)) {
                b.used = tick();
                b.found_so = since.map(|since| FoundSo { since, from, roots });
            }
            (kept, had_asked)
        }
    };
    // (before any program of this run looks into what the maker's were given: an initializer, or an extension's function)
    asked::as_well(&had_asked);
    Some(kept)
}

/// FR21: the base with the most modules that are the first of the import `s`'s, in its order,
/// read from the same regions (an unchanged file is read once per process), if any.
pub(crate) fn prefix(s: &lean_types::lean::environment::ImportState) -> Option<Arc<Kept>> {
    use lean_types::lean::compacted_region::{CompactedRegion, CompactedRegionApi as _};
    use lean_types::lean::environment::ImportStateApi as _;
    let names = s.module_names();
    let mut bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
    let mut best: Option<(usize, usize)> = None;
    for (i, b) in bases.iter().enumerate() {
        let env = b.kept.env();
        let header = header(env);
        let bnames = header.module_names();
        let nb = bnames.len();
        if nb == 0 || nb > names.len() || best.is_some_and(|(_, most)| most >= nb) {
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
            best = Some((i, nb));
        }
    }
    let b = &mut bases[best?.0];
    b.used = tick();
    // (as in [`base_of`])
    asked::as_well(&b.asked);
    Some(b.kept.clone())
}
