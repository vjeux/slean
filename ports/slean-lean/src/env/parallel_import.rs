//! Parallel import: `finalizePersistentExtensions` hands in the imported state of every extension
//! whose `addImportedFn` is slean's own and pure before its loop begins, each a piece of work (spec 010 FR116), and
//! the loop takes each result at the extension's own index, so the environment is updated in the
//! same order as without it. Whoever has nothing to do makes them, those with the most entries first; the loop makes one itself that nobody
//! has begun by then.
//!
//! Pure means made by `registerSimplePersistentEnvExtension` (its
//! `addImportedFn` is `fun as => pure ([], descr.addImportedFn as)` over the descriptor's pure
//! `Array (Array α) → σ`) or by `registerSimpleScopedEnvExtension` (`mkInitial` returns the
//! initial state, `ofOLeanEntry` is `fun _ a => return a`, `addEntry` and `finalizeImport` are
//! pure functions). slean's own are those that the binary registers as it starts, before any program ran: Lean's, whose functions slean has in Rust; and the tables whose
//! functions are slean's whoever registers them (a program's simp set). The registration ports record them ([`Step`]), by index, so the
//! selection is by construction, never by name. Neither reads the `ImportM` context, so another thread
//! gets none: it reads only its extension's imported entries (shared, `lean_obj::Shared`) and
//! owns what it builds, which it hands back shared.
//!
//! A program's function runs in the loop, on the importing thread and in the order of the extensions, as in stock Lean. Its type says that it's pure, but it can do anything
//! there (`implemented_by`, `unsafeBaseIO`): write what another one reads, raise an error of the interpreter's, recurse too deep, end the process.
//!
//! The loop keeps the sequential behaviour: a failure is reported at its extension's
//! index (so the first failure in index order wins, and later extensions do not take effect), and
//! what one printed (a panic message) is captured in streams of its own (`IO.setStdout` and
//! `IO.setStderr` are per thread) and printed at its index. With `SLEAN_DEBUG=recheck` the loop makes
//! every such state, too, and compares the two ([`recheck`]).

use crate::env::env_extension::{imported_state, looks_at_entries};
use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::graph::Walk;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Obj, Shared, Value};
use lean_types::externs::init::system::io;
use lean_types::init::prelude::Name;
use lean_types::init::system::io::{BufferApi, Stream, StreamApi};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
use slean_base::desks::{self, Kind, Later};
use slean_base::sync::{Mutex, OnceLock};
use std::cell::RefCell;
use std::collections::HashMap as FxHashMap;
use std::rc::Rc;

type Ext = lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>;

/// What the import step (`addImportedFn`) of an extension is, known by construction: by the function that registered
/// the extension, and never by its name, which an extension of another import may have (spec 011 FR30).
pub enum Step {
    /// A pure function of the entries, and slean's own: another thread may run it.
    Pure,
    /// spec 012 FR5: a pure one that makes a table whose trees are shared.
    Table(&'static slean_tables::Kind),
    /// spec 044 FR18: slean's own, too, but it goes by more: it reads the environment, begins with what these references of Lean's hold, or evaluates what its entries name
    /// ([`made_of`](super::made_of)). It runs in the loop.
    Reads(Vec<Shared<Obj>>, Option<Evaluated>),
    /// spec 043 FR34: slean's own, of a program's extension, and gives the same state whatever the entries are.
    Ignores,
}

/// The constant that an entry of a scoped extension names, which the import evaluates.
pub type Evaluated = fn(&Obj) -> Option<&Name>;

/// The import steps known, each with its function, by the extension's index (`EnvExtension.idx`).
type Steps = FxHashMap<usize, (Step, Shared<Obj>)>;

fn steps() -> &'static Mutex<Steps> {
    static P: OnceLock<Mutex<Steps>> = OnceLock::new();
    P.get_or_init(Default::default)
}

fn index_of(ext: &Ext) -> Option<usize> {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    ext.to_env_extension().idx().to_small()
}

/// Notes what the import step of `ext` is, for the function that registered it. (Programs register pure ones by the same functions as Lean: those aren't noted.)
pub fn note_step(ext: &Ext, step: Step) {
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    let is_noted = match step {
        Step::Table(_) => true,
        Step::Pure | Step::Reads(..) => slean_leanobj::port::current_init_module().is_some(),
        Step::Ignores => slean_leanobj::port::current_init_module().is_none(),
    };
    if !is_noted {
        return;
    }
    if let Some(i) = index_of(ext) {
        let f = Shared::new(ext.add_imported_fn().clone());
        with_steps(i, |s| s.insert(i, (step, f)));
    }
}

/// Notes that the function of `ext`, a scoped extension of Lean's own, reads these references, and evaluates what its entries name ([`Step::Reads`]).
pub fn note_reads(ext: &ScopedEnvExtension<Obj, Obj, Obj>, of: &[&Obj], evaluated: Evaluated) {
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    let shared = of.iter().map(|r| Shared::new((*r).clone())).collect();
    let step = Step::Reads(shared, Some(evaluated));
    note_step(lean_obj::retype_ref(ext.ext()), step);
}

/// `f` of the import step of `ext`, if that's known: it has to be the function noted, since a program may put an extension with
/// another one into `persistentEnvExtensionsRef`.
fn step_of<R>(ext: &Ext, f: impl FnOnce(&Step) -> R) -> Option<R> {
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    let i = index_of(ext)?;
    let its = |steps: &Steps| {
        let (step, noted) = steps.get(&i)?;
        noted.get().ptr_eq(ext.add_imported_fn()).then(|| f(step))
    };
    match PRISTINE.get().filter(|(n, _)| i < *n) {
        Some((_, steps)) => its(steps),
        None => with_steps(i, |steps| its(steps)),
    }
}

/// What the state goes by that an import gives an extension of Lean's own.
pub enum GoesBy {
    /// The modules' entries alone.
    Entries,
    /// More than that: it begins with what these references hold, and evaluates what its entries name ([`Step::Reads`]).
    More(Vec<Shared<Obj>>, Option<Evaluated>),
}

/// spec 044 FR18: what the state goes by that an import gives `ext`, where that's known ([`Step`]) and `ext` is one of the extensions that Lean registers itself: never a program's, a
/// package's among them, whatever its function is.
pub fn goes_by(ext: &Ext) -> Option<GoesBy> {
    index_of(ext).filter(|i| crate::env::environment::is_leans_own(*i))?;
    step_of(ext, |step| match step {
        Step::Reads(references, evaluated) => GoesBy::More(references.clone(), *evaluated),
        Step::Pure | Step::Table(_) | Step::Ignores => GoesBy::Entries,
    })
}

/// spec 043 FR34: whether the function of `ext` gives the same state whatever the modules' entries are.
pub(crate) fn ignores_entries(ext: &Ext) -> bool {
    step_of(ext, |step| matches!(step, Step::Ignores)) == Some(true)
}

/// Whether another thread may make the state of `ext`, of its entries alone.
fn is_pure(ext: &Ext) -> bool {
    step_of(ext, |step| matches!(step, Step::Pure | Step::Table(_))) == Some(true)
}

/// spec 044 FR3: how many extensions there were when the pristine phase ended, and their import steps: every session's, and nobody changes them any more ([`keep_pristine`]). None in
/// a process that runs no sessions. (Each import asks for each extension's step several times: beside 176 threads that do, a lock around them was most of what 3,000 small files took.)
static PRISTINE: OnceLock<(usize, Steps)> = OnceLock::new();

/// spec 044 FR3: the end of the pristine phase: what's known of the extensions registered so far
/// is every session's, of the later ones each session's own (an extension index past them is the
/// session's own, its registry being a global cell).
pub fn keep_pristine() {
    // (spec 012 FR8)
    let aliases = crate::lean_globals::lean::parser::extension::PARSER_ALIASES_REF.get();
    if let Some(r) = LeanRef::<Obj>::new(aliases.clone()) {
        slean_tables::parsers::leans_aliases_are(r.get());
    }
    PRISTINE.get_or_init(|| {
        let mut steps = steps().lock().unwrap_or_else(|e| e.into_inner());
        let n = crate::env::environment::env_extension_count();
        (n, std::mem::take(&mut *steps))
    });
}

/// Whether the extension index `idx` is one a session registered: past the pristine phase's, a
/// session being bound.
pub(crate) fn session_index(idx: usize) -> bool {
    PRISTINE.get().is_some_and(|(n, _)| idx >= *n) && lean_obj::session::bound()
}

/// spec 044 FR3: the import steps of the extensions a session registered (indices past the
/// pristine phase's: an extension index past them is each session's own).
static SESSION_STEPS: lean_obj::session::SessionLocal<Mutex<Steps>> =
    lean_obj::session::SessionLocal::new();

/// `f` on the notes that have the index `idx`, of an extension that was registered behind the pristine ones: the bound session's, else the process's ([`steps`]).
fn with_steps<R>(idx: usize, f: impl FnOnce(&mut Steps) -> R) -> R {
    if session_index(idx) {
        let own = SESSION_STEPS.get();
        let mut g = own.lock().unwrap_or_else(|e| e.into_inner());
        f(&mut g)
    } else {
        f(&mut steps().lock().unwrap_or_else(|e| e.into_inner()))
    }
}

/// What one of them gives: the `addImportedFn`'s result (its value, or its error), and what it
/// printed.
struct Done {
    result: Result<Shared<Obj>, Shared<Obj>>,
    /// The cells, tasks and references among them, of a state that's marked but for these ([`run`]).
    cells: Vec<Shared<Obj>>,
    /// Whether it reached outside Lean, or made a task ([`crate::env::session_base::acting`]).
    acted: bool,
    /// The heartbeats that it took: the import's, whoever made it.
    heartbeats: u64,
    out: Vec<u8>,
    err: Vec<u8>,
}

/// The states of one `finalizePersistentExtensions` that were handed in.
pub struct Prefetch {
    /// The cells of the states that were taken: whoever marks the environment in the end marks these, too.
    pub cells: Vec<Shared<Obj>>,
    its: Rc<HandedIn>,
    /// (also where an error of a program's function leaves the evaluation in the middle of the import: spec 015 FR90)
    _if_left: slean_base::scoped::IfLeft,
}

/// By the extension's object: its place in
/// `persistentEnvExtensionsRef` can be another one by the time its state is asked for, where an initializer
/// writes into that reference.
struct HandedIn(RefCell<FxHashMap<usize, Ahead>>, Option<Box<dyn Fn()>>);

/// spec 015 FR128: reads the code of what an import evaluates ahead of it, by the environment and the extensions that it begins with, until the function that this gives is called:
/// slean-ir-capi's, which is above this crate.
pub type ReadsAhead = fn(&LeanEnvironment, &LArray<Ext>) -> Box<dyn Fn()>;
static CODE_AHEAD: OnceLock<ReadsAhead> = OnceLock::new();

pub fn code_is_read_by(begin: ReadsAhead) {
    let _ = CODE_AHEAD.set(begin);
}

/// A state that's made ahead of its turn.
struct Ahead {
    /// (held, since it's known by its address)
    _ext: Shared<Ext>,
    /// What it's made of: the extension can have others by the time its state is asked for, where an initializer moved it behind the others, or gave its name to another one.
    entries: Shared<Obj>,
    its: Later<Done>,
}

impl HandedIn {
    /// What an import that failed has left reads its modules' files, which the program may
    /// empty once the import returned: nobody begins it any more, and what somebody is at is waited for.
    fn ends(&self) {
        self.1.iter().for_each(|ends| ends());
        for ahead in self.0.borrow().values() {
            ahead.its.gives_up();
        }
    }
}

/// An empty `IO.FS.Stream.Buffer` in a fresh `IO.Ref`.
fn buffer_ref() -> Obj {
    let b = lean_types::init::system::io::Buffer::mk(
        lean_types::ByteArray::from_obj(lean_obj::LScalarArray::<u8>::new().into_obj()),
        lean_obj::Nat::small(0),
    );
    crate::env::module_data::mk_ref(b.into_obj())
}

/// The bytes written to the buffer in `r`.
fn buffer_bytes(r: &Obj) -> Vec<u8> {
    let b = LeanRef::<Obj>::new(r.clone())
        .expect("a buffer's IO.Ref")
        .get();
    let b = lean_types::init::system::io::Buffer::from_obj(b);
    lean_obj::LScalarArray::<u8>::cast_ref(b.data().as_obj())
        .as_slice()
        .to_vec()
}

/// A persistent heap-allocated dummy `ImportM.Context` (tag-0 2-field constructor `{ env, opts }`):
/// pure extensions' `addImportedFn`s never read its fields, but compiled Lean (such as v4.37's
/// held `ScopedEnvExtension.addImportedFn`) emits `lean_inc_ref(ctx)` assuming a heap object
/// rather than a scalar `Obj::boxed(0)` (spec 036 FR4).
fn dummy_import_ctx() -> Obj {
    static CTX: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        use lean_types::ProdApi as _;
        lean_types::Prod::new(Obj::boxed(0), Obj::boxed(0)).into_obj()
    });
    CTX.get().clone()
}

/// spec 012 FR5: the imported state of `ext`, whose modules' entries are `entries`, where it's a table that's made from another file's.
/// Under `SLEAN_DEBUG=recheck` it's made by its `addImportedFn` as well, and the process ends where the two aren't the same.
pub fn table_of(ext: &Ext, entries: &LArray<LArray<Obj>>) -> Option<Obj> {
    if !lean_obj::session::has_company() {
        return None;
    }
    let kind = step_of(ext, |step| match step {
        Step::Table(kind) => Some(*kind),
        _ => None,
    })??;
    crate::env::pack_read::build_each(entries.iter());
    let made = kind.import(index_of(ext)? as u64, LArray::cast_ref(entries.as_obj()))?;
    let state = crate::env::scoped_env_extension::imported_with(made).into_obj();
    recheck(ext, entries, &dummy_import_ctx(), &state, "spec 012 FR5");
    Some(state)
}

/// `SLEAN_DEBUG=recheck`: the state that `ext` has from elsewhere is made by its `addImportedFn` as well, with the context `ctx`, and the process ends where the two aren't the same
/// ([`Walk::runs`]). Nobody counts the heartbeats of that.
pub(crate) fn recheck(ext: &Ext, entries: &LArray<LArray<Obj>>, ctx: &Obj, state: &Obj, why: &str) {
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    if slean_base::rechecking() {
        let beats = slean_rt::alloc::get_num_heartbeats();
        let leans = imported_state(ext, entries, ctx.clone());
        let mut walk = Walk::new(usize::MAX).runs().thunks();
        let differ = leans.map_or(Some("Lean's fails"), |l| walk.differ(state, &l));
        assert_eq!(differ, None, "slean recheck ({why}): {}", ext.name());
        slean_rt::alloc::set_heartbeats(beats);
    }
}

/// Runs `f` (an `addImportedFn`, its `ImportM` context unread) on `entries` on this thread, with
/// what it prints captured. `for_good`: the environment is never freed ([`start`]).
fn run(ext: &Ext, entries: Obj, for_good: bool) -> Done {
    let entries = LArray::from_obj(entries);
    let (out_ref, err_ref) = (buffer_ref(), buffer_ref());
    let into = |r: &Obj| slean_init::system::init::system::io::of_buffer(r.clone());
    let (old_out, old_err) = (
        io::set_stdout(into(&out_ref)),
        io::set_stderr(into(&err_ref)),
    );
    let before = slean_rt::alloc::get_num_heartbeats();
    let (r, acted) = crate::env::session_base::acting(|| match table_of(ext, &entries) {
        Some(state) => Ok(state),
        None => imported_state(ext, &entries, dummy_import_ctx()),
    });
    let heartbeats = slean_rt::alloc::get_num_heartbeats().wrapping_sub(before);
    io::set_stdout(old_out);
    io::set_stderr(old_err);
    // (here, where it was made: whoever marks the environment in the end finds that done. But for its cells: a task may wait for what the import does only later)
    let cells = match &r {
        Ok(state) if for_good => state.mark_persistent_but_cells(),
        _ => Vec::new(),
    };
    Done {
        cells,
        // (an error is no Lean exception: the import's `IO` error, handed back)
        result: r.map(Shared::new).map_err(Shared::new),
        acted,
        heartbeats,
        out: buffer_bytes(&out_ref),
        err: buffer_bytes(&err_ref),
    }
}

/// Hands in the state of every extension that has imported entries and whose function is slean's own and pure. `entries(i)` is the
/// `importedEntries` of the `i`-th persistent extension; none is made that a kept import has (`is_there`). `for_good`: what the import makes is marked never to be
/// freed once it's done (`leakEnv`). `whole`: the environment, where the import makes all states itself.
pub fn start(
    descrs: &LArray<Ext>,
    for_good: bool,
    is_there: &mut dyn FnMut(&Ext) -> bool,
    entries: impl Fn(usize) -> LArray<LArray<Obj>>,
    whole: Option<&LeanEnvironment>,
) -> Prefetch {
    let pure = descrs
        .iter()
        .enumerate()
        // (one that looks at no entries is run in no time)
        .filter(|(_, d)| is_pure(d) && !is_there(d) && looks_at_entries(d));
    let its = pure.map(|(i, d)| (d, entries(i)));
    let its = its.map(|(d, es)| (es.iter().map(|a| a.len()).sum::<usize>(), d, es));
    let mut all: Vec<_> = its.filter(|(n, ..)| *n > 0).collect();
    // order: which is begun first, and no more: those with the most entries, which take longest
    all.sort_by_key(|(n, ..)| std::cmp::Reverse(*n));
    let hands_in = |(_, d, es): (usize, &Ext, LArray<LArray<Obj>>)| {
        let (ext, entries) = (Shared::new(d.clone()), Shared::new(es.into_obj()));
        let (_ext, es) = (ext.clone(), entries.clone());
        // (in the importing thread's session, as every piece of it, spec 044 FR4: the extensions' functions read its global cells and its `[init]` values)
        let its = desks::later(Kind::default().ahead(), move || {
            run(ext.get(), es.into_inner(), for_good)
        });
        (d.as_obj().addr(), Ahead { _ext, entries, its })
    };
    let its: FxHashMap<_, _> = all.into_iter().map(hands_in).collect();
    let code = CODE_AHEAD.get().zip(whole);
    let code = code.map(|(begin, env)| begin(env, descrs));
    let its = Rc::new(HandedIn(RefCell::new(its), code));
    let left = its.clone();
    Prefetch {
        cells: Vec::new(),
        its,
        _if_left: slean_base::scoped::if_left(move || left.ends()),
    }
}

/// Writes `bytes` to `stream` (`putStr`).
fn put(stream: Stream, bytes: &[u8]) {
    if bytes.is_empty() {
        return;
    }
    let s = lean_obj::LString::new(&String::from_utf8_lossy(bytes));
    let _ = decode_est_out(Closure::cast_ref(stream.put_str()).apply2(s.into_obj(), Obj::boxed(0)));
}

impl Drop for Prefetch {
    fn drop(&mut self) {
        self.its.ends();
    }
}

impl Prefetch {
    /// The new state of the extension `ext`, which has these `entries` now, with what it printed printed
    /// now, and whether its function did more than give it; or `None` when it wasn't handed in, or not with these entries, or nobody has begun it.
    pub fn take(
        &mut self,
        ext: &Ext,
        entries: &LArray<LArray<Obj>>,
    ) -> Option<(Result<Obj, Obj>, bool)> {
        let of = self.its.0.borrow_mut().remove(&ext.as_obj().addr());
        let Ahead {
            _ext,
            entries: had,
            its,
        } = of?;
        if !had.get().ptr_eq(entries.as_obj()) {
            its.gives_up();
            return None;
        }
        // (Nobody has begun it: the loop makes it as if it hadn't been handed in, and so it's this thread's own. What another one makes is marked as shared, all of it.)
        if !slean_base::rechecking() && its.gives_up() {
            return None;
        }
        let done = its.get();
        let own = slean_rt::alloc::get_num_heartbeats();
        slean_rt::alloc::set_heartbeats(own.wrapping_add(done.heartbeats));
        put(io::get_stdout(), &done.out);
        put(io::get_stderr(), &done.err);
        let r = (done.result.map(Shared::into_inner)).map_err(Shared::into_inner);
        // (not a Lean exception: the import's `IO` error, which the loop reports at the extension's place)
        if let Ok(state) = &r
            && !done.acted
        {
            recheck(ext, entries, &dummy_import_ctx(), state, "spec 017 FR10");
        }
        self.cells.extend(done.cells);
        Some((r, done.acted))
    }
}
