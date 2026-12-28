//! Parallel import (`SLEAN_DEBUG=parallel-import-check` also checks it): `finalizePersistentExtensions` hands in the imported state of every extension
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
//! `IO.setStderr` are per thread) and printed at its index. `check` also computes every such state
//! in the loop, compares the two structurally and keeps the loop's, reporting any difference on
//! stderr.

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::graph::Walk;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Obj, Shared, Value};
use lean_types::externs::init::system::io;
use lean_types::init::system::io::{BufferApi, Stream, StreamApi};
use slean_base::desks::{self, Kind, Later};
use slean_base::sync::{Mutex, OnceLock};
use std::cell::RefCell;
use std::collections::{HashMap as FxHashMap, HashSet as FxHashSet};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};

type Ext = lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>;

/// What `SLEAN_DEBUG=parallel-import-check` asks for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    On,
    Check,
}

/// The mode, read once.
pub fn mode() -> Mode {
    static M: OnceLock<Mode> = OnceLock::new();
    *M.get_or_init(|| {
        if slean_base::debug("parallel-import-check") {
            Mode::Check
        } else {
            Mode::On
        }
    })
}

/// What the import step (`addImportedFn`) of an extension is, known by construction: by the function that registered
/// the extension, and never by its name, which an extension of another import may have (spec 011 FR30).
pub enum Step {
    /// A pure function of the entries, and slean's own: another thread may run it.
    Pure,
    /// spec 012 FR5: a pure one that makes a table whose trees are shared.
    Table(&'static slean_tables::Kind),
    /// spec 011 FR31: a scoped extension's, a fold of its entries from what these references hold, tables of Lean's own that
    /// initializers fill (`mkInitial`); `finalizeImport` is `id`, and `ofOLeanEntry` reads only the state and evaluates its
    /// entry's declaration. An extended import continues it from the base's state while they hold the same ([`Tables`]).
    Fold(Vec<Shared<Obj>>),
}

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
    if matches!(step, Step::Pure) && slean_leanobj::port::current_init_module().is_none() {
        return;
    }
    if let Some(i) = index_of(ext) {
        let f = Shared::new(ext.add_imported_fn().clone());
        with_steps(i, |s| s.insert(i, (step, f)));
    }
}

/// `f` of the import step of `ext`, if that's known: it has to be the function noted, since a program may put an extension with
/// another one into `persistentEnvExtensionsRef`.
fn step_of<R>(ext: &Ext, f: impl FnOnce(&Step) -> R) -> Option<R> {
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    let i = index_of(ext)?;
    with_steps(i, |steps| {
        let (step, noted) = steps.get(&i)?;
        noted.get().ptr_eq(ext.add_imported_fn()).then(|| f(step))
    })
}

/// What the tables hold now that the import of `ext` begins with; `None` where it isn't known to be a fold from such.
fn tables_of(ext: &Ext) -> Option<Vec<Shared<Obj>>> {
    let tables = step_of(ext, |step| match step {
        Step::Fold(tables) => Some(tables.iter().map(|t| t.get().clone()).collect::<Vec<_>>()),
        Step::Pure | Step::Table(_) => None,
    })??;
    let held = |t: &Obj| {
        crate::env::keyed_decls_attribute::flush_pending(t);
        Shared::new(LeanRef::<Obj>::new(t.clone()).expect("an IO.Ref").get())
    };
    Some(tables.iter().map(held).collect())
}

/// spec 011 FR31, FR32: what the tables held that an import's extensions began with ([`Step::Fold`]), each one's when its state
/// was made, by the extension's index. While they hold the same, a new import would begin with the same. (By content: each
/// session has tables of its own, into which its imports' initializers write.)
#[derive(Clone, Default)]
pub struct Tables(FxHashMap<usize, Vec<Shared<Obj>>>);

impl Tables {
    /// The state of `ext` is about to be made.
    pub fn note(&mut self, ext: &Ext) {
        if let (Some(i), Some(tables)) = (index_of(ext), tables_of(ext)) {
            self.0.insert(i, tables);
        }
    }

    /// Whether `ext`, which this import had, would begin with the same now.
    pub fn hold_for(&self, ext: &Ext) -> bool {
        let (Some(i), Some(now)) = (index_of(ext), tables_of(ext)) else {
            return false;
        };
        let same = |then: &Vec<Shared<Obj>>| {
            let mut both = then.iter().zip(&now);
            then.len() == now.len() && both.all(|(a, b)| crate::reuse::lean::same(a.get(), b.get()))
        };
        self.0.get(&i).is_some_and(same)
    }

    /// Whether all of them would.
    pub fn hold(&self) -> bool {
        let had = |e: &&Ext| index_of(e).is_some_and(|i| self.0.contains_key(&i));
        let registered = crate::env::module_data::persistent_env_extensions();
        registered.iter().filter(had).all(|e| self.hold_for(e))
    }
}

/// spec 044 FR3: the number of environment extensions when the pristine phase ended
/// ([`keep_pristine`]); `usize::MAX` in a process that runs no sessions.
static PRISTINE_EXTS: AtomicUsize = AtomicUsize::new(usize::MAX);

/// spec 044 FR3: the end of the pristine phase: the marks of the extensions registered so far
/// are every session's, the later ones each session's own (an extension index past them is the
/// session's own, its registry being a global cell).
pub fn keep_pristine() {
    PRISTINE_EXTS.store(
        crate::env::environment::env_extension_count(),
        Ordering::Relaxed,
    );
}

/// Whether the extension index `idx` is one a session registered: past the pristine phase's, a
/// session being bound.
fn session_index(idx: usize) -> bool {
    idx >= PRISTINE_EXTS.load(Ordering::Relaxed) && lean_obj::session::bound()
}

/// spec 044 FR3: the import steps of the extensions a session registered (indices past the
/// pristine phase's: an extension index past them is each session's own).
static SESSION_STEPS: lean_obj::session::SessionLocal<Mutex<Steps>> =
    lean_obj::session::SessionLocal::new();

/// `f` on the notes that have the index `idx`: the bound session's for an extension it
/// registered, else the process's ([`steps`]).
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

/// By the extension's object, which is held: its place in
/// `persistentEnvExtensionsRef` can be another one by the time its state is asked for, where an initializer
/// writes into that reference.
struct HandedIn(RefCell<FxHashMap<usize, (Shared<Ext>, Later<Done>)>>);

impl HandedIn {
    /// What an import that failed has left reads its modules' files, which the program may
    /// empty once the import returned: nobody begins it any more, and what somebody is at is waited for.
    fn ends(&self) {
        for (_, its) in self.0.borrow().values() {
            its.gives_up();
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

lean_obj::import! {
    /// `Thunk.get t` (the boxed form, `t` owned): the runtime's forcing.
    fn thunk_get_boxed(alpha: Obj, t: Obj) -> Obj = "l_Thunk_get___boxed";
}

/// spec 012 FR5: the imported state of `ext`, whose modules' entries are `entries`, where it's a table that's made from another file's.
/// Under `SLEAN_DEBUG=recheck` it's made by its `addImportedFn` as well, and the process ends where the two aren't the same.
pub fn table_of(ext: &Ext, entries: &Obj) -> Option<Obj> {
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    if !lean_obj::session::has_company() {
        return None;
    }
    let kind = step_of(ext, |step| match step {
        Step::Table(kind) => Some(*kind),
        _ => None,
    })??;
    let made = kind.import(index_of(ext)? as u64, LArray::cast_ref(entries))?;
    let state = crate::env::scoped_env_extension::imported_with(made).into_obj();
    if slean_base::rechecking() {
        let f = Closure::cast_ref(ext.add_imported_fn());
        let args = (entries.clone(), dummy_import_ctx(), Obj::boxed(0));
        let leans = decode_est_out(f.apply3(args.0, args.1, args.2));
        let differ = leans.map_or(Some("Lean's fails".into()), |l| graph_diff(&state, &l));
        assert_eq!(differ, None, "slean recheck (spec 012 FR5): {}", ext.name());
    }
    Some(state)
}

/// Runs `f` (an `addImportedFn`, its `ImportM` context unread) on `entries` on this thread, with
/// what it prints captured. `for_good`: the environment is never freed ([`start`]).
fn run(ext: &Ext, entries: Obj, for_good: bool) -> Done {
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    let (out_ref, err_ref) = (buffer_ref(), buffer_ref());
    let into = |r: &Obj| slean_init::system::init::system::io::of_buffer(r.clone());
    let (old_out, old_err) = (
        io::set_stdout(into(&out_ref)),
        io::set_stderr(into(&err_ref)),
    );
    let before = slean_rt::alloc::get_num_heartbeats();
    let (r, acted) = crate::env::session_base::acting(|| {
        let f = Closure::cast_ref(ext.add_imported_fn());
        match table_of(ext, &entries) {
            Some(state) => Ok(state),
            None => decode_est_out(f.apply3(entries, dummy_import_ctx(), Obj::boxed(0))),
        }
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
/// `importedEntries` of the `i`-th persistent extension. `for_good`: what the import makes is marked never to be freed once it's done (`leakEnv`).
pub fn start(
    descrs: &LArray<Ext>,
    for_good: bool,
    entries: impl Fn(usize) -> LArray<LArray<Obj>>,
) -> Prefetch {
    let pure = descrs
        .iter()
        .enumerate()
        .filter(|(_, d)| step_of(d, |s| matches!(s, Step::Pure | Step::Table(_))) == Some(true));
    let its = pure.map(|(i, d)| (d, entries(i)));
    let its = its.map(|(d, es)| (es.iter().map(|a| a.len()).sum::<usize>(), d, es));
    let mut all: Vec<_> = its.filter(|(n, ..)| *n > 0).collect();
    // order: which is begun first, and no more: those with the most entries, which take longest
    all.sort_by_key(|(n, ..)| std::cmp::Reverse(*n));
    let hands_in = |(_, d, es): (usize, &Ext, LArray<LArray<Obj>>)| {
        let (ext, es) = (Shared::new(d.clone()), Shared::new(es.into_obj()));
        // (in the importing thread's session, as every piece of it, spec 044 FR4: the extensions' functions read its global cells and its `[init]` values)
        let its = desks::later(Kind::default().ahead(), move || {
            run(ext.get(), es.into_inner(), for_good)
        });
        (d.as_obj().addr(), (Shared::new(d.clone()), its))
    };
    let its: FxHashMap<_, _> = all.into_iter().map(hands_in).collect();
    let its = Rc::new(HandedIn(RefCell::new(its)));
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

/// The first difference between the object graphs `a` and `b` (constructors by tag, scalars and
/// fields; arrays and strings by contents; big numbers by value; closures by code and captured
/// arguments), shared pairs compared once, or `None` when they are equal: `check`'s comparison.
pub(crate) fn graph_diff(a: &Obj, b: &Obj) -> Option<String> {
    let mut seen: FxHashSet<(usize, usize)> = FxHashSet::default();
    let mut todo: Vec<(Obj, Obj, usize)> = vec![(a.clone(), b.clone(), 0)];
    while let Some((x, y, depth)) = todo.pop() {
        if x.ptr_eq(&y) || !seen.insert((x.addr(), y.addr())) {
            continue;
        }
        let differ = |what: String| Some(format!("depth {depth}: {what}"));
        if x.is_scalar() || y.is_scalar() {
            if x.unbox() != y.unbox() {
                return differ(format!("{:?} vs {:?}", x.unbox(), y.unbox()));
            }
            continue;
        }
        match (x.tag(), y.tag()) {
            (Some(246), Some(246)) => {
                let (p, q) = (LArray::<Obj>::cast_ref(&x), LArray::<Obj>::cast_ref(&y));
                if p.len() != q.len() {
                    return differ(format!("arrays of {} and {}", p.len(), q.len()));
                }
                for (u, v) in p.iter().zip(q.iter()) {
                    todo.push((u.clone(), v.clone(), depth + 1));
                }
            }
            (Some(249), Some(249)) => {
                let (p, q) = (
                    lean_obj::LString::cast_ref(&x).as_str(),
                    lean_obj::LString::cast_ref(&y).as_str(),
                );
                if p != q {
                    return differ(format!("{p:?} vs {q:?}"));
                }
            }
            (Some(250), Some(250)) => {
                let (p, q) = (lean_obj::Nat::cast_ref(&x), lean_obj::Nat::cast_ref(&y));
                if p != q {
                    return differ(format!("{p} vs {q}"));
                }
            }
            (Some(245), Some(245)) => {
                let fp = |o: &Obj| Walk::new(1 << 20).closures().fingerprint(o);
                if fp(&x).is_none() || fp(&x) != fp(&y) {
                    return differ("closures".into());
                }
            }
            (Some(t), Some(u)) if t <= 244 && u <= 244 => {
                let (p, q) = (
                    x.ctor().expect("a constructor"),
                    y.ctor().expect("a constructor"),
                );
                if t != u || p.num_objs() != q.num_objs() || p.scalar_size() != q.scalar_size() {
                    return differ(format!("constructors {t} and {u}"));
                }
                if (0..p.scalar_size()).any(|k| p.u8(k) != q.u8(k)) {
                    return differ(format!("constructor {t}'s scalars"));
                }
                for i in 0..p.num_objs() {
                    todo.push((p.field(i).clone(), q.field(i).clone(), depth + 1));
                }
            }
            // thunks by their values
            (Some(251), Some(251)) => {
                todo.push((
                    thunk_get_boxed(Obj::boxed(0), x.clone()),
                    thunk_get_boxed(Obj::boxed(0), y.clone()),
                    depth + 1,
                ));
            }
            (t, u) => return differ(format!("objects of kinds {t:?} and {u:?}")),
        }
    }
    None
}

impl Drop for Prefetch {
    fn drop(&mut self) {
        self.its.ends();
    }
}

impl Prefetch {
    /// The new state of the extension `ext`, with what it printed printed
    /// now, or `None` when it wasn't handed in, or nobody has begun it. `sequential` computes it in the loop, for `check`.
    pub fn take(
        &mut self,
        ext: &Ext,
        name: &str,
        sequential: impl FnOnce() -> Result<Obj, Obj>,
    ) -> Option<Result<Obj, Obj>> {
        let of = self.its.0.borrow_mut().remove(&ext.as_obj().addr());
        let (_held, its) = of?;
        // (Nobody has begun it: the loop makes it as if it hadn't been handed in, and so it's this thread's own. What another one makes is marked as shared, all of it.)
        if mode() != Mode::Check && its.gives_up() {
            return None;
        }
        let done = its.get();
        let own = slean_rt::alloc::get_num_heartbeats();
        slean_rt::alloc::set_heartbeats(own.wrapping_add(done.heartbeats));
        if done.acted {
            crate::env::session_base::note_acted(|| format!("{name}'s addImportedFn"));
        }
        put(io::get_stdout(), &done.out);
        put(io::get_stderr(), &done.err);
        let r = (done.result.map(Shared::into_inner)).map_err(Shared::into_inner);
        if mode() == Mode::Check {
            let s = sequential();
            let diff = match (&r, &s) {
                (Ok(a), Ok(b)) | (Err(a), Err(b)) => graph_diff(a, b),
                _ => Some("one of them failed".into()),
            };
            if let Some(d) = diff {
                slean_base::eprintln!(
                    "slean: parallel-import-check: {name}: the state made ahead differs ({d})"
                );
            }
            return Some(s);
        }
        self.cells.extend(done.cells);
        Some(r)
    }
}
