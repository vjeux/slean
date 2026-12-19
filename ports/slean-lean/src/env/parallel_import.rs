//! Parallel import (`SLEAN_DEBUG=parallel-import-check` also checks it): `finalizePersistentExtensions` computes the imported state of every extension whose
//! `addImportedFn` is pure by construction on its own worker thread, started before the loop, and
//! the loop takes each result at the extension's own index, so the environment is updated in the
//! same order as without it. Workers run on idle cores only (the cores the kernel counts no
//! runnable thread for, the largest extensions first), so that a fully busy machine imports
//! sequentially and pays no CPU for them.
//!
//! Pure by construction means made by `registerSimplePersistentEnvExtension` (its
//! `addImportedFn` is `fun as => pure ([], descr.addImportedFn as)` over the descriptor's pure
//! `Array (Array α) → σ`) or by `registerSimpleScopedEnvExtension` (`mkInitial` returns the
//! initial state, `ofOLeanEntry` is `fun _ a => return a`, `addEntry` and `finalizeImport` are
//! pure functions): their registration ports record the extensions they create, by index, so the
//! selection is by construction, never by name. Neither reads the `ImportM` context, so a worker
//! gets none: it reads only its extension's imported entries (shared, `lean_obj::Shared`) and
//! owns what it builds, which it hands back shared.
//!
//! The loop keeps the sequential behaviour: a worker's failure is reported at its extension's
//! index (so the first failure in index order wins, and later extensions do not take effect), and
//! what a worker printed (a panic message) is captured in its own streams (`IO.setStdout` and
//! `IO.setStderr` are per thread) and printed at its index. `check` also computes every such state
//! in the loop, compares the two structurally and keeps the loop's, reporting any difference on
//! stderr.

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::graph::Walk;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Obj, Shared, Value};
use lean_types::init::system::io::{BufferApi, Stream, StreamApi};
use std::collections::{HashMap as FxHashMap, HashSet as FxHashSet};
use std::sync::{Mutex, OnceLock};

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

/// How many cores are idle now: the cores this process may use, less the threads the kernel
/// counts as runnable (`/proc/loadavg`'s fourth field, this thread included). The workers only
/// use idle cores, so that a machine that is fully busy (a parallel build) imports sequentially
/// and pays no CPU for them; `None` when the count cannot be read.
fn idle_cores() -> Option<usize> {
    let cores = std::thread::available_parallelism().ok()?.get();
    let s = std::fs::read_to_string("/proc/loadavg").ok()?;
    let runnable: usize = s
        .split_whitespace()
        .nth(3)?
        .split('/')
        .next()?
        .parse()
        .ok()?;
    Some(cores.saturating_sub(runnable))
}

pub fn pure_exts() -> &'static Mutex<FxHashSet<usize>> {
    static P: OnceLock<Mutex<FxHashSet<usize>>> = OnceLock::new();
    P.get_or_init(Default::default)
}

/// spec 044 (prototype, sessions one at a time): the pure extensions' indices the builtin
/// initialization left ([`keep_pristine`]), put back at each session's start
/// ([`back_to_pristine`]): an extension index is a session's own (its registry is a global cell),
/// so another session's pure extension at an index says nothing of this session's.
static PRISTINE: OnceLock<FxHashSet<usize>> = OnceLock::new();

/// Keeps the pure extensions' indices as they are now: the end of the pristine phase.
pub fn keep_pristine() {
    let _ = PRISTINE.set(
        pure_exts()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone(),
    );
}

/// Puts back what [`keep_pristine`] kept: a session's start.
pub fn back_to_pristine() {
    if let Some(p) = PRISTINE.get() {
        *pure_exts().lock().unwrap_or_else(|e| e.into_inner()) = p.clone();
    }
}

/// Records that the environment extension with index `idx` was made by one of the pure
/// constructors (called by their registration ports).
pub fn note_pure(idx: Option<u64>) {
    participate();
    if let Some(i) = idx {
        pure_exts().lock().unwrap().insert(i as usize);
    }
}

/// Whether the environment extension with index `idx` was made by one of the pure constructors.
pub fn is_pure(idx: usize) -> bool {
    pure_exts().lock().unwrap().contains(&idx)
}

/// The fewest imported entries for which a worker pays off.
const MIN_ENTRIES: usize = 1000;

/// What a worker hands back: the `addImportedFn`'s result (its value, or its error), and what it
/// printed.
struct Done {
    result: Shared<Obj>,
    ok: bool,
    out: Vec<u8>,
    err: Vec<u8>,
}

/// The workers of one `finalizePersistentExtensions`, by the extension's index in
/// `persistentEnvExtensionsRef`.
pub struct Prefetch {
    jobs: FxHashMap<usize, std::thread::JoinHandle<Done>>,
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

/// Runs `f` (an `addImportedFn`, its `ImportM` context unread) on `entries` on this thread, with
/// what it prints captured.
fn run(f: &Obj, entries: Obj) -> Done {
    let (out_ref, err_ref) = (buffer_ref(), buffer_ref());
    let old_out = lean_types::externs::init::system::io::set_stdout(
        slean_init::system::init::system::io::of_buffer(out_ref.clone()),
    );
    let old_err = lean_types::externs::init::system::io::set_stderr(
        slean_init::system::init::system::io::of_buffer(err_ref.clone()),
    );
    let r = decode_est_out(Closure::cast_ref(f).apply3(
        entries,
        crate::env::lazy_import::dummy_import_ctx(),
        Obj::boxed(0),
    ));
    lean_types::externs::init::system::io::set_stdout(old_out);
    lean_types::externs::init::system::io::set_stderr(old_err);
    // not a Lean exception: the import's `IO` error, handed back.
    let (ok, v) = match r {
        Ok(v) => (true, v),
        Err(e) => (false, e),
    };
    Done {
        result: Shared::new(v),
        ok,
        out: buffer_bytes(&out_ref),
        err: buffer_bytes(&err_ref),
    }
}

/// Starts a worker for every pure extension with enough imported entries. `entries(i)` is the
/// `importedEntries` of the `i`-th persistent extension.
pub fn start(
    descrs: &LArray<lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>>,
    entries: impl Fn(usize) -> LArray<LArray<Obj>>,
) -> Option<Prefetch> {
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    // The workers use idle cores only (`check` runs every one, to compare them all).
    let cap = match mode() {
        Mode::Check => usize::MAX,
        _ => idle_cores().unwrap_or(0),
    };
    if cap == 0 {
        return None;
    }
    let pure = pure_exts().lock().unwrap().clone();
    let mut candidates = vec![];
    for (i, d) in descrs.iter().enumerate() {
        let idx = d.to_env_extension().idx().to_u64();
        if !idx.is_some_and(|x| pure.contains(&(x as usize))) {
            continue;
        }
        let es = entries(i);
        let n = es.iter().map(|a| a.len()).sum::<usize>();
        if n >= MIN_ENTRIES {
            candidates.push((n, i, es));
        }
    }
    // The largest first, when there are more than idle cores.
    candidates.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    candidates.truncate(cap);
    let mut jobs = FxHashMap::default();
    // spec 044 FR4: the workers run in the importing thread's session (the extensions' functions
    // read its global cells and its `[init]` values)
    let session = lean_obj::session::current();
    for (_, i, es) in candidates {
        let d = descrs.get(i).expect("an extension");
        let f = Shared::new(d.add_imported_fn().clone());
        let es = Shared::new(es.into_obj());
        let session = session.clone();
        let h = std::thread::Builder::new()
            .name("slean-import-ext".into())
            .stack_size(256 << 20)
            .spawn(move || {
                let _bound = session.map(lean_obj::session::bind);
                run(f.get(), es.into_inner())
            })
            .expect("a worker thread");
        jobs.insert(i, h);
    }
    Some(Prefetch { jobs })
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
            // thunks by their values (a lazy imported state on each side: spec 017 FR23)
            (Some(251), Some(251)) => {
                todo.push((
                    crate::env::lazy_import::force_scoped(x.clone()),
                    crate::env::lazy_import::force_scoped(y.clone()),
                    depth + 1,
                ));
            }
            (t, u) => return differ(format!("objects of kinds {t:?} and {u:?}")),
        }
    }
    None
}

impl Prefetch {
    /// The new state of the `i`-th extension: its worker's (joined, with what it printed printed
    /// now), or `None` when it has none. `sequential` computes it in the loop, for `check`.
    pub fn take(
        &mut self,
        i: usize,
        name: &str,
        sequential: impl FnOnce() -> Result<Obj, Obj>,
    ) -> Option<Result<Obj, Obj>> {
        let h = self.jobs.remove(&i)?;
        let done = match h.join() {
            Ok(d) => d,
            Err(p) => std::panic::resume_unwind(p),
        };
        put(
            lean_types::externs::init::system::io::get_stdout(),
            &done.out,
        );
        put(
            lean_types::externs::init::system::io::get_stderr(),
            &done.err,
        );
        let v = done.result.into_inner();
        let r = if done.ok { Ok(v) } else { Err(v) };
        if mode() == Mode::Check {
            let s = sequential();
            let diff = match (&r, &s) {
                (Ok(a), Ok(b)) | (Err(a), Err(b)) => graph_diff(a, b),
                _ => Some("one of them failed".into()),
            };
            if let Some(d) = diff {
                eprintln!("slean: parallel-import-check: {name}: the worker's state differs ({d})");
            }
            return Some(s);
        }
        Some(r)
    }
}

// ----- spec 011 FR19: this registry in an import image's initializers' state -----

/// Registers the pure extensions' indices with the initializers' state (once, from the first
/// [`note_pure`]): saved when a miss's recording ends, put back on a hit that restores the state
/// instead of running the `[init]` declarations that registered the extensions.
fn participate() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        lean_obj::init_snapshot::participate(lean_obj::init_snapshot::Participant {
            name: "slean-env.parallel-import",
            save: save_state,
            restore: restore_state,
        })
    });
}

/// The indices, sorted: a count, then each as 8 little-endian bytes.
pub fn save_state() -> Vec<u8> {
    let mut idxs: Vec<usize> = pure_exts()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .copied()
        .collect();
    idxs.sort_unstable();
    let mut out = Vec::with_capacity(4 + 8 * idxs.len());
    crate::env::lazy_import::put_u32(&mut out, idxs.len());
    for i in idxs {
        out.extend_from_slice(&(i as u64).to_le_bytes());
    }
    out
}

/// [`save_state`]'s bytes put back, added to this process's own; false (nothing changed) for bytes
/// it did not write.
pub fn restore_state(b: &[u8]) -> bool {
    let mut rest = b;
    let Some(count) = crate::env::lazy_import::take_u32(&mut rest) else {
        return false;
    };
    if rest.len() != count.saturating_mul(8) {
        return false;
    }
    let idxs: Vec<usize> = rest
        .chunks_exact(8)
        .map(|c| {
            let mut w = [0u8; 8];
            w.copy_from_slice(c);
            u64::from_le_bytes(w) as usize
        })
        .collect();
    pure_exts()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .extend(idxs);
    true
}
