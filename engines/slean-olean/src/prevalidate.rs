//! spec 017 FR28: the region files of an import validated on worker threads, ahead of the walk
//! that reads them, when the walk finds files no earlier process validated (a first import after an
//! install or a build: every region file of the closure is walked once, spec 017 FR22, and the walk
//! did it one file after the other: 11.3 s before the first command of Mathlib's
//! Order/Filter/Basic on a fresh toolchain, where the next run took 0.42 s; elaborator core, Dec 15).
//! The same workers fill the machine-local region cache from the own `.slean` files of the modules
//! the walk discovers, once it has filled one (a toolchain whose library slean built from source
//! holds each module in its own `.slean`, spec 017 FR44): the walk decoded them one after the
//! other, 34 s for `import Lean` on a fresh cache where the next run took 0.54 s (runtime, Dec 18).
//!
//! slean-olean-abi's reader registers the function that validates a module's region files from disk
//! and records them ([`set_validator`]: its `parts_validate`), and counts the files it walks
//! ([`note_walk`]); slean-env's import walk submits the files of the modules it discovers once it has
//! walked one ([`cold`]), and reads them afterwards as recorded. slean-lean registers the function
//! that fills a module's cache entry from its own `.slean` ([`set_filler`]: slean-db's
//! `ensure_cached`), slean-db counts the entries it fills ([`note_fill`]), and the walk submits the
//! own `.slean` files of the modules it discovers once one was filled ([`filling`]). A warm import
//! submits nothing.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Condvar, Mutex, OnceLock};

/// Validates a chain of region files (a module's `.olean` parts, or its `.ir.sig` then `.ir`), each
/// over the earlier ones, and records the ones that validate.
pub type Validator = fn(&[&str]) -> Result<(), String>;

/// Fills the region cache entry of the module named by the second argument from its own `.slean`,
/// the first argument (slean-db's `ensure_cached`, under the module's fill lock: each entry
/// decoded once, by whichever thread or process takes the lock first).
pub type Filler = fn(&str, &str);

static VALIDATOR: OnceLock<Validator> = OnceLock::new();
static FILLER: OnceLock<Filler> = OnceLock::new();
static WALKS: AtomicU64 = AtomicU64::new(0);
static FILLS: AtomicU64 = AtomicU64::new(0);
static DISABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// No validation on worker threads in this process from now on (the language server's worker
/// zygote, which must stay single-threaded to fork: spec 042 FR2): an import validates its files as it reads them.
/// Fills still run on the workers: decoding a module starts slean-db's decoding threads in any
/// case, so a process that fills is no longer single-threaded (a lake worker's pristine process
/// then forks another for its runs, spec 031 FR66).
pub fn disable() {
    DISABLED.store(true, Ordering::Relaxed);
}

/// Registers the reader's validator (the first registration stays).
pub fn set_validator(f: Validator) {
    let _ = VALIDATOR.set(f);
}

/// Registers the region cache's filler (the first registration stays).
pub fn set_filler(f: Filler) {
    let _ = FILLER.set(f);
}

/// Counts a region file the reader walked (it was not recorded as validated).
pub fn note_walk() {
    WALKS.fetch_add(1, Ordering::Relaxed);
}

/// Counts a region cache entry decoded from a module's own `.slean` in this process.
pub fn note_fill() {
    FILLS.fetch_add(1, Ordering::Relaxed);
}

/// Whether the reader walked a region file in this process: the import is a cold one.
pub fn cold() -> bool {
    WALKS.load(Ordering::Relaxed) > 0
}

/// Whether a region cache entry was filled from an own `.slean` in this process: the region cache
/// is a cold one.
pub fn filling() -> bool {
    FILLS.load(Ordering::Relaxed) > 0
}

/// A worker's job: a chain of region files to validate, or an own `.slean` (its path, then its
/// module's name) whose cache entry to fill.
enum Job {
    Validate(Vec<String>),
    Fill(String, String),
}

struct Queue {
    state: Mutex<State>,
    ready: Condvar,
}

struct State {
    /// Jobs waiting for a worker.
    jobs: VecDeque<Job>,
    /// Fills no walk asked for yet (a cold directory's other modules, [`submit_sweep`]), each with
    /// its file: taken once `jobs` is empty, dropped when the import ends ([`end_sweep`]).
    sweep: VecDeque<(String, Job)>,
    /// The first file of every chain, and every `.slean` file, queued in this process.
    seen: rustc_hash::FxHashSet<String>,
    /// The live workers, started by the first submit after none ran.
    workers: Vec<std::thread::JoinHandle<()>>,
}

static QUEUE: OnceLock<Queue> = OnceLock::new();

fn queue() -> &'static Queue {
    QUEUE.get_or_init(|| Queue {
        state: Mutex::new(State {
            jobs: VecDeque::new(),
            sweep: VecDeque::new(),
            seen: Default::default(),
            workers: Vec::new(),
        }),
        ready: Condvar::new(),
    })
}

fn lock(q: &Queue) -> std::sync::MutexGuard<'_, State> {
    q.state.lock().unwrap_or_else(|e| e.into_inner())
}

fn work() {
    let q = queue();
    loop {
        let job = {
            let mut s = lock(q);
            loop {
                if let Some(job) = s.jobs.pop_front() {
                    break job;
                }
                if let Some((_, job)) = s.sweep.pop_front() {
                    break job;
                }
                s = q.ready.wait(s).unwrap_or_else(|e| e.into_inner());
            }
        };
        match job {
            Job::Validate(chain) => {
                if let Some(f) = VALIDATOR.get() {
                    let refs: Vec<&str> = chain.iter().map(String::as_str).collect();
                    // A chain that does not validate is refused again by the import's own read,
                    // with its message: nothing to report here.
                    let _ = f(&refs);
                }
            }
            // A module that cannot be filled is decoded again by the import's own read, which
            // reports what failed.
            Job::Fill(slean, name) => {
                if let Some(f) = FILLER.get() {
                    f(&slean, &name);
                }
            }
        }
    }
}

/// Queues `jobs` (each once per process, by its key; one the sweep holds moves ahead of it, as the
/// walk needs it now), or with `sweep` behind every walk's job, and starts the workers if none
/// runs.
fn enqueue(jobs: impl IntoIterator<Item = (String, Job)>, sweep: bool) {
    let q = queue();
    let mut s = lock(q);
    let mut queued = false;
    for (key, job) in jobs {
        if s.seen.insert(key.clone()) {
            if sweep {
                s.sweep.push_back((key, job));
            } else {
                s.jobs.push_back(job);
            }
            queued = true;
        } else if !sweep && let Some(at) = s.sweep.iter().position(|(k, _)| *k == key) {
            let (_, job) = s.sweep.remove(at).expect("a position of the sweep");
            s.jobs.push_back(job);
        }
    }
    if queued && s.workers.is_empty() {
        let n = std::thread::available_parallelism()
            .map_or(1, |n| n.get())
            .clamp(2, 16)
            - 1;
        for _ in 0..n {
            if let Ok(h) = std::thread::Builder::new()
                .name("slean-prevalidate".into())
                .spawn(work)
            {
                s.workers.push(h);
            }
        }
    }
    drop(s);
    if queued {
        q.ready.notify_all();
    }
}

/// Queues the chains of region files `chains` for validation on the workers (each chain once per
/// process, by its first file), when a validator is registered. The workers, idle when the queue
/// is empty, live as long as the process.
pub fn submit(chains: Vec<Vec<String>>) {
    if VALIDATOR.get().is_none() || DISABLED.load(Ordering::Relaxed) {
        return;
    }
    enqueue(
        chains
            .into_iter()
            .filter_map(|c| Some((c.first()?.clone(), Job::Validate(c)))),
        false,
    );
}

/// Queues the own `.slean` files `fills` (each a file and its module's name) for filling the
/// region cache on the workers (each file once per process), when a filler is registered.
pub fn submit_fills(fills: Vec<(String, String)>) {
    if FILLER.get().is_none() {
        return;
    }
    enqueue(
        fills
            .into_iter()
            .map(|(slean, name)| (slean.clone(), Job::Fill(slean, name))),
        false,
    );
}

/// Queues the own `.slean` files `fills` the walk has not asked for (the other modules of a
/// directory whose modules it fills: a toolchain's library, nearly all of which `import Lean`
/// reads) behind the walk's own, for the workers its discoveries leave idle: the walk discovers a
/// module's imports only once it has read the module, which kept the workers waiting on it
/// (`import Lean` on a fresh cache 34 s, 15.7 s with the walk's discoveries alone filled ahead).
pub fn submit_sweep(fills: Vec<(String, String)>) {
    if FILLER.get().is_none() {
        return;
    }
    enqueue(
        fills
            .into_iter()
            .map(|(slean, name)| (slean.clone(), Job::Fill(slean, name))),
        true,
    );
}

/// Drops the sweep's fills no worker has taken (the import they were for has ended: what a later
/// import reads, its walk submits again).
pub fn end_sweep() {
    let Some(q) = QUEUE.get() else { return };
    let mut s = lock(q);
    let dropped: Vec<String> = s.sweep.drain(..).map(|(k, _)| k).collect();
    for k in dropped {
        s.seen.remove(&k);
    }
}
