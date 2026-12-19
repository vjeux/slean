//! spec 017 FR28: the region files of an import validated on worker threads, ahead of the walk
//! that reads them, when the walk finds files no earlier process validated (a first import after an
//! install or a build: every region file of the closure is walked once, spec 017 FR22, and the walk
//! did it one file after the other: 11.3 s before the first command of Mathlib's
//! Order/Filter/Basic on a fresh toolchain, where the next run took 0.42 s; elaborator core, Dec 15).
//!
//! slean-olean-abi's reader registers the function that validates a module's region files from disk
//! and records them ([`set_validator`]: its `parts_validate`), and counts the files it walks
//! ([`note_walk`]); slean-env's import walk submits the files of the modules it discovers once it has
//! walked one ([`cold`]), and reads them afterwards as recorded. A warm import submits nothing.

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Condvar, Mutex, OnceLock};

/// Validates a chain of region files (a module's `.olean` parts, or its `.ir.sig` then `.ir`), each
/// over the earlier ones, and records the ones that validate.
pub type Validator = fn(&[&str]) -> Result<(), String>;

static VALIDATOR: OnceLock<Validator> = OnceLock::new();
static WALKS: AtomicU64 = AtomicU64::new(0);
static DISABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// No validation on worker threads in this process from now on (the language server's worker
/// zygote, which must stay single-threaded to fork: spec 042 FR2): an import validates its files as it reads them.
pub fn disable() {
    DISABLED.store(true, Ordering::Relaxed);
}

/// Registers the reader's validator (the first registration stays).
pub fn set_validator(f: Validator) {
    let _ = VALIDATOR.set(f);
}

/// Counts a region file the reader walked (it was not recorded as validated).
pub fn note_walk() {
    WALKS.fetch_add(1, Ordering::Relaxed);
}

/// Whether the reader walked a region file in this process: the import is a cold one.
pub fn cold() -> bool {
    WALKS.load(Ordering::Relaxed) > 0
}

struct Queue {
    state: Mutex<State>,
    ready: Condvar,
    /// Notified whenever a worker has validated a chain ([`before_walk`] waits on it).
    done: Condvar,
}

struct State {
    /// Chains of region files waiting for a worker, the last queued taken first: the import walk is
    /// depth first, so the modules it discovered last are the ones it reads next.
    jobs: Vec<Vec<String>>,
    /// The first file of every chain queued in this process.
    seen: rustc_hash::FxHashSet<String>,
    /// Each file of a chain still queued: its chain's first file.
    queued: rustc_hash::FxHashMap<String, String>,
    /// The first files of the queued chains the import walk took itself ([`before_walk`]), which
    /// the workers skip.
    taken: rustc_hash::FxHashSet<String>,
    /// The files of the chains the workers are validating.
    running: rustc_hash::FxHashSet<String>,
    /// The live workers, started by the first submit after none ran.
    workers: Vec<std::thread::JoinHandle<()>>,
}

static QUEUE: OnceLock<Queue> = OnceLock::new();

fn queue() -> &'static Queue {
    QUEUE.get_or_init(|| Queue {
        state: Mutex::new(State {
            jobs: Vec::new(),
            seen: Default::default(),
            queued: Default::default(),
            taken: Default::default(),
            running: Default::default(),
            workers: Vec::new(),
        }),
        ready: Condvar::new(),
        done: Condvar::new(),
    })
}

fn lock(q: &Queue) -> std::sync::MutexGuard<'_, State> {
    q.state.lock().unwrap_or_else(|e| e.into_inner())
}

fn work() {
    let q = queue();
    loop {
        let chain = {
            let mut s = lock(q);
            loop {
                match s.jobs.pop() {
                    Some(chain) => {
                        for f in &chain {
                            s.queued.remove(f);
                        }
                        if s.taken.remove(&chain[0]) {
                            continue;
                        }
                        s.running.extend(chain.iter().cloned());
                        break chain;
                    }
                    None => s = q.ready.wait(s).unwrap_or_else(|e| e.into_inner()),
                }
            }
        };
        // Its files leave `running` however the validation ends (a panic included), so that a walk
        // waiting for them goes on.
        struct Done<'a>(&'a Queue, &'a [String]);
        impl Drop for Done<'_> {
            fn drop(&mut self) {
                let mut s = lock(self.0);
                for f in self.1 {
                    s.running.remove(f);
                }
                drop(s);
                self.0.done.notify_all();
            }
        }
        let _done = Done(q, &chain);
        if let Some(f) = VALIDATOR.get() {
            let refs: Vec<&str> = chain.iter().map(String::as_str).collect();
            // A chain that does not validate is refused again by the import's own read, with its
            // message: nothing to report here.
            let _ = f(&refs);
        }
    }
}

/// spec 017 FR28: before the import walk walks the region file `path` itself (no record of it): a
/// worker validating its chain is waited for (`true`: the record may have it now), and its chain
/// still queued is taken off the queue (`false`: the walk validates it as it reads it, and no
/// worker walks it again).
pub fn before_walk(path: &str) -> bool {
    let Some(q) = QUEUE.get() else {
        return false;
    };
    let mut s = lock(q);
    if s.running.contains(path) {
        while s.running.contains(path) {
            s = q.done.wait(s).unwrap_or_else(|e| e.into_inner());
        }
        return true;
    }
    if let Some(first) = s.queued.get(path).cloned() {
        s.taken.insert(first);
    }
    false
}

/// Queues `chains` (each once per process, by its first file) and starts the workers if none runs.
fn enqueue(chains: Vec<Vec<String>>) {
    let q = queue();
    let mut s = lock(q);
    let mut queued = false;
    // The first chain taken first (the walk reads the modules in the order it discovered them).
    for chain in chains.into_iter().rev() {
        let Some(key) = chain.first() else { continue };
        if s.seen.insert(key.clone()) {
            for f in &chain {
                s.queued.insert(f.clone(), key.clone());
            }
            s.jobs.push(chain);
            queued = true;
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
    enqueue(chains);
}
