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

use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Condvar, Mutex, OnceLock};

/// Validates a chain of region files (a module's `.olean` parts, or its `.ir.sig` then `.ir`), each
/// over the earlier ones, and records the ones that validate.
pub type Validator = fn(&[&str]) -> Result<(), String>;

static VALIDATOR: OnceLock<Validator> = OnceLock::new();
static WALKS: AtomicU64 = AtomicU64::new(0);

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
    jobs: Mutex<(VecDeque<Vec<String>>, rustc_hash::FxHashSet<String>)>,
    ready: Condvar,
}

fn queue() -> &'static Queue {
    static Q: OnceLock<Queue> = OnceLock::new();
    Q.get_or_init(|| {
        let q = Queue {
            jobs: Mutex::new((VecDeque::new(), Default::default())),
            ready: Condvar::new(),
        };
        // Workers for the life of the process, idle when the queue is empty.
        let n = std::thread::available_parallelism()
            .map_or(1, |n| n.get())
            .clamp(2, 16)
            - 1;
        for _ in 0..n {
            let _ = std::thread::Builder::new()
                .name("slean-prevalidate".into())
                .spawn(work);
        }
        q
    })
}

fn work() {
    let q = queue();
    loop {
        let job = {
            let mut j = q.jobs.lock().unwrap_or_else(|e| e.into_inner());
            loop {
                if let Some(job) = j.0.pop_front() {
                    break job;
                }
                j = q.ready.wait(j).unwrap_or_else(|e| e.into_inner());
            }
        };
        if let Some(f) = VALIDATOR.get() {
            let refs: Vec<&str> = job.iter().map(String::as_str).collect();
            // A chain that does not validate is refused again by the import's own read, with its
            // message: nothing to report here.
            let _ = f(&refs);
        }
    }
}

/// Queues the chains of region files `chains` for validation on the workers (each chain once per
/// process, by its first file), when a validator is registered.
pub fn submit(chains: Vec<Vec<String>>) {
    if VALIDATOR.get().is_none() {
        return;
    }
    let q = queue();
    let mut j = q.jobs.lock().unwrap_or_else(|e| e.into_inner());
    let mut queued = false;
    for c in chains {
        let Some(first) = c.first() else { continue };
        if j.1.insert(first.clone()) {
            j.0.push_back(c);
            queued = true;
        }
    }
    drop(j);
    if queued {
        q.ready.notify_all();
    }
}
