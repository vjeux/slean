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
static DISABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// No validation on worker threads in this process from now on (a fork server, which must stay
/// single-threaded to fork: spec 042 FR2): an import validates its files as it reads them.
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
}

struct State {
    /// Chains waiting for a worker.
    jobs: VecDeque<Vec<String>>,
    /// The first file of every chain queued in this process.
    seen: rustc_hash::FxHashSet<String>,
    /// The live workers, started by the first submit after none ran.
    workers: Vec<std::thread::JoinHandle<()>>,
    /// Set by [`quiesce`] until its workers have exited.
    stop: bool,
}

static QUEUE: OnceLock<Queue> = OnceLock::new();

fn queue() -> &'static Queue {
    QUEUE.get_or_init(|| Queue {
        state: Mutex::new(State {
            jobs: VecDeque::new(),
            seen: Default::default(),
            workers: Vec::new(),
            stop: false,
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
                if s.stop {
                    return;
                }
                if let Some(job) = s.jobs.pop_front() {
                    break job;
                }
                s = q.ready.wait(s).unwrap_or_else(|e| e.into_inner());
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
/// process, by its first file), when a validator is registered. The workers, idle when the queue
/// is empty, live until [`quiesce`]; a submit after it starts new ones.
pub fn submit(chains: Vec<Vec<String>>) {
    if VALIDATOR.get().is_none() || DISABLED.load(Ordering::Relaxed) {
        return;
    }
    let q = queue();
    let mut s = lock(q);
    let mut queued = false;
    for c in chains {
        let Some(first) = c.first() else { continue };
        if s.seen.insert(first.clone()) {
            s.jobs.push_back(c);
            queued = true;
        }
    }
    if queued && s.workers.is_empty() && !s.stop {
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

/// spec 030 FR29: stops the workers and waits for them to exit, dropping the chains still queued
/// (the import's own read validates each file it reaches that no worker recorded), so that a
/// process that must have no other thread alive, a fork-server about to fork, can. A later
/// [`submit`] starts new workers.
pub fn quiesce() {
    let Some(q) = QUEUE.get() else {
        return;
    };
    let workers = {
        let mut s = lock(q);
        if s.workers.is_empty() {
            return;
        }
        s.stop = true;
        s.jobs.clear();
        std::mem::take(&mut s.workers)
    };
    q.ready.notify_all();
    for w in workers {
        let _ = w.join();
    }
    lock(q).stop = false;
}

/// The workers alive.
pub fn workers() -> usize {
    QUEUE.get().map_or(0, |q| lock(q).workers.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;

    static VALIDATED: AtomicUsize = AtomicUsize::new(0);

    fn count(_: &[&str]) -> Result<(), String> {
        VALIDATED.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }

    fn wait_for(n: usize) {
        for _ in 0..2000 {
            if VALIDATED.load(Ordering::SeqCst) >= n {
                return;
            }
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        panic!("{n} chains not validated");
    }

    /// spec 017 FR28, spec 030 FR29: a submit starts the workers, which validate the chains;
    /// `quiesce` stops them all (none alive after it), and a later submit starts new ones that
    /// validate its chains too.
    #[test]
    fn quiesce_stops_the_workers_and_a_later_submit_restarts_them() {
        set_validator(count);
        submit(vec![vec!["/a.olean".into()], vec!["/b.olean".into()]]);
        assert!(workers() > 0);
        wait_for(2);
        quiesce();
        assert_eq!(workers(), 0);
        quiesce();
        submit(vec![vec!["/a.olean".into()]]);
        assert_eq!(workers(), 0, "a chain already queued once starts nothing");
        submit(vec![vec!["/c.olean".into()]]);
        assert!(workers() > 0);
        wait_for(3);
        quiesce();
        assert_eq!(workers(), 0);
    }
}
