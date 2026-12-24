//! spec 017 FR28: the region files of an import validated on worker threads, ahead of the walk
//! that reads them, when the walk finds files no earlier process validated (a first import after an
//! install or a build: every region file of the closure is walked once, spec 017 FR22, and the walk
//! did it one file after the other: 11.3 s before the first command of Mathlib's
//! Order/Filter/Basic on a fresh toolchain, where the next run took 0.42 s; elaborator core, Dec 15).
//!
//! slean-olean-abi's reader registers the function that validates a module's region files from disk
//! and records them ([`set_validator`]: its `parts_validate`), and counts the files it walks
//! ([`note_walk`]); slean-env's import walk submits the files of the modules it discovers once it has
//! walked one ([`cold`]), with its search path ([`set_search_path`]), and reads them afterwards as
//! recorded. A warm import submits nothing.
//!
//! The walk is depth first and learns a module's imports only once it has read the module, so the
//! workers discover the closure ahead of it: a worker taking a module first queues the modules
//! that module imports ([`imported_chains`]), and the modules queued last are taken first (those
//! the walk reads next). The walk waits for a file a worker is validating rather than walk it
//! twice, and takes a file still queued itself ([`before_walk`]). `import Lean` on an empty record:
//! 0.55 s, from 1.04 s when each worker validated only what the walk had read (0.4 s warm). When the
//! walk ends, a module missing included, so do they ([`end`]): what the import leaves of its files is
//! the program's to change (spec 003 FR17).

use crate::closure::ModName;
use slean_base::part::Part;
use slean_base::sync::{Arc, Condvar, Mutex, OnceLock};
use std::sync::atomic::{AtomicU64, Ordering};

/// Validates a chain of region files (a module's `.olean` parts, or its `.ir.sig` then `.ir`), each
/// over the earlier ones, and records the ones that validate.
pub type Validator = fn(&[&str]) -> Result<(), String>;

static VALIDATOR: OnceLock<Validator> = OnceLock::new();
/// Where an import's walk finds the first of a module's `.olean` files ([`set_finder`]).
type Finder = dyn Fn(&ModName) -> Option<std::path::PathBuf> + Send + Sync;
static WALKS: AtomicU64 = AtomicU64::new(0);

/// spec 017 FR28: how the import walk under way finds the files of a module (made once a walk, for the first that comes, until
/// its [`end`]): how the workers find those of the modules that each module they take imports, so that the whole closure is
/// validated ahead of the walk rather than the modules of each module the walk has read.
pub fn set_finder<F>(finder: impl FnOnce() -> F)
where
    F: Fn(&ModName) -> Option<std::path::PathBuf> + Send + Sync + 'static,
{
    let mut s = lock(queue());
    if s.finder.is_none() {
        s.finder = Some(Arc::new(finder()));
    }
}

/// The modules that the module of `olean` imports. The file is read with the decoder, whose every access is bounds
/// checked: one not validated yet gives no imports when malformed, and the walk's own read of it
/// refuses it (spec 017 FR22).
fn imported(olean: &str) -> Vec<ModName> {
    let names = || {
        let part = crate::image::Part::open(std::path::Path::new(olean)).ok()?;
        let img = crate::image::Image::from_parts(vec![part]).ok()?;
        let data = crate::module::ModuleData::read(&img, img.root()).ok()?;
        crate::closure::imports_of(&img, &data).ok()
    };
    names().unwrap_or_default()
}

/// The chains of region files of the modules the module of `olean` imports, as the walk finds
/// them on the search path (the `.olean`, then its `.server` and `.private` parts that exist; the
/// `.ir.sig` then the `.ir`), but for those that `known` says are known.
pub fn imported_chains(olean: &str, known: impl Fn(&ModName) -> bool) -> Vec<Vec<String>> {
    let Some(find) = lock(queue()).finder.clone() else {
        return Vec::new();
    };
    let mut names = imported(olean);
    names.retain(|m| !known(m));
    let text = |p: &std::path::Path| p.to_string_lossy().into_owned();
    let mut chains = Vec::new();
    for m in names {
        let Some(o) = find(&m) else {
            continue;
        };
        let data = Part::DATA.map(|p| p.beside(&o));
        chains.push(
            data.iter()
                .filter(|p| p.is_file())
                .map(|p| text(p))
                .collect(),
        );
        let ir: Vec<String> = Part::CODE
            .map(|p| p.beside(&o))
            .into_iter()
            .take_while(|p| p.is_file())
            .map(|p| text(&p))
            .collect();
        if !ir.is_empty() {
            chains.push(ir);
        }
    }
    chains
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
    /// Of the walk under way.
    finder: Option<Arc<Finder>>,
    /// Chains of region files waiting for a worker, the last queued taken first: the import walk is
    /// depth first, so the modules it discovered last are the ones it reads next.
    jobs: Vec<Vec<String>>,
    /// The first file of every chain queued in this process.
    seen: slean_base::hash::table::FxHashSet<String>,
    /// The modules that this walk's modules import, whose files were looked for: most are imported by many.
    looked_for: slean_base::hash::table::FxHashSet<ModName>,
    /// Each file of a chain still queued: its chain's first file.
    queued: slean_base::hash::table::FxHashMap<String, String>,
    /// The first files of the queued chains the import walk took itself ([`before_walk`]), which
    /// the workers skip.
    taken: slean_base::hash::table::FxHashSet<String>,
    /// The files of the chains the workers are validating.
    running: slean_base::hash::table::FxHashSet<String>,
    /// How many walks ended ([`end`]): what a worker found for an earlier one is not queued.
    ended: u64,
    /// The live workers: one started by the first submit, more as the walk comes to chains none
    /// of them started ([`before_walk`]).
    workers: Vec<std::thread::JoinHandle<()>>,
}

static QUEUE: OnceLock<Queue> = OnceLock::new();

fn queue() -> &'static Queue {
    QUEUE.get_or_init(|| Queue {
        state: Mutex::new(State {
            finder: None,
            jobs: Vec::new(),
            seen: Default::default(),
            looked_for: Default::default(),
            queued: Default::default(),
            taken: Default::default(),
            running: Default::default(),
            ended: 0,
            workers: Vec::new(),
        }),
        ready: Condvar::new(),
        done: Condvar::new(),
    })
}

fn lock(q: &Queue) -> slean_base::sync::MutexGuard<'_, State> {
    q.state.lock().unwrap_or_else(|e| e.into_inner())
}

/// Whether the files of the module `m` were looked for, for one that imports it; from now on they are.
fn looked_for(m: &ModName) -> bool {
    !lock(queue()).looked_for.insert(m.clone())
}

fn work() {
    let q = queue();
    loop {
        let (chain, ended) = {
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
                        break (chain, s.ended);
                    }
                    // Its place in the process's thread budget lent while it waits (spec 010 FR58).
                    None => {
                        s = slean_base::concurrency::yielding(|| {
                            q.ready.wait(s).unwrap_or_else(|e| e.into_inner())
                        })
                    }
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
        // The modules its module imports queued first, for the other workers to take while this
        // one validates it.
        if Part::Olean.is(chain[0].as_ref()) {
            enqueue(imported_chains(&chain[0], looked_for), Some(ended));
        }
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
            // Its place in the process's thread budget lent while it waits (spec 010 FR58).
            s = slean_base::concurrency::yielding(|| {
                q.done.wait(s).unwrap_or_else(|e| e.into_inner())
            });
        }
        return true;
    }
    if let Some(first) = s.queued.get(path).cloned()
        && s.taken.insert(first.clone())
    {
        // The walk came to a chain no worker had started: the workers fall behind it, and one
        // more starts while chains wait (spec 010 FR58).
        if !s.jobs.is_empty() {
            start_worker(&mut s);
        }
        drop(s);
        // The workers still get the modules its module imports, as when one of them takes it.
        if Part::Olean.is(first.as_ref()) {
            enqueue(imported_chains(&first, looked_for), None);
        }
    }
    false
}

/// spec 003 FR17: an import's walk ended, however it did. The chains still queued are given up, and
/// those being validated waited for: no worker reads a file of the import's once this returns. (A
/// walk still under way in another thread validates what it reads itself.)
pub fn end() {
    let Some(q) = QUEUE.get() else { return };
    let mut s = lock(q);
    s.ended += 1;
    for chain in std::mem::take(&mut s.jobs) {
        s.seen.remove(&chain[0]);
    }
    s.queued.clear();
    s.taken.clear();
    s.looked_for.clear();
    s.finder = None;
    let running: Vec<String> = s.running.iter().cloned().collect();
    while running.iter().any(|f| s.running.contains(f)) {
        // Its place in the process's thread budget lent while it waits (spec 010 FR58).
        s = slean_base::concurrency::yielding(|| q.done.wait(s).unwrap_or_else(|e| e.into_inner()));
    }
}

/// Queues `chains` (each once per process, by its first file) and starts the workers if none runs;
/// nothing when they were found for a walk that ended since, `ended` having ended by then.
fn enqueue(chains: Vec<Vec<String>>, ended: Option<u64>) {
    let q = queue();
    let mut s = lock(q);
    if ended.is_some_and(|n| n != s.ended) {
        return;
    }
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
        start_worker(&mut s);
    }
    drop(s);
    if queued {
        q.ready.notify_all();
    }
}

/// Starts a worker, holding a place in the process's thread budget while it lives, lent back while
/// it waits for a chain ([`work`]); none while the budget has none left: the walk then validates
/// what it reads itself (spec 010 FR58).
fn start_worker(s: &mut State) {
    // At most a session's share of the budget while sessions run (spec 010 FR58).
    if s.workers.len() >= slean_base::concurrency::share() {
        return;
    }
    let Some(place) = slean_base::concurrency::acquire_worker() else {
        return;
    };
    if let Ok(h) = std::thread::Builder::new()
        .name("slean-prevalidate".into())
        .spawn(move || {
            let _place = place;
            work()
        })
    {
        s.workers.push(h);
    }
}

/// Queues the chains of region files `chains` for validation on the workers (each chain once per
/// process, by its first file), when a validator is registered. The workers, idle when the queue
/// is empty, live as long as the process.
pub fn submit(chains: Vec<Vec<String>>) {
    if VALIDATOR.get().is_none() {
        return;
    }
    enqueue(chains, None);
}
