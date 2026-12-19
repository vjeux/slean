//! spec 031 FR66: slean's `lake build` runs its modules' `lean` in at most [`count`] workers
//! (`lean --lake-worker`, slean-driver's lake_worker.rs), long-lived processes that keep what their
//! runs import (spec 011 FR32's environment loader), rather than one new process each: a module's
//! command line, directory and the variables Lake sets for it go to an idle worker (or a new one,
//! up to the count; else the next to be idle) as one JSON line, and its exit code and outputs come
//! back. A worker that declines the request (its environment is not the one the request needs, an
//! option changes the process), dies or answers what is not an answer leaves the module to `lean`
//! spawned as before. Lake's output is the same either way. A worker's answers tell the modules
//! whose initializers ran in it (spec 011 FR32), and a module goes to an idle worker whose modules
//! its imports cover (the one holding the most), else a new one, before an idle one that must
//! restart for it (its imports lacking one of them). A module's `lean` also runs in a lane of the
//! machine's, which the builds running on it share (spec 031 FR104, [`machine_lanes`]).

#![forbid(unsafe_code)]

use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Condvar, Mutex};

#[path = "machine_lanes.rs"]
mod machine_lanes;
#[path = "schedule.rs"]
pub mod schedule;

/// What a module's `lean` did: as `IO.Process.output` reports it.
#[derive(Debug, PartialEq, Eq)]
pub struct Ran {
    pub exit: u32,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

struct Worker {
    child: Child,
    /// The modules whose initializers ran in it, as its last answer told them.
    inits: std::collections::BTreeSet<String>,
    /// Its input: closed, the worker ends at the end of it ([`Worker::finish`]).
    stdin: Option<ChildStdin>,
    stdout: BufReader<ChildStdout>,
}

impl Drop for Worker {
    fn drop(&mut self) {
        // A worker dropped for an error may be stuck: ended at once (one already waited for
        // returns its status again).
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Worker {
    /// Ends a worker between requests: its input closed, it ends at the end of it, and it is
    /// waited for (its resources count in the build's own).
    fn finish(mut self) {
        drop(self.stdin.take());
        let _ = self.child.wait();
    }
}

/// spec 031 FR66: ends every idle worker and waits for it, and starts no more: the build's end
/// (`lake`'s main returning, or `IO.Process.exit`), so that no worker outlives the build and the
/// build's resource usage includes its workers'.
pub fn shutdown() {
    let idle = {
        let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
        pool.unavailable = true;
        std::mem::take(&mut pool.idle)
    };
    for w in idle {
        w.finish();
    }
}

#[derive(Default)]
struct Pool {
    /// The `lean` and environment the workers run with: the first request's.
    with: Option<(String, Vec<(String, String)>)>,
    idle: Vec<Worker>,
    started: usize,
    next_id: u64,
    /// A worker failed to start (a `lean` without `--lake-worker`, a platform without it): no
    /// more are tried, every module's `lean` is spawned.
    unavailable: bool,
}

static POOL: Mutex<Pool> = Mutex::new(Pool {
    with: None,
    idle: Vec::new(),
    started: 0,
    next_id: 0,
    unavailable: false,
});
static IDLE: Condvar = Condvar::new();

/// The build's external processes of one kind running at once ([`with_slot`]): at most `n`, the
/// waiting asker with the highest priority taking the next free slot, the first to ask among
/// equals.
struct Slots {
    /// The slots asked for so far (granted or waiting), each asker's turn among equals.
    next: u64,
    /// The slots granted and not yet freed.
    running: u64,
    /// The askers waiting: their priority ([`schedule::current`], 0 for other processes than
    /// modules' `lean`) and turn, the highest priority first, the earliest turn among equals.
    waiting: std::collections::BinaryHeap<(u32, std::cmp::Reverse<u64>)>,
}

/// spec 031 FR66: the kinds of the build's external processes, each with slots of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A module's `lean`, in a worker or spawned: [`count`] slots.
    Lean = 0,
    /// The others (the C compiler, the linker, `git`, `curl`…): [`threads`] slots.
    Other = 1,
}

impl Kind {
    /// The kind of a process running `cmd`.
    pub fn of(cmd: &str) -> Kind {
        if std::path::Path::new(cmd).file_name() == Some(std::ffi::OsStr::new("lean")) {
            Kind::Lean
        } else {
            Kind::Other
        }
    }

    /// How many of its processes run at once.
    fn slots(self) -> usize {
        match self {
            Kind::Lean => count(),
            Kind::Other => threads(),
        }
    }
}

static SLOTS: [Mutex<Slots>; 2] = [
    Mutex::new(Slots {
        next: 0,
        running: 0,
        waiting: std::collections::BinaryHeap::new(),
    }),
    Mutex::new(Slots {
        next: 0,
        running: 0,
        waiting: std::collections::BinaryHeap::new(),
    }),
];
static SLOT_FREED: [Condvar; 2] = [Condvar::new(), Condvar::new()];

/// spec 031 FR66: runs `f`, which runs one of the build's external processes of the kind `kind`
/// (a module's `lean`, in a worker or spawned; or the C compiler, `git`, `curl`…) and waits for it,
/// in one of that kind's process slots, granted in the order they are asked for (a module's `lean`
/// by its priority first, FR115: [`schedule::with_priority`]), while the task
/// manager lends the queued tasks another worker (spec 010 FR47, at most `LEAN_NUM_THREADS` at
/// once). Lake runs its jobs, their processes included, in the task manager's `LEAN_NUM_THREADS`
/// workers, which bounded the processes running at once; but a job waiting for its process held
/// its worker, so with every worker waiting for a module, the jobs that replay the dependencies'
/// traces and find the remaining modules waited for whole modules to end (cslib: the replays of
/// the Mathlib modules its critical path imports ran 25 s after its first modules; built first,
/// they left its modules 47 s instead of 77 s). A module's `lean` waits for no other kind of
/// process: modules waited behind C compilations of minutes that held every slot (LeanCert:
/// 1-second modules waited 324 s behind `Mathlib.Tactic.Widget.StringDiagram:c.o`).
pub(crate) fn with_slot<R>(kind: Kind, f: impl FnOnce() -> R) -> R {
    let (slots, freed) = (&SLOTS[kind as usize], &SLOT_FREED[kind as usize]);
    slean_rt::task::blocking(|| {
        let n = kind.slots() as u64;
        let priority = match kind {
            Kind::Lean => schedule::current(),
            Kind::Other => 0,
        };
        let mut s = slots.lock().unwrap_or_else(|e| e.into_inner());
        let me = (priority, std::cmp::Reverse(s.next));
        s.next += 1;
        s.waiting.push(me);
        while s.running >= n || s.waiting.peek() != Some(&me) {
            s = freed.wait(s).unwrap_or_else(|e| e.into_inner());
        }
        s.waiting.pop();
        s.running += 1;
        // The next asker may take a slot still free.
        freed.notify_all();
        drop(s);
        /// Frees the slot when `f` returns or unwinds.
        struct Freed(&'static Mutex<Slots>, &'static Condvar);
        impl Drop for Freed {
            fn drop(&mut self) {
                let mut s = self.0.lock().unwrap_or_else(|e| e.into_inner());
                s.running -= 1;
                self.1.notify_all();
            }
        }
        let _freed = Freed(slots, freed);
        // spec 031 FR104: a module's `lean` runs in a lane of the machine's, which the builds
        // running on it share.
        let _lane = match kind {
            Kind::Lean => machine().map(|m| m.acquire()),
            Kind::Other => None,
        };
        f()
    })
}

/// spec 031 FR104: the machine's lanes, which this build shares with the slean builds running
/// beside it ([`machine_lanes`]): [`machine_count`] of them, the builds registered under
/// `$XDG_CACHE_HOME/slean/lake-lanes`; `None` without a cache directory. Tests register in a
/// directory of their own, with the memory unknown (admitting every lane).
fn machine() -> Option<&'static machine_lanes::MachineLanes> {
    static MACHINE: std::sync::OnceLock<Option<machine_lanes::MachineLanes>> =
        std::sync::OnceLock::new();
    MACHINE
        .get_or_init(|| {
            #[cfg(not(test))]
            let (dir, available): (_, fn() -> Option<u64>) = (
                slean_base::cache_dir("lake-lanes")?,
                slean_base::mem::available,
            );
            #[cfg(test)]
            let (dir, available): (_, fn() -> Option<u64>) = (
                std::env::temp_dir().join(format!("slean-lake-lanes-{}", std::process::id())),
                || None,
            );
            machine_lanes::MachineLanes::open(&dir, machine_count(), available)
        })
        .as_ref()
}

/// How many slots of `kind` were asked for so far (granted or waiting).
#[cfg(test)]
pub fn slots_asked(kind: Kind) -> u64 {
    SLOTS[kind as usize]
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .next
}

/// As many as `lean` would use threads: `LEAN_NUM_THREADS`, else the processors.
pub fn threads() -> usize {
    std::env::var("LEAN_NUM_THREADS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .filter(|n| *n > 0)
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
}

/// How many workers a build keeps: [`threads`], and at most one per 4 GiB of the machine's memory
/// (each keeps its imports; [`by_memory`]).
pub fn count() -> usize {
    threads().min(by_memory()).max(1)
}

/// spec 031 FR104: the machine's lanes, the same for every build on it: one per processor, and at
/// most one per 4 GiB of memory ([`by_memory`]); as many as [`count`] when `LEAN_NUM_THREADS` is
/// unset.
pub fn machine_count() -> usize {
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    cpus.min(by_memory()).max(1)
}

/// One worker per 4 GiB of the machine's memory (the cgroup's limit when less), at least one.
fn by_memory() -> usize {
    mem_total_mib().map_or(usize::MAX, |m| (m / 4096).max(1) as usize)
}

/// The anonymous memory (MiB) past which a worker retires after an answer: 1 GiB, or half the
/// machine's memory shared among the workers when that is less (at least 512 MiB);
/// `SLEAN_TUNE=lake-worker-rss-mib` overrides it. A larger budget keeps more imports and more
/// memory, and builds no faster (TauCeti and cedar-lean: budgets of 1, 2, 4 and 8 GiB build in
/// the same time, the largest process holding 2.4, 3.4, 4.1–5.2 and 4.4–5.7 GB).
pub fn rss_budget_mib(workers: usize) -> u64 {
    slean_base::tune::<u64>("lake-worker-rss-mib").unwrap_or_else(|| {
        let share = mem_total_mib().map_or(u64::MAX, |m| m / 2 / workers.max(1) as u64);
        share.clamp(512, 1024)
    })
}

/// The machine's memory in MiB (`MemTotal`, or the process's cgroup limit when less).
fn mem_total_mib() -> Option<u64> {
    slean_base::mem::total().map(|b| b >> 20)
}

/// `lean args` (the module's command line) with the variables `env` set, run by a worker; `None`
/// when the caller must spawn `lean` itself: another `lean` or environment than the pool's, no
/// worker could start, or the worker declined, died or answered wrongly.
///
/// `closure`, the package modules the module imports (its setup file's `importArts`), chooses the
/// worker ([`checkout`]).
pub fn run(
    lean: &str,
    args: &[String],
    env: &[(&str, String)],
    closure: Option<&std::collections::BTreeSet<String>>,
) -> Option<Ran> {
    with_slot(Kind::Lean, || run_in_slot(lean, args, env, closure))
}

/// [`run`], in its process slot.
fn run_in_slot(
    lean: &str,
    args: &[String],
    env: &[(&str, String)],
    closure: Option<&std::collections::BTreeSet<String>>,
) -> Option<Ran> {
    let n = count();
    let env: Vec<(String, String)> = env
        .iter()
        .map(|(k, v)| (k.to_string(), v.clone()))
        .collect();
    let (mut worker, id) = checkout(lean, &env, n, closure)?;
    let cwd = std::env::current_dir().ok()?;
    let req = request(id, args, &cwd.to_string_lossy(), &env);
    match exchange(&mut worker, &req, id) {
        Exchange::Ran(ran, retire) => {
            if retire {
                worker.finish();
                lost();
            } else {
                checkin(worker);
            }
            Some(ran)
        }
        Exchange::Declined => {
            checkin(worker);
            None
        }
        Exchange::Broken => {
            lost();
            None
        }
    }
}

/// A worker for `lean` with `env` and a module importing the package modules `closure`: an idle one
/// whose initialized modules `closure` covers ([`covering`]), else a new one when fewer than `n`
/// were started, else an idle one (which restarts for it), else the next to be idle; `None` when
/// the pool runs another `lean` or environment, or the worker cannot start.
fn checkout(
    lean: &str,
    env: &[(String, String)],
    n: usize,
    closure: Option<&std::collections::BTreeSet<String>>,
) -> Option<(Worker, u64)> {
    let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
    if pool.unavailable {
        return None;
    }
    match &pool.with {
        Some((l, e)) if l != lean || e != env => return None,
        Some(_) => {}
        None => pool.with = Some((lean.to_string(), env.to_vec())),
    }
    loop {
        pool.next_id += 1;
        let id = pool.next_id;
        if let Some(i) = covering(&pool.idle, closure) {
            return Some((pool.idle.swap_remove(i), id));
        }
        if pool.started >= n
            && let Some(w) = pool.idle.pop()
        {
            return Some((w, id));
        }
        if pool.started < n {
            pool.started += 1;
            drop(pool);
            return match start(lean, env, rss_budget_mib(n)) {
                Some(w) => Some((w, id)),
                None => {
                    let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
                    pool.unavailable = true;
                    pool.started = pool.started.saturating_sub(1);
                    IDLE.notify_all();
                    None
                }
            };
        }
        pool = IDLE.wait(pool).unwrap_or_else(|e| e.into_inner());
    }
}

/// The idle worker (by its index) a module importing the package modules `closure` runs in in
/// place: one whose initialized modules `closure` holds, the one holding the most (its imports the
/// likeliest to serve the module's); for unknown imports, one where no initializer ran.
pub fn covering_index<'a>(
    inits: impl Iterator<Item = &'a std::collections::BTreeSet<String>>,
    closure: Option<&std::collections::BTreeSet<String>>,
) -> Option<usize> {
    inits
        .enumerate()
        .filter(|(_, i)| match closure {
            Some(c) => i.is_subset(c),
            None => i.is_empty(),
        })
        .max_by_key(|(_, i)| i.len())
        .map(|(k, _)| k)
}

/// [`covering_index`] among the idle workers.
fn covering(
    idle: &[Worker],
    closure: Option<&std::collections::BTreeSet<String>>,
) -> Option<usize> {
    covering_index(idle.iter().map(|w| &w.inits), closure)
}

fn checkin(w: Worker) {
    let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
    pool.idle.push(w);
    IDLE.notify_one();
}

/// A worker gone: one more may start.
fn lost() {
    let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
    pool.started = pool.started.saturating_sub(1);
    IDLE.notify_one();
}

/// A new worker, once it said it is ready (its first line, `ready`, written once Lean's runtime is
/// set up: a `lean` that does not know `--lake-worker` fails instead).
fn start(lean: &str, env: &[(String, String)], rss_budget_mib: u64) -> Option<Worker> {
    let mut child = Command::new(lean)
        .arg("--lake-worker")
        .arg(rss_budget_mib.to_string())
        .envs(env.iter().map(|(k, v)| (k.as_str(), v.as_str())))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .ok()?;
    let stdin = Some(child.stdin.take()?);
    let mut stdout = BufReader::new(child.stdout.take()?);
    let mut ready = String::new();
    let w = Worker {
        child,
        inits: Default::default(),
        stdin,
        stdout: {
            if stdout.read_line(&mut ready).ok()? == 0 || ready.trim_end() != "ready" {
                return None;
            }
            stdout
        },
    };
    Some(w)
}

/// A request's line: `{"id", "argv", "cwd", "env": [[name, value], ...]}`.
pub fn request(id: u64, args: &[String], cwd: &str, env: &[(String, String)]) -> String {
    let env: Vec<[&str; 2]> = env.iter().map(|(k, v)| [k.as_str(), v.as_str()]).collect();
    serde_json::json!({"id": id, "argv": args, "cwd": cwd, "env": env}).to_string()
}

enum Exchange {
    /// What the module's `lean` did, and whether the worker ends now.
    Ran(Ran, bool),
    Declined,
    Broken,
}

fn exchange(w: &mut Worker, req: &str, id: u64) -> Exchange {
    let Some(stdin) = w.stdin.as_mut() else {
        return Exchange::Broken;
    };
    if writeln!(stdin, "{req}")
        .and_then(|()| stdin.flush())
        .is_err()
    {
        return Exchange::Broken;
    }
    let mut line = String::new();
    if !matches!(w.stdout.read_line(&mut line), Ok(n) if n > 0) {
        return Exchange::Broken;
    }
    match answer(&line, id) {
        Some(Answer::Declined) => Exchange::Declined,
        Some(Answer::Ran {
            exit,
            stdout,
            stderr,
            retire,
            inits,
        }) => {
            w.inits = inits.into_iter().collect();
            let mut read = |len: usize| -> Option<Vec<u8>> {
                let mut b = vec![0u8; len];
                w.stdout.read_exact(&mut b).ok()?;
                Some(b)
            };
            match (read(stdout), read(stderr)) {
                (Some(stdout), Some(stderr)) => Exchange::Ran(
                    Ran {
                        exit,
                        stdout,
                        stderr,
                    },
                    retire,
                ),
                _ => Exchange::Broken,
            }
        }
        None => Exchange::Broken,
    }
}

/// An answer's line, for the request `id`.
#[derive(Debug, PartialEq, Eq)]
pub enum Answer {
    /// The exit code, the lengths of the outputs that follow, whether the worker ends after this
    /// answer (its memory budget is spent), and the modules whose initializers ran in it.
    Ran {
        exit: u32,
        stdout: usize,
        stderr: usize,
        retire: bool,
        inits: Vec<String>,
    },
    Declined,
}

/// The answer `line` gives to the request `id`; `None` for what is not one.
pub fn answer(line: &str, id: u64) -> Option<Answer> {
    let v: serde_json::Value = serde_json::from_str(line).ok()?;
    if v.get("id")?.as_u64()? != id {
        return None;
    }
    if v.get("declined").is_some() {
        return Some(Answer::Declined);
    }
    let len = |k: &str| v.get(k)?.as_u64().map(|n| n as usize);
    Some(Answer::Ran {
        exit: u32::try_from(v.get("exit")?.as_i64()?).ok()?,
        stdout: len("stdout")?,
        stderr: len("stderr")?,
        retire: v.get("retire").and_then(serde_json::Value::as_bool) == Some(true),
        inits: v
            .get("inits")
            .and_then(serde_json::Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(|m| m.as_str().map(String::from))
                    .collect()
            })
            .unwrap_or_default(),
    })
}
