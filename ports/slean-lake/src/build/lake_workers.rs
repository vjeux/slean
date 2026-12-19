//! spec 031 FR66, spec 044 FR1: slean's `lake build` runs its modules' `lean` as sessions of a
//! few long-lived worker processes (`lean --lake-worker`, slean-driver's lake_worker.rs), each
//! running up to [`AT_ONCE`] modules at a time, rather than in a process of its own each: a module's
//! command line, directory and the variables Lake sets for it go to a worker with room (a new one
//! while fewer than the build's [`count`] slots allow) as one JSON line, and its exit code and
//! outputs come back by its id. A worker that declines the request (its environment is not the one
//! the request needs, an option changes the process: native plugins run in processes of their own,
//! spec 044 FR12), dies or answers what is not an answer leaves the module to `lean` spawned as
//! before. Lake's output is the same either way. A module's `lean` also runs in a lane of the
//! machine's, which the builds running on it share (spec 031 FR104, [`machine_lanes`]).

#![forbid(unsafe_code)]

use std::sync::{Condvar, Mutex};

#[path = "machine_lanes.rs"]
mod machine_lanes;
#[path = "schedule.rs"]
pub mod schedule;

/// EXPERIMENT (local only): the time a pre-import is asked for, and a module's start and end.
pub fn experiment_log(what: &str, module: &str, extra: &str) {
    if let Ok(path) = std::env::var("SLEAN_PREIMPORT_LOG") {
        use std::io::Write as _;
        let ms = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_millis())
            .unwrap_or(0);
        if let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
        {
            let _ = f.write_all(format!("{ms} {what} {module} {extra}\n").as_bytes());
        }
    }
}

/// spec 045 FR6: where this build writes its pre-imports' files (each removed once run, the
/// directory at the build's end: [`shutdown`]).
fn pre_import_dir() -> std::path::PathBuf {
    std::env::temp_dir().join(format!("slean-pre-import-{}", std::process::id()))
}

/// spec 045 FR6: asks a worker to import `p`'s header ahead of its module (spec 044 FR26's
/// `prepare` request: the header as the source of a file of its own), from a thread of its own (the
/// caller is a job's), at the lowest priority: a ready module's `lean` takes a free slot first
/// (FR8). The worker that keeps the import as a base runs the module next ([`run`]).
pub fn pre_import(p: schedule::PreImport) {
    experiment_log("ask", &p.module, &format!("{} {}", p.last, p.header.len()));
    let _ = std::thread::Builder::new()
        .name("slean-pre-import".into())
        .spawn(move || {
            static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
            let dir = pre_import_dir();
            let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let file = dir.join(format!("PreImport{n}.lean"));
            let setup = dir.join(format!("PreImport{n}.setup.json"));
            if std::fs::create_dir_all(&dir).is_err()
                || std::fs::write(&file, p.source()).is_err()
                || std::fs::write(&setup, &p.setup).is_err()
            {
                return;
            }
            schedule::with_priority(0, || {
                with_slot(Kind::Lean, || {
                    // A module that started while the pre-import waited for its slot imports alone.
                    if !schedule::started(&p.module) {
                        let args: Vec<String> =
                            [file.as_os_str(), "--setup".as_ref(), setup.as_os_str()]
                                .iter()
                                .map(|a| a.to_string_lossy().into_owned())
                                .collect();
                        muxed::prepare(&p.module, &args, count(), AT_ONCE);
                    } else {
                        experiment_log("prepare-late", &p.module, "");
                    }
                })
            });
            let _ = std::fs::remove_file(&file);
            let _ = std::fs::remove_file(&setup);
        });
}

/// What a module's `lean` did: as `IO.Process.output` reports it.
#[derive(Debug, PartialEq, Eq)]
pub struct Ran {
    pub exit: u32,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

/// spec 031 FR66: ends every worker once it answered what it runs, waits for it, and starts no
/// more: the build's end (`lake`'s main returning, or `IO.Process.exit`), so that no worker outlives
/// the build and the build's resource usage includes its workers'.
pub fn shutdown() {
    muxed::shutdown();
    let _ = std::fs::remove_dir_all(pre_import_dir());
}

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

/// How many modules a build runs at once in its workers: [`threads`], and at most one per 4 GiB
/// of the machine's memory ([`by_memory`]); its workers are `ceil(count / AT_ONCE)`.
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

/// The anonymous memory (MiB) past which a worker retires after an answer: half the machine's
/// memory shared among the `workers`, at least 4 GiB (a worker holds up to [`AT_ONCE`] modules'
/// sessions and what ended sessions left, spec 044 OQ2); `SLEAN_TUNE=lake-worker-rss-mib`
/// overrides it.
pub fn rss_budget_mib(workers: usize) -> u64 {
    slean_base::tune::<u64>("lake-worker-rss-mib").unwrap_or_else(|| {
        let share = mem_total_mib().map_or(u64::MAX, |m| m / 2 / workers.max(1) as u64);
        share.max(4096)
    })
}

/// The machine's memory in MiB (`MemTotal`, or the process's cgroup limit when less).
fn mem_total_mib() -> Option<u64> {
    slean_base::mem::total().map(|b| b >> 20)
}

/// spec 044 FR1: how many modules a worker runs at a time, as sessions of its process.
pub const AT_ONCE: usize = 8;

/// `lean args` (the module `module`'s command line) with the variables `env` set, run as a session
/// of a worker (the one that keeps its pre-import, when it has room: spec 045 FR6); `None` when the
/// caller must spawn `lean` itself: another `lean` or environment than the workers', no worker could
/// start, or the worker declined, died or answered wrongly.
pub fn run(module: &str, lean: &str, args: &[String], env: &[(&str, String)]) -> Option<Ran> {
    let env: Vec<(String, String)> = env
        .iter()
        .map(|(k, v)| (k.to_string(), v.clone()))
        .collect();
    with_slot(Kind::Lean, || {
        muxed::run(module, lean, args, &env, count(), AT_ONCE)
    })
}

/// A request's line: `{"id", "argv", "cwd", "env": [[name, value], ...]}`, with `"prepare": true`
/// for a pre-import (spec 044 FR26: its import kept as a base for the module sent next).
pub fn request(
    id: u64,
    args: &[String],
    cwd: &str,
    env: &[(String, String)],
    prepare: bool,
) -> String {
    let env: Vec<[&str; 2]> = env.iter().map(|(k, v)| [k.as_str(), v.as_str()]).collect();
    let mut r = serde_json::json!({"id": id, "argv": args, "cwd": cwd, "env": env});
    if prepare {
        r["prepare"] = serde_json::json!(true);
    }
    r.to_string()
}

enum Exchange {
    /// What the module's `lean` did, whether the worker ends now, and the modules of the base it
    /// kept for a pre-import.
    Ran(Ran, bool, Option<usize>),
    Declined,
    Broken,
}

/// An answer's line, for the request `id`.
#[derive(Debug, PartialEq, Eq)]
pub enum Answer {
    /// The exit code, the lengths of the outputs that follow, whether the worker retires after
    /// this answer (its memory budget is spent), and for a pre-import the modules of the base it
    /// kept (spec 044 FR26).
    Ran {
        exit: u32,
        stdout: usize,
        stderr: usize,
        retire: bool,
        base: Option<usize>,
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
        base: len("base"),
    })
}

/// spec 044 FR1: workers that run up to `at_once` modules at a time each, every module a session
/// of the worker's process: a request goes
/// to a worker with room (a new one while fewer than the build's slots allow), and its answer comes
/// back by its id, read by the worker's reader thread, in the order the sessions end. A worker that
/// says it retires (its memory budget spent) takes no more requests and ends once it answered its
/// last.
mod muxed {
    use super::{Exchange, Ran, answer, request};
    use std::collections::HashMap;
    use std::io::{BufRead, BufReader, Read, Write};
    use std::process::{Child, ChildStdin, Command, Stdio};
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Arc, Condvar, Mutex, mpsc};

    struct Muxed {
        child: Mutex<Child>,
        stdin: Mutex<Option<ChildStdin>>,
        /// The requests sent and not answered yet, each with where its answer goes.
        pending: Mutex<HashMap<u64, mpsc::Sender<Exchange>>>,
        in_flight: AtomicUsize,
        /// It retires or broke: no more requests.
        draining: AtomicBool,
    }

    #[derive(Default)]
    struct Pool {
        with: Option<(String, Vec<(String, String)>)>,
        workers: Vec<Arc<Muxed>>,
        next_id: u64,
        unavailable: bool,
    }

    static POOL: Mutex<Option<Pool>> = Mutex::new(None);
    static ROOM: Condvar = Condvar::new();

    fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
        m.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// spec 045 FR6: the worker that keeps each module's pre-import as a base, by module.
    static PREPARED: Mutex<Option<HashMap<String, Arc<Muxed>>>> = Mutex::new(None);

    /// The module `module`'s `lean` run in a worker (`None`: declined, or no worker, and the build
    /// runs `lean` itself), the one that keeps its pre-import when that one has room; `slots` the
    /// build's, `at_once` each worker's.
    pub(super) fn run(
        module: &str,
        lean: &str,
        args: &[String],
        env: &[(String, String)],
        slots: usize,
        at_once: usize,
    ) -> Option<Ran> {
        let prepared = lock(&PREPARED).as_mut().and_then(|m| m.remove(module));
        let had = prepared.clone();
        let (w, id) = checkout(lean, env, slots.div_ceil(at_once).max(1), at_once, prepared)?;
        if let Some(h) = had {
            super::experiment_log(
                if Arc::ptr_eq(&h, &w) {
                    "routed"
                } else {
                    "unrouted"
                },
                module,
                &format!("{}", h.in_flight.load(Ordering::Acquire)),
            );
        }
        exchange(&w, id, args, env, false).map(|(ran, _)| ran)
    }

    /// spec 045 FR6: `args` (a module's pre-import and its setup, spec 044 FR26) run as a `prepare`
    /// request in a worker with the workers' `lean` and environment, which then runs `module` when
    /// it has room ([`run`]) if it kept the import as a base.
    pub(super) fn prepare(module: &str, args: &[String], slots: usize, at_once: usize) {
        let Some((lean, env)) = lock(&POOL).as_ref().and_then(|p| p.with.clone()) else {
            return;
        };
        let Some((w, id)) = checkout(&lean, &env, slots.div_ceil(at_once).max(1), at_once, None)
        else {
            return;
        };
        super::experiment_log("prepare-sent", module, "");
        let r = exchange(&w, id, args, &env, true);
        super::experiment_log(
            "prepare-answer",
            module,
            &format!(
                "{:?} exit={:?}",
                r.as_ref().and_then(|x| x.1),
                r.as_ref().map(|x| x.0.exit)
            ),
        );
        if let Some((_, Some(_))) = r {
            lock(&PREPARED)
                .get_or_insert_with(HashMap::new)
                .insert(module.to_string(), w);
        }
    }

    /// The request `id` to `w` (checked out for it) and its answer: what its `lean` did, and the
    /// modules of the base the worker kept for a pre-import; `None` when declined or broken.
    fn exchange(
        w: &Arc<Muxed>,
        id: u64,
        args: &[String],
        env: &[(String, String)],
        prepare: bool,
    ) -> Option<(Ran, Option<usize>)> {
        let (tx, rx) = mpsc::channel();
        lock(&w.pending).insert(id, tx);
        let cwd = std::env::current_dir().ok();
        let req = cwd.map(|cwd| request(id, args, &cwd.to_string_lossy(), env, prepare));
        let sent = req.is_some_and(|req| {
            lock(&w.stdin)
                .as_mut()
                .is_some_and(|s| writeln!(s, "{req}").and_then(|()| s.flush()).is_ok())
        });
        let exchange = if sent {
            rx.recv().unwrap_or(Exchange::Broken)
        } else {
            lock(&w.pending).remove(&id);
            Exchange::Broken
        };
        let ran = match exchange {
            Exchange::Ran(ran, retire, base) => {
                if retire {
                    w.draining.store(true, Ordering::Release);
                }
                Some((ran, base))
            }
            Exchange::Declined => None,
            Exchange::Broken => {
                w.draining.store(true, Ordering::Release);
                None
            }
        };
        checkin(w);
        ran
    }

    /// A worker with room for one more request (`prefer` when it has room), and the request's id.
    fn checkout(
        lean: &str,
        env: &[(String, String)],
        max_workers: usize,
        at_once: usize,
        prefer: Option<Arc<Muxed>>,
    ) -> Option<(Arc<Muxed>, u64)> {
        let mut g = lock(&POOL);
        loop {
            let pool = g.get_or_insert_with(Pool::default);
            if pool.unavailable {
                return None;
            }
            match &pool.with {
                Some((l, e)) if l != lean || e != env => return None,
                Some(_) => {}
                None => pool.with = Some((lean.to_string(), env.to_vec())),
            }
            pool.next_id += 1;
            let id = pool.next_id;
            pool.workers.retain(|w| {
                !(w.draining.load(Ordering::Acquire) && w.in_flight.load(Ordering::Acquire) == 0)
            });
            let room = |w: &Arc<Muxed>| {
                !w.draining.load(Ordering::Acquire) && w.in_flight.load(Ordering::Acquire) < at_once
            };
            if let Some(w) = prefer.as_ref().filter(|w| room(w)) {
                w.in_flight.fetch_add(1, Ordering::AcqRel);
                return Some((w.clone(), id));
            }
            if let Some(w) = pool.workers.iter().find(|w| {
                !w.draining.load(Ordering::Acquire) && w.in_flight.load(Ordering::Acquire) < at_once
            }) {
                w.in_flight.fetch_add(1, Ordering::AcqRel);
                return Some((w.clone(), id));
            }
            let live = pool
                .workers
                .iter()
                .filter(|w| !w.draining.load(Ordering::Acquire))
                .count();
            if live < max_workers {
                let budget = super::rss_budget_mib(max_workers);
                match start(lean, env, budget, at_once) {
                    Some(w) => {
                        w.in_flight.fetch_add(1, Ordering::AcqRel);
                        pool.workers.push(w.clone());
                        return Some((w, id));
                    }
                    None => {
                        pool.unavailable = true;
                        ROOM.notify_all();
                        return None;
                    }
                }
            }
            g = ROOM.wait(g).unwrap_or_else(|e| e.into_inner());
        }
    }

    /// A request of `w` answered: room for another, and a retired worker with none left ends.
    fn checkin(w: &Arc<Muxed>) {
        let left = w.in_flight.fetch_sub(1, Ordering::AcqRel) - 1;
        if left == 0 && w.draining.load(Ordering::Acquire) {
            // its input closed, it ends at the end of it
            drop(lock(&w.stdin).take());
            let _ = lock(&w.child).wait();
        }
        let _g = lock(&POOL);
        ROOM.notify_all();
    }

    /// The build's end: no more workers, each one's input closed and the worker waited for.
    pub(super) fn shutdown() {
        let workers = {
            let mut g = lock(&POOL);
            let pool = g.get_or_insert_with(Pool::default);
            pool.unavailable = true;
            std::mem::take(&mut pool.workers)
        };
        for w in workers {
            drop(lock(&w.stdin).take());
            let _ = lock(&w.child).wait();
        }
    }

    /// A new worker, once it said it is ready, with its reader thread.
    fn start(
        lean: &str,
        env: &[(String, String)],
        rss_budget_mib: u64,
        at_once: usize,
    ) -> Option<Arc<Muxed>> {
        let mut child = Command::new(lean)
            .arg("--lake-worker")
            .arg(rss_budget_mib.to_string())
            .arg(at_once.to_string())
            .envs(env.iter().map(|(k, v)| (k.as_str(), v.as_str())))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .ok()?;
        let stdin = child.stdin.take()?;
        let mut stdout = BufReader::new(child.stdout.take()?);
        let mut ready = String::new();
        if stdout.read_line(&mut ready).ok()? == 0 || ready.trim_end() != "ready" {
            let _ = child.kill();
            let _ = child.wait();
            return None;
        }
        let w = Arc::new(Muxed {
            child: Mutex::new(child),
            stdin: Mutex::new(Some(stdin)),
            pending: Mutex::new(HashMap::new()),
            in_flight: AtomicUsize::new(0),
            draining: AtomicBool::new(false),
        });
        let r = w.clone();
        std::thread::spawn(move || read_answers(&r, stdout));
        Some(w)
    }

    /// The worker's answers, each handed to its request; at the end of its output, every request
    /// still waiting is broken.
    fn read_answers(w: &Muxed, mut stdout: BufReader<std::process::ChildStdout>) {
        loop {
            let mut line = String::new();
            if !matches!(stdout.read_line(&mut line), Ok(n) if n > 0) {
                break;
            }
            let Some(id) = serde_json::from_str::<serde_json::Value>(&line)
                .ok()
                .and_then(|v| v.get("id")?.as_u64())
            else {
                break;
            };
            let exchange = match answer(&line, id) {
                Some(super::Answer::Declined) => Exchange::Declined,
                Some(super::Answer::Ran {
                    exit,
                    stdout: out_len,
                    stderr: err_len,
                    retire,
                    base,
                }) => {
                    let mut read = |len: usize| -> Option<Vec<u8>> {
                        let mut b = vec![0u8; len];
                        stdout.read_exact(&mut b).ok()?;
                        Some(b)
                    };
                    match (read(out_len), read(err_len)) {
                        (Some(stdout), Some(stderr)) => Exchange::Ran(
                            Ran {
                                exit,
                                stdout,
                                stderr,
                            },
                            retire,
                            base,
                        ),
                        _ => break,
                    }
                }
                None => Exchange::Broken,
            };
            if let Some(tx) = lock(&w.pending).remove(&id) {
                let _ = tx.send(exchange);
            }
        }
        w.draining.store(true, Ordering::Release);
        for (_, tx) in lock(&w.pending).drain() {
            let _ = tx.send(Exchange::Broken);
        }
    }
}
