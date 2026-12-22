//! spec 031 FR106: the recorder: what a `lake build` observes, kept as it runs (from any thread,
//! through slean-base's `observe` hook), and the plan made of it when the run ends.

use super::{Command, Plan, Stamp};
use rustc_hash::FxHashMap;
use slean_base::observe::{self, Event};
use slean_base::plan_file::{RACY_SECS, racy};
use slean_base::sync::{Mutex, OnceLock};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering};

/// The file observations' shards (by the path's hash): Lake's threads observe tens of thousands
/// of files at once.
const SHARDS: usize = 64;

/// What one path was observed to be: through links, and of the link itself.
type Seen = (Option<Option<Stamp>>, Option<Option<Stamp>>);

struct Recorder {
    cmd: Command,
    start: std::time::SystemTime,
    ttys: u8,
    /// Whether the stamps of a device's files tell what the files hold ([`super::files`]), by device.
    kept_times: Mutex<FxHashMap<u64, bool>>,
    /// The watched environment as the run started ([`super::watched_env`]).
    watched: Vec<(Vec<u8>, Option<Vec<u8>>)>,
    /// The toolchain's `lean` (beside this `lake`), which Lake starts to build a module.
    lean: Option<Vec<u8>>,
    files: Vec<Mutex<FxHashMap<Vec<u8>, Seen>>>,
    rest: Mutex<Rest>,
}

#[derive(Default)]
struct Rest {
    env: HashMap<Vec<u8>, Option<Vec<u8>>>,
    lists: HashMap<Vec<u8>, Option<Vec<Vec<u8>>>>,
    realpaths: HashMap<Vec<u8>, Option<Vec<u8>>>,
    /// When a path (through links or not) was last read, as Lean code first saw it: reading moves it.
    accessed: HashMap<(Vec<u8>, bool), (i64, i64)>,
    /// The directories the allowed read-only git queries ran in (FR107).
    git: Vec<PathBuf>,
    output: Vec<(u8, Vec<u8>)>,
    /// Why the run cannot be recorded at all (the first reason).
    unrecordable: Option<String>,
    /// Why the run cannot be replayed (it wrote in the root package, or built): its jobs may
    /// still be kept (spec 031 FR112).
    unreplayable: Option<String>,
    /// The root package's files the run wrote: outputs, not inputs.
    written: std::collections::HashSet<Vec<u8>>,
    /// Paths observed with two stamps: written by the run, else the run is unrecordable.
    conflicts: Vec<Vec<u8>>,
    /// Lake's cache directory (`Workspace.lakeCache`): its artifact cache is content-addressed
    /// (an output under its inputs' hash), so a module saved there is no input of the run.
    lake_cache: Option<Vec<u8>>,
    /// The earliest time an observed answer stops holding.
    expires: Option<u64>,
    aot: Option<Vec<u8>>,
}

static REC: OnceLock<Recorder> = OnceLock::new();

/// spec 031 FR112: the plan whose jobs this run reuses, whose other observations carry over.
pub(super) static PREV: Mutex<Option<Plan>> = Mutex::new(None);

/// The session Lake itself runs in ([`lakes_session`]): 0 when it runs in none.
static LAKES_SESSION: AtomicU64 = AtomicU64::new(0);

/// spec 031 FR106: the session bound to this thread is Lake's own. The others of this process are
/// modules' runs (spec 044 DEC-8), which stock Lake starts a process each for: what one sees is no input
/// of the build that the module's trace does not name, and what it prints and writes is the module's.
pub(crate) fn lakes_session() {
    LAKES_SESSION.store(slean_rt::session::bound_session_id(), Ordering::Relaxed);
}

/// Whether this thread runs a module, not Lake (a thread bound to no session helps one or the other).
fn runs_a_module() -> bool {
    let s = slean_rt::session::bound_session_id();
    s != 0 && s != LAKES_SESSION.load(Ordering::Relaxed)
}

thread_local! {
    /// This thread runs what a replay runs again itself (the ahead-of-time update's decision):
    /// what it observes is not the plan's.
    static UNOBSERVED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// spec 031 FR106: `f` run unobserved on this thread: work a replay does again itself, against the
/// world as it is then (the ahead-of-time update deciding whether to start, spec 015 FR37).
pub fn unobserved<T>(f: impl FnOnce() -> T) -> T {
    let was = UNOBSERVED.with(|u| u.replace(true));
    let r = f();
    UNOBSERVED.with(|u| u.set(was));
    r
}
static MAX_ACTION: AtomicU8 = AtomicU8::new(0);
/// The run became unreplayable and stopped observing ([`Recorder::unrecordable`]).
static STOPPED: AtomicBool = AtomicBool::new(false);
static BUILT: AtomicBool = AtomicBool::new(false);

/// `Lake.JobAction.replay`: a job past it fetched, unpacked or built something.
pub(super) const REPLAY: u8 = 2;

/// Starts recording `cmd` (once per process).
pub(super) fn begin(cmd: Command) {
    // A run whose diagnostics go anywhere but `lake-plan`'s own log prints what no plan replays,
    // as does a run with debugging checks (`SLEAN_DEBUG`).
    if std::env::var_os("SLEAN_DEBUG").is_some_and(|v| !v.is_empty()) {
        return;
    }
    let logs = std::env::var_os("SLEAN_LOG").unwrap_or_default();
    let logs = logs.to_string_lossy();
    if logs
        .split(',')
        .map(str::trim)
        .any(|it| !it.is_empty() && it.split('=').next() != Some("lake-plan"))
    {
        return;
    }
    use std::io::IsTerminal;
    let ttys = u8::from(std::io::stdout().is_terminal())
        | (u8::from(std::io::stderr().is_terminal()) << 1);
    let watched = watched_now();
    if super::jobs::KEPT {
        super::jobs::start_recording();
    }
    let rec = Recorder {
        cmd,
        start: std::time::SystemTime::now(),
        ttys,
        kept_times: Mutex::new(FxHashMap::default()),
        watched,
        lean: std::env::current_exe()
            .ok()
            .and_then(|e| e.parent().map(|d| d.join("lean")))
            .map(|p| p.into_os_string().into_encoded_bytes()),
        files: (0..SHARDS)
            .map(|_| Mutex::new(FxHashMap::default()))
            .collect(),
        rest: Mutex::new(Rest::default()),
    };
    if REC.set(rec).is_ok() && observe::set_hook(hook) {
        observe::set_on(true);
    }
}

/// Whether this run is being recorded.
fn recording() -> Option<&'static Recorder> {
    REC.get().filter(|_| observe::on())
}

/// spec 031 FR106: this run cannot be replayed (`why`): it did something no observation covers
/// (slean's own code reports what the IO primitives do not see: a download, an install).
pub fn unrecordable(why: &str) {
    if let Some(r) = recording() {
        r.unrecordable(why.to_string());
    }
}

/// spec 031 FR106: a job the monitor reports: its action (`Lake.JobAction`'s index) and whether
/// it spent time building. A job past `replay` makes the run unreplayable.
pub fn saw_job(action: u8, built: bool) {
    if recording().is_some() {
        MAX_ACTION.fetch_max(action, Ordering::Relaxed);
        if built {
            BUILT.store(true, Ordering::Relaxed);
        }
    }
}

/// spec 031 FR106: the run started the ahead-of-time library update of the workspace at `dir`
/// (spec 015 FR37), which its replay starts too.
pub fn saw_aot_update(dir: &Path) {
    if let Some(r) = recording() {
        r.lock().aot = Some(dir.as_os_str().as_encoded_bytes().to_vec());
    }
}

impl Recorder {
    fn lock(&self) -> std::sync::MutexGuard<'_, Rest> {
        self.rest.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn unrecordable(&self, why: String) {
        let mut rest = self.lock();
        if rest.unrecordable.is_none() {
            rest.unrecordable = Some(why);
            // Nothing more to record: the rest of the run is not observed.
            STOPPED.store(true, Ordering::Relaxed);
            observe::set_on(false);
        }
    }

    /// Whether `path` is in the root package's build directory (`.lake/build`).
    fn in_root_build(&self, path: &[u8]) -> bool {
        let root = self.cmd.root.as_os_str().as_encoded_bytes();
        let rel = if path.first() == Some(&b'/') {
            match path.strip_prefix(root) {
                Some(rest) if rest.first() == Some(&b'/') => &rest[1..],
                _ => return false,
            }
        } else {
            path.strip_prefix(b"./").unwrap_or(path)
        };
        rel == b".lake/build" || rel.starts_with(b".lake/build/")
    }

    /// Whether `argv` is the toolchain's `lean` building a root module: the program is the `lean`
    /// beside this `lake`, its source (the first argument) and every file it writes (`-o`, `-i`,
    /// `-c`, `-b`) are the root package's.
    fn builds_root_module(&self, argv: &[&[u8]]) -> bool {
        let Some(lean) = &self.lean else {
            return false;
        };
        if argv.first().is_none_or(|p| *p != lean.as_slice()) {
            return false;
        }
        let Some(source) = argv.get(1) else {
            return false;
        };
        if !self.in_root(source) {
            return false;
        }
        argv.windows(2)
            .all(|w| !matches!(w[0], b"-o" | b"-i" | b"-c" | b"-b") || self.in_root(w[1]))
    }

    /// Whether `path` is the root package's own (below the workspace's directory, not below its
    /// dependencies' `.lake/packages`).
    fn in_root(&self, path: &[u8]) -> bool {
        let root = self.cmd.root.as_os_str().as_encoded_bytes();
        let rel = if path.first() == Some(&b'/') {
            match path.strip_prefix(root) {
                Some(rest) if rest.first() == Some(&b'/') => &rest[1..],
                _ => return false,
            }
        } else {
            path.strip_prefix(b"./").unwrap_or(path)
        };
        !rel.starts_with(b".lake/packages/") && !rel.starts_with(b"..")
    }

    /// spec 031 FR129: whether `stamp`, a file's that was read at `path`, tells what the file holds.
    fn told_by(&self, path: &[u8], stamp: &Stamp) -> bool {
        let mut kept = self.kept_times.lock().unwrap_or_else(|e| e.into_inner());
        super::files::stamp_tells_content(stamp, || {
            *kept
                .entry(stamp.dev)
                .or_insert_with(|| super::files::keeps_times(super::check::path_of(path)))
        })
    }

    fn file(&self, path: &[u8], follow: bool, stamp: Option<Stamp>) {
        let shard = shard_of(path);
        let mut map = self.files[shard].lock().unwrap_or_else(|e| e.into_inner());
        // Most observations repeat one already made: no key allocated for them.
        if !map.contains_key(path) {
            map.insert(path.to_vec(), Seen::default());
        }
        let Some(seen) = map.get_mut(path) else {
            return;
        };
        let slot = if follow { &mut seen.0 } else { &mut seen.1 };
        match slot {
            None => *slot = Some(stamp),
            Some(old) if *old == stamp => {}
            Some(_) => {
                // The latest stamp kept; the run wrote the file, else it changed under the run.
                *slot = Some(stamp);
                drop(map);
                self.lock().conflicts.push(path.to_vec());
            }
        }
    }
}

/// The shard of `path`: by its directory, so that a shard sorted on its own keeps a directory's
/// paths together (the plan file's front coding shares their prefix) and the shards sort in
/// parallel.
fn shard_of(path: &[u8]) -> usize {
    use std::hash::Hasher;
    let dir = &path[..path.iter().rposition(|&b| b == b'/').unwrap_or(0)];
    let mut h = rustc_hash::FxHasher::default();
    h.write(dir);
    (h.finish() % SHARDS as u64) as usize
}

/// slean-rt's observation hook while recording.
fn hook(e: &Event<'_>) {
    let Some(r) = REC.get() else {
        return;
    };
    if UNOBSERVED.with(std::cell::Cell::get) || runs_a_module() {
        return;
    }
    match *e {
        Event::Stat {
            path,
            follow,
            stamp,
        } => r.file(path, follow, stamp),
        Event::Read { path, stamp } => match stamp {
            Some(s) if !r.told_by(path, &s) => r.unrecordable(format!(
                "read {}, whose times do not tell what it holds",
                String::from_utf8_lossy(path)
            )),
            _ => r.file(path, true, stamp),
        },
        Event::Accessed { path, follow, at } => {
            r.lock()
                .accessed
                .entry((path.to_vec(), follow))
                .or_insert(at);
        }
        Event::List { path, names } => {
            let mut names = names.map(<[Vec<u8>]>::to_vec);
            if let Some(n) = &mut names {
                n.sort();
            }
            let mut rest = r.lock();
            match rest.lists.get(path) {
                Some(old) if *old != names => {
                    drop(rest);
                    r.unrecordable(format!(
                        "{} changed while the build ran",
                        String::from_utf8_lossy(path)
                    ));
                }
                Some(_) => {}
                None => {
                    rest.lists.insert(path.to_vec(), names);
                }
            }
        }
        Event::RealPath { path, real } => {
            r.lock()
                .realpaths
                .entry(path.to_vec())
                .or_insert_with(|| real.map(<[u8]>::to_vec));
        }
        Event::Env { name, value } => {
            r.lock()
                .env
                .entry(name.to_vec())
                .or_insert_with(|| value.map(<[u8]>::to_vec));
        }
        Event::CurrentDir { dir } => {
            if dir != Some(r.cmd.root.as_os_str().as_encoded_bytes()) {
                r.unrecordable("the working directory changed".into());
            }
        }
        // The executable's path and stamp are the plan's own key.
        Event::AppPath { .. } => {}
        Event::Spawn {
            argv,
            cwd,
            same_env,
            prints,
        } => {
            let shown = || {
                argv.iter()
                    .map(|a| String::from_utf8_lossy(a))
                    .collect::<Vec<_>>()
                    .join(" ")
            };
            // (a query with variables of its own, `GIT_DIR` say, is not one its files bound; one that
            // prints by itself says what no record has)
            let plain = same_env && !prints;
            if let Some(dir) = super::git::allowed(argv, cwd, &r.cmd.root).filter(|_| plain) {
                r.lock().git.push(dir);
            } else if r.builds_root_module(argv) {
                // spec 031 FR112: a root module built by the toolchain's `lean` (its source and
                // outputs the root package's): no replay, its jobs still kept.
                let mut rest = r.lock();
                if rest.unreplayable.is_none() {
                    rest.unreplayable = Some(format!("started `{}`", shown()));
                }
            } else {
                r.unrecordable(format!("started `{}`", shown()));
            }
        }
        Event::Mutate {
            what,
            path,
            changed,
        } => {
            if changed {
                let in_cache = r
                    .lock()
                    .lake_cache
                    .as_ref()
                    .is_some_and(|c| path.starts_with(c) && path.get(c.len()) == Some(&b'/'));
                if in_cache {
                    // spec 031 FR112: a module saved in Lake's artifact cache: no replay.
                    let mut rest = r.lock();
                    if rest.unreplayable.is_none() {
                        rest.unreplayable =
                            Some(format!("{what} {}", String::from_utf8_lossy(path)));
                    }
                } else if r.in_root(path) {
                    // An output of the root package: no replay, its jobs still kept.
                    let mut rest = r.lock();
                    if rest.unreplayable.is_none() {
                        rest.unreplayable =
                            Some(format!("{what} {}", String::from_utf8_lossy(path)));
                    }
                    rest.written.insert(path.to_vec());
                } else {
                    r.unrecordable(format!("{what} {}", String::from_utf8_lossy(path)));
                }
            } else if what == "create-dir" {
                // A directory found existing: an observation of it.
                let stamp = Stamp::at(Path::new(&*String::from_utf8_lossy(path)), true);
                r.file(path, true, stamp);
            }
        }
        Event::Output { fd, bytes } => {
            let mut rest = r.lock();
            match rest.output.last_mut() {
                Some((last, buf)) if *last == fd => buf.extend_from_slice(bytes),
                _ => rest.output.push((fd, bytes.to_vec())),
            }
        }
        Event::Unknown { at } => r.unrecordable(format!(
            "called {}:{}, which says nothing of what it saw or did",
            at.file(),
            at.line()
        )),
        Event::Deadline { at } => {
            let mut rest = r.lock();
            rest.expires = Some(rest.expires.map_or(at, |e| e.min(at)));
        }
    }
}

/// Ends the recording: saves the plan when the run can be replayed, else removes the one it did
/// not take.
pub(super) fn finish(code: i32) {
    let Some(r) = REC.get() else {
        return;
    };
    if !observe::on() && !STOPPED.load(Ordering::Relaxed) {
        return;
    }
    observe::set_on(false);
    let t0 = std::time::Instant::now();
    let path = super::plan_path(&r.cmd.root);
    match r.plan(code) {
        Ok(plan) => match slean_base::plan_file::write(&path, &plan) {
            Ok(()) => log(&format!(
                "saved ({} files, {} listings, {} variables{}{}; {} ms)",
                plan.files.len(),
                plan.lists.len(),
                plan.env.len(),
                if plan.replay { ", a replay" } else { "" },
                if plan.jobs.is_some() {
                    ", its jobs"
                } else {
                    ""
                },
                t0.elapsed().as_millis()
            )),
            Err(e) => log(&format!("not saved: {e}")),
        },
        Err(why) => {
            let _ = std::fs::remove_file(&path);
            log(&format!("not saved: {why}"));
        }
    }
}

pub(super) fn log(msg: &str) {
    if let Some(t) = slean_base::log("lake-plan") {
        t.write(&format!("slean: lake plan: {msg}\n"));
    }
}

impl Recorder {
    /// The plan this run makes, or why it makes none.
    fn plan(&self, code: i32) -> Result<Plan, String> {
        let mut rest = std::mem::take(&mut *self.lock());
        if let Some(why) = rest.unrecordable.take() {
            return Err(why);
        }
        // A path seen with two stamps is one the run wrote, or a directory it wrote in; both are
        // outputs, not inputs.
        let wrote_in = |p: &[u8]| {
            rest.written
                .iter()
                .any(|w| w.len() > p.len() && w.starts_with(p) && w[p.len()] == b'/')
        };
        let lake_cache = rest.lake_cache.clone();
        let in_lake_cache = |p: &[u8]| {
            lake_cache
                .as_ref()
                .is_some_and(|c| p.starts_with(c) && p.get(c.len()) == Some(&b'/'))
        };
        let mut outputs = Vec::new();
        for p in &rest.conflicts {
            if rest.written.contains(p) || in_lake_cache(p) {
                continue;
            }
            if !wrote_in(p) {
                return Err(format!(
                    "{} changed while the build ran",
                    String::from_utf8_lossy(p)
                ));
            }
            outputs.push(p.clone());
        }
        rest.written.extend(outputs);
        // spec 031 FR106: a replay only of a run that changed and built nothing.
        let replay = rest.unreplayable.is_none()
            && MAX_ACTION.load(Ordering::Relaxed) <= REPLAY
            && !BUILT.load(Ordering::Relaxed);
        // spec 031 FR112: the jobs of a run that ended well.
        let jobs = if !super::jobs::KEPT {
            Err("none are".to_string())
        } else if code == 0 || super::jobs::active() {
            super::jobs::capture(code == 0)
        } else {
            Err(format!("exit code {code}"))
        };
        if !replay && let Err(why) = &jobs {
            return Err(format!(
                "{}; its jobs not kept: {why}",
                rest.unreplayable
                    .clone()
                    .unwrap_or_else(|| "a job fetched, unpacked or built something".into())
            ));
        }
        let t0 = std::time::Instant::now();
        // FR107: the git queries, through their inputs, into the shards (an observation the run
        // made of the same path is kept: an input fills only what it left unobserved).
        rest.git.sort();
        rest.git.dedup();
        for dir in &rest.git {
            for (p, follow, stamp) in super::git::inputs(dir)? {
                let mut map = self.files[shard_of(&p)]
                    .lock()
                    .unwrap_or_else(|e| e.into_inner());
                let seen = map.entry(p).or_default();
                let slot = if follow { &mut seen.0 } else { &mut seen.1 };
                if slot.is_none() {
                    *slot = Some(stamp);
                }
            }
        }
        let t_git = t0.elapsed();
        let start = self
            .start
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|_| "the clock is before 1970".to_string())?;
        let start = (start.as_secs() as i64, start.subsec_nanos());
        // Each shard sorted on its own, in parallel; FR108: no stamp from the two seconds before
        // the run.
        let written = &rest.written;
        // spec 031 FR112: a plan of jobs alone (the run built) keeps nothing of Lake's cache, where
        // it saved modules (content-addressed), nor of the root package's build directory but what
        // the run did not write in it: the outputs of the root modules a reusing run does not run
        // (root keys), which hold as the plan's other observations do.
        let written_dirs: std::collections::HashSet<&[u8]> = written
            .iter()
            .flat_map(|w| {
                w.iter()
                    .enumerate()
                    .filter(|(_, b)| **b == b'/')
                    .map(|(i, _)| &w[..i])
            })
            .collect();
        let outputs = |p: &[u8]| {
            !replay
                && (in_lake_cache(p)
                    || (self.in_root_build(p) && (written.contains(p) || written_dirs.contains(p))))
        };
        let sorted: Vec<Result<Vec<(Vec<u8>, Seen)>, String>> = slean_base::sync::scope(|s| {
            let handles: Vec<_> = self
                .files
                .iter()
                .map(|shard| {
                    s.spawn(move || {
                        // The root package's outputs the run wrote are not inputs.
                        let mut files: Vec<(Vec<u8>, Seen)> =
                            std::mem::take(&mut *shard.lock().unwrap_or_else(|e| e.into_inner()))
                                .into_iter()
                                .filter(|(p, _)| !written.contains(p) && !outputs(p))
                                .collect();
                        files.sort_unstable_by(|a, b| a.0.cmp(&b.0));
                        for (path, (follow, nofollow)) in &files {
                            for s in [*follow, *nofollow].into_iter().flatten().flatten() {
                                if racy(&s, start) {
                                    return Err(format!(
                                        "{} changed within {RACY_SECS} seconds of the build",
                                        String::from_utf8_lossy(path)
                                    ));
                                }
                            }
                        }
                        Ok(files)
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| {
                    h.join()
                        .unwrap_or_else(|_| Err("a shard's sort panicked".into()))
                })
                .collect()
        });
        let mut files: Vec<(Vec<u8>, Seen)> = Vec::new();
        for shard in sorted {
            files.extend(shard?);
        }
        let t_sort = t0.elapsed();
        let mut env: HashMap<Vec<u8>, Option<Vec<u8>>> = self.watched.iter().cloned().collect();
        for (k, v) in rest.env {
            env.entry(k).or_insert(v);
        }
        // spec 031 FR112: a run that reused a plan's jobs observed only the root package: the
        // plan's other observations, which held as it started, carry over (and its jobs file,
        // when the run's jobs are the same).
        let prev_jobs = PREV
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .as_ref()
            .and_then(|p| p.jobs);
        if super::jobs::active()
            && let Some(prev) = PREV.lock().unwrap_or_else(|e| e.into_inner()).take()
        {
            let changed: std::collections::HashSet<Vec<u8>> =
                super::jobs::changed_sources().into_iter().collect();
            let have: rustc_hash::FxHashSet<&[u8]> =
                files.iter().map(|(p, _)| p.as_slice()).collect();
            // In the plan's order: a directory's paths stay together (its front coding).
            let carried: Vec<(Vec<u8>, Seen)> = prev
                .files
                .iter()
                .filter_map(|f| {
                    let p = prev.path(f);
                    (!have.contains(p)
                        && !changed.contains(p)
                        && !rest.written.contains(p)
                        && !outputs(p))
                    .then(|| (p.to_vec(), (f.follow, f.nofollow)))
                })
                .collect();
            drop(have);
            files.extend(carried);
            for (k, v) in prev.env {
                env.entry(k).or_insert(v);
            }
            for (k, v) in prev.lists {
                rest.lists.entry(k).or_insert(v);
            }
            for (k, v) in prev.realpaths {
                rest.realpaths.entry(k).or_insert(v);
            }
            for (path, follow, at) in prev.accessed {
                rest.accessed.entry((path, follow)).or_insert(at);
            }
        }
        let mut env: Vec<_> = env.into_iter().collect();
        env.sort();
        let mut lists: Vec<_> = rest
            .lists
            .into_iter()
            .filter(|(p, _)| !outputs(p))
            .collect();
        lists.sort();
        let mut realpaths: Vec<_> = rest
            .realpaths
            .into_iter()
            .filter(|(p, _)| !outputs(p))
            .collect();
        realpaths.sort();
        let mut accessed: Vec<_> = rest
            .accessed
            .into_iter()
            .filter(|((p, _), _)| !outputs(p))
            .map(|((p, follow), at)| (p, follow, at))
            .collect();
        accessed.sort();
        let exe = std::env::current_exe().map_err(|e| format!("the executable: {e}"))?;
        let mut plan = Plan {
            args: self.cmd.args.clone(),
            cwd: self.cmd.root.as_os_str().as_encoded_bytes().to_vec(),
            exe_stamp: Stamp::at(&exe, true),
            exe: exe.into_os_string().into_encoded_bytes(),
            start,
            code,
            ttys: self.ttys,
            aot: rest.aot,
            expires: rest.expires,
            env,
            files: Vec::with_capacity(files.len()),
            paths: Vec::with_capacity(files.iter().map(|(p, _)| p.len()).sum()),
            lists,
            realpaths,
            accessed,
            output: rest.output,
            replay,
            sources: Vec::new(),
            jobs: None,
        };
        match jobs {
            Ok((super::jobs::Captured::New(bytes), sources)) => {
                let t_jobs = std::time::Instant::now();
                match slean_base::plan_file::write_jobs(&super::plan_path(&self.cmd.root), &bytes) {
                    Ok(r) => {
                        plan.sources = sources;
                        plan.jobs = Some(r);
                    }
                    Err(e) => log(&format!("jobs not saved: {e}")),
                }
                log(&format!(
                    "jobs file: {} bytes, written in {} ms",
                    bytes.len(),
                    t_jobs.elapsed().as_millis()
                ));
            }
            Ok((super::jobs::Captured::Same, sources)) => {
                plan.sources = sources;
                plan.jobs = prev_jobs;
            }
            Err(_) => {}
        }
        for (path, (follow, nofollow)) in &files {
            plan.push_file(path, *follow, *nofollow);
        }
        log(&format!(
            "plan made: {} ms git inputs, {} ms sorting, {} ms the rest",
            t_git.as_millis(),
            (t_sort - t_git).as_millis(),
            (t0.elapsed() - t_sort).as_millis()
        ));
        Ok(plan)
    }
}

/// spec 031 FR112: Lake's cache directory for this run's workspace (its artifact cache).
pub(super) fn lake_cache(dir: &[u8]) {
    if let Some(r) = REC.get() {
        r.lock().lake_cache = Some(dir.strip_suffix(b"/").unwrap_or(dir).to_vec());
    }
}

/// The watched environment now, as [`begin`] snapshots it.
pub(super) fn watched_now() -> Vec<(Vec<u8>, Option<Vec<u8>>)> {
    let mut watched: Vec<(Vec<u8>, Option<Vec<u8>>)> = std::env::vars_os()
        .map(|(k, v)| (k.into_encoded_bytes(), Some(v.into_encoded_bytes())))
        .filter(|(k, _)| super::watched_env(k))
        .collect();
    watched.sort();
    watched
}
