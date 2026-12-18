//! spec 031 FR106: the recorder: what a `lake build` observes, kept as it runs (from any thread,
//! through slean-base's `observe` hook), and the plan made of it when the run ends.

use super::{Command, FileObs, Plan, Stamp};
use slean_base::plan_file::{RACY_SECS, racy};
use slean_base::observe::{self, Event};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
use std::sync::{Mutex, OnceLock};

/// The file observations' shards (by the path's hash): Lake's threads observe tens of thousands
/// of files at once.
const SHARDS: usize = 64;

/// What one path was observed to be: through links, and of the link itself.
type Seen = (Option<Option<Stamp>>, Option<Option<Stamp>>);

struct Recorder {
    cmd: Command,
    start: std::time::SystemTime,
    ttys: u8,
    /// slean's cache root: its files are slean's own caches, each checked by its own keys, not
    /// the run's inputs.
    cache_root: Option<PathBuf>,
    /// The watched environment as the run started ([`super::watched_env`]).
    watched: Vec<(Vec<u8>, Option<Vec<u8>>)>,
    files: Vec<Mutex<HashMap<Vec<u8>, Seen>>>,
    rest: Mutex<Rest>,
}

#[derive(Default)]
struct Rest {
    env: HashMap<Vec<u8>, Option<Vec<u8>>>,
    lists: HashMap<Vec<u8>, Option<Vec<Vec<u8>>>>,
    realpaths: HashMap<Vec<u8>, Option<Vec<u8>>>,
    /// The directories the allowed read-only git queries ran in (FR107).
    git: Vec<PathBuf>,
    output: Vec<(u8, Vec<u8>)>,
    /// Why the run cannot be replayed (the first reason).
    unrecordable: Option<String>,
    /// The earliest time an observed answer stops holding.
    expires: Option<u64>,
    aot: Option<Vec<u8>>,
}

static REC: OnceLock<Recorder> = OnceLock::new();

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
static BUILT: AtomicBool = AtomicBool::new(false);

/// `Lake.JobAction.replay`: a job past it fetched, unpacked or built something.
const REPLAY: u8 = 2;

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
    let rec = Recorder {
        cmd,
        start: std::time::SystemTime::now(),
        ttys,
        cache_root: slean_base::cache_root(),
        watched,
        files: (0..SHARDS).map(|_| Mutex::new(HashMap::new())).collect(),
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
        }
    }

    /// Whether `path` is not an input: slean's caches, and the kernel's own files.
    fn ignored(&self, path: &[u8]) -> bool {
        if [&b"/proc/"[..], b"/sys/", b"/dev/"]
            .iter()
            .any(|p| path.starts_with(p))
        {
            return true;
        }
        match &self.cache_root {
            Some(root) => {
                let root = root.as_os_str().as_encoded_bytes();
                path.starts_with(root) && path.get(root.len()).is_none_or(|&b| b == b'/')
            }
            None => false,
        }
    }

    fn file(&self, path: &[u8], follow: bool, stamp: Option<Stamp>) {
        if self.ignored(path) {
            return;
        }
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
                drop(map);
                self.unrecordable(format!(
                    "{} changed while the build ran",
                    String::from_utf8_lossy(path)
                ));
            }
        }
    }
}

fn shard_of(path: &[u8]) -> usize {
    // FNV-1a: cheap and spread enough for shards.
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in path {
        h = (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
    }
    (h % SHARDS as u64) as usize
}

/// slean-rt's observation hook while recording.
fn hook(e: &Event<'_>) {
    let Some(r) = REC.get() else {
        return;
    };
    if UNOBSERVED.with(std::cell::Cell::get) {
        return;
    }
    match *e {
        Event::Stat {
            path,
            follow,
            stamp,
        } => r.file(path, follow, stamp),
        Event::Read { path, stamp } => r.file(path, true, stamp),
        Event::List { path, names } => {
            if r.ignored(path) {
                return;
            }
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
            if r.ignored(path) {
                return;
            }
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
        Event::Spawn { argv, cwd } => match super::git::allowed(argv, cwd, &r.cmd.root) {
            Some(dir) => r.lock().git.push(dir),
            None => r.unrecordable(format!(
                "started `{}`",
                argv.iter()
                    .map(|a| String::from_utf8_lossy(a))
                    .collect::<Vec<_>>()
                    .join(" ")
            )),
        },
        Event::Mutate {
            what,
            path,
            changed,
        } => {
            if changed && !r.ignored(path) {
                r.unrecordable(format!("{what} {}", String::from_utf8_lossy(path)));
            } else if !changed && what == "create-dir" && !r.ignored(path) {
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
        Event::Volatile { what } => r.unrecordable(format!("read {what}")),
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
    if !observe::on() {
        return;
    }
    observe::set_on(false);
    let path = super::plan_path(&r.cmd.root);
    match r.plan(code) {
        Ok(plan) => match slean_base::plan_file::write(&path, &plan) {
            Ok(()) => log(&format!(
                "saved ({} files, {} listings, {} variables)",
                plan.files.len(),
                plan.lists.len(),
                plan.env.len()
            )),
            Err(e) => log(&format!("not saved: {e}")),
        },
        Err(why) => {
            let _ = std::fs::remove_file(&path);
            log(&format!("not saved: {why}"));
        }
    }
}

fn log(msg: &str) {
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
        if MAX_ACTION.load(Ordering::Relaxed) > REPLAY || BUILT.load(Ordering::Relaxed) {
            return Err("a job fetched, unpacked or built something".into());
        }
        let mut files: HashMap<Vec<u8>, Seen> = HashMap::new();
        for shard in &self.files {
            files.extend(std::mem::take(
                &mut *shard.lock().unwrap_or_else(|e| e.into_inner()),
            ));
        }
        // FR107: the git queries, through their inputs.
        rest.git.sort();
        rest.git.dedup();
        for dir in &rest.git {
            for (p, follow, stamp) in super::git::inputs(dir)? {
                let seen = files.entry(p).or_default();
                let slot = if follow { &mut seen.0 } else { &mut seen.1 };
                if slot.is_none() {
                    *slot = Some(stamp);
                }
            }
        }
        let start = self
            .start
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|_| "the clock is before 1970".to_string())?;
        let start = (start.as_secs() as i64, start.subsec_nanos());
        let mut files: Vec<FileObs> = files
            .into_iter()
            .map(|(path, (follow, nofollow))| FileObs {
                path,
                follow,
                nofollow,
            })
            .collect();
        files.sort_by(|a, b| a.path.cmp(&b.path));
        // FR108: no stamp from the two seconds before the run.
        for f in &files {
            for s in [f.follow, f.nofollow].into_iter().flatten().flatten() {
                if racy(&s, start) {
                    return Err(format!(
                        "{} changed within {RACY_SECS} seconds of the build",
                        String::from_utf8_lossy(&f.path)
                    ));
                }
            }
        }
        let mut env: HashMap<Vec<u8>, Option<Vec<u8>>> = self.watched.iter().cloned().collect();
        for (k, v) in rest.env {
            env.entry(k).or_insert(v);
        }
        let mut env: Vec<_> = env.into_iter().collect();
        env.sort();
        let mut lists: Vec<_> = rest.lists.into_iter().collect();
        lists.sort();
        let mut realpaths: Vec<_> = rest.realpaths.into_iter().collect();
        realpaths.sort();
        let exe = std::env::current_exe().map_err(|e| format!("the executable: {e}"))?;
        Ok(Plan {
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
            files,
            lists,
            realpaths,
            output: rest.output,
        })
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
