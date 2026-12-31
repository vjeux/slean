//! spec 031 FR106: the recorder: what a `lake build` observes, kept as it runs (from any thread,
//! through slean-base's `observe` hook), and the plan made of it when the run ends.

use super::{Command, FileId, Plan};
use slean_base::desks;
use slean_base::file::Seen;
use slean_base::hash::table::FxHashMap;
use slean_base::observe::{self, Event};
use slean_base::plan_file::racy;
use slean_base::sync::{Mutex, OnceLock, RwLock};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// The file observations' shards (by the path's hash): Lake's threads observe tens of thousands
/// of files at once.
const SHARDS: usize = 64;

/// What one path was observed to be: through links, and of the link itself.
type OnePath = (Option<Seen>, Option<Seen>);

struct Recorder {
    cmd: Command,
    start: std::time::SystemTime,
    ttys: u8,
    /// Whether the stamps of a device's files tell what the files hold ([`super::files`]), by device.
    kept_times: RwLock<FxHashMap<u64, bool>>,
    /// The watched environment as the run started ([`super::watched_env`]).
    watched: Vec<(Vec<u8>, Option<Vec<u8>>)>,
    files: Vec<RwLock<FxHashMap<Vec<u8>, OnePath>>>,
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
    /// Why the run cannot be replayed (the first reason).
    unrecordable: Option<String>,
    /// The earliest time an observed answer stops holding.
    expires: Option<u64>,
}

static REC: OnceLock<Recorder> = OnceLock::new();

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

/// The run became unreplayable and stopped observing ([`Recorder::unrecordable`]).
static STOPPED: AtomicBool = AtomicBool::new(false);

/// `Lake.JobAction.replay`: a job past it fetched, unpacked or built something.
const REPLAY: u8 = 2;

/// Starts recording `cmd` (once per process).
pub(super) fn begin(cmd: Command) {
    // A run whose diagnostics go anywhere but `lake-plan`'s own log prints what no plan replays,
    // as does a run with debugging checks (`SLEAN_DEBUG`).
    if slean_base::env::SLEAN_DEBUG
        .get()
        .is_some_and(|v| !v.is_empty())
    {
        return;
    }
    let logs = slean_base::env::SLEAN_LOG.get().unwrap_or_default();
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
        kept_times: RwLock::new(FxHashMap::default()),
        watched,
        files: (0..SHARDS)
            .map(|_| RwLock::new(FxHashMap::default()))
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
    if action > REPLAY || built {
        unrecordable("a job fetched, unpacked or built something");
    }
}

impl Recorder {
    fn lock(&self) -> slean_base::sync::MutexGuard<'_, Rest> {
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

    /// spec 031 FR129: whether `stamp`, a file's that was read at `path`, tells what the file holds.
    fn told_by(&self, path: &[u8], stamp: &FileId) -> bool {
        let device = stamp.device();
        stamp.tells_content_where(|| {
            let kept = self.kept_times.read().unwrap_or_else(|e| e.into_inner());
            let known = kept.get(&device).copied();
            drop(kept);
            known.unwrap_or_else(|| {
                let keeps = slean_os::files::keeps_times(super::check::path_of(path));
                let mut kept = self.kept_times.write().unwrap_or_else(|e| e.into_inner());
                *kept.entry(device).or_insert(keeps)
            })
        })
    }

    fn file(&self, path: &[u8], follow: bool, is: Seen) {
        let files = &self.files[shard_of(path)];
        // Most observations repeat one already made, of a package's pack each of its modules': nobody waits for another one there, and no key is allocated.
        let its = |seen: &OnePath| if follow { seen.0 } else { seen.1 };
        let is_known = |map: &FxHashMap<Vec<u8>, OnePath>| map.get(path).and_then(its) == Some(is);
        if is_known(&files.read().unwrap_or_else(|e| e.into_inner())) {
            return;
        }
        let mut map = files.write().unwrap_or_else(|e| e.into_inner());
        let seen = map.entry(path.to_vec()).or_default();
        let slot = if follow { &mut seen.0 } else { &mut seen.1 };
        match slot {
            None => *slot = Some(is),
            Some(old) if *old == is => {}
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

/// The shard of `path`: by its directory, so that a shard sorted on its own keeps a directory's
/// paths together (the plan file's front coding shares their prefix) and the shards sort in
/// parallel.
fn shard_of(path: &[u8]) -> usize {
    use std::hash::Hasher;
    let dir = &path[..path.iter().rposition(|&b| b == b'/').unwrap_or(0)];
    let mut h = slean_base::hash::table::FxHasher::default();
    h.write(dir);
    (h.finish() % SHARDS as u64) as usize
}

/// slean-rt's observation hook while recording.
fn hook(e: &Event<'_>) {
    let Some(r) = REC.get() else {
        return;
    };
    if runs_a_module() {
        return;
    }
    match *e {
        // (whoever asked was told why, and that can be another reason the next time)
        Event::Stat { path, is, .. } | Event::Read { path, is } if is == Seen::Refused => r
            .unrecordable(format!(
                "the system refuses {}",
                String::from_utf8_lossy(path)
            )),
        Event::Stat { path, follow, is } => r.file(path, follow, is),
        // (its stamp says that, too, and Lake asks that of thousands that it reads: one table has all)
        Event::Kind { path, is } => r.file(path, true, is),
        Event::Read { path, is } => match is {
            Seen::There(s) if !r.told_by(path, &s) => r.unrecordable(format!(
                "read {}, whose times do not tell what it holds",
                String::from_utf8_lossy(path)
            )),
            _ => r.file(path, true, is),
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
                r.unrecordable(format!("{what} {}", String::from_utf8_lossy(path)));
            } else if what == "create-dir" {
                // A directory found existing: an observation of it.
                let is = Seen::at(Path::new(&*String::from_utf8_lossy(path)), true);
                r.file(path, true, is);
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
                "saved ({} files, {} listings, {} variables; {} ms)",
                plan.files.len(),
                plan.lists.len(),
                plan.env.len(),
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
        let t0 = std::time::Instant::now();
        // FR107: the git queries, through their inputs, into the shards (an observation the run
        // made of the same path is kept: an input fills only what it left unobserved).
        rest.git.sort();
        rest.git.dedup();
        for (p, follow, is) in super::git::inputs(&rest.git)? {
            let mut map = self.files[shard_of(&p)]
                .write()
                .unwrap_or_else(|e| e.into_inner());
            let seen = map.entry(p).or_default();
            let slot = if follow { &mut seen.0 } else { &mut seen.1 };
            if slot.is_none() {
                *slot = Some(is);
            }
        }
        let t_git = t0.elapsed();
        let start = self
            .start
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|_| "the clock is before 1970".to_string())?;
        let start = (start.as_secs() as i64, start.subsec_nanos());
        // Each shard sorted on its own; FR108: no stamp from just before the run.
        let sorted = desks::each(self.files.len(), |i| {
            let mut shard = self.files[i].write().unwrap_or_else(|e| e.into_inner());
            let mut files: Vec<(Vec<u8>, OnePath)> =
                std::mem::take(&mut *shard).into_iter().collect();
            // order: a map's keys
            files.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            for (path, (follow, nofollow)) in &files {
                for s in [*follow, *nofollow]
                    .into_iter()
                    .flatten()
                    .filter_map(Seen::there)
                {
                    if racy(&s, start) {
                        return Err(format!(
                            "{} changed too shortly before the build",
                            String::from_utf8_lossy(path)
                        ));
                    }
                }
            }
            Ok(files)
        });
        let mut files: Vec<(Vec<u8>, OnePath)> = Vec::new();
        for shard in sorted {
            files.extend(shard?);
        }
        let t_sort = t0.elapsed();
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
        let mut accessed: Vec<_> = rest
            .accessed
            .into_iter()
            .map(|((p, follow), at)| (p, follow, at))
            .collect();
        accessed.sort();
        let exe = std::env::current_exe().map_err(|e| format!("the executable: {e}"))?;
        let mut plan = Plan {
            args: self.cmd.args.clone(),
            cwd: self.cmd.root.as_os_str().as_encoded_bytes().to_vec(),
            exe_stamp: FileId::at(&exe, true),
            exe: exe.into_os_string().into_encoded_bytes(),
            start,
            code,
            ttys: self.ttys,
            expires: rest.expires,
            env,
            files: Vec::with_capacity(files.len()),
            paths: Vec::with_capacity(files.iter().map(|(p, _)| p.len()).sum()),
            lists,
            realpaths,
            accessed,
            output: rest.output,
        };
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

/// The watched environment now, as [`begin`] snapshots it.
pub(super) fn watched_now() -> Vec<(Vec<u8>, Option<Vec<u8>>)> {
    let mut watched: Vec<(Vec<u8>, Option<Vec<u8>>)> = slean_base::env::all()
        .map(|(k, v)| (k.into_encoded_bytes(), Some(v.into_encoded_bytes())))
        .filter(|(k, _)| super::watched_env(k))
        .collect();
    watched.sort();
    watched
}

#[cfg(test)]
mod tests {
    use super::*;

    fn recorder() -> Recorder {
        Recorder {
            cmd: Command {
                args: Vec::new(),
                root: PathBuf::new(),
            },
            start: std::time::SystemTime::now(),
            ttys: 0,
            kept_times: RwLock::default(),
            watched: Vec::new(),
            files: (0..SHARDS).map(|_| RwLock::default()).collect(),
            rest: Mutex::default(),
        }
    }

    /// spec 031 FR106: what all threads of a build observe at once is there as if they had come one after the other: each file with what it was, through links and of the link itself, and that it wasn't
    /// there; and whoever sees a file otherwise than another one did says that it changed.
    #[test]
    fn what_all_threads_see_at_once_is_all_there() {
        let dir = std::env::temp_dir().join(format!("slean-recorder-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = |i: usize| dir.join(format!("f{i}"));
        let files = 200;
        let ids: Vec<Seen> = (0..files)
            .map(|i| {
                if i % 3 > 0 {
                    std::fs::write(path(i), "x".repeat(i)).unwrap();
                }
                Seen::at(&path(i), true)
            })
            .collect();
        let bytes = |i: usize| path(i).as_os_str().as_encoded_bytes().to_vec();
        let its = recorder();
        slean_base::sync::scope(|s| {
            for t in 0..16 {
                let (its, ids) = (&its, &ids);
                s.spawn(move || {
                    for i in (0..files).map(|i| (i * 7 + t) % files) {
                        its.file(&bytes(i), true, ids[i]);
                        if i % 2 == 0 {
                            its.file(&bytes(i), false, ids[i]);
                        }
                    }
                });
            }
        });
        let seen = |i: usize| {
            let files = its.files[shard_of(&bytes(i))].read().unwrap();
            files.get(&bytes(i)).copied()
        };
        for i in 0..files {
            assert_eq!(
                seen(i),
                Some((Some(ids[i]), (i % 2 == 0).then_some(ids[i])))
            );
        }
        let many: usize = its.files.iter().map(|f| f.read().unwrap().len()).sum();
        assert_eq!(many, files);
        assert_eq!(its.lock().unrecordable, None);
        std::fs::write(path(4), "another").unwrap();
        its.file(&bytes(4), true, Seen::at(&path(4), true));
        let why = its.lock().unrecordable.clone().unwrap();
        assert!(why.ends_with("f4 changed while the build ran"), "{why}");
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
