//! spec 031 FR105: what a module's run observed of its workspace: the values through which a
//! build's outputs can depend on where its checkout lies, and the workspace's files and
//! directories it read, which its input hash does not cover. They are recorded at the runtime's
//! choke points while a lake worker's run (slean-driver's lake_worker.rs) has armed the record.
//! Lake shares the module's outputs with the package's other checkouts only when the run
//! observed no such value, and another checkout restores them only when each file the run read
//! has the same content there. Std only.

use slean_base::observe::Event;
use slean_base::sync::Mutex;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

/// `IO.currentDir`.
pub const CURRENT_DIR: u32 = 1 << 0;
/// A real path (`IO.FS.realPath`) or an environment variable (`IO.getEnv`) naming the workspace.
pub const WORKSPACE_VALUE: u32 = 1 << 1;
/// A process spawned (`IO.Process.spawn`), which may read anything.
pub const PROCESS: u32 = 1 << 2;

/// What the armed run's observations are measured against.
struct Scope {
    /// The workspace's directory, as given and canonical.
    roots: Vec<PathBuf>,
    /// The run's inputs (its source, its setup file), canonical: reading them is no read.
    inputs: Vec<PathBuf>,
}

/// The variable Lake sets for a module's `lean` (spec 031 FR105): the workspace's directory, for
/// the run to record what it observes of it and leave the record in [`result_file`].
pub const VAR: &str = "SLEAN_INTERNAL_OBSERVE";

/// Per-session (spec 044 FR8) or process-wide observation record for one `lean` run.
#[derive(Default)]
struct ObserveState {
    scope: Mutex<Option<Scope>>,
    /// Where the armed run leaves its record ([`finish`]).
    result: Mutex<Option<PathBuf>>,
    observed: AtomicU32,
    /// The workspace's files and directories the run read (canonical), other than its inputs.
    reads: Mutex<Vec<PathBuf>>,
}

#[cfg(feature = "runtime")]
static STATE: crate::session::SessionLocal<ObserveState> = crate::session::SessionLocal::new();

#[cfg(not(feature = "runtime"))]
static STATE: slean_base::sync::OnceLock<ObserveState> = slean_base::sync::OnceLock::new();

/// Unique suffix for atomic `.json.tmp` renames when multiple sessions finish concurrently.
static NEXT_TMP: AtomicU64 = AtomicU64::new(0);

#[inline]
fn with_state<R>(f: impl FnOnce(&ObserveState) -> R) -> R {
    #[cfg(feature = "runtime")]
    {
        STATE.with(f)
    }
    #[cfg(not(feature = "runtime"))]
    {
        f(STATE.get_or_init(ObserveState::default))
    }
}

fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Records, from now on, what this run (session or process) observes of the workspace at `root`;
/// reading the run's `inputs` (its source and setup files) is no read.
pub fn arm(root: &Path, inputs: &[PathBuf]) {
    let mut roots = vec![root.to_path_buf()];
    if let Ok(c) = std::fs::canonicalize(root)
        && c != root
    {
        roots.push(c);
    }
    let inputs = inputs
        .iter()
        .map(|p| std::fs::canonicalize(root.join(p)).unwrap_or_else(|_| root.join(p)))
        .collect();
    with_state(|st| {
        st.observed.store(0, Ordering::Relaxed);
        lock(&st.reads).clear();
        *lock(&st.scope) = Some(Scope { roots, inputs });
    });
}

/// Where a run of the module with source `source` in the workspace `root` leaves its record: under
/// the workspace's build directory, named by the hash of the source's canonical path.
pub fn result_file(root: &Path, source: &Path) -> PathBuf {
    let src = std::fs::canonicalize(root.join(source)).unwrap_or_else(|_| root.join(source));
    let h = slean_base::hash::murmur64a(src.as_os_str().as_encoded_bytes(), 0);
    root.join(".lake")
        .join("build")
        .join("slean-observe")
        .join(format!("{h:016x}.json"))
}

/// Reads [`VAR`] from the bound session's environment overrides first (spec 044 FR8), falling back
/// to the process environment when unbound or not overridden.
fn observe_root_from_env() -> Option<std::ffi::OsString> {
    #[cfg(feature = "runtime")]
    if let Some(ov) = crate::session::env_var(VAR) {
        return ov.filter(|r| !r.is_empty()).map(std::ffi::OsString::from);
    }
    std::env::var_os(VAR).filter(|r| !r.is_empty())
}

/// For a `lean` run with `args` that Lake asked to (its [`VAR`] set to the workspace's directory):
/// arms the record, the run's inputs being its `.lean` file and its setup file (`--setup FILE`),
/// and leaves it in [`result_file`] when the run ends ([`finish`], also before `IO.Process.exit`).
pub fn arm_from_env(args: &[String]) {
    if let Some(root) = observe_root_from_env() {
        arm_run(Path::new(&root), args);
    }
}

/// [`arm_from_env`] for the workspace `root`.
fn arm_run(root: &Path, args: &[String]) {
    let mut inputs = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == "--setup" {
            inputs.extend(it.next().map(PathBuf::from));
        } else if a.ends_with(".lean") {
            inputs.push(PathBuf::from(a));
        }
    }
    let Some(source) = inputs
        .iter()
        .find(|p| p.extension().is_some_and(|e| e == "lean"))
    else {
        return;
    };
    let result = result_file(root, source);
    arm(root, &inputs);
    with_state(|st| {
        *lock(&st.result) = Some(result);
    });
    // Standalone process runs flush via process `at_exit`; session runs flush in `startup::shell`
    // (an exit ends a session's run there too: `session::end_by_exit`) without touching the
    // process-wide `at_exit` hook.
    #[cfg(feature = "runtime")]
    if crate::session::is_bound() {
        return;
    }
    crate::io::at_exit(finish);
}

/// Leaves the armed run's record in its [`result_file`] (once): `{"bits": BITS, "reads": [[PATH,
/// HASH], ...]}`, the observed values' bits and the workspace's files read, each by its path
/// relative to the workspace and its content's hash in hexadecimal.
pub fn finish() {
    let Some(f) = with_state(|st| lock(&st.result).take()) else {
        return;
    };
    let reads: Vec<String> = reads()
        .into_iter()
        .map(|(p, h)| format!("[{},\"{h:016x}\"]", json_string(&p)))
        .collect();
    let text = format!(
        "{{\"bits\":{},\"reads\":[{}]}}",
        observed(),
        reads.join(",")
    );
    let seq = NEXT_TMP.fetch_add(1, Ordering::Relaxed);
    let tmp = f.with_extension(format!("json.tmp.{}.{seq}", std::process::id()));
    let written = f
        .parent()
        .map_or(Ok(()), std::fs::create_dir_all)
        .and_then(|()| std::fs::write(&tmp, text))
        .and_then(|()| std::fs::rename(&tmp, &f));
    if written.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
}

/// `s` as a JSON string.
fn json_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// What the run observed since [`arm`]: a set of the bits above (none when not armed).
pub fn observed() -> u32 {
    with_state(|st| st.observed.load(Ordering::Relaxed))
}

/// The workspace's files and directories the run read since [`arm`], each by its path relative
/// to the workspace and the hash of its content now ([`content_hash`]), in the order first read.
pub fn reads() -> Vec<(String, u64)> {
    with_state(|st| {
        let s = lock(&st.scope);
        let Some(sc) = s.as_ref() else {
            return Vec::new();
        };
        lock(&st.reads)
            .iter()
            .filter_map(|p| {
                let rel = sc.roots.iter().find_map(|r| p.strip_prefix(r).ok())?;
                Some((rel.to_string_lossy().into_owned(), content_hash(p)?))
            })
            .collect()
    })
}

/// The hash of a file's bytes, or of a directory's sorted entry names; `None` when it cannot be
/// read.
pub fn content_hash(p: &Path) -> Option<u64> {
    if p.is_dir() {
        let mut names: Vec<Vec<u8>> = std::fs::read_dir(p)
            .ok()?
            .flatten()
            .map(|e| e.file_name().as_encoded_bytes().to_vec())
            .collect();
        names.sort();
        Some(slean_base::hash::murmur64a(&names.join(&0u8), 1))
    } else {
        Some(slean_base::hash::murmur64a(&std::fs::read(p).ok()?, 0))
    }
}

fn note(st: &ObserveState, bit: u32, what: &str) {
    st.observed.fetch_or(bit, Ordering::Relaxed);
    slean_base::logln!("lake-share", "{what}");
}

/// `IO.currentDir` was called.
pub fn current_dir() {
    with_state(|st| {
        if lock(&st.scope).is_some() {
            note(st, CURRENT_DIR, "currentDir");
        }
    });
}

/// What Lean code reached outside Lean ([`set_effect_hook`]).
#[derive(Clone, Copy, Debug)]
pub enum Effect<'a> {
    /// A file or directory opened for reading, or listed.
    Read(&'a [u8]),
    /// A process spawned.
    Spawn,
    /// Anything else ([`outside`]).
    Other,
}

/// spec 043 FR3: called, armed or not, whenever Lean code reaches anything outside Lean: slean-lean
/// records it as a read of the command being elaborated, whose result, or what it leaves outside,
/// then depends on more than its text and imports (`include_str`'s file, an `input_dir` a `#eval`
/// lists, the clock it prints, the file it writes). Set once at startup.
static EFFECT_HOOK: slean_base::sync::OnceLock<fn(Effect<'_>)> = slean_base::sync::OnceLock::new();

/// Sets the hook called with each [`Effect`] of Lean code.
pub fn set_effect_hook(hook: fn(Effect<'_>)) {
    let _ = EFFECT_HOOK.set(hook);
}

fn effect(e: Effect<'_>) {
    crate::session::reached_outside();
    if let Some(hook) = EFFECT_HOOK.get() {
        hook(e);
    }
}

/// spec 031 FR106: what a function of the runtime reached outside Lean for the Lean code that called
/// it ([`outside`], [`open_read`], [`spawn`]), until the function says what it was. `lake build`'s plan
/// gives a run's answer again while all the run saw is as it was, so it has to know all of it. A
/// function that says it hands the observation over ([`Outside::is`]), or knows that an earlier one
/// covers it ([`Outside::known`]). One that says nothing drops this value, and that is what the plan
/// hears: something of which nothing is known, after which no answer is given again. (Unless slean's own
/// code called the function, and knows: [`own`].)
pub struct Outside(&'static core::panic::Location<'static>);

impl Outside {
    /// It is `event`, which a plan holds.
    pub fn is<'a>(self, event: impl FnOnce() -> Event<'a>) {
        if slean_base::observe::on() {
            slean_base::observe::emit(&event());
        }
        self.known();
    }

    /// It is what an observation handed over before covers (the bytes of a file whose stamp the open
    /// gave).
    pub fn known(self) {
        core::mem::forget(self);
    }
}

impl Drop for Outside {
    fn drop(&mut self) {
        if slean_base::observe::on() && !OWN.get() {
            slean_base::observe::emit(&Event::Unknown { at: self.0 });
        }
    }
}

thread_local! {
    /// slean's own code called the function of the runtime this thread runs ([`own`]).
    static OWN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// spec 031 FR106: `f`, one call that slean's own code makes of a function of the runtime, which runs no
/// Lean code. What the function says it saw is an input of a build as ever; what it does not say is
/// none, for the code that calls it knows what it is: a lock Lake holds for itself, the time a file was
/// last read, which comes with its metadata and nobody looks at (reading the file moves it).
pub fn own<T>(f: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            OWN.set(self.0);
        }
    }
    let _restore = Restore(OWN.replace(true));
    f()
}

/// The time `path` was last read was given to the caller, with the rest of its metadata.
pub(crate) fn accessed(path: &[u8], follow: bool, at: (i64, i64)) {
    if slean_base::observe::on() && !OWN.get() {
        slean_base::observe::emit(&Event::Accessed { path, follow, at });
    }
}

/// spec 043 FR3: Lean code reaches outside Lean otherwise than by reading a file or directory
/// ([`open_read`]) or spawning a process ([`spawn`]): the rest of the file system, an open file,
/// the environment, the clock, randomness, another process, the network, standard error. Every
/// function of the runtime that asks the system for something, or changes something in it, calls
/// it first, and says what it was if it can ([`Outside`]); Lean's own references, tasks and
/// heartbeats are not outside.
#[track_caller]
pub fn outside() -> Outside {
    effect(Effect::Other);
    Outside(core::panic::Location::caller())
}

/// spec 031 FR106: Lean code got an object's address, as unsafe code can: another in each process, and
/// so no input a plan holds. (No effect of the command being elaborated, spec 043 FR3: Lean's own code
/// compares addresses to skip work, which changes no result.)
#[track_caller]
pub fn address() {
    drop(Outside(core::panic::Location::caller()));
}

/// A value Lean code got (`what`: a real path, an environment variable's value): an observation
/// when it names the workspace.
pub fn value(what: &str, v: &[u8]) {
    with_state(|st| {
        let s = lock(&st.scope);
        let Some(sc) = s.as_ref() else {
            return;
        };
        let named = sc.roots.iter().any(|r| {
            let r = r.as_os_str().as_encoded_bytes();
            !r.is_empty() && v.windows(r.len()).any(|w| w == r)
        });
        drop(s);
        if named {
            note(
                st,
                WORKSPACE_VALUE,
                &format!("{what} {}", String::from_utf8_lossy(v)),
            );
        }
    });
}

/// A file opened for reading, or a directory listed (`path` as Lean code gave it): a read
/// recorded when it lies in the workspace and is not one of the run's inputs.
#[track_caller]
pub fn open_read(path: &[u8]) -> Outside {
    let outside = Outside(core::panic::Location::caller());
    effect(Effect::Read(path));
    with_state(|st| {
        let s = lock(&st.scope);
        let Some(sc) = s.as_ref() else {
            return;
        };
        // A Lean `String` is UTF-8.
        let Ok(given) = std::str::from_utf8(path) else {
            return;
        };
        let Ok(real) = std::fs::canonicalize(given) else {
            // A file that does not exist reads nothing.
            return;
        };
        let read = sc.roots.iter().any(|r| real.starts_with(r)) && !sc.inputs.contains(&real);
        drop(s);
        if read {
            let mut reads = lock(&st.reads);
            if !reads.contains(&real) {
                slean_base::logln!("lake-share", "read {}", real.display());
                reads.push(real);
            }
        }
    });
    outside
}

/// A process was spawned.
#[track_caller]
pub fn spawn(cmd: &[u8]) -> Outside {
    let outside = Outside(core::panic::Location::caller());
    effect(Effect::Spawn);
    with_state(|st| {
        if lock(&st.scope).is_some() {
            note(
                st,
                PROCESS,
                &format!("spawn {}", String::from_utf8_lossy(cmd)),
            );
        }
    });
    outside
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR105: an armed run observes the current directory, a value naming the
    /// workspace and a spawned process, and records each file or directory of the workspace it
    /// reads other than its inputs, once, with the hash of its content; a value or file outside
    /// the workspace, and the run's inputs, are neither; a run Lake asked to record leaves the
    /// record in the file Lake reads.
    #[test]
    fn a_run_observes_what_names_its_workspace() {
        let ws = std::env::temp_dir().join(format!("slean-observe-{}", std::process::id()));
        std::fs::create_dir_all(ws.join("A")).unwrap();
        std::fs::write(ws.join("A/Main.lean"), "def x := 1").unwrap();
        std::fs::write(ws.join("data.txt"), "1").unwrap();
        let outside =
            std::env::temp_dir().join(format!("slean-observe-out-{}", std::process::id()));
        std::fs::write(&outside, "2").unwrap();
        arm(&ws, &[PathBuf::from("A/Main.lean")]);
        open_read(ws.join("A/Main.lean").as_os_str().as_encoded_bytes());
        open_read(outside.as_os_str().as_encoded_bytes());
        value("HOME", b"/nowhere");
        assert_eq!(observed(), 0, "inputs and paths outside the workspace");
        assert!(reads().is_empty());
        open_read(ws.join("data.txt").as_os_str().as_encoded_bytes());
        open_read(ws.join("data.txt").as_os_str().as_encoded_bytes());
        open_read(ws.join("A").as_os_str().as_encoded_bytes());
        assert_eq!(observed(), 0, "a read is no observation");
        let read = reads();
        assert_eq!(read.len(), 2, "each read once: {read:?}");
        assert_eq!(read[0].0, "data.txt");
        assert_eq!(Some(read[0].1), content_hash(&ws.join("data.txt")));
        assert_eq!(read[1].0, "A");
        std::fs::write(ws.join("data.txt"), "3").unwrap();
        assert_ne!(reads()[0].1, read[0].1, "a read's hash is its content's");
        value(
            "LEAN_PATH",
            format!("/x:{}/.lake/build", ws.display()).as_bytes(),
        );
        current_dir();
        spawn(b"git");
        assert_eq!(observed(), WORKSPACE_VALUE | CURRENT_DIR | PROCESS);
        arm(&ws, &[]);
        assert_eq!(observed(), 0, "arming starts a new record");
        assert!(reads().is_empty());
        // A run Lake asked to record (`SLEAN_INTERNAL_OBSERVE`) leaves its record where Lake
        // looks for it, by its source: the bits and the reads, relative, with their hashes.
        arm_run(
            &ws,
            &[
                "--setup".into(),
                "A/Main.setup.json".into(),
                "A/Main.lean".into(),
            ],
        );
        open_read(ws.join("data.txt").as_os_str().as_encoded_bytes());
        current_dir();
        finish();
        let record = std::fs::read_to_string(result_file(&ws, Path::new("A/Main.lean"))).unwrap();
        assert_eq!(
            record,
            format!(
                "{{\"bits\":{CURRENT_DIR},\"reads\":[[\"data.txt\",\"{:016x}\"]]}}",
                content_hash(&ws.join("data.txt")).unwrap()
            )
        );
        let _ = std::fs::remove_dir_all(&ws);
        let _ = std::fs::remove_file(&outside);
    }

    /// spec 044 FR8, spec 031 FR105: concurrent sessions with distinct `SLEAN_INTERNAL_OBSERVE`
    /// overrides record and flush their workspace observations independently without clobbering
    /// each other or the unbound process state.
    #[cfg(feature = "runtime")]
    #[test]
    fn sessions_observe_independently() {
        let base = std::env::temp_dir().join(format!("slean-observe-sess-{}", std::process::id()));
        let ws1 = base.join("ws1");
        let ws2 = base.join("ws2");
        std::fs::create_dir_all(ws1.join("A")).unwrap();
        std::fs::create_dir_all(ws2.join("B")).unwrap();
        std::fs::write(ws1.join("A/One.lean"), "def one := 1").unwrap();
        std::fs::write(ws1.join("f1.txt"), "hello").unwrap();
        std::fs::write(ws2.join("B/Two.lean"), "def two := 2").unwrap();
        std::fs::write(ws2.join("f2.txt"), "world").unwrap();

        let s1 = crate::session::Session::new();
        s1.set_env([(VAR.to_string(), ws1.to_string_lossy().into_owned())]);
        let s2 = crate::session::Session::new();
        s2.set_env([(VAR.to_string(), ws2.to_string_lossy().into_owned())]);

        let ws1_c = ws1.clone();
        let t1 = std::thread::spawn(move || {
            s1.run(|| {
                arm_from_env(&["A/One.lean".into()]);
                open_read(ws1_c.join("f1.txt").as_os_str().as_encoded_bytes());
                current_dir();
                finish();
            })
            .unwrap();
        });
        let ws2_c = ws2.clone();
        let t2 = std::thread::spawn(move || {
            s2.run(|| {
                arm_from_env(&["B/Two.lean".into()]);
                open_read(ws2_c.join("f2.txt").as_os_str().as_encoded_bytes());
                spawn(b"echo");
                finish();
            })
            .unwrap();
        });
        t1.join().unwrap();
        t2.join().unwrap();

        let rec1 = std::fs::read_to_string(result_file(&ws1, Path::new("A/One.lean"))).unwrap();
        let rec2 = std::fs::read_to_string(result_file(&ws2, Path::new("B/Two.lean"))).unwrap();
        assert_eq!(
            rec1,
            format!(
                "{{\"bits\":{CURRENT_DIR},\"reads\":[[\"f1.txt\",\"{:016x}\"]]}}",
                content_hash(&ws1.join("f1.txt")).unwrap()
            )
        );
        assert_eq!(
            rec2,
            format!(
                "{{\"bits\":{PROCESS},\"reads\":[[\"f2.txt\",\"{:016x}\"]]}}",
                content_hash(&ws2.join("f2.txt")).unwrap()
            )
        );
        let _ = std::fs::remove_dir_all(&base);
    }
}
