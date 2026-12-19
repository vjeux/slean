//! spec 031 FR105: what a module's run observed of its workspace: the values through which a
//! build's outputs can depend on where its checkout lies, and the workspace's files and
//! directories it read, which its input hash does not cover. They are recorded at the runtime's
//! choke points while a lake worker's run (slean-driver's lake_worker.rs) has armed the record.
//! Lake shares the module's outputs with the package's other checkouts only when the run
//! observed no such value, and another checkout restores them only when each file the run read
//! has the same content there. Std only.

use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU32, Ordering};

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

static SCOPE: Mutex<Option<Scope>> = Mutex::new(None);
/// Where the armed run leaves its record ([`finish`]).
static RESULT: Mutex<Option<PathBuf>> = Mutex::new(None);
static OBSERVED: AtomicU32 = AtomicU32::new(0);
/// The workspace's files and directories the run read (canonical), other than its inputs.
static READS: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());

fn scope() -> std::sync::MutexGuard<'static, Option<Scope>> {
    SCOPE.lock().unwrap_or_else(|e| e.into_inner())
}

fn reads_held() -> std::sync::MutexGuard<'static, Vec<PathBuf>> {
    READS.lock().unwrap_or_else(|e| e.into_inner())
}

/// Records, from now on, what this process observes of the workspace at `root`; reading the
/// run's `inputs` (its source and setup files) is no read.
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
    OBSERVED.store(0, Ordering::Relaxed);
    reads_held().clear();
    *scope() = Some(Scope { roots, inputs });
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

/// For a `lean` run with `args` that Lake asked to (its [`VAR`] set to the workspace's directory):
/// arms the record, the run's inputs being its `.lean` file and its setup file (`--setup FILE`),
/// and leaves it in [`result_file`] when the run ends ([`finish`], also before `IO.Process.exit`).
pub fn arm_from_env(args: &[String]) {
    if let Some(root) = std::env::var_os(VAR).filter(|r| !r.is_empty()) {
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
    *RESULT.lock().unwrap_or_else(|e| e.into_inner()) = Some(result);
    crate::io::at_exit(finish);
}

/// Leaves the armed run's record in its [`result_file`] (once): `{"bits": BITS, "reads": [[PATH,
/// HASH], ...]}`, the observed values' bits and the workspace's files read, each by its path
/// relative to the workspace and its content's hash in hexadecimal.
pub fn finish() {
    let Some(f) = RESULT.lock().unwrap_or_else(|e| e.into_inner()).take() else {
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
    let tmp = f.with_extension(format!("json.tmp{}", std::process::id()));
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
    OBSERVED.load(Ordering::Relaxed)
}

/// The workspace's files and directories the run read since [`arm`], each by its path relative
/// to the workspace and the hash of its content now ([`content_hash`]), in the order first read.
pub fn reads() -> Vec<(String, u64)> {
    let s = scope();
    let Some(sc) = s.as_ref() else {
        return Vec::new();
    };
    reads_held()
        .iter()
        .filter_map(|p| {
            let rel = sc.roots.iter().find_map(|r| p.strip_prefix(r).ok())?;
            Some((rel.to_string_lossy().into_owned(), content_hash(p)?))
        })
        .collect()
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

fn note(bit: u32, what: &str) {
    OBSERVED.fetch_or(bit, Ordering::Relaxed);
    slean_base::logln!("lake-share", "{what}");
}

/// `IO.currentDir` was called.
pub fn current_dir() {
    if scope().is_some() {
        note(CURRENT_DIR, "currentDir");
    }
}

/// spec 043 FR3: called, armed or not, with each file or directory Lean code opens for reading
/// (`IO.FS.Handle.mk`, `System.FilePath.readDir`) and, with `None`, each process it spawns:
/// slean-lean records it as a read of the command being elaborated, whose result then depends on
/// more than its text and imports (`include_str`'s file, an `input_dir` a `#eval` lists). Set once
/// at startup.
static EFFECT_HOOK: std::sync::OnceLock<fn(Option<&[u8]>)> = std::sync::OnceLock::new();

/// Sets the hook called with each file or directory Lean code reads and each process it spawns.
pub fn set_effect_hook(hook: fn(Option<&[u8]>)) {
    let _ = EFFECT_HOOK.set(hook);
}

fn effect(path: Option<&[u8]>) {
    if let Some(hook) = EFFECT_HOOK.get() {
        hook(path);
    }
}

/// A value Lean code got (`what`: a real path, an environment variable's value): an observation
/// when it names the workspace.
pub fn value(what: &str, v: &[u8]) {
    let s = scope();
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
            WORKSPACE_VALUE,
            &format!("{what} {}", String::from_utf8_lossy(v)),
        );
    }
}

/// A file opened for reading, or a directory listed (`path` as Lean code gave it): a read
/// recorded when it lies in the workspace and is not one of the run's inputs.
pub fn open_read(path: &[u8]) {
    effect(Some(path));
    let s = scope();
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
        let mut reads = reads_held();
        if !reads.contains(&real) {
            slean_base::logln!("lake-share", "read {}", real.display());
            reads.push(real);
        }
    }
}

/// A process was spawned.
pub fn spawn(cmd: &[u8]) {
    effect(None);
    if scope().is_some() {
        note(PROCESS, &format!("spawn {}", String::from_utf8_lossy(cmd)));
    }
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
}
