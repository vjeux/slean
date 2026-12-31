//! spec 031 FR106: what this process observes of the world (the files it reads, stats and lists,
//! the environment variables it reads, the processes it starts, what it changes and what it
//! prints), reported by Lean's IO primitives (slean-rt) and by slean's own readers of the file
//! system, for a recorder that keeps a command's inputs (slean-lake's plan cache,
//! `.lake/config/slean-plan.build`). Here, in the crate every other depends on, so that any of
//! them can report. Nothing is observed until a recorder installs its
//! hook ([`set_hook`]) and turns observing on ([`set_on`]): until then each primitive pays one
//! relaxed load ([`on`]).
//!
//! What Lean code reaches outside itself is reported by the function of the runtime it calls, and a
//! function that reports nothing of what it saw is reported as that ([`Event::Unknown`], slean-rt's
//! `observe::Outside`): a recorder never takes silence for a run that saw nothing.

use crate::sync::OnceLock;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};

use crate::file::{FileId, Seen, of_open};

/// One observation.
#[derive(Debug)]
pub enum Event<'a> {
    /// `stat` (`follow`) or `lstat` of `path`.
    Stat {
        path: &'a [u8],
        follow: bool,
        is: Seen,
    },
    /// `stat` of `path`, of which whoever asks is told no more than whether something is there, and of which kind.
    Kind { path: &'a [u8], is: Seen },
    /// `path` opened for reading: what the open found there.
    Read { path: &'a [u8], is: Seen },
    /// The time `path` was last read (seconds and nanoseconds), given to Lean code with the rest of
    /// what `stat` says ([`Event::Stat`], whose stamp leaves it out: slean's own readers never look).
    Accessed {
        path: &'a [u8],
        follow: bool,
        at: (i64, i64),
    },
    /// The listing of the directory `path`: its entries' names, or `None` when it could not be
    /// listed.
    List {
        path: &'a [u8],
        names: Option<&'a [Vec<u8>]>,
    },
    /// `realPath path`: the real path, or `None` when it has none.
    RealPath {
        path: &'a [u8],
        real: Option<&'a [u8]>,
    },
    /// The environment variable `name`: its value, or `None` when it is unset.
    Env {
        name: &'a [u8],
        value: Option<&'a [u8]>,
    },
    /// The working directory, or `None` when it could not be read.
    CurrentDir { dir: Option<&'a [u8]> },
    /// The running executable's path (`IO.appPath`).
    AppPath { path: Option<&'a [u8]> },
    /// A process started: its command line, its directory (`None`: this process's), whether its
    /// environment is this process's, and whether it prints to an output of this process's.
    Spawn {
        argv: &'a [&'a [u8]],
        cwd: Option<&'a [u8]>,
        same_env: bool,
        prints: bool,
    },
    /// A change to the file system at `path` (`what`: `write`, `create-dir`, `remove`, `rename`,
    /// `link`, `chmod`, `temp`, `chdir`); `changed` false when it changed nothing (a directory
    /// that already exists).
    Mutate {
        what: &'static str,
        path: &'a [u8],
        changed: bool,
    },
    /// Bytes written to the process's standard output (1) or standard error (2).
    Output { fd: u8, bytes: &'a [u8] },
    /// Something outside Lean that Lean code saw or did, of which nothing else is known: where the
    /// function of slean's runtime it called is.
    Unknown {
        at: &'static std::panic::Location<'static>,
    },
    /// An answer that holds only until this time (Unix seconds): a decision made against the
    /// clock (the CDN's retry of an unreachable channel).
    Deadline { at: u64 },
}

/// A recorder's hook: called with each observation, from whichever thread made it.
pub type Hook = fn(&Event<'_>);

static HOOK: OnceLock<Hook> = OnceLock::new();
static ON: AtomicBool = AtomicBool::new(false);

/// Installs the recorder's hook (once per process; a second hook is refused: `false`).
pub fn set_hook(hook: Hook) -> bool {
    HOOK.set(hook).is_ok()
}

/// Turns observing on or off.
pub fn set_on(on: bool) {
    ON.store(on, Ordering::SeqCst);
}

/// Whether observations are being recorded: the primitives build an [`Event`] only then.
#[inline]
pub fn on() -> bool {
    ON.load(Ordering::Relaxed)
}

/// Hands `event` to the recorder's hook (callers check [`on`] first).
pub fn emit(event: &Event<'_>) {
    if let Some(hook) = HOOK.get() {
        hook(event);
    }
}

/// The file at `path`, which is `stamp` now, isn't opened again: whoever asks knows what it holds since it had that stamp, which tells of every change. An observer hears of it as of one that's read.
pub fn is_known(path: &std::path::Path, stamp: FileId) {
    if on() {
        emit(&Event::Read {
            path: path.as_os_str().as_encoded_bytes(),
            is: Seen::There(stamp),
        });
    }
}

// ----- slean's own readers of the file system, observed: std's functions of the same names.

fn bytes(p: &Path) -> &[u8] {
    p.as_os_str().as_encoded_bytes()
}

/// `std::fs::read`, observed (the stamp from the open file: no other `stat`).
pub fn read(path: impl AsRef<Path>) -> std::io::Result<Vec<u8>> {
    let path = path.as_ref();
    crate::fsgate::wait(path);
    if !on() {
        return std::fs::read(path);
    }
    let mut f = open(path)?;
    let mut buf = Vec::new();
    std::io::Read::read_to_end(&mut f, &mut buf)?;
    Ok(buf)
}

/// `std::fs::read_to_string`, observed (the stamp from the open file: no other `stat`).
pub fn read_to_string(path: impl AsRef<Path>) -> std::io::Result<String> {
    let path = path.as_ref();
    crate::fsgate::wait(path);
    if !on() {
        return std::fs::read_to_string(path);
    }
    let mut f = open(path)?;
    let mut s = String::new();
    std::io::Read::read_to_string(&mut f, &mut s)?;
    Ok(s)
}

/// `std::fs::File::open`, observed (as a read of the whole file: its stamp as opened).
pub fn open(path: impl AsRef<Path>) -> std::io::Result<std::fs::File> {
    let path = path.as_ref();
    crate::fsgate::wait(path);
    let r = std::fs::File::open(path);
    if on() {
        let is = match &r {
            Ok(file) => Seen::of(&of_open(file)),
            Err(e) => Seen::nothing(e),
        };
        emit(&Event::Read {
            path: bytes(path),
            is,
        });
    }
    r
}

/// What the system says of the file at `path`, and which one it is by that, of one look, observed (`follow`: through a symbolic link; else of the link itself).
pub fn look(path: impl AsRef<Path>, follow: bool) -> std::io::Result<(std::fs::Metadata, FileId)> {
    let path = path.as_ref();
    crate::fsgate::wait(path);
    let r = crate::file::look(path, follow);
    if on() {
        emit(&Event::Stat {
            path: bytes(path),
            follow,
            is: Seen::of(&r),
        });
    }
    r
}

/// `std::fs::metadata`, observed. (Who hears of it is told which file it is: on Windows that takes more than its metadata.)
pub fn metadata(path: impl AsRef<Path>) -> std::io::Result<std::fs::Metadata> {
    if on() {
        return look(path, true).map(|(md, _)| md);
    }
    let path = path.as_ref();
    crate::fsgate::wait(path);
    std::fs::metadata(path)
}

/// What the file at `path` is (through symbolic links), or `None` when there is none, observed.
pub fn file_id(path: impl AsRef<Path>) -> Option<FileId> {
    look(path, true).ok().map(|(_, id)| id)
}

/// `std::fs::symlink_metadata`, observed, as [`metadata`] is.
pub fn symlink_metadata(path: impl AsRef<Path>) -> std::io::Result<std::fs::Metadata> {
    if on() {
        return look(path, false).map(|(md, _)| md);
    }
    let path = path.as_ref();
    crate::fsgate::wait(path);
    std::fs::symlink_metadata(path)
}

/// What's at `path` (through symbolic links), observed, for who goes by no more of it than whether that's something, and of which kind.
fn kind(path: &Path) -> Option<std::fs::Metadata> {
    crate::fsgate::wait(path);
    if !on() {
        return std::fs::metadata(path).ok();
    }
    let r = crate::file::look(path, true);
    emit(&Event::Kind {
        path: bytes(path),
        is: Seen::of(&r),
    });
    r.ok().map(|(md, _)| md)
}

/// `Path::exists`, observed.
pub fn exists(path: impl AsRef<Path>) -> bool {
    kind(path.as_ref()).is_some()
}

/// `Path::is_file`, observed.
pub fn is_file(path: impl AsRef<Path>) -> bool {
    kind(path.as_ref()).is_some_and(|md| md.is_file())
}

/// `Path::is_dir`, observed.
pub fn is_dir(path: impl AsRef<Path>) -> bool {
    kind(path.as_ref()).is_some_and(|md| md.is_dir())
}

/// The names of a directory's entries (`std::fs::read_dir`), observed.
pub fn read_dir_names(path: impl AsRef<Path>) -> std::io::Result<Vec<OsString>> {
    let path = path.as_ref();
    crate::fsgate::wait(path);
    let r: std::io::Result<Vec<OsString>> = std::fs::read_dir(path).map(|rd| {
        rd.filter_map(Result::ok)
            .map(|e| e.file_name())
            .collect::<Vec<_>>()
    });
    if on() {
        let names: Option<Vec<Vec<u8>>> = r
            .as_ref()
            .ok()
            .map(|n| n.iter().map(|s| s.as_encoded_bytes().to_vec()).collect());
        emit(&Event::List {
            path: bytes(path),
            names: names.as_deref(),
        });
    }
    r
}

/// `std::fs::canonicalize`, observed.
pub fn canonicalize(path: impl AsRef<Path>) -> std::io::Result<PathBuf> {
    let path = path.as_ref();
    crate::fsgate::wait(path);
    let r = std::fs::canonicalize(path);
    if on() {
        emit(&Event::RealPath {
            path: bytes(path),
            real: r.as_ref().ok().map(|p| bytes(p)),
        });
    }
    r
}

/// A change to the file system slean-lake makes natively (`what` at `path`), reported before it
/// is made: a recorded run that changes anything outside slean's caches is not replayable.
pub fn mutate(what: &'static str, path: &Path) {
    if on() {
        emit(&Event::Mutate {
            what,
            path: bytes(path),
            changed: true,
        });
    }
}

/// `std::fs::create_dir_all`, observed: a change only when the directory was missing.
pub fn create_dir_all(path: impl AsRef<Path>) -> std::io::Result<()> {
    let path = path.as_ref();
    crate::fsgate::wait(path);
    if on() {
        let existing = std::fs::metadata(path).is_ok_and(|m| m.is_dir());
        emit(&Event::Mutate {
            what: "create-dir",
            path: bytes(path),
            changed: !existing,
        });
    }
    std::fs::create_dir_all(path)
}

/// An answer that holds only until `at` (Unix seconds), observed.
pub fn deadline(at: u64) {
    if on() {
        emit(&Event::Deadline { at });
    }
}

/// A process slean-lake starts natively (`argv` in `cwd`) and whose output it reads, reported before it
/// starts.
pub fn spawn(argv: &[&OsStr], cwd: Option<&Path>) {
    if on() {
        let argv: Vec<&[u8]> = argv.iter().map(|a| a.as_encoded_bytes()).collect();
        emit(&Event::Spawn {
            argv: &argv,
            cwd: cwd.map(bytes),
            same_env: true,
            prints: false,
        });
    }
}
