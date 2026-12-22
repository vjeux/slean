//! spec 031 FR106: what this process observes of the world (the files it reads, stats and lists,
//! the environment variables it reads, the processes it starts, what it changes and what it
//! prints), reported by Lean's IO primitives (slean-rt) and by slean's own readers of the file
//! system, for a recorder that keeps a command's inputs (slean-lake's plan cache,
//! `.lake/config/slean-plan.build`). Here, in the crate every other depends on, so that any of
//! them can report. Nothing is observed until a recorder installs its
//! hook ([`set_hook`]) and turns observing on ([`set_on`]): until then each primitive pays one
//! relaxed load ([`on`]).

use crate::sync::OnceLock;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};

pub use crate::stamp::Stamp;

/// One observation.
#[derive(Debug)]
pub enum Event<'a> {
    /// `stat` (`follow`) or `lstat` of `path`: its stamp, or `None` when it has none.
    Stat {
        path: &'a [u8],
        follow: bool,
        stamp: Option<Stamp>,
    },
    /// `path` opened for reading: its stamp as the open found it, or `None` when it could not be
    /// opened.
    Read {
        path: &'a [u8],
        stamp: Option<Stamp>,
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
    /// A process started: its command line and its directory (`None`: this process's).
    Spawn {
        argv: &'a [&'a [u8]],
        cwd: Option<&'a [u8]>,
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
    /// An input no stamp covers (randomness, a file slean serves that the file system lacks).
    Volatile { what: &'static str },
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

/// Bytes written to the C stream on descriptor `fd` (0 when the stream is neither standard
/// output nor standard error: a file's handle, which [`opened`] already reported).
pub fn output(fd: u8, bytes: &[u8]) {
    if fd != 0 {
        emit(&Event::Output { fd, bytes });
    }
}

/// A file opened with Lean's `Handle.mk` mode `mode` (0 read, 1 write, 2 write new, 3 read and
/// write, 4 append): a read's stamp (`md`: the opened file's own metadata, `None` when the open
/// failed), else a change (`opened`: the open succeeded).
pub fn opened(path: &[u8], mode: u8, opened: bool, md: Option<&std::fs::Metadata>) {
    if mode == 0 {
        emit(&Event::Read {
            path,
            stamp: md.map(Stamp::of),
        });
    } else {
        emit(&Event::Mutate {
            what: "write",
            path,
            changed: opened,
        });
    }
}

/// A file slean's own code opened for reading (`file`: the open's result, `None` when it failed):
/// its stamp as opened.
pub fn read_file(path: &std::path::Path, file: Option<&std::fs::File>) {
    if on() {
        let stamp = file.and_then(|f| f.metadata().ok()).map(|m| Stamp::of(&m));
        emit(&Event::Read {
            path: path.as_os_str().as_encoded_bytes(),
            stamp,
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
        let stamp = r
            .as_ref()
            .ok()
            .and_then(|f| f.metadata().ok())
            .map(|m| Stamp::of(&m));
        emit(&Event::Read {
            path: bytes(path),
            stamp,
        });
    }
    r
}

/// `std::fs::metadata`, observed.
pub fn metadata(path: impl AsRef<Path>) -> std::io::Result<std::fs::Metadata> {
    let path = path.as_ref();
    crate::fsgate::wait(path);
    let r = std::fs::metadata(path);
    if on() {
        emit(&Event::Stat {
            path: bytes(path),
            follow: true,
            stamp: r.as_ref().ok().map(Stamp::of),
        });
    }
    r
}

/// `std::fs::symlink_metadata`, observed.
pub fn symlink_metadata(path: impl AsRef<Path>) -> std::io::Result<std::fs::Metadata> {
    let path = path.as_ref();
    crate::fsgate::wait(path);
    let r = std::fs::symlink_metadata(path);
    if on() {
        emit(&Event::Stat {
            path: bytes(path),
            follow: false,
            stamp: r.as_ref().ok().map(Stamp::of),
        });
    }
    r
}

/// `Path::exists`, observed.
pub fn exists(path: impl AsRef<Path>) -> bool {
    metadata(path).is_ok()
}

/// `Path::is_file`, observed.
pub fn is_file(path: impl AsRef<Path>) -> bool {
    metadata(path).is_ok_and(|m| m.is_file())
}

/// `Path::is_dir`, observed.
pub fn is_dir(path: impl AsRef<Path>) -> bool {
    metadata(path).is_ok_and(|m| m.is_dir())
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

/// `std::env::var_os`, observed.
pub fn var_os(name: impl AsRef<OsStr>) -> Option<OsString> {
    let name = name.as_ref();
    let v = std::env::var_os(name);
    if on() {
        emit(&Event::Env {
            name: name.as_encoded_bytes(),
            value: v.as_ref().map(|v| v.as_encoded_bytes()),
        });
    }
    v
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

/// A process slean-lake starts natively (`argv` in `cwd`), reported before it starts.
pub fn spawn(argv: &[&OsStr], cwd: Option<&Path>) {
    if on() {
        let argv: Vec<&[u8]> = argv.iter().map(|a| a.as_encoded_bytes()).collect();
        emit(&Event::Spawn {
            argv: &argv,
            cwd: cwd.map(bytes),
        });
    }
}
