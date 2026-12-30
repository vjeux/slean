//! spec 035 FR21: the build directories a CDN install is putting in place while the build goes on.
//! Whatever this process opens, lists, stats or changes under one of them (the directory itself
//! aside: the install makes it first, empty, so that whether the package has a build directory is
//! answered at once), through Lean's file primitives (slean-rt) or slean's observed readers
//! ([`crate::observe`]), waits until the gate opens: once the install is in place, or failed and
//! left the packages unbuilt. Nothing in the process sees a package half installed, nor decides on
//! its absence, and Lake describes the build (its job graph, its modules' headers) while the
//! install finishes. Until a gate is closed each check is one relaxed load.

use crate::sync::{Condvar, Mutex};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};

static CLOSED: AtomicBool = AtomicBool::new(false);
static DIRS: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());
static OPENED: Condvar = Condvar::new();

std::thread_local! {
    /// Whether this thread does the install's own work ([`exempt`]), which never waits.
    static EXEMPT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

crate::noted! {
    pub(crate) fn note { exempt: cell(EXEMPT) }
}

/// Runs `f` on this thread exempt from the gate: the install's own work (the downloads, the
/// staging, the commit and what it records after), which the gate waits for.
pub fn exempt<R>(f: impl FnOnce() -> R) -> R {
    with_exempt(true, f)
}

/// `f` as on a thread that is or isn't one of the install's: a piece of work is what the thread was that made it, whoever does it ([`crate::desks`]).
pub(crate) fn with_exempt<R>(is: bool, f: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            EXEMPT.with(|e| e.set(self.0));
        }
    }
    let _restore = Restore(EXEMPT.with(|e| e.replace(is)));
    f()
}

/// Whether the calling thread is ([`exempt`]).
pub(crate) fn is_exempt() -> bool {
    EXEMPT.get()
}

/// The gate closed on some directories; dropping it opens the gate.
pub struct Closed(());

/// Closes the gate on `dirs` (absolute paths): a reader of a path under one of them (not the
/// directory itself) waits until the [`Closed`] this returns is dropped.
pub fn close(dirs: Vec<PathBuf>) -> Closed {
    *DIRS.lock().unwrap_or_else(|e| e.into_inner()) = dirs;
    CLOSED.store(true, Ordering::SeqCst);
    Closed(())
}

impl Drop for Closed {
    fn drop(&mut self) {
        let mut dirs = DIRS.lock().unwrap_or_else(|e| e.into_inner());
        dirs.clear();
        CLOSED.store(false, Ordering::SeqCst);
        OPENED.notify_all();
    }
}

/// Waits while `path` is under a directory the gate is closed on (a relative path taken from
/// the current directory).
#[inline]
pub fn wait(path: &Path) {
    crate::goes::before(path);
    if CLOSED.load(Ordering::Relaxed) {
        wait_closed(path);
    }
}

/// [`wait`] for a path given as its bytes (a Lean `String`'s, UTF-8).
#[inline]
pub fn wait_bytes(path: &[u8]) {
    if CLOSED.load(Ordering::Relaxed)
        && let Ok(s) = std::str::from_utf8(path)
    {
        wait_closed(Path::new(s));
    }
}

#[cold]
fn wait_closed(path: &Path) {
    if EXEMPT.with(|e| e.get()) {
        return;
    }
    let joined;
    let path = match std::env::current_dir() {
        Ok(cwd) if path.is_relative() => {
            joined = cwd.join(path);
            joined.as_path()
        }
        _ => path,
    };
    let is_shut = |dirs: &mut Vec<PathBuf>| dirs.iter().any(|d| path.starts_with(d) && path != d);
    let mut dirs = DIRS.lock().unwrap_or_else(|e| e.into_inner());
    if is_shut(&mut dirs) {
        // (the install's own work may need this thread's place)
        crate::desks::rests(|| drop(OPENED.wait_while(dirs, is_shut)));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR21: a reader under a closed directory waits until the gate opens; one elsewhere
    /// does not.
    #[test]
    fn readers_under_a_closed_directory_wait_for_it_to_open() {
        let dir = std::env::temp_dir().join(format!("slean-fsgate-{}", std::process::id()));
        let gate = close(vec![dir.join("build")]);
        wait(&dir.join("other/file"));
        wait(Path::new("relative/elsewhere"));
        wait(&dir.join("build"));
        let waited = std::sync::Arc::new(AtomicBool::new(false));
        let reader = {
            let (dir, waited) = (dir.clone(), waited.clone());
            crate::thread::spawn(move || {
                wait_bytes(
                    dir.join("build/lib/lean/M.trace")
                        .to_str()
                        .unwrap()
                        .as_bytes(),
                );
                waited.store(true, Ordering::SeqCst);
            })
        };
        std::thread::sleep(std::time::Duration::from_millis(50));
        assert!(
            !waited.load(Ordering::SeqCst),
            "the reader waits while the gate is closed"
        );
        drop(gate);
        reader.join().unwrap();
        assert!(waited.load(Ordering::SeqCst));
        wait(&dir.join("build/lib"));
        // The install's own thread never waits, nor do the helpers it's lent: the gate would wait for them.
        let gate = close(vec![dir.join("build")]);
        let (done, told) = std::sync::mpsc::channel();
        crate::thread::spawn(move || {
            use crate::desks::{both, each};
            let inside = dir.join("build/lib/lean/M.trace");
            exempt(|| {
                wait(&inside);
                let _ = done.send("itself");
                both(|| wait(&inside), || wait(&inside));
                let _ = done.send("a helper");
                each(2 * crate::concurrency::budget(), |_| {
                    std::thread::sleep(std::time::Duration::from_millis(1));
                    wait(&inside)
                });
                let _ = done.send("many helpers");
            });
        });
        let told: Vec<_> =
            std::iter::from_fn(|| told.recv_timeout(std::time::Duration::from_secs(10)).ok())
                .collect();
        drop(gate);
        assert_eq!(told, ["itself", "a helper", "many helpers"]);
    }
}
