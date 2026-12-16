//! spec 031 FR22: the processes a native build starts (each module's `lean`, the C compiler and
//! linker) stop with it. SIGINT, SIGTERM or SIGHUP to `lake` stops every child it is running,
//! removes the files they were writing, and exits with 128 plus the signal (spec 031 FR2). A
//! terminal's Ctrl-C reaches the children itself (they share `lake`'s process group); a signal
//! sent to `lake` alone (an editor stopping a build, `timeout`, `kill`) would otherwise leave them
//! running, finishing modules whose traces no one writes.
//!
//! Outputs are never half-written either way: `lean` writes `.slean`, `.olean` and trace files
//! under temporary names renamed into place, and a module's old outputs are removed before its
//! `lean` starts, so an interrupted module has no outputs and is built again.

#[cfg(unix)]
use nix::sys::signal::{Signal, kill};
#[cfg(unix)]
use nix::unistd::Pid;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

#[derive(Clone)]
struct Running {
    pid: u32,
    files: Vec<PathBuf>,
}

/// The children running now. A stop holds the lock until the process exits, so no worker starts
/// another child once it began.
static RUNNING: Mutex<Vec<Running>> = Mutex::new(Vec::new());

/// `cmd.output()` (no standard input, its output captured), the child registered while it runs
/// with `files`, the paths it writes: a stop removes them, and the temporary files beside them
/// named by the child's process id.
pub fn output(cmd: &mut Command, files: &[PathBuf]) -> std::io::Result<Output> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let child = {
        let mut running = RUNNING.lock().unwrap_or_else(|e| e.into_inner());
        let child = cmd.spawn()?;
        running.push(Running {
            pid: child.id(),
            files: files.to_vec(),
        });
        child
    };
    let pid = child.id();
    let out = child.wait_with_output();
    RUNNING
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .retain(|r| r.pid != pid);
    out
}

/// spec 030 FR29: registers a process this build did not start itself but stops with it (a job
/// the fork-server forked for it), with the paths it writes, as [`output`] registers its children.
pub fn register(pid: u32, files: &[PathBuf]) {
    RUNNING
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .push(Running {
            pid,
            files: files.to_vec(),
        });
}

/// Forgets a process [`register`] registered, once it has exited.
pub fn unregister(pid: u32) {
    RUNNING
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .retain(|r| r.pid != pid);
}

/// Makes SIGINT, SIGTERM and SIGHUP stop the running children with the process ([`stop`]), then
/// exit with 128 plus the signal. Installed once per process; without it a signal ends the process
/// as by default.
pub fn stop_with_signals() {
    #[cfg(unix)]
    {
        static ONCE: std::sync::Once = std::sync::Once::new();
        ONCE.call_once(|| {
            use signal_hook::consts::{SIGHUP, SIGINT, SIGTERM};
            let Ok(mut signals) = signal_hook::iterator::Signals::new([SIGINT, SIGTERM, SIGHUP])
            else {
                return;
            };
            let _ = std::thread::Builder::new()
                .name("slean-build-signals".into())
                .spawn(move || {
                    if let Some(sig) = signals.forever().next() {
                        stop(Duration::from_secs(2));
                        std::process::exit(128 + sig);
                    }
                });
        });
    }
}

/// Stops every running child ([`end`]) and keeps the registry locked: the process exits next.
pub fn stop(grace: Duration) {
    let running = RUNNING.lock().unwrap_or_else(|e| e.into_inner());
    end(&running, grace);
    std::mem::forget(running);
}

/// Ends the children `running`: SIGTERM, then SIGKILL for those still there after `grace`; then
/// removes the files they were writing.
fn end(running: &[Running], grace: Duration) {
    #[cfg(unix)]
    {
        let alive = |pid: u32| kill(Pid::from_raw(pid as i32), None).is_ok();
        for r in running {
            let _ = kill(Pid::from_raw(r.pid as i32), Signal::SIGTERM);
        }
        let deadline = Instant::now() + grace;
        while Instant::now() < deadline && running.iter().any(|r| alive(r.pid)) {
            std::thread::sleep(Duration::from_millis(20));
        }
        for r in running.iter().filter(|r| alive(r.pid)) {
            let _ = kill(Pid::from_raw(r.pid as i32), Signal::SIGKILL);
        }
    }
    #[cfg(windows)]
    {
        let _ = grace;
        for r in running {
            let _ = Command::new("taskkill")
                .args(["/F", "/T", "/PID", &r.pid.to_string()])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
        }
    }
    for r in running {
        for f in &r.files {
            for p in written_by(f, r.pid) {
                let _ = std::fs::remove_file(p);
            }
        }
    }
}

/// The paths process `pid` may have written for `file`: the file, and the temporary names Lean's
/// writers give it before renaming it into place (`<file>.tmp.<pid>`, the region writer's;
/// `<stem>.slean.<pid>.tmp`, a module's own `.slean`).
pub fn written_by(file: &Path, pid: u32) -> Vec<PathBuf> {
    let mut out = vec![file.to_path_buf()];
    out.push(PathBuf::from(format!("{}.tmp.{pid}", file.display())));
    if file.extension().is_some_and(|e| e == "slean") {
        out.push(file.with_extension(format!("slean.{pid}.tmp")));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR22: a stopped child's files go, the temporary names Lean's writers use included.
    #[test]
    fn a_stopped_childs_files_are_named_by_its_pid() {
        let f = Path::new("/b/lib/lean/M.slean");
        assert_eq!(
            written_by(f, 42),
            vec![
                PathBuf::from("/b/lib/lean/M.slean"),
                PathBuf::from("/b/lib/lean/M.slean.tmp.42"),
                PathBuf::from("/b/lib/lean/M.slean.42.tmp"),
            ]
        );
        assert_eq!(
            written_by(Path::new("/b/M.olean"), 7),
            vec![
                PathBuf::from("/b/M.olean"),
                PathBuf::from("/b/M.olean.tmp.7")
            ]
        );
    }

    /// spec 031 FR22: a stop ends the running children (SIGTERM, then SIGKILL after the grace
    /// period) and removes the files they were writing; a child started through [`output`] is
    /// registered only while it runs.
    #[test]
    fn a_stop_ends_running_children_and_removes_their_files() {
        let dir = std::env::temp_dir().join(format!("slean-children-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("M.slean");
        let mine = |r: &Running| r.files.contains(&file);
        let quick = output(&mut Command::new("true"), std::slice::from_ref(&file)).unwrap();
        assert!(quick.status.success());
        assert!(!RUNNING.lock().unwrap().iter().any(mine));
        let worker = {
            let file = file.clone();
            std::thread::spawn(move || output(Command::new("sleep").arg("60"), &[file]))
        };
        let start = Instant::now();
        let entry = loop {
            if let Some(r) = RUNNING.lock().unwrap().iter().find(|r| mine(r)) {
                break r.clone();
            }
            assert!(start.elapsed() < Duration::from_secs(10), "no child");
            std::thread::sleep(Duration::from_millis(10));
        };
        let tmp = dir.join(format!("M.slean.{}.tmp", entry.pid));
        std::fs::write(&file, "half").unwrap();
        std::fs::write(&tmp, "half").unwrap();
        // `end` on this test's child only (`stop` would keep the registry locked).
        end(std::slice::from_ref(&entry), Duration::from_secs(2));
        let out = worker.join().unwrap().unwrap();
        assert!(!out.status.success(), "the child was not stopped");
        assert!(start.elapsed() < Duration::from_secs(30));
        assert!(!file.exists() && !tmp.exists());
        assert!(!RUNNING.lock().unwrap().iter().any(mine));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
