//! spec 030 FR29: the fork-server client: a native build's module jobs run their `lean` in a
//! child the fork-server forks (slean-driver's `fork_server`, `lean --slean-fork-server`), whose
//! parent read every dependency module's parts once, instead of a fresh process that opens, maps
//! and validates the closure's files again (Phase 2a v0 of the in-process `lake build`: 0.76 s of
//! a 0.98 s import of a Mathlib-dependent header was the kernel's file work).
//!
//! The server is started once per build, after the dependency packages' modules are built, with a
//! module setup listing them and their artifacts. A job it declines, or any job once it failed,
//! runs in a fresh process: the [`LeanRunner`] contract (spec 030 FR20) is the same files, output
//! and exit status either way. A job the server runs is registered with the build's children
//! (spec 031 FR22) under its own pid, so a stopped build stops it and removes its files.

use super::build::LeanRunner;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::net::UnixStream;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// A running fork-server and where its jobs' output goes.
#[derive(Debug)]
pub struct ForkServer {
    lean: PathBuf,
    lean_path: String,
    /// The server's own directory: its socket, preload file and the jobs' output files.
    dir: PathBuf,
    socket: PathBuf,
    child: Mutex<Option<std::process::Child>>,
    seq: AtomicUsize,
    /// Set once the server failed: every job then runs in a fresh process.
    broken: AtomicBool,
}

impl ForkServer {
    /// Starts the server of `lean` for `LEAN_PATH=lean_path`, preloading the modules `preload` (a
    /// module setup: `imports` and their `importArts`) lists; `None` when it did not start (its
    /// reason under `SLEAN_LOG=fork-server`).
    pub fn start(lean: &Path, lean_path: &str, preload: &serde_json::Value) -> Option<ForkServer> {
        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "slean-fork-server-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let log = |why: &str| {
            if let Some(t) = slean_config::log("fork-server") {
                t.write(&format!("fork-server: not started: {why}\n"));
            }
        };
        // The server is Linux's (slean-driver: its children's exits come from a signalfd).
        if !cfg!(target_os = "linux") {
            log("no fork-server on this platform");
            return None;
        }
        if let Err(e) = std::fs::create_dir_all(&dir) {
            log(&format!("{}: {e}", dir.display()));
            return None;
        }
        let preload_file = dir.join("preload.json");
        let socket = dir.join("socket");
        if let Err(e) = std::fs::write(&preload_file, preload.to_string()) {
            log(&format!("{}: {e}", preload_file.display()));
            let _ = std::fs::remove_dir_all(&dir);
            return None;
        }
        let started = std::time::Instant::now();
        let child = std::process::Command::new(lean)
            .arg("--slean-fork-server")
            .arg(&socket)
            .arg(&preload_file)
            .env("LEAN_PATH", lean_path)
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn();
        let mut child = match child {
            Ok(c) => c,
            Err(e) => {
                log(&format!("{}: {e}", lean.display()));
                let _ = std::fs::remove_dir_all(&dir);
                return None;
            }
        };
        // A stopped build stops the server too (spec 031 FR22); its jobs die with it.
        crate::children::register(child.id(), &[]);
        let mut line = String::new();
        let ready = child
            .stdout
            .take()
            .is_some_and(|o| BufReader::new(o).read_line(&mut line).is_ok())
            && line.starts_with("ready ");
        if !ready {
            let mut err = String::new();
            if let Some(mut e) = child.stderr.take() {
                let _ = std::io::Read::read_to_string(&mut e, &mut err);
            }
            let _ = child.kill();
            let _ = child.wait();
            crate::children::unregister(child.id());
            log(err.trim());
            let _ = std::fs::remove_dir_all(&dir);
            return None;
        }
        if let Some(t) = slean_config::log("fork-server") {
            // `ready <modules> <reads kept> <warm | cold>`: `cold` when the server walked them
            // twice, the first walk a cold one (in an image it then left)
            let field = |i: usize| line.split_whitespace().nth(i).unwrap_or("?").to_string();
            t.write(&format!(
                "fork-server: {} modules preloaded ({} reads kept) in {:.2} s by pid {}{}\n",
                field(1),
                field(2),
                started.elapsed().as_secs_f64(),
                child.id(),
                if field(3) == "cold" {
                    ", walked twice (the first walk cold)"
                } else {
                    ""
                }
            ));
        }
        Some(ForkServer {
            lean: lean.to_path_buf(),
            lean_path: lean_path.to_string(),
            dir,
            socket,
            child: Mutex::new(Some(child)),
            seq: AtomicUsize::new(0),
            broken: AtomicBool::new(false),
        })
    }

    fn fail(&self, why: &str) {
        if !self.broken.swap(true, Ordering::Relaxed)
            && let Some(t) = slean_config::log("fork-server")
        {
            t.write(&format!(
                "fork-server: jobs run in fresh processes from now: {why}\n"
            ));
        }
    }
}

impl LeanRunner for ForkServer {
    fn run(
        &self,
        lean: &Path,
        args: &[String],
        env: &[(String, String)],
    ) -> Option<std::io::Result<std::process::Output>> {
        if self.broken.load(Ordering::Relaxed) || lean != self.lean {
            return None;
        }
        // The server's environment is the build's, with its `LEAN_PATH`: a job that sets anything
        // else (`SLEAN_INTERNAL_NATIVE_IMPORTS`) runs in a fresh process.
        if env
            .iter()
            .any(|(k, v)| k != "LEAN_PATH" || *v != self.lean_path)
        {
            return None;
        }
        let n = self.seq.fetch_add(1, Ordering::Relaxed);
        let out = self.dir.join(format!("{n}.out"));
        let err = self.dir.join(format!("{n}.err"));
        // What the server walks before forking the job, so that every part its child reads was
        // read in the server, those of modules this build made included: the module's own imports
        // and the artifacts its setup lists, at its level.
        let walk = self.dir.join(format!("{n}.walk.json"));
        let walk = match walk_setup(args) {
            Some(v) if std::fs::write(&walk, v.to_string()).is_ok() => Some(walk),
            _ => None,
        };
        let mut conn = match UnixStream::connect(&self.socket) {
            Ok(c) => c,
            Err(e) => {
                self.fail(&format!("{}: {e}", self.socket.display()));
                return None;
            }
        };
        let job = serde_json::json!({
            "args": args,
            "stdout": out.display().to_string(),
            "stderr": err.display().to_string(),
            "walk": walk.as_ref().map(|w| w.display().to_string()),
        });
        if writeln!(conn, "{job}").and_then(|_| conn.flush()).is_err() {
            self.fail("the server closed the connection");
            return None;
        }
        let mut lines = BufReader::new(&conn).lines();
        let mut next =
            || -> Option<serde_json::Value> { serde_json::from_str(&lines.next()?.ok()?).ok() };
        let Some(first) = next() else {
            self.fail("the server closed the connection");
            return None;
        };
        let Some(pid) = first.get("pid").and_then(|p| p.as_u64()) else {
            match first.get("declined").and_then(|d| d.as_str()) {
                // A server that could not fork for this job (another thread alive in it for a
                // while, say) may for the next one: this job alone runs in a fresh process.
                Some(why) => {
                    if let Some(t) = slean_config::log("fork-server") {
                        t.write(&format!(
                            "fork-server: a job runs in a fresh process: {why}\n"
                        ));
                    }
                }
                None => self.fail("an unexpected answer"),
            }
            return None;
        };
        // The files `lean` writes, from its arguments: a stopped build removes them (spec 031 FR22).
        let written: Vec<PathBuf> = args
            .windows(2)
            .filter(|w| matches!(w[0].as_str(), "-o" | "-i" | "-c"))
            .map(|w| PathBuf::from(&w[1]))
            .collect();
        crate::children::register(pid as u32, &written);
        let status = next();
        crate::children::unregister(pid as u32);
        let status = match status {
            Some(v) => {
                if let Some(c) = v.get("code").and_then(|c| c.as_i64()) {
                    std::process::ExitStatus::from_raw(((c as i32) & 0xff) << 8)
                } else if let Some(s) = v.get("signal").and_then(|s| s.as_i64()) {
                    std::process::ExitStatus::from_raw(s as i32)
                } else {
                    // Forked, then not waited for: no status to give.
                    self.fail("a job's status was lost");
                    return Some(Err(std::io::Error::other("the fork-server lost a job")));
                }
            }
            None => {
                self.fail("the server died during a job");
                return Some(Err(std::io::Error::other("the fork-server died")));
            }
        };
        let stdout = std::fs::read(&out).unwrap_or_default();
        let stderr = std::fs::read(&err).unwrap_or_default();
        let _ = std::fs::remove_file(&out);
        let _ = std::fs::remove_file(&err);
        if let Some(w) = &walk {
            let _ = std::fs::remove_file(w);
        }
        Some(Ok(std::process::Output {
            status,
            stdout,
            stderr,
        }))
    }
}

/// The module setup the server walks before a job (`lean <file> … --setup <setup>`): the job's
/// setup with the imports of the file's header and whether it is a `module`.
fn walk_setup(args: &[String]) -> Option<serde_json::Value> {
    let setup = args
        .windows(2)
        .find(|w| w[0] == "--setup")
        .map(|w| PathBuf::from(&w[1]))?;
    let file = args.iter().find(|a| a.ends_with(".lean"))?;
    let header = super::header::parse_header(&std::fs::read_to_string(file).ok()?).ok()?;
    let mut v: serde_json::Value = serde_json::from_slice(&std::fs::read(setup).ok()?).ok()?;
    let imports: Vec<serde_json::Value> = header
        .imports
        .iter()
        .map(|i| {
            serde_json::json!({
                "module": i.module.to_string(),
                "importAll": i.import_all,
                "isExported": i.is_exported,
                "isMeta": i.is_meta,
            })
        })
        .collect();
    let o = v.as_object_mut()?;
    o.insert("imports".into(), serde_json::Value::Array(imports));
    o.insert("isModule".into(), serde_json::Value::Bool(header.is_module));
    Some(v)
}

impl Drop for ForkServer {
    fn drop(&mut self) {
        if let Some(mut c) = self.child.lock().unwrap_or_else(|e| e.into_inner()).take() {
            let _ = c.kill();
            let _ = c.wait();
            crate::children::unregister(c.id());
        }
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}
