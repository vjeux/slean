//! spec 030 FR20: `SLEAN_BUILD_WORKERS=N`, the build's modules compiled by up to N warm
//! `slean --build-worker` processes (slean-driver's `build_worker`) instead of a new `lean` each,
//! for measuring perf-meta's unlock (A) until the daemon owns the pool. A worker starts with the
//! environment of the job it is started for and serves the jobs of that `lean` and environment
//! (a worker declines any other: the job then starts `lean`); it is replaced after
//! `SLEAN_BUILD_WORKER_JOBS` jobs (default 16), since every import a process makes stays in its
//! memory (Lean marks an imported environment persistent). A worker that fails mid-job is killed
//! and its job runs in a new `lean`.

use super::build::LeanRunner;
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::net::UnixStream;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdout, Command, Stdio};
use std::sync::{Arc, Condvar, Mutex};

/// The pool: idle workers, and how many there are in all (idle or running a job).
#[derive(Debug)]
pub struct WorkerPool {
    max: usize,
    max_jobs: usize,
    dir: PathBuf,
    state: Mutex<PoolState>,
    freed: Condvar,
}

#[derive(Debug, Default)]
struct PoolState {
    idle: Vec<Worker>,
    total: usize,
    next: usize,
}

#[derive(Debug)]
struct Worker {
    child: Child,
    /// Kept open: the worker writes a line here when it is ready, and nothing after.
    _ready: BufReader<ChildStdout>,
    conn: UnixStream,
    lean: PathBuf,
    env: Vec<(String, String)>,
    jobs: usize,
}

impl Drop for Worker {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

enum Answer {
    Ran(std::process::Output),
    Declined,
}

impl WorkerPool {
    /// The pool `SLEAN_BUILD_WORKERS` asks for, if any.
    pub fn from_env() -> Option<Arc<dyn LeanRunner>> {
        let max = std::env::var("SLEAN_BUILD_WORKERS")
            .ok()?
            .parse::<usize>()
            .ok()
            .filter(|n| *n > 0)?;
        let max_jobs = std::env::var("SLEAN_BUILD_WORKER_JOBS")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .filter(|n| *n > 0)
            .unwrap_or(16);
        let dir = std::env::temp_dir().join(format!("slean-build-workers-{}", std::process::id()));
        std::fs::create_dir_all(&dir).ok()?;
        Some(Arc::new(WorkerPool {
            max,
            max_jobs,
            dir,
            state: Mutex::new(PoolState::default()),
            freed: Condvar::new(),
        }))
    }

    /// An idle worker of this `lean` and environment, else a new one (in place of an idle
    /// worker of another when the pool is full), else the first one freed.
    fn take(&self, lean: &Path, env: &[(String, String)]) -> std::io::Result<Worker> {
        let mut st = self.state.lock().expect("pool");
        loop {
            if let Some(i) = st.idle.iter().position(|w| w.lean == lean && w.env == env) {
                return Ok(st.idle.swap_remove(i));
            }
            if st.total >= self.max
                && let Some(w) = st.idle.pop()
            {
                drop(w);
                st.total -= 1;
            }
            if st.total < self.max {
                st.total += 1;
                st.next += 1;
                let id = st.next;
                drop(st);
                let w = self.start(id, lean, env);
                if w.is_err() {
                    self.state.lock().expect("pool").total -= 1;
                    self.freed.notify_one();
                }
                return w;
            }
            st = self.freed.wait(st).expect("pool");
        }
    }

    fn start(&self, id: usize, lean: &Path, env: &[(String, String)]) -> std::io::Result<Worker> {
        let sock = self.dir.join(format!("w{id}.sock"));
        let mut cmd = Command::new(lean);
        cmd.arg("--build-worker")
            .arg(&sock)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit());
        for (k, v) in env {
            cmd.env(k, v);
        }
        let mut child = cmd.spawn()?;
        let mut ready = BufReader::new(child.stdout.take().expect("piped"));
        let mut line = String::new();
        ready.read_line(&mut line)?;
        if line.trim() != "ready" {
            let _ = child.kill();
            let _ = child.wait();
            return Err(std::io::Error::other("the worker did not start"));
        }
        let conn = UnixStream::connect(&sock)?;
        Ok(Worker {
            child,
            _ready: ready,
            conn,
            lean: lean.to_path_buf(),
            env: env.to_vec(),
            jobs: 0,
        })
    }

    fn give_back(&self, w: Worker) {
        let mut st = self.state.lock().expect("pool");
        if w.jobs >= self.max_jobs {
            drop(w);
            st.total -= 1;
        } else {
            st.idle.push(w);
        }
        drop(st);
        self.freed.notify_one();
    }

    fn discard(&self, w: Worker) {
        drop(w);
        self.state.lock().expect("pool").total -= 1;
        self.freed.notify_one();
    }
}

impl Worker {
    fn request(&mut self, args: &[String], env: &[(String, String)]) -> std::io::Result<Answer> {
        let cwd = std::env::current_dir()?;
        let job = serde_json::json!({"args": args, "env": env, "cwd": cwd});
        writeln!(self.conn, "{job}")?;
        self.conn.flush()?;
        // One byte at a time up to the newline: the bytes after it are the output's.
        let mut head = Vec::new();
        let mut byte = [0u8; 1];
        loop {
            self.conn.read_exact(&mut byte)?;
            if byte[0] == b'\n' {
                break;
            }
            head.push(byte[0]);
        }
        let head: serde_json::Value =
            serde_json::from_slice(&head).map_err(std::io::Error::other)?;
        if head.get("declined").is_some() {
            return Ok(Answer::Declined);
        }
        let len = |k: &str| head.get(k).and_then(|v| v.as_u64()).unwrap_or(0) as usize;
        let code = head.get("code").and_then(|v| v.as_u64()).unwrap_or(1) as i32;
        let mut stdout = vec![0u8; len("stdout")];
        self.conn.read_exact(&mut stdout)?;
        let mut stderr = vec![0u8; len("stderr")];
        self.conn.read_exact(&mut stderr)?;
        Ok(Answer::Ran(std::process::Output {
            status: std::process::ExitStatus::from_raw((code & 0xff) << 8),
            stdout,
            stderr,
        }))
    }
}

impl LeanRunner for WorkerPool {
    fn run(
        &self,
        lean: &Path,
        args: &[String],
        env: &[(String, String)],
    ) -> Option<std::io::Result<std::process::Output>> {
        let mut w = self.take(lean, env).ok()?;
        match w.request(args, env) {
            Ok(Answer::Ran(out)) => {
                w.jobs += 1;
                self.give_back(w);
                Some(Ok(out))
            }
            Ok(Answer::Declined) => {
                self.give_back(w);
                None
            }
            Err(_) => {
                self.discard(w);
                None
            }
        }
    }
}
