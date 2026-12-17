//! spec 031 FR66: with `SLEAN_TUNE=lake-workers=N`, slean's `lake build` runs its modules' `lean`
//! in at most N workers (`lean --lake-worker`, slean-driver's lake_worker.rs) rather than one new
//! process each: a module's command line, directory and the variables Lake sets for it go to an
//! idle worker (or a new one, up to N; else the next to be idle) as one JSON line, and its exit
//! code and outputs come back. A worker that declines the request (its environment is not the
//! one the request needs), dies or answers what is not an answer leaves the module to `lean`
//! spawned as before. An A/B switch until the corpus decides (spec 006 DEC-8): Lake's output stays
//! the same either way. Std only.

#![forbid(unsafe_code)]

use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Condvar, Mutex};

/// What a module's `lean` did: as `IO.Process.output` reports it.
#[derive(Debug, PartialEq, Eq)]
pub struct Ran {
    pub exit: u32,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

struct Worker {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Drop for Worker {
    fn drop(&mut self) {
        // Its input closed (dropped with it) ends it; a worker dropped for an error may be stuck.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

#[derive(Default)]
struct Pool {
    /// The `lean` and environment the workers run with: the first request's.
    with: Option<(String, Vec<(String, String)>)>,
    idle: Vec<Worker>,
    started: usize,
    next_id: u64,
    /// A worker failed to start (a `lean` without `--lake-worker`, a platform without it): no
    /// more are tried, every module's `lean` is spawned.
    unavailable: bool,
}

static POOL: Mutex<Pool> = Mutex::new(Pool {
    with: None,
    idle: Vec::new(),
    started: 0,
    next_id: 0,
    unavailable: false,
});
static IDLE: Condvar = Condvar::new();

/// The number of workers `SLEAN_TUNE=lake-workers=N` asks for; `None`: no workers.
pub fn wanted() -> Option<usize> {
    slean_config::tune::<usize>("lake-workers").filter(|n| *n > 0)
}

/// `lean args` (the module's command line) with the variables `env` set, run by a worker; `None`
/// when the caller must spawn `lean` itself: no workers wanted, another `lean` or environment than
/// the pool's, or the worker declined, died or answered wrongly.
pub fn run(lean: &str, args: &[String], env: &[(&str, String)]) -> Option<Ran> {
    let n = wanted()?;
    let env: Vec<(String, String)> = env
        .iter()
        .map(|(k, v)| (k.to_string(), v.clone()))
        .collect();
    let (mut worker, id) = checkout(lean, &env, n)?;
    let cwd = std::env::current_dir().ok()?;
    let req = request(id, args, &cwd.to_string_lossy(), &env);
    match exchange(&mut worker, &req, id) {
        Exchange::Ran(ran, retire) => {
            if retire {
                drop(worker);
                lost();
            } else {
                checkin(worker);
            }
            Some(ran)
        }
        Exchange::Declined => {
            checkin(worker);
            None
        }
        Exchange::Broken => {
            lost();
            None
        }
    }
}

/// An idle worker for `lean` with `env`, a new one when fewer than `n` were started, else the next
/// to be idle; `None` when the pool runs another `lean` or environment, or the worker cannot start.
fn checkout(lean: &str, env: &[(String, String)], n: usize) -> Option<(Worker, u64)> {
    let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
    if pool.unavailable {
        return None;
    }
    match &pool.with {
        Some((l, e)) if l != lean || e != env => return None,
        Some(_) => {}
        None => pool.with = Some((lean.to_string(), env.to_vec())),
    }
    loop {
        pool.next_id += 1;
        let id = pool.next_id;
        if let Some(w) = pool.idle.pop() {
            return Some((w, id));
        }
        if pool.started < n {
            pool.started += 1;
            drop(pool);
            return match start(lean, env) {
                Some(w) => Some((w, id)),
                None => {
                    let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
                    pool.unavailable = true;
                    pool.started = pool.started.saturating_sub(1);
                    IDLE.notify_all();
                    None
                }
            };
        }
        pool = IDLE.wait(pool).unwrap_or_else(|e| e.into_inner());
    }
}

fn checkin(w: Worker) {
    let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
    pool.idle.push(w);
    IDLE.notify_one();
}

/// A worker gone: one more may start.
fn lost() {
    let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
    pool.started = pool.started.saturating_sub(1);
    IDLE.notify_one();
}

/// A new worker, once it said it is ready (its first line, `ready`, written once Lean's runtime is
/// set up: a `lean` that does not know `--lake-worker` fails instead).
fn start(lean: &str, env: &[(String, String)]) -> Option<Worker> {
    let mut child = Command::new(lean)
        .arg("--lake-worker")
        .envs(env.iter().map(|(k, v)| (k.as_str(), v.as_str())))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .ok()?;
    let stdin = child.stdin.take()?;
    let mut stdout = BufReader::new(child.stdout.take()?);
    let mut ready = String::new();
    let w = Worker {
        child,
        stdin,
        stdout: {
            if stdout.read_line(&mut ready).ok()? == 0 || ready.trim_end() != "ready" {
                return None;
            }
            stdout
        },
    };
    Some(w)
}

/// A request's line: `{"id", "argv", "cwd", "env": [[name, value], ...]}`.
pub fn request(id: u64, args: &[String], cwd: &str, env: &[(String, String)]) -> String {
    let env: Vec<[&str; 2]> = env.iter().map(|(k, v)| [k.as_str(), v.as_str()]).collect();
    serde_json::json!({"id": id, "argv": args, "cwd": cwd, "env": env}).to_string()
}

enum Exchange {
    /// What the module's `lean` did, and whether the worker ends now.
    Ran(Ran, bool),
    Declined,
    Broken,
}

fn exchange(w: &mut Worker, req: &str, id: u64) -> Exchange {
    if writeln!(w.stdin, "{req}")
        .and_then(|()| w.stdin.flush())
        .is_err()
    {
        return Exchange::Broken;
    }
    let mut line = String::new();
    if !matches!(w.stdout.read_line(&mut line), Ok(n) if n > 0) {
        return Exchange::Broken;
    }
    match answer(&line, id) {
        Some(Answer::Declined) => Exchange::Declined,
        Some(Answer::Ran {
            exit,
            stdout,
            stderr,
            retire,
        }) => {
            let mut read = |len: usize| -> Option<Vec<u8>> {
                let mut b = vec![0u8; len];
                w.stdout.read_exact(&mut b).ok()?;
                Some(b)
            };
            match (read(stdout), read(stderr)) {
                (Some(stdout), Some(stderr)) => Exchange::Ran(
                    Ran {
                        exit,
                        stdout,
                        stderr,
                    },
                    retire,
                ),
                _ => Exchange::Broken,
            }
        }
        None => Exchange::Broken,
    }
}

/// An answer's line, for the request `id`.
#[derive(Debug, PartialEq, Eq)]
pub enum Answer {
    /// The exit code, the lengths of the outputs that follow, and whether the worker ends after
    /// this answer (its memory budget is spent).
    Ran {
        exit: u32,
        stdout: usize,
        stderr: usize,
        retire: bool,
    },
    Declined,
}

/// The answer `line` gives to the request `id`; `None` for what is not one.
pub fn answer(line: &str, id: u64) -> Option<Answer> {
    let v: serde_json::Value = serde_json::from_str(line).ok()?;
    if v.get("id")?.as_u64()? != id {
        return None;
    }
    if v.get("declined").is_some() {
        return Some(Answer::Declined);
    }
    let len = |k: &str| v.get(k)?.as_u64().map(|n| n as usize);
    Some(Answer::Ran {
        exit: u32::try_from(v.get("exit")?.as_i64()?).ok()?,
        stdout: len("stdout")?,
        stderr: len("stderr")?,
        retire: v.get("retire").and_then(serde_json::Value::as_bool) == Some(true),
    })
}
