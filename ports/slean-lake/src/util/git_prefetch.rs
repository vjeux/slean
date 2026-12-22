//! spec 031 FR63: the read-only git queries Lake makes of every Git dependency each time it loads a
//! workspace (`git remote get-url origin`, then `git diff --exit-code HEAD`: `materializeGitRepo`),
//! started for all of the dependencies at once when the load reaches them (`materializeDeps`)
//! rather than one after another as Lake gets to each. Lake's own query then takes the answer,
//! git's, when nothing else ran git in that repository since the query started; otherwise it runs
//! git itself, as in Lake. Std only.

#![forbid(unsafe_code)]

use slean_base::sync::Mutex;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread::JoinHandle;

/// `GitRepo.getRemoteUrl? "origin"`'s arguments (`captureGit?`).
pub const REMOTE_URL: [&str; 3] = ["remote", "get-url", "origin"];
/// `GitRepo.hasNoDiff`'s arguments (`testGit`).
pub const NO_DIFF: [&str; 3] = ["diff", "--exit-code", "HEAD"];

/// A query's answer, as Lake's would be: `captureProc?`'s (the trimmed output of a run that
/// succeeded) or `testProc`'s (whether it succeeded).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    Captured(Option<String>),
    Tested(bool),
}

struct Started {
    generation: u64,
    epoch: u64,
    answer: JoinHandle<Answer>,
}

#[derive(Default)]
struct State {
    /// Per repository (canonical path), bumped whenever git runs in it for anything else.
    generations: HashMap<PathBuf, u64>,
    /// Bumped by a git command that may create a repository (`git clone`).
    epoch: u64,
    started: HashMap<(PathBuf, &'static str), Started>,
}

static STATE: Mutex<Option<State>> = Mutex::new(None);

fn with_state<T>(f: impl FnOnce(&mut State) -> T) -> T {
    let mut s = STATE.lock().unwrap_or_else(|e| e.into_inner());
    f(s.get_or_insert_with(State::default))
}

fn key(repo: &Path) -> Option<PathBuf> {
    std::fs::canonicalize(repo).ok()
}

/// A remote URL read without git: `Some(answer)`, or `None` when git must answer (spec 031 FR65).
pub type NativeUrl = fn(&Path) -> Option<Option<String>>;

/// Starts both queries in each of `repos` that has a `.git`, each in a thread of its own, as Lake
/// runs them: git in the repository, no standard input; `get-url`'s output captured (or the URL
/// `native` reads, when it can), `diff`'s streams discarded.
pub fn start(repos: impl IntoIterator<Item = PathBuf>, native: NativeUrl) {
    for repo in repos {
        let Some(k) = key(&repo) else {
            continue;
        };
        if !repo.join(".git").exists() {
            continue;
        }
        for args in [REMOTE_URL, NO_DIFF] {
            // The generation before the query starts: git running in the repository from then on
            // (even before the insertion below) leaves the answer unused.
            let (generation, epoch) =
                with_state(|s| (s.generations.get(&k).copied().unwrap_or(0), s.epoch));
            let dir = repo.clone();
            let answer = std::thread::spawn(move || match native(&dir) {
                Some(url) if args == REMOTE_URL => Answer::Captured(url),
                _ => run(&dir, args),
            });
            let started = Started {
                generation,
                epoch,
                answer,
            };
            with_state(|s| s.started.insert((k.clone(), args[0]), started));
        }
    }
}

/// `args` run as Lake runs that query.
fn run(repo: &Path, args: [&str; 3]) -> Answer {
    let mut c = Command::new("git");
    c.args(args).current_dir(repo).stdin(Stdio::null());
    if args == REMOTE_URL {
        let out = c.stdout(Stdio::piped()).stderr(Stdio::piped()).output();
        Answer::Captured(match out {
            Ok(o) if o.status.code() == Some(0) => {
                Some(trim_ascii(&String::from_utf8_lossy(&o.stdout)).to_string())
            }
            _ => None,
        })
    } else {
        let status = c.stdout(Stdio::null()).stderr(Stdio::null()).status();
        Answer::Tested(status.is_ok_and(|s| s.code() == Some(0)))
    }
}

/// `String.trim`: leading and trailing ASCII whitespace removed.
fn trim_ascii(s: &str) -> &str {
    s.trim_matches(|c: char| matches!(c, ' ' | '\t' | '\r' | '\n'))
}

/// The answer of the query `args` started in `repo`, when it was started and nothing ran git in
/// that repository (or cloned one) since; it is then forgotten, as Lake asks once.
pub fn take(repo: &Path, args: &[&str]) -> Option<Answer> {
    let which = [REMOTE_URL, NO_DIFF].into_iter().find(|q| q[..] == *args)?;
    let k = key(repo)?;
    let started = with_state(|s| {
        let st = s.started.remove(&(k.clone(), which[0]))?;
        let current = s.generations.get(&k).copied().unwrap_or(0);
        (st.generation == current && st.epoch == s.epoch).then_some(st)
    })?;
    started.answer.join().ok()
}

/// Git runs in `repo` for something else: what was started there no longer answers.
pub fn ran_in(repo: &Path) {
    if let Some(k) = key(repo) {
        with_state(|s| *s.generations.entry(k).or_insert(0) += 1);
    }
}

/// Git runs somewhere a repository may appear (`git clone`): nothing started answers.
pub fn ran_anywhere() {
    with_state(|s| s.epoch += 1);
}
