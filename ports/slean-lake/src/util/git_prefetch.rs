//! spec 031 FR63: the read-only git queries Lake makes of every Git dependency each time it loads a
//! workspace (`git remote get-url origin`, `git rev-parse --verify --end-of-options HEAD`, then `git diff
//! --exit-code HEAD`: `materializeGitRepo`), started for all of the dependencies at once when the load
//! reaches them (`materializeDeps`) rather than one after another as Lake gets to each. Lake's own query
//! then takes the answer, git's, when git ran for nothing else in that repository since the query started, nor the code of
//! another package's `lakefile.lean`; otherwise it runs git itself, as in Lake. Std only.

#![forbid(unsafe_code)]

use slean_base::asked;
use slean_base::chars::trim_ascii;
use slean_base::desks::{Kind, Later, later, rests};
use slean_base::sync::Mutex;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// `GitRepo.getRemoteUrl? "origin"`'s arguments (`captureGit?`).
pub const REMOTE_URL: &[&str] = &["remote", "get-url", "origin"];
/// `GitRepo.getHeadRevision?`'s (`captureGit?`).
pub const HEAD: &[&str] = &["rev-parse", "--verify", "--end-of-options", "HEAD"];
/// `GitRepo.hasNoDiff`'s (`testGit`).
pub const NO_DIFF: &[&str] = &["diff", "--exit-code", "HEAD"];
const QUERIES: [&[&str]; 3] = [REMOTE_URL, HEAD, NO_DIFF];

/// A query's answer, as Lake's would be: `captureProc?`'s (the trimmed output of a run that
/// succeeded) or `testProc`'s (whether it succeeded). None where git couldn't be asked ([`asked::answer`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    Captured(Option<String>),
    Tested(bool),
}

struct Started {
    generation: u64,
    epoch: u64,
    answer: Later<Option<Answer>>,
}

#[derive(Default)]
struct State {
    /// Per repository (canonical path), bumped whenever git runs in it for anything else.
    generations: HashMap<PathBuf, u64>,
    /// Bumped by what may create or change any repository ([`ran_anywhere`]).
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

/// The query with these arguments, when it is one of those started.
fn query(args: &[&str]) -> Option<&'static [&'static str]> {
    QUERIES.into_iter().find(|q| *q == args)
}

/// Starts the queries in each of `repos` that has a `.git`, all beside one another, as Lake runs them:
/// git in the repository, no standard input; the first two's output captured, `diff`'s streams discarded.
pub fn start(repos: impl IntoIterator<Item = PathBuf>) {
    for repo in repos {
        let Some(k) = key(&repo) else {
            continue;
        };
        if !repo.join(".git").exists() {
            continue;
        }
        for args in QUERIES {
            // The generation before the query starts: git running in the repository from then on
            // (even before the insertion below) leaves the answer unused.
            let (generation, epoch) =
                with_state(|s| (s.generations.get(&k).copied().unwrap_or(0), s.epoch));
            let dir = repo.clone();
            let started = Started {
                generation,
                epoch,
                // (git works while the piece only waits for it)
                answer: later(Kind::default(), move || rests(|| run(&dir, args))),
            };
            with_state(|s| s.started.insert((k.clone(), args[0]), started));
        }
    }
}

/// `args` run as Lake runs that query: what git answers. (All of the repositories' run at once here, so on a full machine some may not start.
/// Lake's own query is made then, in its turn.)
fn run(repo: &Path, args: &[&str]) -> Option<Answer> {
    let mut c = Command::new("git");
    c.args(args).current_dir(repo).stdin(Stdio::null());
    if args == NO_DIFF {
        c.stdout(Stdio::null()).stderr(Stdio::null());
        let said = asked::answer(&mut c).ok()?;
        return Some(Answer::Tested(said.status.success()));
    }
    let said = asked::answer(&mut c).ok()?;
    let out = || trim_ascii(&String::from_utf8_lossy(&said.stdout)).to_string();
    Some(Answer::Captured(said.status.success().then(out)))
}

/// The answer of the query `args` started in `repo`, when it was started, git gave one, and nothing ran git in
/// that repository (or cloned one) since; it is then forgotten, as Lake asks once.
pub fn take(repo: &Path, args: &[&str]) -> Option<Answer> {
    let which = query(args)?;
    let k = key(repo)?;
    let started = with_state(|s| {
        let st = s.started.remove(&(k.clone(), which[0]))?;
        let current = s.generations.get(&k).copied().unwrap_or(0);
        (st.generation == current && st.epoch == s.epoch).then_some(st)
    })?;
    started.answer.get()
}

/// Git runs in `repo` with `args`: unless it is one of the queries, which change nothing, what was started
/// there no longer answers.
pub fn runs_in(repo: &Path, args: &[&str]) {
    if query(args).is_none()
        && let Some(k) = key(repo)
    {
        with_state(|s| *s.generations.entry(k).or_insert(0) += 1);
    }
}

/// Something ran that may have changed any repository, or made one: `git clone`, or the code of a package's configuration.
/// Nothing started before answers.
pub fn ran_anywhere() {
    with_state(|s| s.epoch += 1);
}
