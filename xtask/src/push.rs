//! `cargo xtask push`: the only way to push to main (spec 004 FR13). It rebases on origin/main,
//! runs `cargo xtask pre-push` (built from the rebased tree), pushes HEAD to main, fetches, and
//! confirms with `git merge-base --is-ancestor HEAD origin/main`; on a rejection (main moved) it
//! rebases and tries again. It exits non-zero unless the commit is on origin/main, so a push
//! git rejected is never reported as landed.

use crate::util::repo_root;
use std::path::Path;
use std::process::Command;

pub const USAGE: &str = "  push [--tries N] [--tests]
      The lander's push to main (spec 004 FR13): rebase on origin/main and `cargo xtask
      pre-push` (--tests: with tests), then under the remote branch push-lock (a 5-minute lease
      renewed every minute, released on exit or a signal) the final step: rebase, the checks the
      incoming commits can affect, push, confirm; a rejection rebases and retries up to N times
      (default 6). Exits non-zero unless the commit landed. Needs SLEAN_PUSH_HOLDER.
";

/// What one push attempt came to.
#[derive(Debug, PartialEq)]
pub enum Attempt {
    /// The commit is on origin/main.
    Landed,
    /// Git rejected the push because main moved: rebase and try again.
    Retry,
    /// Anything else: report it.
    Failed(String),
}

/// Classifies an attempt from git push's output and whether HEAD is now on origin/main.
pub fn classify(push_output: &str, on_main: bool) -> Attempt {
    if on_main {
        return Attempt::Landed;
    }
    let rejected = [
        "[rejected]",
        "fetch first",
        "non-fast-forward",
        "[remote rejected]",
    ]
    .iter()
    .any(|m| push_output.contains(m));
    if rejected && !push_output.contains("[remote rejected]") {
        Attempt::Retry
    } else {
        Attempt::Failed(push_output.trim().to_string())
    }
}

pub(crate) fn git(dir: &Path, args: &[&str]) -> Result<(bool, String), String> {
    if let Some(r) = crate::relay::intercept(dir, args) {
        let (ok, out, err) = r?;
        return Ok((ok, out + &err));
    }
    let o = Command::new("git")
        .args(both_names(args))
        .current_dir(dir)
        .output()
        .map_err(|e| format!("git {}: {e}", crate::relay::shown(args)))?;
    Ok((
        o.status.success(),
        String::from_utf8_lossy(&o.stdout).to_string() + &String::from_utf8_lossy(&o.stderr),
    ))
}

/// spec 004 FR19: what the pre-push checks left changed in tracked files before the rebase. A
/// Cargo.lock that cargo rewrote for the branch's Cargo.toml changes is committed (the lockfile
/// follows the manifests); any other change fails the push, naming the files, since the rebase
/// would refuse the dirty tree with git's bare "You have unstaged changes" (Dec 13: tactics
/// dropped dependencies from two Cargo.toml files and bounced three times that way, with an
/// empty reason).
fn settle_build_changes(dir: &Path) -> Result<(), String> {
    let (_, status) = git(dir, &["status", "--porcelain", "--untracked-files=no"])?;
    let changed: Vec<String> = status
        .lines()
        .filter_map(|l| l.get(3..))
        .map(|f| f.trim().to_string())
        .filter(|f| !f.is_empty())
        .collect();
    if changed.is_empty() {
        return Ok(());
    }
    if changed.iter().all(|f| f == "Cargo.lock") {
        crate::lander::commit_identity(dir).map_err(|e| format!("push: {e}"))?;
        let (ok, out) = git(
            dir,
            &[
                "commit",
                "-q",
                "-m",
                "Cargo.lock follows the Cargo.toml changes (push)",
                "--",
                "Cargo.lock",
            ],
        )?;
        if !ok {
            return Err(format!(
                "push: committing the rewritten Cargo.lock failed: {out}"
            ));
        }
        eprintln!("push: cargo rewrote Cargo.lock for the branch's Cargo.toml changes: committed");
        return Ok(());
    }
    Err(format!(
        "push: pre-push failed: its checks changed tracked files the branch left stale ({}): commit the changes they make",
        changed.join(", ")
    ))
}

/// The `-c` options that authenticate a push with the GitHub CLI's token, when `gh` has one
/// (otherwise git's own credentials are used).
pub(crate) fn auth_options() -> Vec<String> {
    let Ok(o) = Command::new("gh").args(["auth", "token"]).output() else {
        return vec![];
    };
    let token = String::from_utf8_lossy(&o.stdout).trim().to_string();
    if !o.status.success() || token.is_empty() {
        return vec![];
    }
    let basic = base64(format!("x-access-token:{token}").as_bytes());
    vec![
        "-c".into(),
        "credential.helper=".into(),
        "-c".into(),
        format!("http.extraHeader=Authorization: Basic {basic}"),
        // A stalled transfer (under 1 KB/s for a minute) fails instead of hanging the caller.
        "-c".into(),
        "http.lowSpeedLimit=1000".into(),
        "-c".into(),
        "http.lowSpeedTime=60".into(),
    ]
}

fn base64(bytes: &[u8]) -> String {
    const T: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let b = [
            chunk[0],
            *chunk.get(1).unwrap_or(&0),
            *chunk.get(2).unwrap_or(&0),
        ];
        let n = (b[0] as u32) << 16 | (b[1] as u32) << 8 | b[2] as u32;
        for i in 0..4 {
            if i <= chunk.len() {
                out.push(T[(n >> (18 - 6 * i) & 63) as usize] as char);
            } else {
                out.push('=');
            }
        }
    }
    out
}

/// The locks this process holds, one per checkout (tests push from several at once): (checkout,
/// remote, auth, lock commit). Each is released by its guard, or by the signal handler when a
/// signal stops the push (a lock left behind would block every pusher until its lease ends).
type Held = (std::path::PathBuf, String, Vec<String>, String);
static HELD: std::sync::Mutex<Vec<Held>> = std::sync::Mutex::new(Vec::new());

thread_local! {
    /// A holder name for this thread's pushes, before SLEAN_PUSH_HOLDER (tests running two
    /// pushers in one process).
    static TEST_HOLDER: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// What a push holding the lock is doing (`rebase`, `retry check`, `push`): shown in the lock
/// commit (`push-lock: <holder> (step: <step>) until <t>`), so a long hold says what runs in it.
static STEP: std::sync::Mutex<String> = std::sync::Mutex::new(String::new());
/// Whether this process holds the lock while a check runs: an in-lock check is capped
/// ([`IN_LOCK_CHECK_SECS`]).
static IN_LOCK: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// The longest a check may run while the lock is held; past it the check is stopped, the lock
/// released and the check rerun outside it.
pub const IN_LOCK_CHECK_SECS: u64 = 120;
/// The error a check stopped at [`IN_LOCK_CHECK_SECS`] returns.
pub const IN_LOCK_TIMEOUT: &str = "the in-lock check ran past its cap";

fn set_step(step: &str) {
    if let Ok(mut s) = STEP.lock() {
        *s = step.to_string();
    }
}

/// ` (step: <step>)` for the lock commit, or nothing.
fn step_note() -> String {
    match STEP.lock() {
        Ok(s) if !s.is_empty() => format!(" (step: {s})"),
        _ => String::new(),
    }
}

/// Releases every lock this process holds (the signal handler).
fn release_held() {
    let held = HELD
        .lock()
        .map(|mut h| std::mem::take(&mut *h))
        .unwrap_or_default();
    for (dir, remote, auth, sha) in held {
        release(&dir, &remote, &auth, &sha);
    }
}

/// Releases the lock held for checkout `dir`, if any.
fn release_held_for(dir: &Path) {
    let held = HELD.lock().ok().and_then(|mut h| {
        let i = h.iter().position(|e| e.0 == dir)?;
        Some(h.remove(i))
    });
    if let Some((dir, remote, auth, sha)) = held {
        release(&dir, &remote, &auth, &sha);
    }
}

/// Appends a landed push's lock wait and hold times to `target/push-log.tsv` (spec 004 FR13), so
/// lock contention shows: unix time, holder, wait s, hold s, commit.
/// This push's retries, by trigger, for its summary line in the push-log (spec 004 FR13; the
/// coordinator, Dec 10: attempts and triggers were never recorded centrally).
static RETRIES: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());

/// Records a retry and its trigger.
pub(crate) fn note_retry(trigger: &str) {
    if let Ok(mut r) = RETRIES.lock() {
        r.push(trigger.to_string());
    }
}

/// The main commit the push last rebased onto, which its checks compare with (`pre-push --base`):
/// a later fetch of origin/main must not fail them (Dec 10: the check after a drift commit failed
/// with "HEAD does not contain origin/main").
static CHECK_BASE: std::sync::Mutex<String> = std::sync::Mutex::new(String::new());

fn set_check_base(base: &str) {
    if let Ok(mut b) = CHECK_BASE.lock() {
        *b = base.to_string();
    }
}

/// The retries noted so far (and clears them).
pub(crate) fn take_retries() -> Vec<String> {
    RETRIES
        .lock()
        .map(|mut r| std::mem::take(&mut *r))
        .unwrap_or_default()
}

/// The pre-push phases' seconds over this push's checks (`target/prepush-timings.txt` after each).
static PHASES: std::sync::Mutex<Vec<(String, f64)>> = std::sync::Mutex::new(Vec::new());

/// Adds one check's phase timings (`name=secs ...`; `failed=<phase>` is skipped) to [`PHASES`].
fn add_phases(line: &str) {
    let Ok(mut p) = PHASES.lock() else {
        return;
    };
    for (k, v) in line.split_whitespace().filter_map(|kv| kv.split_once('=')) {
        let Ok(s) = v.parse::<f64>() else {
            continue;
        };
        match p.iter_mut().find(|(n, _)| n == k) {
            Some(e) => e.1 += s,
            None => p.push((k.to_string(), s)),
        }
    }
}

/// The summary line of a push in the push-log: its outcome, wall time, retries by trigger, the
/// checks' phase seconds, and how stale its tree was (spec 004 FR13; the coordinator, Dec 10:
/// attempts, triggers and phase times were never recorded centrally).
pub fn summary_line(
    holder: &str,
    landed: bool,
    wall: f64,
    retries: &[String],
    phases: &[(String, f64)],
    behind: usize,
    stale_xtask: bool,
) -> String {
    let ph: Vec<String> = phases.iter().map(|(n, s)| format!("{n}={s:.0}")).collect();
    format!(
        "push-summary: {holder} {} in {wall:.0} s, {} retr{}{}; checks {}; started {behind} commit(s) behind main{}",
        if landed { "landed" } else { "failed" },
        retries.len(),
        if retries.len() == 1 { "y" } else { "ies" },
        if retries.is_empty() {
            String::new()
        } else {
            format!(" [{}]", retries.join(" | "))
        },
        if ph.is_empty() {
            "none".to_string()
        } else {
            ph.join(" ")
        },
        if stale_xtask { ", xtask stale" } else { "" }
    )
}

/// The last landed push's holder, lock wait and hold (seconds), for [`log_push_remote`].
static LAST_TIMES: std::sync::Mutex<Option<(String, f64, f64)>> = std::sync::Mutex::new(None);

/// The branch that records every landed push's lock wait and hold, one empty commit each
/// (`git log origin/push-log`): contention across all pushers, not one checkout's.
pub const PUSH_LOG_REF: &str = "refs/heads/push-log";

/// The message of a [`PUSH_LOG_REF`] commit.
pub fn push_log_message(holder: &str, waited: f64, held: f64, head: &str) -> String {
    format!("push-log: {holder} waited {waited:.0} s held {held:.0} s {head}")
}

/// Appends a landed push's wait and hold to [`PUSH_LOG_REF`] (spec 004 FR13), after the lock is
/// released; best effort: a race with another pusher's record retries, a failure is reported.
pub(crate) fn log_push_remote(
    dir: &Path,
    remote: &str,
    auth: &[String],
    holder: &str,
    waited: f64,
    held: f64,
    head: &str,
) {
    append_push_log(
        dir,
        remote,
        auth,
        &push_log_message(holder, waited, held, head),
    );
}

/// Appends one empty commit with message `msg` to [`PUSH_LOG_REF`] (a landing, a reservation).
pub(crate) fn append_push_log(dir: &Path, remote: &str, auth: &[String], msg: &str) {
    let msg = msg.to_string();
    for _ in 0..5 {
        let mut a: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
        a.extend(["ls-remote", remote, PUSH_LOG_REF]);
        let parent = git_out(dir, &a)
            .ok()
            .and_then(|o| o.split_whitespace().next().map(String::from))
            .unwrap_or_default();
        if !parent.is_empty() {
            let mut f: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
            f.extend(["fetch", "-q", remote, PUSH_LOG_REF]);
            if git_out(dir, &f).is_err() {
                continue;
            }
        }
        let mut c = vec!["commit-tree", EMPTY_TREE];
        if !parent.is_empty() {
            c.extend(["-p", &parent]);
        }
        c.extend(["-m", &msg]);
        let Ok(commit) = git_out(dir, &c) else {
            continue;
        };
        let lease = format!("--force-with-lease={PUSH_LOG_REF}:{parent}");
        let refspec = format!("{commit}:{PUSH_LOG_REF}");
        let mut p: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
        p.extend(["push", "-q", &lease, remote, &refspec]);
        if git_out(dir, &p).is_ok() {
            return;
        }
    }
    eprintln!("push: could not record the push in {PUSH_LOG_REF}");
}

fn log_push(dir: &Path, holder: &str, waited: f64, held: f64, head: &str) {
    use std::io::Write as _;
    if let Ok(mut t) = LAST_TIMES.lock() {
        *t = Some((holder.to_string(), waited, held));
    }
    let path = dir.join("target").join("push-log.tsv");
    let new = !path.exists();
    let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&path)
    else {
        return;
    };
    if new {
        let _ = writeln!(f, "# unix\tholder\twait_s\thold_s\tcommit");
    }
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    let _ = writeln!(f, "{now}\t{holder}\t{waited:.0}\t{held:.0}\t{head}");
}

/// Fetches `remote`'s main and points `refs/remotes/<remote>/main` at it (a remote without the
/// default fetch refspec moves only FETCH_HEAD: tactic-meta's origin/main stood 83 commits
/// behind, so gen-check took main's generator commits for the pusher's, Dec 10). Returns the commit.
fn fetch_main(dir: &Path, remote: &str) -> Result<String, String> {
    let (ok, out) = git(dir, &["fetch", "-q", remote, "main"])?;
    if !ok {
        return Err(format!("push: fetching {remote}/main failed:\n{out}"));
    }
    let sha = git_out(dir, &["rev-parse", "FETCH_HEAD"])?
        .trim()
        .to_string();
    git(
        dir,
        &["update-ref", &format!("refs/remotes/{remote}/main"), &sha],
    )?;
    Ok(sha)
}

/// The first words of a push the lander's union must not make ([`withdrawn`]); the lander
/// bounces no branch for it and composes again.
pub const WITHDRAWN: &str = "push: withdrawn";

/// spec 004 FR16: the branches a lander's union holds with the tips the round composed, from
/// SLEAN_LANDER_TIPS (`<holder>=<tip>`, separated by spaces); none outside the lander.
fn lander_tips(spec: &str) -> Vec<(String, String)> {
    spec.split_whitespace()
        .filter_map(|p| p.split_once('='))
        .map(|(h, t)| (h.to_string(), t.to_string()))
        .collect()
}

/// spec 004 FR16: why a lander's union must not land: a branch it holds was deleted since the
/// round fetched it (its owner withdrew it) or rewritten (its tip no longer contains the composed
/// one). A branch that only gained commits lands the composed tip and keeps the rest for the
/// next round. None while every branch still holds its composed tip.
fn withdrawn(
    dir: &Path,
    remote: &str,
    tips: &[(String, String)],
) -> Result<Option<String>, String> {
    for (holder, tip) in tips {
        let r = format!("refs/heads/land/{holder}");
        let (ok, out) = git(dir, &["ls-remote", remote, &r])?;
        if !ok {
            return Err(format!("push: listing {remote}'s {r} failed:\n{out}"));
        }
        let Some(now) = out
            .lines()
            .find(|l| l.ends_with(&r))
            .and_then(|l| l.split_whitespace().next())
        else {
            return Ok(Some(format!(
                "land/{holder} was deleted since the round fetched it"
            )));
        };
        if now == tip {
            continue;
        }
        let (ok, out) = git(dir, &["fetch", "-q", remote, &r])?;
        if !ok {
            return Err(format!("push: fetching {remote}'s {r} failed:\n{out}"));
        }
        let (contains, _) = git(dir, &["merge-base", "--is-ancestor", tip, "FETCH_HEAD"])?;
        if !contains {
            return Ok(Some(format!(
                "land/{holder} was rewritten since the round fetched it (now {})",
                &now[..now.len().min(9)]
            )));
        }
    }
    Ok(None)
}

fn rebase(dir: &Path, remote: &str) -> Result<String, String> {
    let sha = fetch_main(dir, remote)?;
    rebase_with(dir, &["rebase", &sha]).map_err(|out| {
        format!("push: rebasing on {remote}/main failed (a conflict to resolve by hand):\n{out}")
    })?;
    Ok(sha)
}

/// Runs the rebase `start` (`git pull --rebase …`, `git rebase <upstream>`) in `dir`. A
/// Cargo.lock conflict takes the upstream's lock and re-resolves the workspace's own entries
/// (spec 004 FR13), and a Markdown file where both sides only added lines at one place keeps both
/// (spec 004 FR77); any other conflict aborts the rebase: `Err` with git's output (no file is
/// generated: each is its owner's to resolve).
pub fn rebase_with(dir: &Path, start: &[&str]) -> Result<(), String> {
    rebase_collect(dir, start).map(|_| ())
}

/// [`rebase_with`], also returning the files whose conflicts it resolved (every round).
pub fn rebase_collect(dir: &Path, start: &[&str]) -> Result<Vec<String>, String> {
    let (mut ok, mut out) = git(dir, start)?;
    let mut all_files: Vec<String> = vec![];
    let mut rounds = 0;
    while !ok && rounds < 100 {
        rounds += 1;
        let names = git(dir, &["diff", "--name-only", "--diff-filter=U"])?.1;
        let conflicted: Vec<&str> = names.lines().filter(|l| !l.trim().is_empty()).collect();
        if conflicted.is_empty() {
            break;
        }
        for p in &conflicted {
            let resolved = match *p {
                "Cargo.lock" => resolve_lock(dir)?,
                p => p.ends_with(".md") && keep_both_additions(dir, p)?,
            };
            if !resolved {
                let _ = git(dir, &["rebase", "--abort"]);
                return Err(out);
            }
            all_files.push(p.to_string());
        }
        (ok, out) = git(dir, &["-c", "core.editor=true", "rebase", "--continue"])?;
    }
    if !ok {
        let _ = git(dir, &["rebase", "--abort"]);
        return Err(out);
    }
    Ok(all_files)
}

/// spec 004 FR13: a Cargo.lock conflict takes main's lock and re-resolves the workspace's own entries
/// offline (seconds; the coordinator, Dec 10). An error, the rebase aborted, when that fails.
fn resolve_lock(dir: &Path) -> Result<bool, String> {
    git(dir, &["checkout", "--ours", "--", "Cargo.lock"])?;
    let o = Command::new("cargo")
        .args(["update", "--workspace", "--offline"])
        .current_dir(dir)
        .output()
        .map_err(|e| format!("cargo update: {e}"))?;
    if !o.status.success() {
        let _ = git(dir, &["rebase", "--abort"]);
        return Err(format!(
            "push: resolving the Cargo.lock conflict (`cargo update --workspace --offline`) failed:\n{}",
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    git(dir, &["add", "--", "Cargo.lock"])?;
    println!("push: rebase conflict in Cargo.lock: main's lock, workspace entries re-resolved");
    Ok(true)
}

/// spec 004 FR77: resolves the conflicts of the Markdown file `path` when in each of them both sides
/// only added lines (a requirement, a row of a table): main's, then the branch's. Whether it did; a
/// line either side changed is left to the branch's owner.
fn keep_both_additions(dir: &Path, path: &str) -> Result<bool, String> {
    git(dir, &["checkout", "--conflict=diff3", "--", path])?;
    let file = dir.join(path);
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    let Some(both) = both_additions(&text) else {
        return Ok(false);
    };
    std::fs::write(&file, both).map_err(|e| format!("{}: {e}", file.display()))?;
    git(dir, &["add", "--", path])?;
    println!("push: rebase conflict in {path}: both sides only added lines, both kept");
    Ok(true)
}

/// The text of a file with diff3 conflict markers, each conflict replaced by its two sides; `None`
/// when one of them changes or deletes a line of the common text.
fn both_additions(text: &str) -> Option<String> {
    let mut out = String::new();
    let mut lines = text.split_inclusive('\n');
    while let Some(l) = lines.next() {
        if !l.starts_with("<<<<<<< ") {
            out.push_str(l);
            continue;
        }
        let mut ours = vec![];
        loop {
            let l = lines.next()?;
            if l.starts_with("||||||| ") {
                break;
            }
            ours.push(l);
            out.push_str(l);
        }
        if lines.next()?.trim_end() != "=======" {
            return None;
        }
        loop {
            let l = lines.next()?;
            if l.starts_with(">>>>>>> ") {
                break;
            }
            // (A line both sides added is one addition.)
            if l.trim().is_empty() || !ours.contains(&l) {
                out.push_str(l);
            }
        }
    }
    Some(out)
}

/// Pushes HEAD of the repository at `dir` to `remote`'s main until it lands or `tries` run out.
/// `check(None)` (the full pre-push) runs first, without the push lock, on the tree rebased onto
/// the current main; then, holding the lock, it rebases again and runs `check(Some(old..new))`
/// (the fast checks of what came in since; skipped when nothing did), pushes and confirms, so
/// the lock is held for a minute or two, not for a full pre-push. Returns the commit that landed.
pub fn push_until_landed(
    dir: &Path,
    remote: &str,
    tries: usize,
    auth: &[String],
    check: &dyn Fn(Option<&str>) -> Result<(), String>,
) -> Result<String, String> {
    // The full checks, outside the lock.
    let mut checked_on = rebase(dir, remote)?;
    // spec 004 FR72: an agent's commits and the lander's unions alike.
    crate::internal_names::refuse(dir, &checked_on, "HEAD", "push")?;
    if let Some(why) = crate::lander::unapproved(dir, &checked_on, "HEAD") {
        return Err(format!("push: {why}"));
    }
    set_check_base(&checked_on);
    check(None)?;
    // The push lock, for the final step only.
    // The holder (`cargo xtask push` requires SLEAN_PUSH_HOLDER; tests fall back to the pid) and
    // its machine, as a hash of the hostname (no hostname in the repository: the lock is a ref).
    let holder = format!(
        "{} [{}]",
        TEST_HOLDER
            .with(|h| h.borrow().clone())
            .or_else(|| std::env::var("SLEAN_PUSH_HOLDER").ok())
            .unwrap_or_else(|| format!("pid {}", std::process::id())),
        machine_tag()
    );
    // Takes the lock and starts renewing its lease every minute while it is held (a holder
    // killed without releasing frees the lock within LOCK_LEASE_SECS). Returns the seconds
    // waited.
    let take = || -> Result<f64, String> {
        let wait_since = std::time::Instant::now();
        let lock = acquire(dir, remote, auth, &holder, 45 * 60)?;
        HELD.lock()
            .unwrap()
            .push((dir.to_path_buf(), remote.to_string(), auth.to_vec(), lock));
        let holder = holder.clone();
        let ours = dir.to_path_buf();
        std::thread::spawn(move || {
            let held = |h: &Vec<Held>| h.iter().any(|e| e.0 == ours);
            loop {
                for _ in 0..LOCK_RENEW_SECS {
                    std::thread::sleep(std::time::Duration::from_secs(1));
                    if !HELD.lock().is_ok_and(|h| held(&h)) {
                        return;
                    }
                }
                let Ok(mut h) = HELD.lock() else { return };
                let Some((dir, remote, auth, sha)) = h.iter_mut().find(|e| e.0 == ours) else {
                    return;
                };
                match renew(dir, remote, auth, &holder, sha, LOCK_LEASE_SECS, unix_now()) {
                    Ok(new) => *sha = new,
                    Err(e) => eprintln!("push: could not renew the push lock: {e}"),
                }
            }
        });
        Ok(wait_since.elapsed().as_secs_f64())
    };
    struct Release(std::path::PathBuf);
    impl Drop for Release {
        fn drop(&mut self) {
            release_held_for(&self.0);
        }
    }
    let _release = Release(dir.to_path_buf());
    // The reservation this push takes for a slow retry (dropped when it returns).
    let reserved: std::cell::RefCell<Option<Reservation>> = std::cell::RefCell::new(None);
    let mut waited = take()?;
    let mut held_since = std::time::Instant::now();
    let mut held = true;
    // Retries that build, each run outside the lock (bounded: main can keep moving).
    let mut outside = 0;
    // Retry checks run under the lock since it was last taken: past 2, the lock is released
    // and the next retry runs outside it (spec 004 FR13).
    let mut in_lock_retries = 0;
    let mut attempt = 0;
    // Runs a retry check outside the lock (releasing it first when held).
    let run_outside = |held: &mut bool, range: &str, why: &str| -> Result<(), String> {
        eprintln!("push: {why}: releasing the push lock while the retry check runs");
        if *held {
            release_held_for(dir);
            *held = false;
        }
        set_step("");
        check(Some(range))
    };
    while attempt < tries {
        if !held {
            waited += take()?;
            held_since = std::time::Instant::now();
            held = true;
            in_lock_retries = 0;
        }
        set_step("rebase");
        settle_build_changes(dir)?;
        let fetched = fetch_main(dir, remote)?;
        rebase_with(dir, &["rebase", &fetched]).map_err(|out| {
            format!(
                "push: rebasing on {remote}/main failed (a conflict to resolve by hand):\n{out}"
            )
        })?;
        let base = git(dir, &["rev-parse", &format!("{remote}/main")])?
            .1
            .trim()
            .to_string();
        set_check_base(&base);
        if base != checked_on {
            let range = format!("{checked_on}..{base}");
            // spec 004 FR13: a retry that builds (a global file such as Cargo.lock, or related
            // crates, changed on both sides) runs outside the lock, so the other pushes land
            // meanwhile; the lock is taken again for the push (Dec 9: an in-lock rebuild after a
            // Cargo.lock change held the lock 20 minutes while main stood still).
            if outside < 6
                && let Some(why) = retry_builds(dir, &checked_on, &base)
            {
                outside += 1;
                note_retry(&format!("main moved; slow retry: {why}"));
                // spec 004 FR13: a retry that rebuilds everything (a global file) reserves the
                // lock, so the pushes arriving meanwhile wait behind it instead of landing first
                // and forcing it again; a retry checking related crates (minutes) does not.
                if reserves(&why) && reserved.borrow().is_none() {
                    match Reservation::take(dir, remote, auth, &holder) {
                        Ok(Some(r)) => {
                            eprintln!(
                                "push: reserved the push lock for this retry (a {RESERVE_LEASE_SECS} s lease renewed while it runs, at most {RESERVE_MAX_SECS} s)"
                            );
                            *reserved.borrow_mut() = Some(r);
                        }
                        // Another push's slow retry holds the reservation: this retry would be
                        // undone when that one lands. Wait behind it (taking the lock waits for
                        // the reservation), then rebase and reserve (build, Dec 10: its retry ran
                        // unreserved behind elab-do's and lost again).
                        Ok(None) => {
                            outside -= 1;
                            note_retry("waited behind another push's reservation");
                            eprintln!(
                                "push: another push reserved the lock for its slow retry: waiting for it, then this retry"
                            );
                            if held {
                                release_held_for(dir);
                                held = false;
                            }
                            continue;
                        }
                        Err(e) => {
                            eprintln!("push: reserving the lock failed ({e}); retrying unreserved")
                        }
                    }
                }
                run_outside(&mut held, &range, &format!("the retry builds ({why})"))?;
                checked_on = base;
                continue;
            }
            if in_lock_retries >= 2 {
                run_outside(
                    &mut held,
                    &range,
                    "a third retry check under the same hold of the lock",
                )?;
                checked_on = base;
                continue;
            }
            in_lock_retries += 1;
            note_retry("main moved; in-lock retry check");
            set_step("retry check");
            IN_LOCK.store(true, std::sync::atomic::Ordering::SeqCst);
            let r = check(Some(&range));
            IN_LOCK.store(false, std::sync::atomic::Ordering::SeqCst);
            match r {
                Ok(()) => {}
                // Stopped at its cap: rerun outside the lock.
                Err(e) if e.contains(IN_LOCK_TIMEOUT) => {
                    // The stopped check may have left a generator's raw output in the tree
                    // (kernel-perf, Dec 10: lean-calls' `pub mod` lines before rustfmt): the tree
                    // was clean when the push started, so put the committed files back.
                    let _ = git(dir, &["checkout", "-q", "--", "."]);
                    note_retry("in-lock check stopped at its cap");
                    run_outside(&mut held, &range, &e)?;
                    checked_on = base;
                    continue;
                }
                Err(e) => return Err(e),
            }
            checked_on = base;
        }
        // spec 004 FR16: a lander's union lands only while every branch it holds still holds
        // the tip the round composed (Dec 20: a backout its owner had deleted landed anyway).
        let tips = lander_tips(&std::env::var("SLEAN_LANDER_TIPS").unwrap_or_default());
        if let Some(why) = withdrawn(dir, remote, &tips)? {
            return Err(format!("{WITHDRAWN}: {why}; nothing was pushed"));
        }
        attempt += 1;
        set_step("push");
        let mut args: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
        args.extend(["push", remote, "HEAD:main"]);
        let (_, out) = git(dir, &args)?;
        let _ = fetch_main(dir, remote)?;
        let (on_main, _) = git(
            dir,
            &[
                "merge-base",
                "--is-ancestor",
                "HEAD",
                &format!("{remote}/main"),
            ],
        )?;
        match classify(&out, on_main) {
            Attempt::Landed => {
                set_step("");
                let (_, head) = git(dir, &["rev-parse", "--short=12", "HEAD"])?;
                let held = held_since.elapsed().as_secs_f64();
                eprintln!("push: waited {waited:.0} s for the push lock, held it {held:.0} s");
                log_push(dir, &holder, waited, held, head.trim());
                if let Some(r) = reserved.borrow().as_ref() {
                    r.landed.set(true);
                }
                return Ok(head.trim().to_string());
            }
            // Main moved under the lock: a push that didn't take it (by hand, or an old xtask).
            Attempt::Retry => {
                note_retry("main moved under the lock (a push without it)");
                eprintln!("push: attempt {attempt}: main moved, rebasing and retrying")
            }
            Attempt::Failed(why) => return Err(format!("push: git push failed:\n{why}")),
        }
    }
    Err(format!(
        "push: NOTHING LANDED: not on {remote}/main after {tries} attempts (main kept moving)"
    ))
}

/// [`push_until_landed`] on `origin` with no credentials and generators that change nothing (tests).
#[cfg(test)]
pub(crate) fn landed_for_tests(
    dir: &Path,
    tries: usize,
    check: &dyn Fn(Option<&str>) -> Result<(), String>,
) -> Result<String, String> {
    push_until_landed(dir, "origin", tries, &[], check)
}

/// This machine, for the lock's holder: 8 hex digits of an FNV-1a hash of its hostname (which
/// stays out of the repository).
pub fn machine_tag() -> String {
    let host = std::fs::read_to_string("/proc/sys/kernel/hostname").unwrap_or_default();
    let mut h: u32 = 0x811c_9dc5;
    for b in host.trim().bytes() {
        h ^= u32::from(b);
        h = h.wrapping_mul(0x0100_0193);
    }
    format!("{h:08x}")
}

/// Whether a retry that builds for `why` (a [`retry_builds`] reason) reserves the lock: a global
/// file (Cargo.lock, the toolchain), the slow retries.
pub fn reserves(why: &str) -> bool {
    why.ends_with(" changed")
}

/// Why a retry after a rebase from `old` to `new` builds (the reasons of
/// [`crate::prepush::retry_build_reason`]), or None when its checks are fast.
fn retry_builds(dir: &Path, old: &str, new: &str) -> Option<String> {
    let incoming = git_out(dir, &["diff", "--name-only", &format!("{old}..{new}")]).ok()?;
    let pushed = git_out(dir, &["diff", "--name-only", &format!("{new}..HEAD")]).ok()?;
    let graph = crate::prepush::crate_graph().ok()?;
    let inc: Vec<&str> =
        crate::prepush::without_workspace_lock(dir, old, incoming.lines().collect());
    let pushed: Vec<&str> =
        crate::prepush::without_workspace_lock(dir, old, pushed.lines().collect());
    crate::prepush::retry_build_reason(&inc, &pushed, &graph)
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    // spec 004 FR13: every push names its holder, so the lock and the push-log always say who
    // holds or held it (Dec 10: an anonymous "pid 2325502" held the lock for half an hour).
    if std::env::var("SLEAN_PUSH_HOLDER").map_or(true, |h| h.trim().is_empty()) {
        return Err(
            "push: set SLEAN_PUSH_HOLDER to your track (`SLEAN_PUSH_HOLDER=kernel cargo xtask push`): the push lock and the push-log name who holds them".into(),
        );
    }
    // spec 004 FR13: the line-keyed merge driver .gitattributes names (`merge=slean-lines`) for
    // ports.txt, calls*.txt and the canary list, registered in this checkout's config
    // so the rebases below (and the owner's own) honour deletions and edits.
    if let Err(e) = crate::merge_lines::register(&repo_root()) {
        eprintln!("push: registering the merge driver failed: {e}");
    }
    let tries = args
        .iter()
        .position(|a| a == "--tries")
        .and_then(|i| args.get(i + 1))
        .and_then(|n| n.parse().ok())
        .unwrap_or(6);
    let tests = args.iter().any(|a| a == "--tests");
    let root = repo_root();
    // A signal (Ctrl-C, a kill) releases the push lock before exiting.
    slean_oracle::process::install_signal_handlers();
    slean_oracle::process::at_signal(release_held);
    let check = |incoming: Option<&str>| -> Result<(), String> {
        // A subprocess built from the rebased tree: the checks' own code (budgets, spec
        // rules) must be the tree's, not this binary's. The first attempt runs the whole
        // pre-push; a retry after a clean rebase only what the incoming commits can affect.
        let mut a = vec!["xtask", "pre-push", "--no-fetch"];
        let base = CHECK_BASE.lock().map(|b| b.clone()).unwrap_or_default();
        if !base.is_empty() {
            a.push("--base");
            a.push(&base);
        }
        match incoming {
            None if tests => a.push("--tests"),
            None => {}
            Some(range) => {
                a.push("--retry-incoming");
                a.push(range);
            }
        }
        // Its own process group, stopped with this one by a signal (an orphaned pre-push would
        // go on building).
        let mut cmd = Command::new("cargo");
        cmd.args(&a).current_dir(&root);
        let mut child = crate::util::own_process_group(&mut cmd)
            .spawn()
            .map_err(|e| format!("cargo xtask pre-push: {e}"))?;
        let pgid = child.id() as i32;
        slean_oracle::process::track_group(pgid);
        // A check under the lock is capped (IN_LOCK_CHECK_SECS): past it its process group is
        // stopped and the caller reruns it outside the lock.
        let capped = IN_LOCK.load(std::sync::atomic::Ordering::SeqCst);
        let started = std::time::Instant::now();
        let status = loop {
            match child.try_wait() {
                Ok(Some(s)) => break Ok(s),
                Ok(None) if capped && started.elapsed().as_secs() >= IN_LOCK_CHECK_SECS => {
                    slean_oracle::process::kill_group(pgid);
                    let _ = child.wait();
                    slean_oracle::process::untrack_group(pgid);
                    return Err(format!("push: {IN_LOCK_TIMEOUT} ({IN_LOCK_CHECK_SECS} s)"));
                }
                Ok(None) => std::thread::sleep(std::time::Duration::from_millis(200)),
                Err(e) => break Err(e),
            }
        };
        slean_oracle::process::untrack_group(pgid);
        if let Ok(t) = std::fs::read_to_string(root.join("target/prepush-timings.txt")) {
            add_phases(&t);
        }
        let status = status.map_err(|e| format!("cargo xtask pre-push: {e}"))?;
        if status.success() {
            Ok(())
        } else {
            Err("push: pre-push failed; nothing was pushed".into())
        }
    };
    let auth = auth_options();
    // spec 004 FR13: one summary line per push in the push-log (outcome, retries by trigger,
    // phase seconds, staleness), so landing problems can be measured across pushers.
    let started = std::time::Instant::now();
    let _ = git_out(&root, &["fetch", "-q", "origin", "main"]);
    let behind: usize = git_out(&root, &["rev-list", "--count", "HEAD..origin/main"])
        .ok()
        .and_then(|n| n.trim().parse().ok())
        .unwrap_or(0);
    let stale_xtask = !git(
        &root,
        &["diff", "--quiet", "HEAD", "origin/main", "--", "xtask/"],
    )
    .map(|(ok, _)| ok)
    .unwrap_or(true);
    let result = push_until_landed(&root, "origin", tries, &auth, &check);
    let phases = PHASES.lock().map(|p| p.clone()).unwrap_or_default();
    append_push_log(
        &root,
        "origin",
        &auth,
        &summary_line(
            &format!(
                "{} [{}]",
                std::env::var("SLEAN_PUSH_HOLDER").unwrap_or_default(),
                machine_tag()
            ),
            result.is_ok(),
            started.elapsed().as_secs_f64(),
            &take_retries(),
            &phases,
            behind,
            stale_xtask,
        ),
    );
    let head = result?;
    println!("push: {head} is on origin/main");
    // After the lock is released: the shared record of every push's wait and hold.
    if let Some((holder, waited, held)) = LAST_TIMES.lock().ok().and_then(|mut t| t.take()) {
        log_push_remote(&root, "origin", &auth, &holder, waited, held, &head);
    }
    if let Ok(left) = std::fs::read_to_string(root.join(crate::prepush::NOT_RUN)) {
        println!("push: NOT RUN before it landed: {left}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR16: a lander's union does not land once a branch it holds was deleted or
    /// rewritten since the round fetched it; a branch that did not move, and one that only gained
    /// commits, let it land (positive controls).
    #[test]
    fn a_withdrawn_or_rewritten_branch_keeps_the_union_from_landing() {
        assert_eq!(
            lander_tips("ir=abc tactics=def"),
            vec![
                ("ir".to_string(), "abc".to_string()),
                ("tactics".to_string(), "def".to_string())
            ]
        );
        assert!(lander_tips("").is_empty());
        let base = std::env::temp_dir().join(format!("slean-withdrawn-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |dir: &Path, args: &[&str]| {
            let (ok, out) = git(dir, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
            out
        };
        let origin = base.join("origin.git");
        run(
            &base,
            &[
                "init",
                "-q",
                "--bare",
                "-b",
                "main",
                origin.to_str().unwrap(),
            ],
        );
        let a = base.join("a");
        run(
            &base,
            &["clone", "-q", origin.to_str().unwrap(), a.to_str().unwrap()],
        );
        run(&a, &["config", "user.email", "t@example.com"]);
        run(&a, &["config", "user.name", "t"]);
        let commit = |msg: &str| {
            std::fs::write(a.join("f"), msg).unwrap();
            run(&a, &["add", "f"]);
            run(&a, &["commit", "-q", "-m", msg]);
            run(&a, &["rev-parse", "HEAD"]).trim().to_string()
        };
        let one = commit("one");
        run(&a, &["push", "-q", "origin", "HEAD:refs/heads/land/x"]);
        run(&a, &["push", "-q", "origin", "HEAD:refs/heads/land/y"]);
        let tips = vec![
            ("x".to_string(), one.clone()),
            ("y".to_string(), one.clone()),
        ];
        assert_eq!(withdrawn(&a, "origin", &tips).unwrap(), None);
        // y gains a commit: the composed tip is still in it.
        commit("two");
        run(&a, &["push", "-q", "origin", "HEAD:refs/heads/land/y"]);
        assert_eq!(withdrawn(&a, "origin", &tips).unwrap(), None);
        // y is rewritten: a new root no longer holds the composed tip.
        run(&a, &["checkout", "-q", "--orphan", "rewrite"]);
        commit("one again");
        run(
            &a,
            &["push", "-q", "-f", "origin", "HEAD:refs/heads/land/y"],
        );
        let why = withdrawn(&a, "origin", &tips).unwrap().unwrap();
        assert!(why.starts_with("land/y was rewritten"), "{why}");
        // x is deleted: its owner withdrew it.
        run(&a, &["push", "-q", "origin", ":refs/heads/land/x"]);
        let why = withdrawn(&a, "origin", &tips).unwrap().unwrap();
        assert!(why.starts_with("land/x was deleted"), "{why}");
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 004 FR19: before the rebase, a Cargo.lock cargo rewrote is committed, any other
    /// changed tracked file fails the push with a pre-push failure naming it, and a clean tree
    /// passes untouched (positive control).
    #[test]
    fn build_changes_are_committed_or_named() {
        let dir = std::env::temp_dir().join(format!("slean-settle-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let run = |args: &[&str]| assert!(git(&dir, args).unwrap().0, "git {args:?}");
        run(&["init", "-q"]);
        // The commit `settle_build_changes` makes needs this repository's own identity: a CI
        // runner has no global one (`commit_identity`).
        run(&["config", "user.name", "t"]);
        run(&["config", "user.email", "t@t"]);
        std::fs::write(dir.join("Cargo.lock"), "a\n").unwrap();
        std::fs::write(dir.join("lib.rs"), "fn f() {}\n").unwrap();
        run(&["add", "."]);
        run(&[
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@t",
            "commit",
            "-q",
            "-m",
            "base",
        ]);
        assert!(settle_build_changes(&dir).is_ok());
        std::fs::write(dir.join("Cargo.lock"), "b\n").unwrap();
        settle_build_changes(&dir).unwrap();
        let (_, status) = git(&dir, &["status", "--porcelain"]).unwrap();
        assert!(status.trim().is_empty(), "{status}");
        let (_, log) = git(&dir, &["log", "--oneline"]).unwrap();
        assert!(log.contains("Cargo.lock follows"), "{log}");
        std::fs::write(dir.join("lib.rs"), "fn f() { }\n").unwrap();
        let e = settle_build_changes(&dir).unwrap_err();
        assert!(e.contains("pre-push failed") && e.contains("lib.rs"), "{e}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR13: a push lands only when the commit is on origin/main; a rejection retries;
    /// anything else fails.
    #[test]
    fn a_push_is_landed_only_when_on_origin_main() {
        assert_eq!(classify("", true), Attempt::Landed);
        assert_eq!(
            classify(" ! [rejected]        HEAD -> main (fetch first)", false),
            Attempt::Retry
        );
        assert!(matches!(
            classify("fatal: unable to access", false),
            Attempt::Failed(_)
        ));
        assert!(matches!(
            classify(" ! [remote rejected] HEAD -> main (protected)", false),
            Attempt::Failed(_)
        ));
        assert_eq!(base64(b"x-access-token:abc"), "eC1hY2Nlc3MtdG9rZW46YWJj");
    }

    /// spec 004 FR13: the longer a push has waited for the lock, the faster it polls, so the
    /// longest waiter takes a freed lock first.
    #[test]
    fn the_longest_waiter_polls_fastest() {
        assert_eq!(poll_interval_ms(0), 10_000);
        assert_eq!(poll_interval_ms(299), 10_000);
        assert_eq!(poll_interval_ms(300), 3_000);
        assert_eq!(poll_interval_ms(900), 1_000);
        assert!(poll_interval_ms(3600) < poll_interval_ms(600));
    }

    /// spec 004 FR13: two pushes in one process (tests run in parallel) each release their own
    /// lock. The held lock used to be one process-wide slot: a push that landed while another
    /// held its lock released only its own slot's content and the other's lock stayed behind
    /// (CI at 8d5aff5a: "the push lock is released after the push").
    #[test]
    fn concurrent_pushes_release_their_own_locks() {
        let base = std::env::temp_dir().join(format!("slean-push2-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |dir: &Path, args: &[&str]| {
            let (ok, out) = git(dir, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
        };
        // Two remotes, each with a pusher (b) holding one commit and a writer (a) that moves main.
        let repo = |k: &str| -> (std::path::PathBuf, std::path::PathBuf, std::path::PathBuf) {
            let origin = base.join(format!("origin{k}.git"));
            run(
                &base,
                &[
                    "init",
                    "-q",
                    "--bare",
                    "-b",
                    "main",
                    origin.to_str().unwrap(),
                ],
            );
            let clone = |name: &str| {
                let d = base.join(format!("{name}{k}"));
                run(
                    &base,
                    &["clone", "-q", origin.to_str().unwrap(), d.to_str().unwrap()],
                );
                run(&d, &["config", "user.email", "t@example.com"]);
                run(&d, &["config", "user.name", "t"]);
                d
            };
            let a = clone("a");
            std::fs::write(a.join("f"), "1").unwrap();
            run(&a, &["add", "f"]);
            run(&a, &["commit", "-q", "-m", "one"]);
            run(&a, &["push", "-q", "origin", "HEAD:main"]);
            let b = clone("b");
            std::fs::write(b.join("g"), "2").unwrap();
            run(&b, &["add", "g"]);
            run(&b, &["commit", "-q", "-m", "two"]);
            (origin, a, b)
        };
        let (_, a1, b1) = repo("1");
        let (_, _, b2) = repo("2");
        let (tx, rx) = std::sync::mpsc::channel::<()>();
        // Push 1: its first check moves main, so its retry check runs holding the lock; there it
        // waits until push 2 has landed.
        let p1 = {
            let b1 = b1.clone();
            std::thread::spawn(move || {
                landed_for_tests(&b1, 3, &|incoming| {
                    if incoming.is_none() {
                        std::fs::write(a1.join("h"), "3").unwrap();
                        let ok = |args: &[&str]| assert!(git(&a1, args).unwrap().0, "{args:?}");
                        ok(&["add", "h"]);
                        ok(&["commit", "-q", "-m", "three"]);
                        ok(&["push", "-q", "origin", "HEAD:main"]);
                    } else {
                        rx.recv().unwrap();
                    }
                    Ok(())
                })
            })
        };
        // Push 2 starts once push 1 holds its lock, lands, then lets push 1 finish.
        let t0 = std::time::Instant::now();
        while read_lock(&b1, "origin", &[]).unwrap().is_none() {
            assert!(t0.elapsed().as_secs() < 60, "push 1 never took its lock");
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        landed_for_tests(&b2, 3, &|_| Ok(())).unwrap();
        tx.send(()).unwrap();
        p1.join().unwrap().unwrap();
        assert!(
            read_lock(&b1, "origin", &[]).unwrap().is_none(),
            "push 1's lock is released"
        );
        assert!(
            read_lock(&b2, "origin", &[]).unwrap().is_none(),
            "push 2's lock is released"
        );
    }

    /// spec 004 FR13: a conflict in generated files only, met by the rebase under the lock, is
    /// spec 004 FR13: a pre-push failing only on generated drift (the regenerated files left in
    /// spec 004 FR13: a clone whose remote lacks the default fetch refspec (only FETCH_HEAD moves
    /// on a fetch) still rebases onto, checks against and confirms on the current main.
    #[test]
    fn a_remote_without_a_fetch_refspec_still_lands() {
        let base = std::env::temp_dir().join(format!("slean-push-refspec-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |dir: &Path, args: &[&str]| {
            let (ok, out) = git(dir, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
        };
        let origin = base.join("origin.git");
        run(
            &base,
            &[
                "init",
                "-q",
                "--bare",
                "-b",
                "main",
                origin.to_str().unwrap(),
            ],
        );
        let clone = |name: &str| {
            let d = base.join(name);
            run(
                &base,
                &["clone", "-q", origin.to_str().unwrap(), d.to_str().unwrap()],
            );
            run(&d, &["config", "user.email", "t@example.com"]);
            run(&d, &["config", "user.name", "t"]);
            d
        };
        let a = clone("a");
        std::fs::write(a.join("one.txt"), "1").unwrap();
        run(&a, &["add", "-A"]);
        run(&a, &["commit", "-q", "-m", "one"]);
        run(&a, &["push", "-q", "origin", "HEAD:main"]);
        let b = clone("b");
        run(&b, &["config", "--unset-all", "remote.origin.fetch"]);
        // main moves on after b cloned: b's origin/main is stale from now on.
        std::fs::write(a.join("two.txt"), "2").unwrap();
        run(&a, &["add", "-A"]);
        run(&a, &["commit", "-q", "-m", "two"]);
        run(&a, &["push", "-q", "origin", "HEAD:main"]);
        std::fs::write(b.join("b.txt"), "b").unwrap();
        run(&b, &["add", "-A"]);
        run(&b, &["commit", "-q", "-m", "b"]);
        let head = landed_for_tests(&b, 3, &|_| Ok(())).unwrap();
        assert!(!head.is_empty());
        let (_, log) = git(&b, &["log", "--format=%s", "origin/main"]).unwrap();
        assert_eq!(log.lines().collect::<Vec<_>>(), vec!["b", "two", "one"]);
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 004 FR13: a retry that builds (here Cargo.lock came in) runs outside the push lock,
    /// The order two pushes land in when one (b) runs a rebuilding retry outside the lock and
    /// another (c) arrives meanwhile; `drop_reservation` deletes b's reservation first (the
    /// positive control).
    fn reservation_order(tag: &str, drop_reservation: bool) -> Vec<String> {
        let base =
            std::env::temp_dir().join(format!("slean-push-res-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |dir: &Path, args: &[&str]| {
            let (ok, out) = git(dir, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
        };
        let origin = base.join("origin.git");
        run(
            &base,
            &[
                "init",
                "-q",
                "--bare",
                "-b",
                "main",
                origin.to_str().unwrap(),
            ],
        );
        let clone = |name: &str| {
            let d = base.join(name);
            run(
                &base,
                &["clone", "-q", origin.to_str().unwrap(), d.to_str().unwrap()],
            );
            run(&d, &["config", "user.email", "t@example.com"]);
            run(&d, &["config", "user.name", "t"]);
            d
        };
        let a = clone("a");
        std::fs::write(a.join("f"), "1").unwrap();
        run(&a, &["add", "f"]);
        run(&a, &["commit", "-q", "-m", "one"]);
        run(&a, &["push", "-q", "origin", "HEAD:main"]);
        let b = clone("b");
        std::fs::write(b.join("h"), "3").unwrap();
        run(&b, &["add", "h"]);
        run(&b, &["commit", "-q", "-m", "b"]);
        let c = clone("c");
        std::fs::write(c.join("k"), "4").unwrap();
        run(&c, &["add", "k"]);
        run(&c, &["commit", "-q", "-m", "c"]);
        TEST_HOLDER.with(|h| *h.borrow_mut() = Some("pusher b".into()));
        let other: std::cell::RefCell<Option<std::thread::JoinHandle<()>>> = Default::default();
        landed_for_tests(&b, 3, &|incoming| {
            match incoming {
                // While b's full pre-push runs, a lands a Cargo.lock change: b's retry rebuilds.
                None => {
                    std::fs::write(a.join("Cargo.lock"), "lock").unwrap();
                    run(&a, &["add", "Cargo.lock"]);
                    run(&a, &["commit", "-q", "-m", "lock"]);
                    run(&a, &["push", "-q", "origin", "HEAD:main"]);
                }
                // During b's rebuilding retry (outside the lock), c pushes.
                Some(_) => {
                    if drop_reservation {
                        run(&b, &["push", "-q", "origin", &format!(":{RESERVE_REF}")]);
                    }
                    let c = c.clone();
                    *other.borrow_mut() = Some(std::thread::spawn(move || {
                        TEST_HOLDER.with(|h| *h.borrow_mut() = Some("pusher c".into()));
                        landed_for_tests(&c, 3, &|_| Ok(())).unwrap();
                    }));
                    std::thread::sleep(std::time::Duration::from_secs(4));
                }
            }
            Ok(())
        })
        .unwrap();
        other.into_inner().unwrap().join().unwrap();
        run(&b, &["fetch", "-q", "origin"]);
        let (_, log) = git(&b, &["log", "--format=%s", "origin/main"]).unwrap();
        let order = log.lines().map(String::from).collect();
        assert!(
            read_reservation(&b, "origin", &[], unix_now())
                .unwrap()
                .is_none(),
            "dropped"
        );
        let _ = std::fs::remove_dir_all(&base);
        order
    }

    /// spec 004 FR13: an in-lock check stopped at its cap leaves the tree as committed for the
    /// retry outside the lock (kernel-perf, Dec 10: a stopped regeneration's raw output failed the
    /// retry with uncommitted changes).
    #[test]
    fn a_stopped_in_lock_check_restores_the_tree() {
        let base = std::env::temp_dir().join(format!("slean-push-stopped-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |dir: &Path, args: &[&str]| {
            let (ok, out) = git(dir, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
        };
        let origin = base.join("origin.git");
        run(
            &base,
            &[
                "init",
                "-q",
                "--bare",
                "-b",
                "main",
                origin.to_str().unwrap(),
            ],
        );
        let clone = |name: &str| {
            let d = base.join(name);
            run(
                &base,
                &["clone", "-q", origin.to_str().unwrap(), d.to_str().unwrap()],
            );
            run(&d, &["config", "user.email", "t@example.com"]);
            run(&d, &["config", "user.name", "t"]);
            d
        };
        let a = clone("a");
        std::fs::write(a.join("f"), "1").unwrap();
        run(&a, &["add", "f"]);
        run(&a, &["commit", "-q", "-m", "one"]);
        run(&a, &["push", "-q", "origin", "HEAD:main"]);
        let b = clone("b");
        std::fs::write(b.join("h"), "3").unwrap();
        run(&b, &["add", "h"]);
        run(&b, &["commit", "-q", "-m", "b"]);
        let calls = std::cell::Cell::new(0);
        let clean_outside: std::cell::RefCell<Vec<bool>> = Default::default();
        landed_for_tests(&b, 3, &|incoming| {
            match incoming {
                None => {
                    std::fs::write(a.join("g"), "light").unwrap();
                    run(&a, &["add", "g"]);
                    run(&a, &["commit", "-q", "-m", "light"]);
                    run(&a, &["push", "-q", "origin", "HEAD:main"]);
                }
                Some(_) => {
                    calls.set(calls.get() + 1);
                    if calls.get() == 1 {
                        // The in-lock check: a generator wrote raw output, then the cap stopped it.
                        std::fs::write(b.join("h"), "raw generator output").unwrap();
                        return Err(format!("push: {IN_LOCK_TIMEOUT} (120 s)"));
                    }
                    let status =
                        git_out(&b, &["status", "--porcelain", "--untracked-files=no"]).unwrap();
                    clean_outside.borrow_mut().push(status.is_empty());
                }
            }
            Ok(())
        })
        .unwrap();
        assert_eq!(clean_outside.into_inner(), vec![true]);
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 004 FR13: only a push whose own diff changes generator code or tables, or a global
    /// A scratch repository whose `main` and `feature` each changed `spec.md` (from `base`) their own
    /// way, on `feature`.
    fn two_versions(name: &str, base: &str, main: &str, feature: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("slean-push-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let run = |args: &[&str]| {
            let (ok, out) = git(&dir, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
        };
        run(&["init", "-q", "-b", "main"]);
        run(&["config", "user.email", "t@example.com"]);
        run(&["config", "user.name", "t"]);
        for (branch, text) in [("main", base), ("feature", feature), ("main", main)] {
            if branch == "feature" {
                run(&["checkout", "-q", "-b", "feature"]);
            } else if text == main {
                run(&["checkout", "-q", "main"]);
            }
            std::fs::write(dir.join("spec.md"), text).unwrap();
            run(&["add", "-A"]);
            run(&["commit", "-q", "-m", branch]);
        }
        run(&["checkout", "-q", "feature"]);
        dir
    }

    /// spec 004 FR77: main and a branch that each added a requirement and its row at one place of a
    /// spec both land, main's first, in both places.
    #[test]
    fn two_additions_to_a_document_both_land() {
        let of = |r: &str, t: &str| format!("- FR1\n{r}\n| FR1 | a |\n{t}\nend\n");
        let dir = two_versions(
            "additions",
            &of("", ""),
            &of("- FR2\n- FR3\n", "| FR2 | b |\n"),
            &of("- FR4\n", "| FR4 | d |\n"),
        );
        let resolved = super::rebase_collect(&dir, &["rebase", "main"]).unwrap();
        assert_eq!(resolved, ["spec.md"]);
        assert_eq!(
            std::fs::read_to_string(dir.join("spec.md")).unwrap(),
            of("- FR2\n- FR3\n- FR4\n", "| FR2 | b |\n| FR4 | d |\n")
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR77: a line both sides changed, or one side changed beside the other's addition,
    /// stops the rebase, the branch as it was.
    #[test]
    fn a_changed_line_stays_a_conflict() {
        for (name, main, feature) in [
            ("changed", "a\nmain\nc\n", "a\nfeature\nc\n"),
            ("beside", "a\nb\nadded\nc\n", "a\nchanged\nc\n"),
        ] {
            let dir = two_versions(name, "a\nb\nc\n", main, feature);
            assert!(
                super::rebase_collect(&dir, &["rebase", "main"]).is_err(),
                "{name}"
            );
            assert_eq!(
                std::fs::read_to_string(dir.join("spec.md")).unwrap(),
                feature
            );
            let (_, status) = git(&dir, &["status", "--porcelain=v1", "--branch"]).unwrap();
            assert_eq!(status.trim(), "## feature", "{name}");
            let _ = std::fs::remove_dir_all(&dir);
        }
        let conflict = "<<<<<<< main\nx\n||||||| base\n=======\ny\n>>>>>>> branch\n";
        assert_eq!(super::both_additions(conflict).as_deref(), Some("x\ny\n"));
        assert_eq!(
            super::both_additions(&conflict.replace("base\n", "base\nold\n")),
            None
        );
        assert_eq!(
            super::both_additions("no conflict\n").as_deref(),
            Some("no conflict\n")
        );
    }

    /// spec 004 FR13: a Cargo.lock conflict in a rebase takes main's lock and re-resolves the
    /// workspace's entries offline; both sides' new crates are in the result.
    #[test]
    fn a_cargo_lock_conflict_is_resolved_offline() {
        let base = std::env::temp_dir().join(format!("slean-push-lock-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |args: &[&str]| {
            let (ok, out) = git(&base, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
        };
        let krate = |name: &str| {
            let d = crate::util::crate_dir(&base, name);
            std::fs::create_dir_all(d.join("src")).unwrap();
            std::fs::write(
                d.join("Cargo.toml"),
                format!("[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2021\"\n"),
            )
            .unwrap();
            std::fs::write(d.join("src/lib.rs"), "").unwrap();
        };
        let lock = || {
            let o = Command::new("cargo")
                .args(["generate-lockfile", "--offline"])
                .current_dir(&base)
                .output()
                .unwrap();
            assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        };
        run(&["init", "-q", "-b", "main"]);
        run(&["config", "user.email", "t@example.com"]);
        run(&["config", "user.name", "t"]);
        std::fs::write(
            base.join("Cargo.toml"),
            "[workspace]\nmembers = [\"crates/*\"]\nresolver = \"2\"\n",
        )
        .unwrap();
        std::fs::write(base.join(".gitignore"), "target/\n").unwrap();
        krate("aa");
        krate("mm");
        lock();
        run(&["add", "-A"]);
        run(&["commit", "-q", "-m", "base"]);
        run(&["checkout", "-q", "-b", "feature"]);
        krate("ff");
        lock();
        run(&["add", "-A"]);
        run(&["commit", "-q", "-m", "feature crate"]);
        run(&["checkout", "-q", "main"]);
        krate("gg");
        lock();
        run(&["add", "-A"]);
        run(&["commit", "-q", "-m", "main crate"]);
        run(&["checkout", "-q", "feature"]);
        let files = rebase_collect(&base, &["rebase", "main"]).unwrap();
        assert_eq!(files, vec!["Cargo.lock".to_string()]);
        let lock_text = std::fs::read_to_string(base.join("Cargo.lock")).unwrap();
        assert!(lock_text.contains("name = \"ff\"") && lock_text.contains("name = \"gg\""));
        assert!(!lock_text.contains("<<<<<<<"));
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 004 FR13: a Cargo.lock's external dependencies are its packages with a source.
    #[test]
    fn lock_dependencies_are_the_sourced_packages() {
        let lock = "[[package]]\nname = \"aa\"\nversion = \"0.0.0\"\n\n[[package]]\nname = \"serde\"\nversion = \"1.0.200\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n";
        let deps = crate::prepush::lock_deps(lock);
        assert_eq!(
            deps.into_iter().collect::<Vec<_>>(),
            vec![("serde".to_string(), "1.0.200".to_string())]
        );
    }

    /// spec 004 FR13: a slow retry, for a global file, reserves the lock; one for related crates
    /// does not.
    #[test]
    fn only_slow_retries_reserve_the_lock() {
        assert!(reserves("Cargo.lock changed"));
        assert!(!reserves(
            "ports/lean-types (incoming) and xtask (pushed) are related"
        ));
    }

    /// spec 004 FR13: a slow retry that finds another push's reservation waits behind it instead
    /// of running unreserved, then reserves the lock itself and lands; the reservation is a
    /// renewable lease, dropped when the push returns (build, Dec 10).
    #[test]
    fn a_slow_retry_queues_behind_another_reservation() {
        let base = std::env::temp_dir().join(format!("slean-push-queue-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |dir: &Path, args: &[&str]| {
            let (ok, out) = git(dir, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
        };
        let origin = base.join("origin.git");
        run(
            &base,
            &[
                "init",
                "-q",
                "--bare",
                "-b",
                "main",
                origin.to_str().unwrap(),
            ],
        );
        let clone = |name: &str| {
            let d = base.join(name);
            run(
                &base,
                &["clone", "-q", origin.to_str().unwrap(), d.to_str().unwrap()],
            );
            run(&d, &["config", "user.email", "t@example.com"]);
            run(&d, &["config", "user.name", "t"]);
            d
        };
        let a = clone("a");
        std::fs::write(a.join("f"), "1").unwrap();
        run(&a, &["add", "f"]);
        run(&a, &["commit", "-q", "-m", "one"]);
        run(&a, &["push", "-q", "origin", "HEAD:main"]);
        let b = clone("b");
        std::fs::write(b.join("h"), "3").unwrap();
        run(&b, &["add", "h"]);
        run(&b, &["commit", "-q", "-m", "b"]);
        TEST_HOLDER.with(|h| *h.borrow_mut() = Some("pusher b".into()));
        let other_until: std::cell::Cell<u64> = std::cell::Cell::new(0);
        let retries = std::cell::Cell::new(0);
        let reserved_in_retry: std::cell::RefCell<Vec<Option<String>>> = Default::default();
        let land = |file: &str, msg: &str| {
            std::fs::write(a.join(file), msg).unwrap();
            run(&a, &["add", file]);
            run(&a, &["commit", "-q", "-m", msg]);
            run(&a, &["push", "-q", "origin", "HEAD:main"]);
        };
        landed_for_tests(&b, 3, &|incoming| {
            match incoming {
                // During b's full check, a lands an unrelated change: b's first retry is fast,
                // under the lock.
                None => land("g", "light"),
                Some(_) => {
                    retries.set(retries.get() + 1);
                    if retries.get() == 1 {
                        // During that retry, a lands a Cargo.lock change (b's next retry is
                        // slow) and another push reserves the lock for 8 s.
                        land("Cargo.lock", "lock");
                        other_until.set(unix_now() + 8);
                        reserve(&a, "origin", &[], "pusher x", other_until.get())
                            .unwrap()
                            .unwrap();
                    } else {
                        reserved_in_retry.borrow_mut().push(
                            read_reservation(&b, "origin", &[], unix_now())
                                .unwrap()
                                .map(|r| r.0),
                        );
                    }
                }
            }
            Ok(())
        })
        .unwrap();
        assert!(
            unix_now() >= other_until.get(),
            "b waited for the other reservation"
        );
        assert_eq!(
            reserved_in_retry.into_inner(),
            vec![Some(format!("pusher b [{}]", machine_tag()))],
            "b's retry ran once, under its own reservation"
        );
        assert!(
            read_reservation(&b, "origin", &[], unix_now())
                .unwrap()
                .is_none(),
            "dropped"
        );
        let _ = std::fs::remove_dir_all(&base);
    }

    /// lands after it, not before (positive control: with the reservation deleted, it lands
    /// first).
    #[test]
    fn a_rebuilding_retry_reserves_the_lock() {
        assert_eq!(
            reservation_order("on", false),
            vec!["c", "b", "lock", "one"]
        );
        assert_eq!(
            reservation_order("off", true),
            vec!["b", "c", "lock", "one"]
        );
    }

    /// so other pushes land meanwhile; the lock is taken again for the push.
    #[test]
    fn a_retry_that_builds_runs_outside_the_lock() {
        let base = std::env::temp_dir().join(format!("slean-push-out-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |dir: &Path, args: &[&str]| {
            let (ok, out) = git(dir, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
        };
        let origin = base.join("origin.git");
        run(
            &base,
            &[
                "init",
                "-q",
                "--bare",
                "-b",
                "main",
                origin.to_str().unwrap(),
            ],
        );
        let clone = |name: &str| {
            let d = base.join(name);
            run(
                &base,
                &["clone", "-q", origin.to_str().unwrap(), d.to_str().unwrap()],
            );
            run(&d, &["config", "user.email", "t@example.com"]);
            run(&d, &["config", "user.name", "t"]);
            d
        };
        let a = clone("a");
        std::fs::write(a.join("f"), "1").unwrap();
        run(&a, &["add", "f"]);
        run(&a, &["commit", "-q", "-m", "one"]);
        run(&a, &["push", "-q", "origin", "HEAD:main"]);
        let b = clone("b");
        std::fs::write(b.join("h"), "3").unwrap();
        run(&b, &["add", "h"]);
        run(&b, &["commit", "-q", "-m", "three"]);
        let lock_free_in_retry: std::cell::RefCell<Vec<bool>> = Default::default();
        let head = landed_for_tests(&b, 3, &|incoming| {
            match incoming {
                // While the full pre-push runs, a lands a Cargo.lock change.
                None => {
                    std::fs::write(a.join("Cargo.lock"), "lock").unwrap();
                    run(&a, &["add", "Cargo.lock"]);
                    run(&a, &["commit", "-q", "-m", "lock"]);
                    run(&a, &["push", "-q", "origin", "HEAD:main"]);
                }
                Some(_) => lock_free_in_retry
                    .borrow_mut()
                    .push(read_lock(&b, "origin", &[]).unwrap().is_none()),
            }
            Ok(())
        })
        .unwrap();
        assert!(!head.is_empty());
        assert_eq!(
            lock_free_in_retry.into_inner(),
            vec![true],
            "the retry ran once, without the lock"
        );
        let (on, _) = git(&b, &["merge-base", "--is-ancestor", "HEAD", "origin/main"]).unwrap();
        assert!(on);
        assert!(read_lock(&b, "origin", &[]).unwrap().is_none());
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 004 FR13: with a local remote that moves under it, the push rebases, retries and
    /// lands; the result is confirmed on the remote's main.
    #[test]
    fn a_rejected_push_rebases_and_lands() {
        let base = std::env::temp_dir().join(format!("slean-push-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |dir: &Path, args: &[&str]| {
            let (ok, out) = git(dir, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
        };
        let origin = base.join("origin.git");
        run(
            &base,
            &[
                "init",
                "-q",
                "--bare",
                "-b",
                "main",
                origin.to_str().unwrap(),
            ],
        );
        let clone = |name: &str| {
            let d = base.join(name);
            run(
                &base,
                &["clone", "-q", origin.to_str().unwrap(), d.to_str().unwrap()],
            );
            run(&d, &["config", "user.email", "t@example.com"]);
            run(&d, &["config", "user.name", "t"]);
            d
        };
        let a = clone("a");
        std::fs::write(a.join("f"), "1").unwrap();
        run(&a, &["add", "f"]);
        run(&a, &["commit", "-q", "-m", "one"]);
        run(&a, &["push", "-q", "origin", "HEAD:main"]);
        let b = clone("b");
        // a moves main; b's first push is rejected, then it rebases and lands.
        std::fs::write(a.join("g"), "2").unwrap();
        run(&a, &["add", "g"]);
        run(&a, &["commit", "-q", "-m", "two"]);
        run(&a, &["push", "-q", "origin", "HEAD:main"]);
        std::fs::write(b.join("h"), "3").unwrap();
        run(&b, &["add", "h"]);
        run(&b, &["commit", "-q", "-m", "three"]);
        // The full pre-push runs (without the lock) while a moves main again; holding the lock,
        // the push rebases and checks only what came in since (Some(range)), then lands.
        let calls: std::cell::RefCell<Vec<Option<String>>> = Default::default();
        let head = landed_for_tests(&b, 3, &|incoming| {
            if calls.borrow().is_empty() {
                std::fs::write(a.join("j"), "5").unwrap();
                run(&a, &["add", "j"]);
                run(&a, &["commit", "-q", "-m", "five"]);
                run(&a, &["push", "-q", "origin", "HEAD:main"]);
            }
            calls.borrow_mut().push(incoming.map(String::from));
            Ok(())
        })
        .unwrap();
        assert!(!head.is_empty());
        let (on, _) = git(&b, &["merge-base", "--is-ancestor", "HEAD", "origin/main"]).unwrap();
        assert!(on);
        let calls = calls.into_inner();
        assert_eq!(calls.len(), 2, "{calls:?}");
        assert!(
            calls[0].is_none(),
            "the first attempt runs the full pre-push"
        );
        let range = calls[1].clone().expect("the retry names what came in");
        let (_, log) = git(&b, &["log", "--format=%s", &range]).unwrap();
        assert_eq!(log.trim(), "five");
        assert!(
            read_lock(&b, "origin", &[]).unwrap().is_none(),
            "the push lock is released after the push"
        );
        // A failing check pushes nothing.
        std::fs::write(b.join("i"), "4").unwrap();
        run(&b, &["add", "i"]);
        run(&b, &["commit", "-q", "-m", "four"]);
        assert!(landed_for_tests(&b, 3, &|_| Err("no".into())).is_err());
        let (on, _) = git(&b, &["merge-base", "--is-ancestor", "HEAD", "origin/main"]).unwrap();
        assert!(!on);
        let _ = std::fs::remove_dir_all(&base);
    }
}

/// The remote branch that serializes `cargo xtask push` (spec 004 FR13): a pusher holds it
/// from its rebase to its confirmed push, so cooperating pushers don't keep invalidating each
/// other's checks. Its value is an empty commit saying who holds it and until when (a lease: a
/// holder that dies blocks nobody for longer).
pub const LOCK_REF: &str = "refs/heads/push-lock";
/// A lock's lease: its holder renews it every [`LOCK_RENEW_SECS`] while it holds it, so a holder
/// killed without releasing it (a timeout, SIGKILL) frees it within this time.
pub const LOCK_LEASE_SECS: u64 = 5 * 60;
/// How often a holder renews its lease.
pub const LOCK_RENEW_SECS: u64 = 60;
/// Git's empty tree, which every repository has.
pub(crate) const EMPTY_TREE: &str = "4b825dc642cb6eb9a060e54bf8d69288fbee4904";

/// `args` for git, a `diff` or `log` naming a renamed file by both its names (spec 004 FR19), code moved
/// to a documentation name being code taken out, and each name as it is, not quoted: a letter beyond
/// ASCII would hide how it ends.
pub(crate) fn both_names<'a>(args: &[&'a str]) -> Vec<&'a str> {
    let mut args = args.to_vec();
    if matches!(args.first(), Some(&"diff" | &"log")) {
        args.insert(1, "--no-renames");
        args.splice(0..0, ["-c", "core.quotePath=false"]);
    }
    args
}

pub(crate) fn git_out(dir: &Path, args: &[&str]) -> Result<String, String> {
    if let Some(r) = crate::relay::intercept(dir, args) {
        let (ok, out, err) = r?;
        if !ok {
            return Err(format!("git {}: {}", crate::relay::shown(args), err.trim()));
        }
        return Ok(out.trim().to_string());
    }
    let o = Command::new("git")
        .args(both_names(args))
        .current_dir(dir)
        .output()
        .map_err(|e| format!("git {}: {e}", crate::relay::shown(args)))?;
    if !o.status.success() {
        return Err(format!(
            "git {}: {}",
            crate::relay::shown(args),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
}

/// Who holds the push lock, when someone does: (holder, lease end in unix seconds, commit).
pub fn read_lock(
    dir: &Path,
    remote: &str,
    auth: &[String],
) -> Result<Option<(String, u64, String)>, String> {
    let mut a: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    a.extend(["ls-remote", remote, LOCK_REF]);
    let out = git_out(dir, &a)?;
    let Some(sha) = out.split_whitespace().next() else {
        return Ok(None);
    };
    // The lock commit itself, unless we already have it. Released between the two reads, the
    // ref is gone: the lock is free.
    if git_out(dir, &["cat-file", "-e", sha]).is_err() {
        let mut f: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
        f.extend(["fetch", "-q", remote, LOCK_REF]);
        if let Err(e) = git_out(dir, &f) {
            let again = git_out(dir, &a)?;
            if again.trim().is_empty() {
                return Ok(None);
            }
            return Err(e);
        }
    }
    let msg = git_out(dir, &["log", "-1", "--format=%B", sha])?;
    Ok(Some(parse_lock_message(&msg, sha)))
}

/// an unreadable one counts as expired.
pub fn parse_lock_message(msg: &str, sha: &str) -> (String, u64, String) {
    let body = msg.trim().strip_prefix("push-lock: ").unwrap_or("");
    match body.rsplit_once(" until ") {
        Some((holder, until)) => (
            // The holder without its current step (` (step: ...)`, [`lock_step`]).
            holder
                .rsplit_once(" (step: ")
                .map_or(holder, |(h, _)| h)
                .to_string(),
            until.trim().parse().unwrap_or(0),
            sha.to_string(),
        ),
        None => ("an unreadable lock".to_string(), 0, sha.to_string()),
    }
}

/// Takes the push lock for `lease` seconds from `now` if it is free or its lease ended; returns
/// the lock commit (to release), or who holds it.
pub fn try_acquire(
    dir: &Path,
    remote: &str,
    auth: &[String],
    holder: &str,
    lease: u64,
    now: u64,
) -> Result<Result<String, (String, u64)>, String> {
    let expected = match read_lock(dir, remote, auth)? {
        None => String::new(),
        Some((_, until, sha)) if until < now => sha,
        Some((who, until, _)) => return Ok(Err((who, until))),
    };
    let msg = format!("push-lock: {holder}{} until {}", step_note(), now + lease);
    let commit = git_out(dir, &["commit-tree", EMPTY_TREE, "-m", &msg])?;
    let lease_arg = format!("--force-with-lease={LOCK_REF}:{expected}");
    let refspec = format!("{commit}:{LOCK_REF}");
    let mut a: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    a.extend(["push", "-q", &lease_arg, remote, &refspec]);
    match git_out(dir, &a) {
        Ok(_) => Ok(Ok(commit)),
        // Someone else took it between the read and the push; a lock nobody holds that we
        // still can't take is a refused push (permissions, a protected branch): an error, not a
        // wait.
        Err(e) => match read_lock(dir, remote, auth)? {
            Some((w, u, _)) => Ok(Err((w, u))),
            None => Err(format!("push: cannot take the push lock ({LOCK_REF}): {e}")),
        },
    }
}

/// Renews a held lock (`ours`) for `lease` seconds from `now`: a new lock commit pushed over
/// ours, its sha returned; an error when the lock is no longer ours.
pub fn renew(
    dir: &Path,
    remote: &str,
    auth: &[String],
    holder: &str,
    ours: &str,
    lease: u64,
    now: u64,
) -> Result<String, String> {
    let msg = format!("push-lock: {holder}{} until {}", step_note(), now + lease);
    let commit = git_out(dir, &["commit-tree", EMPTY_TREE, "-m", &msg])?;
    let lease_arg = format!("--force-with-lease={LOCK_REF}:{ours}");
    let refspec = format!("{commit}:{LOCK_REF}");
    let mut a: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    a.extend(["push", "-q", &lease_arg, remote, &refspec]);
    git_out(dir, &a).map(|_| commit)
}

/// Releases the push lock if it is still `ours` (a lock someone took over after our lease
/// ended is theirs).
pub fn release(dir: &Path, remote: &str, auth: &[String], ours: &str) {
    let lease_arg = format!("--force-with-lease={LOCK_REF}:{ours}");
    let refspec = format!(":{LOCK_REF}");
    let mut a: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    a.extend(["push", "-q", &lease_arg, remote, &refspec]);
    let _ = git_out(dir, &a);
}

pub(crate) fn unix_now() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

/// Whether a push-lock error is final: a free lock whose push the server refuses for good
/// (permission denied, HTTP 403, a protected branch). Everything else is retried: network errors,
/// a lock released mid-read, and a push that lost a race for a free lock (GitHub answers two
/// concurrent ref creations with "[remote rejected] (failed)").
pub fn is_permanent_lock_error(e: &str) -> bool {
    let l = e.to_lowercase();
    e.starts_with("push: cannot take the push lock")
        && ["denied", "403", "protected", "not allowed"]
            .iter()
            .any(|w| l.contains(w))
}

/// Waits (up to `max_wait` seconds, re-reading every 10 s) for the push lock and takes it.
pub fn acquire(
    dir: &Path,
    remote: &str,
    auth: &[String],
    holder: &str,
    max_wait: u64,
) -> Result<String, String> {
    let start = unix_now();
    let mut last_holder = String::new();
    let mut transient = 0;
    loop {
        let now = unix_now();
        // spec 004 FR13: a push reserving the lock for its rebuilding retry goes first.
        if let Ok(Some((who, until, _))) = read_reservation(dir, remote, auth, now)
            && who != holder
        {
            let label = format!("{who}, reserved for its rebuilding retry");
            if label != last_holder {
                eprintln!(
                    "push: waiting for the push lock ({label}, reservation ends in {} s)",
                    until.saturating_sub(now)
                );
                last_holder = label;
            }
            if now.saturating_sub(start) >= max_wait {
                return Err(format!(
                    "push: NOTHING LANDED: the push lock stayed reserved ({last_holder}) for {max_wait} s and this push gave up; your commits are still only local: run `cargo xtask push` again"
                ));
            }
            std::thread::sleep(std::time::Duration::from_millis(poll_interval_ms(
                now.saturating_sub(start),
            )));
            continue;
        }
        let attempt = match try_acquire(dir, remote, auth, holder, LOCK_LEASE_SECS, now) {
            Ok(a) => a,
            // A free lock we can't take won't become takable by waiting.
            Err(e) if is_permanent_lock_error(&e) => return Err(e),
            // A network error (an HTTP 502 from ls-remote, a fetch cut off): read again.
            Err(e) => {
                transient += 1;
                if transient > 12 {
                    return Err(format!("push: reading the push lock kept failing: {e}"));
                }
                eprintln!("push: reading the push lock failed, retrying in 10 s: {e}");
                std::thread::sleep(std::time::Duration::from_secs(10));
                continue;
            }
        };
        transient = 0;
        match attempt {
            Ok(commit) => return Ok(commit),
            Err((who, until)) => {
                if who != last_holder {
                    eprintln!(
                        "push: waiting for the push lock ({who}, lease ends in {} s)",
                        until.saturating_sub(now)
                    );
                    last_holder = who;
                }
                if now.saturating_sub(start) >= max_wait {
                    return Err(format!(
                        "push: NOTHING LANDED: the push lock stayed held ({last_holder}) for {max_wait} s and this push gave up; your commits are still only local: run `cargo xtask push` again"
                    ));
                }
                // The longer a push has waited, the faster it polls (spec 004 FR13: everyone at
                // 10 s let a fresh pusher win as often as one waiting for 30 minutes; meta-match
                // lost 8 handoffs in a row on Dec 9), so the longest waiter takes a freed lock.
                std::thread::sleep(std::time::Duration::from_millis(poll_interval_ms(
                    now.saturating_sub(start),
                )));
            }
        }
    }
}

/// The branch a push whose retry rebuilds (a forced regeneration, a Cargo.lock change) reserves
/// while that retry runs outside the lock (spec 004 FR13): other pushes wait for the lock behind
/// it instead of landing first, so its retry does not have to start over (Dec 10: meta-match's
/// push lost every race for two hours, each retry an 11-minute regeneration of every crate). An
/// empty commit naming the holder and the reservation's end: a lease of [`RESERVE_LEASE_SECS`]
/// its holder renews every minute while its retry runs, up to [`RESERVE_MAX_SECS`] after it was
/// taken (build, Dec 10: a 25-minute regenerating retry outlived a fixed 20-minute reservation);
/// the holder drops it once it lands or fails, and a dead holder's lapses within the lease.
pub const RESERVE_REF: &str = "refs/heads/push-reserve";
/// A reservation's lease: renewed every minute while its holder lives.
pub const RESERVE_LEASE_SECS: u64 = 5 * 60;
/// The longest a reservation lasts, renewals included.
pub const RESERVE_MAX_SECS: u64 = 25 * 60;

/// Who reserves the lock, when someone does and the reservation has not ended: (holder, end in
/// unix seconds, commit).
pub fn read_reservation(
    dir: &Path,
    remote: &str,
    auth: &[String],
    now: u64,
) -> Result<Option<(String, u64, String)>, String> {
    let mut a: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    a.extend(["ls-remote", remote, RESERVE_REF]);
    let out = git_out(dir, &a)?;
    let Some(sha) = out.split_whitespace().next() else {
        return Ok(None);
    };
    if git_out(dir, &["cat-file", "-e", sha]).is_err() {
        let mut f: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
        f.extend(["fetch", "-q", remote, RESERVE_REF]);
        if git_out(dir, &f).is_err() {
            return Ok(None);
        }
    }
    let msg = git_out(dir, &["log", "-1", "--format=%B", sha])?;
    let body = msg.trim().strip_prefix("push-reserve: ").unwrap_or("");
    let Some((who, until)) = body.rsplit_once(" until ") else {
        return Ok(None);
    };
    let until: u64 = until.trim().parse().unwrap_or(0);
    Ok((until > now).then(|| (who.to_string(), until, sha.to_string())))
}

/// Reserves the lock for `holder` until `until` (unix seconds) when nobody else does (a lapsed
/// reservation is taken over): the reservation commit, or None when someone else holds one.
pub fn reserve(
    dir: &Path,
    remote: &str,
    auth: &[String],
    holder: &str,
    until: u64,
) -> Result<Option<String>, String> {
    let now = unix_now();
    let mut a: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    a.extend(["ls-remote", remote, RESERVE_REF]);
    let expected = git_out(dir, &a)?
        .split_whitespace()
        .next()
        .unwrap_or("")
        .to_string();
    if let Some((who, _, _)) = read_reservation(dir, remote, auth, now)?
        && who != holder
    {
        return Ok(None);
    }
    let msg = format!("push-reserve: {holder} until {until}");
    let commit = git_out(dir, &["commit-tree", EMPTY_TREE, "-m", &msg])?;
    let lease = format!("--force-with-lease={RESERVE_REF}:{expected}");
    let refspec = format!("{commit}:{RESERVE_REF}");
    let mut p: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    p.extend(["push", "-q", &lease, remote, &refspec]);
    Ok(git_out(dir, &p).ok().map(|_| commit))
}

/// A reservation this push holds: a lease renewed every minute by a thread, up to
/// [`RESERVE_MAX_SECS`] after it was taken, and dropped when the handle is.
pub struct Reservation {
    dir: std::path::PathBuf,
    remote: String,
    auth: Vec<String>,
    holder: String,
    start: u64,
    /// Set when the push landed: the push-log line says so.
    pub landed: std::cell::Cell<bool>,
    sha: std::sync::Arc<std::sync::Mutex<String>>,
    stop: std::sync::Arc<std::sync::atomic::AtomicBool>,
    renewer: Option<std::thread::JoinHandle<()>>,
}

impl Reservation {
    /// Reserves the lock for `holder`, or None when another push holds a reservation.
    pub fn take(
        dir: &Path,
        remote: &str,
        auth: &[String],
        holder: &str,
    ) -> Result<Option<Reservation>, String> {
        let start = unix_now();
        let Some(sha) = reserve(dir, remote, auth, holder, start + RESERVE_LEASE_SECS)? else {
            return Ok(None);
        };
        let sha = std::sync::Arc::new(std::sync::Mutex::new(sha));
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let (d, r, a, h) = (
            dir.to_path_buf(),
            remote.to_string(),
            auth.to_vec(),
            holder.to_string(),
        );
        let (s, st) = (sha.clone(), stop.clone());
        let renewer = std::thread::spawn(move || {
            loop {
                for _ in 0..60 {
                    if st.load(std::sync::atomic::Ordering::SeqCst) {
                        return;
                    }
                    std::thread::sleep(std::time::Duration::from_secs(1));
                }
                let now = unix_now();
                let until = (now + RESERVE_LEASE_SECS).min(start + RESERVE_MAX_SECS);
                if until <= now {
                    return;
                }
                if let Ok(Some(new)) = reserve(&d, &r, &a, &h, until)
                    && let Ok(mut cur) = s.lock()
                {
                    *cur = new;
                }
            }
        });
        Ok(Some(Reservation {
            dir: dir.to_path_buf(),
            remote: remote.to_string(),
            auth: auth.to_vec(),
            holder: holder.to_string(),
            start,
            landed: std::cell::Cell::new(false),
            sha,
            stop,
            renewer: Some(renewer),
        }))
    }
}

impl Drop for Reservation {
    fn drop(&mut self) {
        self.stop.store(true, std::sync::atomic::Ordering::SeqCst);
        if let Some(h) = self.renewer.take() {
            let _ = h.join();
        }
        let sha = self.sha.lock().map(|s| s.clone()).unwrap_or_default();
        unreserve(&self.dir, &self.remote, &self.auth, &sha);
        // spec 004 FR13: every reservation is logged, so the time it held others back shows.
        append_push_log(
            &self.dir,
            &self.remote,
            &self.auth,
            &format!(
                "push-reserve: {} held a lock reservation {} s ({})",
                self.holder,
                unix_now().saturating_sub(self.start),
                if self.landed.get() {
                    "landed"
                } else {
                    "released without landing"
                }
            ),
        );
    }
}

/// Drops the reservation `ours` (a no-op when it is no longer ours).
pub fn unreserve(dir: &Path, remote: &str, auth: &[String], ours: &str) {
    let lease = format!("--force-with-lease={RESERVE_REF}:{ours}");
    let refspec = format!(":{RESERVE_REF}");
    let mut p: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    p.extend(["push", "-q", &lease, remote, &refspec]);
    let _ = git_out(dir, &p);
}

/// How long a push waiting for the lock sleeps between attempts after waiting `waited` seconds:
/// 10 s, then 3 s after 5 minutes, then 1 s after 15.
pub fn poll_interval_ms(waited: u64) -> u64 {
    match waited {
        0..300 => 10_000,
        300..900 => 3_000,
        _ => 1_000,
    }
}

#[cfg(test)]
mod lock_tests {
    use super::*;

    /// spec 004 FR13: every landed push appends its wait and hold to the remote's push-log
    /// branch, in order, so contention across all pushers shows in one `git log`.
    #[test]
    fn landed_pushes_are_recorded_in_the_push_log() {
        let base = std::env::temp_dir().join(format!("slean-pushlog-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let origin = base.join("origin.git");
        let run = |dir: &Path, args: &[&str]| assert!(git(dir, args).unwrap().0, "git {args:?}");
        run(
            &base,
            &[
                "init",
                "-q",
                "--bare",
                "-b",
                "main",
                origin.to_str().unwrap(),
            ],
        );
        let a = base.join("a");
        run(
            &base,
            &["clone", "-q", origin.to_str().unwrap(), a.to_str().unwrap()],
        );
        run(&a, &["config", "user.email", "t@example.com"]);
        run(&a, &["config", "user.name", "t"]);
        log_push_remote(&a, "origin", &[], "frontend", 12.0, 3.0, "abc");
        log_push_remote(&a, "origin", &[], "oracle", 600.4, 141.0, "def");
        run(&a, &["fetch", "-q", "origin", PUSH_LOG_REF]);
        let log = git_out(&a, &["log", "--format=%s", "FETCH_HEAD"]).unwrap();
        assert_eq!(
            log.lines().collect::<Vec<_>>(),
            vec![
                "push-log: oracle waited 600 s held 141 s def",
                "push-log: frontend waited 12 s held 3 s abc"
            ]
        );
    }

    /// spec 004 FR13: the push lock is taken when free, refused while another pusher's lease
    /// runs, taken over once it ended, and released only by its holder.
    #[test]
    fn the_push_lock_serializes_pushers() {
        let base = std::env::temp_dir().join(format!("slean-lock-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |dir: &Path, args: &[&str]| {
            let (ok, out) = git(dir, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
        };
        let origin = base.join("origin.git");
        run(
            &base,
            &[
                "init",
                "-q",
                "--bare",
                "-b",
                "main",
                origin.to_str().unwrap(),
            ],
        );
        let clone = |name: &str| {
            let d = base.join(name);
            run(
                &base,
                &["clone", "-q", origin.to_str().unwrap(), d.to_str().unwrap()],
            );
            run(&d, &["config", "user.email", "t@example.com"]);
            run(&d, &["config", "user.name", "t"]);
            d
        };
        let (a, b) = (clone("a"), clone("b"));
        let now = unix_now();
        let held = try_acquire(&a, "origin", &[], "pusher a", 600, now)
            .unwrap()
            .expect("a free lock is taken");
        assert_eq!(
            try_acquire(&b, "origin", &[], "pusher b", 600, now).unwrap(),
            Err(("pusher a".to_string(), now + 600))
        );
        // Only its holder releases it.
        release(
            &b,
            "origin",
            &[],
            "0000000000000000000000000000000000000000",
        );
        assert!(read_lock(&b, "origin", &[]).unwrap().is_some());
        release(&a, "origin", &[], &held);
        assert!(read_lock(&b, "origin", &[]).unwrap().is_none());
        // A lease that ended is taken over.
        try_acquire(&a, "origin", &[], "pusher a", 0, now - 10)
            .unwrap()
            .unwrap();
        let taken = try_acquire(&b, "origin", &[], "pusher b", 600, now).unwrap();
        // A network error while reading the lock is retried; only a free lock git refuses is final.
        assert!(!is_permanent_lock_error(
            "git ls-remote origin refs/heads/push-lock: The requested URL returned error: 502"
        ));
        assert!(!is_permanent_lock_error(
            "git fetch -q origin refs/heads/push-lock: fatal: couldn't find remote ref refs/heads/push-lock"
        ));
        assert!(is_permanent_lock_error(
            "push: cannot take the push lock (refs/heads/push-lock): denied"
        ));
        // Every pusher reads the same holder.
        assert!(read_lock(&a, "origin", &[]).unwrap().is_some());
        assert!(taken.is_ok(), "{taken:?}");
        // spec 004 FR13: the holder renews its lease; a stale lock commit renews nothing.
        let ours = taken.unwrap();
        let renewed = renew(&b, "origin", &[], "pusher b", &ours, 300, now + 60).unwrap();
        let (who, until, _) = read_lock(&a, "origin", &[]).unwrap().unwrap();
        assert_eq!((who.as_str(), until), ("pusher b", now + 360));
        assert!(renew(&a, "origin", &[], "pusher a", &ours, 300, now + 60).is_err());
        // Once the renewed lease ends, a waiter takes it over.
        assert!(matches!(
            try_acquire(&a, "origin", &[], "pusher a", 300, now + 200).unwrap(),
            Err(_)
        ));
        assert!(
            try_acquire(&a, "origin", &[], "pusher a", 300, now + 400)
                .unwrap()
                .is_ok()
        );
        let _ = renewed;
        assert_eq!(
            parse_lock_message("push-lock: frontend until 123\n", "x"),
            ("frontend".to_string(), 123, "x".to_string())
        );
        let _ = std::fs::remove_dir_all(&base);
    }
}

#[cfg(test)]
mod union_tests {
    /// spec 004 FR13: the files every batch edits merge with the line-keyed driver
    /// (`merge=slean-lines`, not `merge=union`), which keeps both sides' appended lines and
    /// honours deletions (crate::merge_lines' tests cover its semantics).
    #[test]
    fn append_only_files_use_the_line_keyed_merge() {
        use crate::merge_lines::{DRIVER, ROWS};
        let attrs = include_str!("../../.gitattributes");
        for (f, driver) in [
            ("xtask/src/abi/updates.txt", DRIVER),
            ("engines/slean-oracle/data/mathlib-canary.txt", DRIVER),
            ("specs/**/*.md", ROWS),
            ("DIFFERENCES.md", ROWS),
        ] {
            assert!(attrs.contains(&format!("{f} merge={driver}\n")), "{f}");
        }
        assert!(!attrs.contains("merge=union"));
    }
}
