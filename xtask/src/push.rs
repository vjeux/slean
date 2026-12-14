//! `cargo xtask push`: the only way to push to main (spec 004 FR13). It rebases on origin/main,
//! runs `cargo xtask pre-push` (built from the rebased tree), pushes HEAD to main, fetches, and
//! confirms with `git merge-base --is-ancestor HEAD origin/main`; on a rejection (main moved) it
//! rebases and tries again. It exits non-zero unless the commit is on origin/main, so a push
//! git rejected is never reported as landed.

use crate::util::repo_root;
use std::path::Path;
use std::process::Command;

pub const USAGE: &str = "  push [--tries N] [--tests] [--wait] [--status] [--no-queue]
      The only way to push to main (spec 004 FR13): rebase on origin/main and `cargo xtask
      pre-push` (--tests: with tests). With SLEAN_PUSH_HOLDER set and a merge-queue merger alive
      (refs/heads/queue-merger renewed in the last 3 minutes), the checked commits are queued as
      refs/heads/queue/<holder>/<ms> and the command returns: the merger rebases every queued
      push onto main, checks the batch once and lands it, or rejects a push that conflicts or
      fails the check. Every push first prints (and clears) the outcomes of the holder's earlier
      queued pushes; --status prints them only; --wait waits for this push's outcome. Without a
      merger (or with --no-queue) the push takes the remote branch push-lock for the final step
      (rebase, the checks the incoming commits can affect, push, confirm; a rejection rebases and
      retries up to N times, default 6); the lock has a 5-minute lease renewed every minute and
      is released on exit or a signal. Exits non-zero unless the commit landed or was queued.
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
    let o = Command::new("git")
        .args(args)
        .current_dir(dir)
        .output()
        .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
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

/// The generators that own every one of `conflicted` (paths with the first lines of main's side
/// of each), when each is a generated file (an output of a generator whose header says
/// "Generated by `cargo xtask"); `None` when any is written by hand.
pub fn generated_only<'a>(
    gens: &'a [crate::gen_check::Generator],
    conflicted: &[(String, String)],
) -> Option<Vec<&'a crate::gen_check::Generator>> {
    if conflicted.is_empty() {
        return None;
    }
    let mut owners: Vec<&crate::gen_check::Generator> = vec![];
    for (path, head) in conflicted {
        if !head.contains("Generated by `cargo xtask") {
            return None;
        }
        let g = crate::gen_check::selected(gens, &[path.as_str()])
            .into_iter()
            .find(|g| g.outputs.iter().any(|o| crate::gen_check::matches(path, o)))?;
        if !owners.iter().any(|o| o.name == g.name) {
            owners.push(g);
        }
    }
    Some(owners)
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

fn rebase(dir: &Path, remote: &str) -> Result<String, String> {
    let sha = fetch_main(dir, remote)?;
    rebase_with(dir, &["rebase", &sha]).map_err(|out| {
        format!("push: rebasing on {remote}/main failed (a conflict to resolve by hand):\n{out}")
    })?;
    Ok(sha)
}

/// Runs the rebase `start` (`git pull --rebase …`, `git rebase <upstream>`) in `dir`. A conflict
/// confined to generated files takes the upstream's side, reruns their generators over the merged
/// inputs (fmt included) and continues (spec 004 FR13); the checks still run on the result.
/// Another conflict aborts the rebase: `Err` with git's output.
pub fn rebase_with(dir: &Path, start: &[&str]) -> Result<(), String> {
    rebase_with_regen(dir, start, true).map(|_| ())
}

/// [`rebase_with`], where `regen` false leaves a generated-only conflict at the upstream's side
/// without rerunning its generators, which are returned for the caller to rerun once over the
/// final tree with [`regenerate`] (the merge queue, after a whole batch).
pub fn rebase_with_regen(
    dir: &Path,
    start: &[&str],
    regen: bool,
) -> Result<Vec<crate::gen_check::Generator>, String> {
    rebase_collect(dir, start, regen).map(|(g, _)| g)
}

/// [`rebase_with_regen`], also returning the generated files that conflicted (every round).
pub fn rebase_collect(
    dir: &Path,
    start: &[&str],
    regen: bool,
) -> Result<(Vec<crate::gen_check::Generator>, Vec<String>), String> {
    let (mut ok, mut out) = git(dir, start)?;
    let mut pending: Vec<crate::gen_check::Generator> = vec![];
    let mut all_files: Vec<String> = vec![];
    let mut rounds = 0;
    while !ok && rounds < 100 {
        rounds += 1;
        let names = git(dir, &["diff", "--name-only", "--diff-filter=U"])?.1;
        let conflicted: Vec<(String, String)> = names
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|p| {
                let ours = git(dir, &["show", &format!(":2:{p}")])
                    .map(|(_, s)| s.lines().take(3).collect::<Vec<_>>().join("\n"))
                    .unwrap_or_default();
                (p.to_string(), ours)
            })
            .collect();
        let gens = crate::gen_check::generators(dir);
        // spec 004 FR13: a Cargo.lock conflict takes main's lock and re-resolves the workspace's
        // own entries offline (seconds; the coordinator, Dec 10).
        let conflicted: Vec<(String, String)> = if conflicted.iter().any(|(p, _)| p == "Cargo.lock")
        {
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
            println!(
                "push: rebase conflict in Cargo.lock: main's lock, workspace entries re-resolved"
            );
            all_files.push("Cargo.lock".to_string());
            let rest: Vec<(String, String)> = conflicted
                .into_iter()
                .filter(|(p, _)| p != "Cargo.lock")
                .collect();
            if rest.is_empty() {
                let (o2, out2) = git(dir, &["-c", "core.editor=true", "rebase", "--continue"])?;
                ok = o2;
                out = out2;
                continue;
            }
            rest
        } else {
            conflicted
        };
        let Some(owners) = generated_only(&gens, &conflicted) else {
            break;
        };
        let files: Vec<&str> = conflicted.iter().map(|(p, _)| p.as_str()).collect();
        all_files.extend(files.iter().map(|f| f.to_string()));
        println!(
            "push: rebase conflict in generated files only ({}): main's side, {} {}",
            files.join(", "),
            if regen {
                "regenerated by"
            } else {
                "to regenerate by"
            },
            owners
                .iter()
                .map(|g| g.name.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        );
        let mut args = vec!["checkout", "--ours", "--"];
        args.extend(&files);
        git(dir, &args)?;
        if regen {
            let fs: Vec<String> = files.iter().map(|f| f.to_string()).collect();
            if let Err(e) = regenerate(dir, &owners, &fs) {
                let _ = git(dir, &["rebase", "--abort"]);
                return Err(e);
            }
        } else {
            for g in owners {
                if !pending.iter().any(|p| p.name == g.name) {
                    pending.push(g.clone());
                }
            }
        }
        let mut add = vec!["add", "-A", "--"];
        add.extend(&files);
        git(dir, &add)?;
        (ok, out) = git(dir, &["-c", "core.editor=true", "rebase", "--continue"])?;
    }
    if !ok {
        let _ = git(dir, &["rebase", "--abort"]);
        return Err(out);
    }
    Ok((pending, all_files))
}

/// A generator's arguments for a regeneration after `files` conflicted: the port-exports
/// generator (`abi-gen --exports --force`) regenerates only the crates whose
/// `src/gen/exports.rs` conflicted, with IR's incremental `--crate <crate>` (~20 s each)
/// instead of every crate (lake-config's push looped on `--force` inside the lock, Dec 10).
pub fn regen_args(args: &[String], files: &[String]) -> Vec<String> {
    let crates: Vec<&str> = files
        .iter()
        .filter_map(|f| {
            f.strip_prefix("crates/")?
                .strip_suffix("/src/gen/exports.rs")
        })
        .collect();
    if !args.iter().any(|a| a == "--exports") || crates.is_empty() {
        return args.to_vec();
    }
    let mut out: Vec<String> = args.iter().filter(|a| *a != "--force").cloned().collect();
    for c in crates {
        out.push("--crate".into());
        out.push(c.to_string());
    }
    out
}

/// Reruns `owners` over the tree in `dir` through its own `cargo xtask` (this binary may predate a
/// generator change the tree brought in: the merger's did, 21:30), then `cargo fmt --all`, and
/// stages whatever they rewrote.
pub fn regenerate(
    dir: &Path,
    owners: &[&crate::gen_check::Generator],
    files: &[String],
) -> Result<(), String> {
    // The generators read Lean's toolchain from LEAN_SYSROOT (elan's when unset, as gen-check).
    let sysroot = crate::gen_check::lean_sysroot()?;
    for g in owners {
        let st = Command::new("cargo")
            .arg("xtask")
            .args(regen_args(&g.args, files))
            .current_dir(dir)
            .env("LEAN_SYSROOT", &sysroot)
            .status()
            .map_err(|e| format!("{}: {e}", g.name))?;
        if !st.success() {
            return Err(format!("push: regenerating {} failed", g.name));
        }
    }
    let _ = Command::new("cargo")
        .args(["fmt", "--all"])
        .current_dir(dir)
        .status();
    // The generators' outputs (whatever they rewrote).
    let mut add = vec!["add", "-A", "--"];
    let outs: Vec<String> = owners
        .iter()
        .flat_map(|g| g.outputs.iter())
        // A suffix pattern (`/src/gen/exports.rs`): that file in every crate.
        .map(|o| match o.strip_prefix('/') {
            Some(s) => format!(":(glob)**/{s}"),
            None => o.clone(),
        })
        .collect();
    add.extend(outs.iter().map(String::as_str));
    git(dir, &add)?;
    Ok(())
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
    regen: &dyn Fn(&Path, &[crate::gen_check::Generator], &[String]) -> Result<(), String>,
) -> Result<String, String> {
    // The full checks, outside the lock.
    let mut checked_on = rebase(dir, remote)?;
    set_check_base(&checked_on);
    if let Err(e) = check(None) {
        // spec 004 FR13: a pre-push that fails only because generated files drifted from the
        // commit once regenerated on the newest main (another owner's ports.txt moved a generated
        // section: no textual conflict for the rebase to see) leaves the regenerated files in the
        // tree; they are committed as a regeneration and the checks run again, once (Dec 10:
        // olean/db's lean-derive push failed four times on it).
        let Some(files) = generated_drift(dir) else {
            return Err(e);
        };
        note_retry("generated drift after the rebase");
        eprintln!(
            "push: generated files drifted from main's inputs ({}): committing the regeneration and checking again",
            files.join(", ")
        );
        let mut add = vec!["add", "--"];
        add.extend(files.iter().map(String::as_str));
        git(dir, &add)?;
        git(
            dir,
            &[
                "commit",
                "-q",
                "-m",
                "generated files regenerated after rebasing onto main (generated)",
            ],
        )?;
        check(None)?;
    }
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
        // A conflict in generated files only is resolved to main's side here and regenerated
        // below, outside the lock: never a generator run (let alone `abi-gen --exports --force`)
        // while others wait (Dec 10: lake-config's push looped on it inside the lock for 20+
        // minutes after build's batch landed in the same crate).
        let fetched = fetch_main(dir, remote)?;
        let (pending, files) =
            rebase_collect(dir, &["rebase", &fetched], false).map_err(|out| {
                format!(
                    "push: rebasing on {remote}/main failed (a conflict to resolve by hand):\n{out}"
                )
            })?;
        let base = git(dir, &["rev-parse", &format!("{remote}/main")])?
            .1
            .trim()
            .to_string();
        set_check_base(&base);
        if !pending.is_empty() {
            eprintln!(
                "push: generated files conflicted with main ({}): releasing the push lock to regenerate them",
                files.join(", ")
            );
            release_held_for(dir);
            held = false;
            set_step("");
            note_retry(&format!("generated conflict ({})", files.join(" ")));
            regen(dir, &pending, &files)?;
            let (_, status) = git(dir, &["status", "--porcelain", "--untracked-files=no"])?;
            if !status.trim().is_empty() {
                git(dir, &["add", "-u"])?;
                let names: Vec<&str> = pending.iter().map(|g| g.name.as_str()).collect();
                git(
                    dir,
                    &[
                        "commit",
                        "-q",
                        "-m",
                        &format!(
                            "{}: regenerated after rebasing onto main (generated)",
                            names.join(", ")
                        ),
                    ],
                )?;
            }
            // The next round takes the lock again; its retry check covers what came in and the
            // regeneration (checked_on stays).
            continue;
        }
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
                // spec 004 FR13: a retry that regenerates or rebuilds everything (a generator's
                // sources on both sides, a global file) reserves the lock, so the pushes arriving
                // meanwhile wait behind it instead of landing first and forcing it again; a
                // retry checking related crates (minutes) does not.
                let pushed: Vec<String> =
                    git_out(dir, &["diff", "--name-only", &format!("{base}..HEAD")])
                        .unwrap_or_default()
                        .lines()
                        .map(String::from)
                        .collect();
                if reserves(&why, &pushed) && reserved.borrow().is_none() {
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
    push_until_landed(dir, "origin", tries, &[], check, &|_, _, _| Ok(()))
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

/// The tracked files the tree changes, when every one is a generated file (its first lines carry
/// a generator's header, as [`generated_only`] reads them): the drift a failed gen-check leaves.
fn generated_drift(dir: &Path) -> Option<Vec<String>> {
    let status = git_out(dir, &["status", "--porcelain", "--untracked-files=no"]).ok()?;
    let files: Vec<String> = status
        .lines()
        // `XY path` (the output may come trimmed, losing the first line's leading space).
        .filter_map(|l| l.split_whitespace().last().map(String::from))
        .collect();
    if files.is_empty() {
        return None;
    }
    // A hand file (ports.txt) whose changes all lie inside its generated blocks counts as generated.
    let rest: Vec<&String> = files
        .iter()
        .filter(|f| {
            let diff = git_out(dir, &["diff", "-U0", "--", f]).unwrap_or_default();
            let new = std::fs::read_to_string(dir.join(f)).unwrap_or_default();
            let old = git_out(dir, &["show", &format!("HEAD:{f}")]).unwrap_or_default();
            !inside_generated_blocks(&old, &new, &diff)
        })
        .collect();
    if rest.is_empty() {
        return Some(files);
    }
    let heads: Vec<(String, String)> = rest
        .iter()
        .map(|f| {
            let head = std::fs::read_to_string(dir.join(f))
                .map(|t| t.lines().take(3).collect::<Vec<_>>().join("\n"))
                .unwrap_or_default();
            ((*f).clone(), head)
        })
        .collect();
    generated_only(&crate::gen_check::generators(dir), &heads).map(|_| files)
}

/// Whether every hunk of `diff` (`git diff -U0` of a hand file) lies inside a generated block of
/// both texts: from a `# ---- … generated by … ----` line to its `# ---- end of … ----` line
/// (olean/db, Dec 10: ports.txt's derived-instance section, regenerated after a rebase).
pub fn inside_generated_blocks(old: &str, new: &str, diff: &str) -> bool {
    let blocks = |t: &str| -> Vec<(usize, usize)> {
        let mut out = vec![];
        let mut start = None;
        for (i, l) in t.lines().enumerate() {
            if l.starts_with("# ---- end of") {
                if let Some(s) = start.take() {
                    out.push((s, i + 1));
                }
            } else if l.starts_with("# ----") && l.contains("generated by") {
                start = Some(i + 1);
            }
        }
        out
    };
    let (ob, nb) = (blocks(old), blocks(new));
    // Lines `a..a+n` (1-based) strictly between a block's markers; n = 0: an insertion or a
    // deletion after line `a`, which must sit at or after the start marker, before the end one.
    let inside = |bs: &[(usize, usize)], a: usize, n: usize| {
        bs.iter().any(|&(s, e)| {
            if n == 0 {
                a >= s && a < e
            } else {
                a > s && a + n - 1 < e
            }
        })
    };
    let range = |p: &str| -> Option<(usize, usize)> {
        let p = p.get(1..)?;
        let (x, y) = p.split_once(',').unwrap_or((p, "1"));
        Some((x.parse().ok()?, y.parse().ok()?))
    };
    let mut hunks = 0;
    for h in diff.lines().filter(|l| l.starts_with("@@ ")) {
        let parts: Vec<&str> = h.split_whitespace().collect();
        let (Some((a, b)), Some((c, d))) = (
            parts.get(1).and_then(|p| range(p)),
            parts.get(2).and_then(|p| range(p)),
        ) else {
            return false;
        };
        if !inside(&ob, a, b) || !inside(&nb, c, d) {
            return false;
        }
        hunks += 1;
    }
    hunks > 0
}

/// Whether a retry that builds for `why` (a [`retry_builds`] reason) reserves the lock: a
/// regeneration (both sides change a generator's sources) or a global file (Cargo.lock, the
/// toolchain): the slow retries (Dec 10: meta-match's 11-minute `abi-gen --exports --force`).
pub fn reserves(why: &str, pushed: &[String]) -> bool {
    why.ends_with(" changed")
        || pushed
            .iter()
            .any(|f| GENERATOR_CODE.iter().any(|p| f.starts_with(p)))
}

/// The generators' code and tables: a push changing them regenerates every crate on its retries
/// (`abi-gen --exports --force`), so it reserves the lock (the coordinator, Dec 10: such changes go
/// through IR's batches, per AGENTS.md ownership).
pub const GENERATOR_CODE: &[&str] = &[
    "crates/lean-abi-gen/",
    "xtask/src/gen_check.rs",
    "xtask/src/rt.rs",
    "xtask/src/grammar_gen.rs",
    "lean-patches/",
];

/// Why a retry after a rebase from `old` to `new` builds (the reasons of
/// [`crate::prepush::retry_build_reason`]), or None when its checks are fast.
fn retry_builds(dir: &Path, old: &str, new: &str) -> Option<String> {
    let incoming = git_out(dir, &["diff", "--name-only", &format!("{old}..{new}")]).ok()?;
    let pushed = git_out(dir, &["diff", "--name-only", &format!("{new}..HEAD")]).ok()?;
    let graph = crate::prepush::crate_graph().ok()?;
    let gens = crate::gen_check::generators(dir);
    let inc: Vec<&str> =
        crate::prepush::without_workspace_lock(dir, old, incoming.lines().collect());
    let pushed: Vec<&str> =
        crate::prepush::without_workspace_lock(dir, old, pushed.lines().collect());
    crate::prepush::retry_build_reason(&inc, &pushed, &graph, &gens)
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
    // ports.txt, calls*.txt, batches.tsv and the canary list, registered in this checkout's config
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
        use std::os::unix::process::CommandExt;
        let mut child = Command::new("cargo")
            .args(&a)
            .current_dir(&root)
            .process_group(0)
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
    // The merge queue (spec 004 FR13): the outcomes of this holder's earlier queued pushes
    // first; then, when a merger is alive, the checked commits are queued instead of pushed
    // under the lock.
    let holder = std::env::var("SLEAN_PUSH_HOLDER").ok();
    if let Some(h) = &holder {
        let rejected = crate::merge_queue::report_outcomes(&root, "origin", &auth, h);
        if args.iter().any(|a| a == "--status") {
            return if rejected == 0 {
                Ok(())
            } else {
                Err(format!("push: {rejected} queued push(es) rejected"))
            };
        }
    }
    let queue = !args.iter().any(|a| a == "--no-queue")
        && holder.is_some()
        && crate::merge_queue::merger_alive(&root, "origin", &auth);
    if let (true, Some(h)) = (queue, &holder) {
        let base = rebase(&root, "origin")?;
        check(None)?;
        let seq = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_millis() as u64);
        let name = crate::merge_queue::queue_ref(h, seq);
        let mut a: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
        let refspec = format!("HEAD:{name}");
        a.extend(["push", "-q", "origin", &refspec]);
        git_out(&root, &a)?;
        println!(
            "push: queued as {name} (checked on origin/main {}); the merge queue checks the batch and lands it, and your next `cargo xtask push` (or `--status`) reports the outcome",
            &base[..12.min(base.len())]
        );
        if args.iter().any(|a| a == "--wait") {
            return wait_queued(&root, &auth, h, seq);
        }
        return Ok(());
    }
    let regen = |d: &Path, g: &[crate::gen_check::Generator], f: &[String]| {
        let refs: Vec<&crate::gen_check::Generator> = g.iter().collect();
        regenerate(d, &refs, f)
    };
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
    let result = push_until_landed(&root, "origin", tries, &auth, &check, &regen);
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
    Ok(())
}

/// `--wait`: until the merge queue landed or rejected `holder`'s push `seq` (checked every 15 s,
/// for at most two hours).
fn wait_queued(root: &Path, auth: &[String], holder: &str, seq: u64) -> Result<(), String> {
    let h = crate::merge_queue::sanitize(holder);
    for _ in 0..480 {
        std::thread::sleep(std::time::Duration::from_secs(15));
        let mut a: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
        let landed = format!("{}{h}/{seq}", crate::merge_queue::LANDED_PREFIX);
        let rejected = format!("{}{h}/{seq}", crate::merge_queue::REJECTED_PREFIX);
        a.extend(["ls-remote", "origin", &landed, &rejected]);
        let out = git_out(root, &a).unwrap_or_default();
        if out.trim().is_empty() {
            continue;
        }
        let n = crate::merge_queue::report_outcomes(root, "origin", auth, holder);
        return if n == 0 {
            Ok(())
        } else {
            Err("push: the merge queue rejected the push".into())
        };
    }
    Err("push: still queued after two hours".into())
}

#[cfg(test)]
mod tests {
    use super::*;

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

    /// spec 004 FR13: a rebase conflict confined to generated files (headers saying
    /// "Generated by `cargo xtask") is resolved by their generators; any hand-written file in
    /// the conflict leaves it to a person.
    #[test]
    fn a_conflict_in_generated_files_only_is_regenerated() {
        let gens = crate::gen_check::generators(&repo_root());
        let generated = "// Generated by `cargo xtask abi-gen --calls` from crates/lean-abi-gen/calls.txt; do not edit.";
        let calls = |p: &str| (p.to_string(), generated.to_string());
        let owners = generated_only(
            &gens,
            &[
                calls("crates/lean-calls/src/lean.rs"),
                calls("crates/lean-calls/src/lean/elab.rs"),
            ],
        )
        .unwrap();
        assert_eq!(
            owners.iter().map(|g| g.name.as_str()).collect::<Vec<_>>(),
            vec!["lean-calls"]
        );
        let exports = ("crates/slean-lake/src/gen/exports.rs".to_string(), "//! Generated by `cargo xtask abi-gen --exports` from this crate's `ports.txt`; do not".to_string());
        let owners =
            generated_only(&gens, &[calls("crates/lean-calls/src/lean.rs"), exports]).unwrap();
        assert_eq!(owners.len(), 2);
        let hand = (
            "crates/lean-calls/src/lib.rs".to_string(),
            "//! Calls into compiled Lean (SAFETY.md tier 2): for each module of".to_string(),
        );
        assert!(generated_only(&gens, &[calls("crates/lean-calls/src/lean.rs"), hand]).is_none());
        // A hand-written file no generator writes is never regenerated, whatever its head says
        // (ports.txt is written in part by the generators since spec 002 FR17's derived instances
        // and spec 016 FR46's constants, so it no longer stands for one).
        assert!(
            generated_only(
                &gens,
                &[(
                    "crates/slean-lake/src/lib.rs".to_string(),
                    generated.to_string()
                )]
            )
            .is_none()
        );
        assert!(generated_only(&gens, &[]).is_none());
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

    /// spec 004 FR13: a regeneration after a generated-only conflict regenerates only the
    /// conflicting crates' exports (`--crate`, never `--force`); other generators keep their
    /// arguments.
    #[test]
    fn a_generated_conflict_regenerates_only_its_crates() {
        let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<String>>();
        let exports = s(&[
            "abi-gen",
            "--exports",
            "--force",
            "--lean-build",
            "target/lean4/build/release/stage1",
        ]);
        assert_eq!(
            regen_args(
                &exports,
                &s(&[
                    "crates/slean-lake/src/gen/exports.rs",
                    "crates/lean-calls/src/lean.rs"
                ])
            ),
            s(&[
                "abi-gen",
                "--exports",
                "--lean-build",
                "target/lean4/build/release/stage1",
                "--crate",
                "slean-lake"
            ])
        );
        assert_eq!(
            regen_args(&exports, &s(&["crates/lean-calls/src/lean.rs"])),
            exports
        );
        let calls = s(&["abi-gen", "--calls"]);
        assert_eq!(
            regen_args(&calls, &s(&["crates/slean-lake/src/gen/exports.rs"])),
            calls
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

    /// spec 004 FR13: a hand file's drift inside its generated block (ports.txt's derived
    /// instances) counts as generated; a change outside the block does not (olean/db, Dec 10).
    #[test]
    fn drift_inside_a_generated_block_counts_as_generated() {
        let base = std::env::temp_dir().join(format!("slean-push-block-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |args: &[&str]| {
            let (ok, out) = git(&base, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
        };
        run(&["init", "-q"]);
        run(&["config", "user.email", "t@example.com"]);
        run(&["config", "user.name", "t"]);
        let text = |derived: &str, hand: &str| {
            format!(
                "Lean.A.f = a::f\n{hand}\n# ---- derived instances: generated by `cargo xtask abi-gen --safe` (spec 002 FR17); do not edit ----\n{derived}# ---- end of derived instances ----\n"
            )
        };
        std::fs::write(
            base.join("ports.txt"),
            text(
                "Lean.A.instBEqX = derived\nLean.A.instReprX = derived\n",
                "Lean.A.g = a::g",
            ),
        )
        .unwrap();
        run(&["add", "-A"]);
        run(&["commit", "-q", "-m", "one"]);
        let check = || {
            let diff = git_out(&base, &["diff", "-U0", "--", "ports.txt"]).unwrap();
            let new = std::fs::read_to_string(base.join("ports.txt")).unwrap();
            let old = git_out(&base, &["show", "HEAD:ports.txt"]).unwrap();
            inside_generated_blocks(&old, &new, &diff)
        };
        // A derived entry dropped and one added, inside the block: generated.
        std::fs::write(
            base.join("ports.txt"),
            text(
                "Lean.A.instReprX = derived\nLean.A.instHashableX = derived\n",
                "Lean.A.g = a::g",
            ),
        )
        .unwrap();
        assert!(check());
        // A hand entry changed outside the block: not generated.
        std::fs::write(
            base.join("ports.txt"),
            text(
                "Lean.A.instBEqX = derived\nLean.A.instReprX = derived\n",
                "Lean.A.g = a::g2",
            ),
        )
        .unwrap();
        assert!(!check());
        // The block's marker itself edited: not generated.
        std::fs::write(
            base.join("ports.txt"),
            text(
                "Lean.A.instBEqX = derived\nLean.A.instReprX = derived\n",
                "Lean.A.g = a::g",
            )
            .replace("end of derived", "end of the derived"),
        )
        .unwrap();
        assert!(!check());
        let _ = std::fs::remove_dir_all(&base);
    }

    /// the tree) commits the regeneration and checks again, once; other changes still fail.
    #[test]
    fn generated_drift_is_committed_and_checked_again() {
        let base = std::env::temp_dir().join(format!("slean-push-drift-{}", std::process::id()));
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
        let b = base.join("b");
        run(
            &base,
            &["clone", "-q", origin.to_str().unwrap(), b.to_str().unwrap()],
        );
        run(&b, &["config", "user.email", "t@example.com"]);
        run(&b, &["config", "user.name", "t"]);
        let header = "//! Generated by `cargo xtask abi-gen --exports` from this crate's `ports.txt`; do not edit.\n";
        let file = "crates/x/src/gen/exports.rs";
        std::fs::create_dir_all(b.join("crates/x/src/gen")).unwrap();
        std::fs::write(b.join(file), format!("{header}one\n")).unwrap();
        run(&b, &["add", "-A"]);
        run(&b, &["commit", "-q", "-m", "one"]);
        run(&b, &["push", "-q", "origin", "HEAD:main"]);
        std::fs::write(b.join("notes.txt"), "b").unwrap();
        run(&b, &["add", "-A"]);
        run(&b, &["commit", "-q", "-m", "b"]);
        let calls = std::cell::Cell::new(0);
        let head = landed_for_tests(&b, 3, &|incoming| {
            if incoming.is_none() {
                calls.set(calls.get() + 1);
                if calls.get() == 1 {
                    // gen-check left a regenerated file in the tree and failed.
                    std::fs::write(b.join(file), format!("{header}regenerated\n")).unwrap();
                    return Err("generated file(s) differ from the commit once regenerated".into());
                }
            }
            Ok(())
        })
        .unwrap();
        assert!(!head.is_empty());
        assert_eq!(calls.get(), 2, "checked again once");
        let (_, landed) = git(&b, &["show", &format!("origin/main:{file}")]).unwrap();
        assert!(landed.ends_with("regenerated\n"), "{landed}");
        // A failure that leaves a hand-written change is not drift: it fails.
        std::fs::write(b.join("notes.txt"), "c").unwrap();
        run(&b, &["commit", "-q", "-am", "c"]);
        let r = landed_for_tests(&b, 3, &|incoming| {
            if incoming.is_none() {
                std::fs::write(b.join("notes.txt"), "d").unwrap();
                return Err("no".into());
            }
            Ok(())
        });
        assert!(r.is_err());
        let _ = std::fs::remove_dir_all(&base);
    }

    /// regenerated with the lock released; the push then takes the lock again and lands.
    #[test]
    fn a_generated_conflict_under_the_lock_regenerates_outside_it() {
        let base = std::env::temp_dir().join(format!("slean-push-genfile-{}", std::process::id()));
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
        let header = "//! Generated by `cargo xtask abi-gen --exports` from this crate's `ports.txt`; do not edit.\n";
        let genfile = "crates/x/src/gen/exports.rs";
        let a = clone("a");
        std::fs::create_dir_all(a.join("crates/x/src/gen")).unwrap();
        std::fs::write(a.join(genfile), format!("{header}one\n")).unwrap();
        run(&a, &["add", "-A"]);
        run(&a, &["commit", "-q", "-m", "one"]);
        run(&a, &["push", "-q", "origin", "HEAD:main"]);
        let b = clone("b");
        std::fs::write(b.join(genfile), format!("{header}b\n")).unwrap();
        run(&b, &["commit", "-q", "-am", "b"]);
        let lock_free_in_regen: std::cell::RefCell<Vec<bool>> = Default::default();
        let head = push_until_landed(
            &b,
            "origin",
            3,
            &[],
            &|incoming| {
                // While the full pre-push runs, a lands a conflicting change of the same file.
                if incoming.is_none() {
                    std::fs::write(a.join(genfile), format!("{header}a\n")).unwrap();
                    run(&a, &["commit", "-q", "-am", "a"]);
                    run(&a, &["push", "-q", "origin", "HEAD:main"]);
                }
                Ok(())
            },
            &|dir, gens, files| {
                assert!(gens.iter().any(|g| g.name == "port exports"), "{gens:?}");
                assert_eq!(files, [genfile.to_string()]);
                lock_free_in_regen
                    .borrow_mut()
                    .push(read_lock(dir, "origin", &[]).unwrap().is_none());
                std::fs::write(dir.join(genfile), format!("{header}regenerated\n")).unwrap();
                Ok(())
            },
        )
        .unwrap();
        assert!(!head.is_empty());
        assert_eq!(
            lock_free_in_regen.into_inner(),
            vec![true],
            "regenerated once, without the lock"
        );
        let (_, landed) = git(&b, &["show", &format!("origin/main:{genfile}")]).unwrap();
        assert!(landed.ends_with("regenerated\n"), "{landed}");
        assert!(read_lock(&b, "origin", &[]).unwrap().is_none());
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
            let d = base.join("crates").join(name);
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
        let (_, files) = rebase_collect(&base, &["rebase", "main"], false).unwrap();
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

    /// file, reserves the lock; ports.txt overlaps and related crates do not.
    #[test]
    fn only_slow_retries_reserve_the_lock() {
        let none: Vec<String> = vec![];
        let exports = "both sides change the port exports generator's sources";
        assert!(reserves("Cargo.lock changed", &none));
        assert!(reserves(
            exports,
            &["crates/lean-abi-gen/src/monads.rs".to_string()]
        ));
        assert!(!reserves(
            exports,
            &["crates/slean-elab/ports.txt".to_string()]
        ));
        assert!(!reserves(
            "crates/lean-calls (incoming) and xtask (pushed) are related",
            &none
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

pub(crate) fn git_out(dir: &Path, args: &[&str]) -> Result<String, String> {
    let o = Command::new("git")
        .args(args)
        .current_dir(dir)
        .output()
        .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
    if !o.status.success() {
        return Err(format!(
            "git {}: {}",
            args.join(" "),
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

/// The holder and lease end a lock commit's message names ("push-lock: <holder> until <unix>");
/// The step a lock commit `sha` names (`push-lock: <holder> (step: <step>) until <t>`), read
/// from the local object store (after [`read_lock`] fetched it).
pub fn lock_step(dir: &Path, sha: &str) -> Option<String> {
    let msg = git_out(dir, &["log", "-1", "--format=%B", sha]).ok()?;
    let (_, rest) = msg.split_once(" (step: ")?;
    let (step, _) = rest.split_once(") until ")?;
    Some(step.to_string())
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
/// push lost every race for two hours, each retry an 11-minute `abi-gen --exports --force`). An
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
        let attrs = include_str!("../../.gitattributes");
        for f in [
            "porting/batches.tsv",
            "crates/lean-abi-gen/calls.txt",
            "crates/lean-abi-gen/calls-aux.txt",
            "crates/*/ports.txt",
        ] {
            assert!(
                attrs.contains(&format!("{f} merge={}", crate::merge_lines::DRIVER)),
                "{f}"
            );
        }
        assert!(!attrs.contains("merge=union"));
        let (m, c) = crate::merge_lines::merge(
            "porting/batches.tsv",
            "date\tagent\n",
            "date\tagent\n2026-12-09\tkernel\n",
            "date\tagent\n2026-12-09\ttactics\n",
        );
        assert_eq!(
            (m.as_str(), c),
            ("date\tagent\n2026-12-09\tkernel\n2026-12-09\ttactics\n", 0)
        );
    }
}

/// `cargo xtask push-reserve [--release]`: takes the lock reservation by hand for
/// SLEAN_PUSH_HOLDER (waiting for another holder's to end), or releases one of ours, for a push
/// already in flight whose binary predates the reservation or that the coordinator puts next
/// (spec 004 FR13; Dec 10: the stack fixing the failing pushes had to land first).
pub fn reserve_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let root = repo_root();
    let auth = auth_options();
    let who_am_i = std::env::var("SLEAN_PUSH_HOLDER")
        .ok()
        .filter(|h| !h.trim().is_empty())
        .ok_or("push-reserve: set SLEAN_PUSH_HOLDER")?;
    let holder = format!("{who_am_i} [{}]", machine_tag());
    if args.iter().any(|a| a == "--release") {
        if let Some((who, _, sha)) = read_reservation(&root, "origin", &auth, unix_now())?
            && who == holder
        {
            unreserve(&root, "origin", &auth, &sha);
            println!("push-reserve: released");
        }
        return Ok(());
    }
    loop {
        match read_reservation(&root, "origin", &auth, unix_now())? {
            Some((who, until, _)) if who != holder => {
                eprintln!(
                    "push-reserve: waiting for {who}'s reservation ({} s left)",
                    until.saturating_sub(unix_now())
                );
                std::thread::sleep(std::time::Duration::from_secs(5));
            }
            _ => break,
        }
    }
    let until = unix_now() + RESERVE_MAX_SECS;
    match reserve(&root, "origin", &auth, &holder, until)? {
        Some(_) => {
            println!("push-reserve: {holder} reserved the lock until {until}");
            Ok(())
        }
        None => Err("push-reserve: another push reserved it first".into()),
    }
}
