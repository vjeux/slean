//! `cargo xtask merge-queue`: the batching merge queue's merger (spec 004 FR13). Pushers queue
//! their checked commits under `refs/heads/queue/<holder>/<seq>` (`cargo xtask push`, which falls
//! back to the push lock when no merger is alive); the merger rebases every queued push onto main
//! in order, checks the batch once (`pre-push --check-only`: fmt, gen-check, `cargo check`,
//! spec-check, unsafe-report), and lands it under the push lock (pushers on the lock keep
//! working). A push that conflicts by hand (not just in generated files) is rejected at once; a
//! failing batch is bisected by prefix and only its culprit is rejected. Outcomes are refs the
//! pusher's next `cargo xtask push` prints and deletes: `landed/<holder>/<seq>` (the commit on
//! main) and `rejected/<holder>/<seq>` (an empty commit over the push, its message the reason).
//! The merger proves it is alive by renewing `refs/heads/queue-merger` every minute.

use crate::push::{
    EMPTY_TREE, acquire, auth_options, git, git_out, log_push_remote, rebase_with, release,
    unix_now,
};
use std::path::Path;

pub const QUEUE_PREFIX: &str = "refs/heads/queue/";
pub const LANDED_PREFIX: &str = "refs/heads/landed/";
pub const REJECTED_PREFIX: &str = "refs/heads/rejected/";
/// The merger's heartbeat: an empty commit "queue-merger: alive at <unix>", renewed every minute.
pub const HEARTBEAT_REF: &str = "refs/heads/queue-merger";
/// A heartbeat older than this means no merger runs: pushes take the push lock instead.
pub const HEARTBEAT_STALE_SECS: u64 = 180;

pub const USAGE: &str = "  merge-queue [--once] [--remote NAME]
      The merge queue's merger (spec 004 FR13): every queued push (refs/heads/queue/<holder>/<seq>,
      oldest first) rebased onto main, the batch checked once (pre-push --check-only), landed
      under the push lock; a push that conflicts by hand is rejected, a failing batch bisected to
      reject only its culprit. Runs until stopped (renewing refs/heads/queue-merger every minute);
      --once merges what is queued and exits.
";

/// A queued push.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub refname: String,
    pub holder: String,
    pub seq: u64,
    pub commit: String,
}

/// A holder's name as a ref component.
pub fn sanitize(holder: &str) -> String {
    let s: String = holder
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || "._-".contains(c) {
                c
            } else {
                '-'
            }
        })
        .collect();
    if s.is_empty() { "anonymous".into() } else { s }
}

/// The ref `holder`'s push number `seq` is queued under.
pub fn queue_ref(holder: &str, seq: u64) -> String {
    format!("{QUEUE_PREFIX}{}/{seq}", sanitize(holder))
}

/// The refs `git ls-remote` lists under `prefix` (`<prefix><holder>/<seq>`), oldest first.
pub fn parse_refs(ls_remote: &str, prefix: &str) -> Vec<Entry> {
    let mut v: Vec<Entry> = ls_remote
        .lines()
        .filter_map(|l| {
            let (sha, name) = l.split_once('\t')?;
            let rest = name.strip_prefix(prefix)?;
            let (holder, seq) = rest.rsplit_once('/')?;
            Some(Entry {
                refname: name.to_string(),
                holder: holder.to_string(),
                seq: seq.parse().ok()?,
                commit: sha.to_string(),
            })
        })
        .collect();
    v.sort_by(|a, b| (a.seq, &a.holder).cmp(&(b.seq, &b.holder)));
    v
}

fn ls_remote(dir: &Path, remote: &str, auth: &[String], pattern: &str) -> Result<String, String> {
    let mut a: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    a.extend(["ls-remote", remote, pattern]);
    git_out(dir, &a)
}

fn push_refs(dir: &Path, remote: &str, auth: &[String], refspecs: &[String]) -> Result<(), String> {
    if refspecs.is_empty() {
        return Ok(());
    }
    let mut a: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    a.extend(["push", "-q", remote]);
    a.extend(refspecs.iter().map(String::as_str));
    git_out(dir, &a).map(|_| ())
}

/// The last lines of a long output, for a rejection message.
fn tail(s: &str, n: usize) -> String {
    let lines: Vec<&str> = s.lines().collect();
    lines[lines.len().saturating_sub(n)..].join("\n")
}

/// Whether a merger renewed its heartbeat in the last [`HEARTBEAT_STALE_SECS`].
pub fn merger_alive(dir: &Path, remote: &str, auth: &[String]) -> bool {
    let Ok(out) = ls_remote(dir, remote, auth, HEARTBEAT_REF) else {
        return false;
    };
    let Some(sha) = out.split_whitespace().next() else {
        return false;
    };
    let mut f: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    f.extend(["fetch", "-q", remote, HEARTBEAT_REF]);
    if git_out(dir, &f).is_err() {
        return false;
    }
    let msg = git_out(dir, &["log", "-1", "--format=%s", sha]).unwrap_or_default();
    heartbeat_fresh(&msg, unix_now())
}

/// Whether a heartbeat message ("queue-merger: alive at <unix>") is fresh at `now`.
pub fn heartbeat_fresh(msg: &str, now: u64) -> bool {
    msg.trim()
        .strip_prefix("queue-merger: alive at ")
        .and_then(|t| t.parse::<u64>().ok())
        .is_some_and(|t| now.saturating_sub(t) < HEARTBEAT_STALE_SECS)
}

fn beat(dir: &Path, remote: &str, auth: &[String]) {
    let msg = format!("queue-merger: alive at {}", unix_now());
    // A failed beat is logged (22:11-22:20 the beats stopped while the lock's renewals went on).
    match git_out(dir, &["commit-tree", EMPTY_TREE, "-m", &msg]) {
        Ok(c) => {
            if let Err(e) = push_refs(
                dir,
                remote,
                auth,
                &[format!("+{}:{HEARTBEAT_REF}", c.trim())],
            ) {
                eprintln!("merge-queue: renewing the heartbeat failed: {e}");
            }
        }
        Err(e) => eprintln!("merge-queue: making the heartbeat commit failed: {e}"),
    }
}

/// The batch rebased onto `base`: its head, the applied pushes with the commit each ends at, and
/// the pushes rejected for a conflict to resolve by hand.
struct Applied {
    head: String,
    applied: Vec<(Entry, String)>,
    rejected: Vec<(Entry, String)>,
}

fn apply(dir: &Path, base: &str, entries: &[Entry]) -> Result<Applied, String> {
    apply_with(dir, base, entries, false)
}

/// The batch rebased onto `base`. A generated-only conflict takes main's side, and its generators
/// rerun once over the whole batch, their changes committed on top (`regen_each` reruns them at
/// each conflict instead, which tells which push a failing generator comes from).
fn apply_with(
    dir: &Path,
    base: &str,
    entries: &[Entry],
    regen_each: bool,
) -> Result<Applied, String> {
    let mut head = base.to_string();
    let mut applied = vec![];
    let mut rejected = vec![];
    let mut pending: Vec<crate::gen_check::Generator> = vec![];
    // A check leaves regenerated files behind when it fails (21:45: every later checkout failed
    // on them): the worktree is the merger's, so it starts clean.
    let _ = git(dir, &["rebase", "--abort"]);
    git_out(dir, &["reset", "-q", "--hard"])?;
    git_out(dir, &["clean", "-fdq"])?;
    for e in entries {
        git_out(dir, &["checkout", "-q", "-f", "--detach", &e.commit])?;
        match crate::push::rebase_with_regen(dir, &["rebase", &head], regen_each) {
            Ok(gens) => {
                for g in gens {
                    if !pending.iter().any(|p| p.name == g.name) {
                        pending.push(g);
                    }
                }
                head = git_out(dir, &["rev-parse", "HEAD"])?.trim().to_string();
                applied.push((e.clone(), head.clone()));
            }
            Err(out) => rejected.push((
                e.clone(),
                format!(
                    "conflicts with main or an earlier queued push (rebase on main and push again):\n{}",
                    tail(&out, 15)
                ),
            )),
        }
    }
    git_out(dir, &["checkout", "-q", "--detach", &head])?;
    if !pending.is_empty() {
        let owners: Vec<&crate::gen_check::Generator> = pending.iter().collect();
        if let Err(e) = crate::push::regenerate(dir, &owners, &[]) {
            eprintln!("merge-queue: {e} over the batch; regenerating at each conflict instead");
            return apply_with(dir, base, entries, true);
        }
        if !git(dir, &["diff", "--cached", "--quiet"])?.0 {
            let names: Vec<&str> = pending.iter().map(|g| g.name.as_str()).collect();
            git_out(
                dir,
                &[
                    "commit",
                    "-q",
                    "-m",
                    &format!(
                        "merge-queue: regenerate {} over the batch (generated-only rebase conflicts)",
                        names.join(", ")
                    ),
                ],
            )?;
            head = git_out(dir, &["rev-parse", "HEAD"])?.trim().to_string();
        }
    }
    Ok(Applied {
        head,
        applied,
        rejected,
    })
}

/// What a merge round did.
#[derive(Debug, PartialEq, Eq)]
pub enum Round {
    /// Nothing queued.
    Idle,
    /// Main moved under the batch (a push through the lock): merge again.
    Moved,
    /// Landed (as this main commit) these pushes, and rejected those.
    Done {
        landed: Vec<(String, String)>,
        rejected: Vec<String>,
    },
}

/// One round: the queued pushes rebased onto `remote`'s main, checked (`check` runs in `dir` on
/// the checked-out batch), bisected on failure, landed, and their outcomes recorded.
pub fn round(
    dir: &Path,
    remote: &str,
    auth: &[String],
    check: &dyn Fn(&Path, &[String]) -> Result<(), String>,
    retry: &dyn Fn(&Path, &str) -> Result<(), String>,
    held: bool,
) -> Result<Round, String> {
    let mut f: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    f.extend(["fetch", "-q", remote, "main"]);
    git_out(dir, &f)?;
    let base = git_out(dir, &["rev-parse", &format!("{remote}/main")])?
        .trim()
        .to_string();
    let mut queued = parse_refs(
        &ls_remote(dir, remote, auth, &format!("{QUEUE_PREFIX}*"))?,
        QUEUE_PREFIX,
    );
    if queued.is_empty() {
        return Ok(Round::Idle);
    }
    // The queued commits, by their refs.
    let mut f: Vec<String> = auth.to_vec();
    f.extend(["fetch".into(), "-q".into(), remote.into()]);
    f.extend(queued.iter().map(|e| e.refname.clone()));
    git_out(dir, &f.iter().map(String::as_str).collect::<Vec<_>>())?;
    let mut rejected: Vec<(Entry, String)> = vec![];
    let mut batch = loop {
        let mut a = apply(dir, &base, &queued)?;
        rejected.extend(std::mem::take(&mut a.rejected));
        if a.applied.is_empty() {
            break a;
        }
        match check(dir, &sides(dir, &base, &a.applied)?) {
            Ok(()) => break a,
            Err(why) => {
                let pushes: Vec<Entry> = a.applied.iter().map(|(e, _)| e.clone()).collect();
                // A push whose crates the errors name (the only one) is confirmed by the batch
                // passing without it, which check also clears the rest to land; otherwise the
                // shortest failing prefix's last push is the culprit (a single push needs no
                // search).
                if let Some(i) = named_culprit(dir, &base, &a.applied, &why)
                    && pushes.len() > 1
                {
                    let rest: Vec<Entry> = pushes
                        .iter()
                        .enumerate()
                        .filter(|(j, _)| *j != i)
                        .map(|(_, e)| e.clone())
                        .collect();
                    let r = apply(dir, &base, &rest)?;
                    if r.rejected.is_empty()
                        && !r.applied.is_empty()
                        && check(dir, &sides(dir, &base, &r.applied)?).is_ok()
                    {
                        eprintln!(
                            "merge-queue: {} fails the batch's check (the errors name its crates): rejected",
                            pushes[i].refname
                        );
                        rejected.push((
                            pushes[i].clone(),
                            format!("fails the check:\n{}", tail(&why, 25)),
                        ));
                        break r;
                    }
                }
                let (mut lo, mut hi) = (1, pushes.len());
                let mut why_hi = why;
                while lo < hi {
                    let mid = (lo + hi) / 2;
                    let p = apply(dir, &base, &pushes[..mid])?;
                    match check(dir, &sides(dir, &base, &p.applied)?) {
                        Ok(()) => lo = mid + 1,
                        Err(w) => {
                            hi = mid;
                            why_hi = w;
                        }
                    }
                }
                let culprit = pushes[hi - 1].clone();
                eprintln!(
                    "merge-queue: {} fails the batch's check: rejected",
                    culprit.refname
                );
                rejected.push((
                    culprit.clone(),
                    format!("fails the check:\n{}", tail(&why_hi, 25)),
                ));
                queued = pushes.into_iter().filter(|e| e != &culprit).collect();
                if queued.is_empty() {
                    break Applied {
                        head: base.clone(),
                        applied: vec![],
                        rejected: vec![],
                    };
                }
            }
        }
    };
    let mut landed = vec![];
    if !batch.applied.is_empty() {
        // The merger holds the lock for its whole run (`held`); a single round takes it here.
        let lock = if held {
            None
        } else {
            Some(acquire(dir, remote, auth, "merge-queue", 45 * 60)?)
        };
        let mut f: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
        f.extend(["fetch", "-q", remote, "main"]);
        if git_out(dir, &f).is_err() {
            if let Some(l) = &lock {
                release(dir, remote, auth, l);
            }
            return Ok(Round::Moved);
        }
        let now = git_out(dir, &["rev-parse", &format!("{remote}/main")])?
            .trim()
            .to_string();
        let mut head = batch.head.clone();
        let mut applied = batch.applied.clone();
        if now != base {
            // Pushes through the lock landed during the check: holding the lock (so main stays
            // put), the batch is rebased onto them and rechecked only for what they can affect
            // (`pre-push --retry-incoming`, as a push's retry), instead of starting over.
            let old: Vec<String> =
                git_out(dir, &["rev-list", "--reverse", &format!("{base}..{head}")])?
                    .lines()
                    .map(String::from)
                    .collect();
            git_out(dir, &["checkout", "-q", "--detach", &head])?;
            let ok = rebase_with(dir, &["rebase", &now]).is_ok()
                && retry(dir, &format!("{base}..{now}")).is_ok();
            if !ok {
                let _ = git(dir, &["checkout", "-q", "--detach", &now]);
                if let Some(l) = &lock {
                    release(dir, remote, auth, l);
                }
                return Ok(Round::Moved);
            }
            head = git_out(dir, &["rev-parse", "HEAD"])?.trim().to_string();
            let new: Vec<String> =
                git_out(dir, &["rev-list", "--reverse", &format!("{now}..{head}")])?
                    .lines()
                    .map(String::from)
                    .collect();
            // Each push's last commit, by position (all at the batch's head if the rebase dropped
            // a commit that was already upstream).
            for (_, at) in applied.iter_mut() {
                *at = match old.iter().position(|c| c == at) {
                    Some(i) if old.len() == new.len() => new[i].clone(),
                    _ => head.clone(),
                };
            }
        }
        let pushed = push_refs(dir, remote, auth, &[format!("{head}:refs/heads/main")]);
        if let Some(l) = &lock {
            release(dir, remote, auth, l);
        }
        if pushed.is_err() {
            return Ok(Round::Moved);
        }
        for (e, at) in &applied {
            landed.push((e.refname.clone(), at.clone()));
        }
        batch.applied = applied;
    }
    // Outcomes: landed/<holder>/<seq> at the push's last commit on main, rejected/<holder>/<seq>
    // over the push with the reason; then the queue refs go.
    let mut refspecs: Vec<String> = vec![];
    for (e, at) in &batch.applied {
        let name = e.refname.replacen(QUEUE_PREFIX, LANDED_PREFIX, 1);
        refspecs.push(format!("+{at}:{name}"));
        refspecs.push(format!(":{}", e.refname));
    }
    for (e, why) in &rejected {
        let msg = format!("rejected: {} {why}", e.refname);
        let c = git_out(
            dir,
            &["commit-tree", EMPTY_TREE, "-p", &e.commit, "-m", &msg],
        )?;
        let name = e.refname.replacen(QUEUE_PREFIX, REJECTED_PREFIX, 1);
        refspecs.push(format!("+{}:{name}", c.trim()));
        refspecs.push(format!(":{}", e.refname));
    }
    push_refs(dir, remote, auth, &refspecs)?;
    for (e, at) in &batch.applied {
        log_push_remote(
            dir,
            remote,
            auth,
            &format!(
                "merge-queue ({}, batch of {})",
                e.holder,
                batch.applied.len()
            ),
            0.0,
            0.0,
            &at[..12.min(at.len())],
        );
    }
    Ok(Round::Done {
        landed,
        rejected: rejected.into_iter().map(|(e, _)| e.refname).collect(),
    })
}

/// The check of a batch: `cargo xtask pre-push --no-fetch --check-only` on the checked-out tree.
/// The recheck of a batch rebased onto pushes that landed during its check (`range` is what came
/// in): `cargo xtask pre-push --no-fetch --check-only --retry-incoming RANGE`.
fn pre_push_retry(dir: &Path, range: &str, base: &str) -> Result<(), String> {
    // `--base` when the batch's pre-push knows it (the merger's remote need not be `origin`).
    let knows_base = std::fs::read_to_string(dir.join("xtask/src/prepush.rs"))
        .is_ok_and(|s| s.contains("\"base\""));
    let base_args: Vec<&str> = if knows_base {
        vec!["--base", base]
    } else {
        vec![]
    };
    let o = std::process::Command::new("cargo")
        .args([
            "xtask",
            "pre-push",
            "--no-fetch",
            "--check-only",
            "--retry-incoming",
            range,
        ])
        .args(&base_args)
        .current_dir(dir)
        .output()
        .map_err(|e| format!("cargo xtask pre-push: {e}"))?;
    if o.status.success() {
        Ok(())
    } else {
        Err(format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        ))
    }
}

/// The crate directories (`crates/<name>`) a text names.
pub fn crates_named(text: &str) -> std::collections::BTreeSet<String> {
    let mut out = std::collections::BTreeSet::new();
    let mut rest = text;
    while let Some(i) = rest.find("crates/") {
        let tail = &rest[i + "crates/".len()..];
        let name: String = tail
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '-' || *c == '_')
            .collect();
        if !name.is_empty() && tail[name.len()..].starts_with('/') {
            out.insert(format!("crates/{name}"));
        }
        rest = tail;
    }
    out
}

/// The index of the one applied push whose changed files lie in the crates a failing check's
/// output names (compiler errors, gen-check's differing files); `None` when no push or several
/// do.
fn named_culprit(
    dir: &Path,
    base: &str,
    applied: &[(Entry, String)],
    output: &str,
) -> Option<usize> {
    let named = crates_named(output);
    if named.is_empty() {
        return None;
    }
    let mut prev = base.to_string();
    let mut hits = vec![];
    for (i, (_, at)) in applied.iter().enumerate() {
        let files = git_out(dir, &["diff", "--name-only", &format!("{prev}..{at}")]).ok()?;
        if !crates_named(&files).is_disjoint(&named) {
            hits.push(i);
        }
        prev = at.clone();
    }
    (hits.len() == 1).then(|| hits[0])
}

/// The sides of a batch for its check (`pre-push --batch-sides`): the commits landed on main since
/// the oldest of its pushes was checked, then each push's commits in the batch.
fn sides(dir: &Path, base: &str, applied: &[(Entry, String)]) -> Result<Vec<String>, String> {
    // The oldest check: the merge base with main furthest from it.
    let mut oldest = (0usize, base.to_string());
    for (e, _) in applied {
        let mb = git_out(dir, &["merge-base", &e.commit, base])?
            .trim()
            .to_string();
        let n: usize = git_out(dir, &["rev-list", "--count", &format!("{mb}..{base}")])?
            .trim()
            .parse()
            .unwrap_or(0);
        if n > oldest.0 {
            oldest = (n, mb);
        }
    }
    let mut out = vec![format!("{}..{base}", oldest.1)];
    let mut prev = base.to_string();
    for (_, at) in applied {
        out.push(format!("{prev}..{at}"));
        prev = at.clone();
    }
    Ok(out)
}

/// The check of a batch: `cargo xtask pre-push --no-fetch --check-only --batch-sides SIDES` on the
/// checked-out tree.
fn pre_push_check(dir: &Path, sides: &[String], base: &str) -> Result<(), String> {
    // The batch's own pre-push when it knows `--batch-sides` and `--base`; a tree from before
    // them gets this binary's (the merger is built in its worktree, so its checks run on the
    // checked-out batch).
    let tree = std::fs::read_to_string(dir.join("xtask/src/prepush.rs")).unwrap_or_default();
    let own = tree.contains("batch-sides") && tree.contains("\"base\"");
    let mut cmd = if own {
        let mut c = std::process::Command::new("cargo");
        c.arg("xtask");
        c
    } else {
        std::process::Command::new(std::env::current_exe().map_err(|e| e.to_string())?)
    };
    cmd.args([
        "pre-push",
        "--no-fetch",
        "--check-only",
        "--base",
        base,
        "--batch-sides",
    ])
    .arg(sides.join(","));
    let o = cmd
        .current_dir(dir)
        .output()
        .map_err(|e| format!("cargo xtask pre-push: {e}"))?;
    if o.status.success() {
        Ok(())
    } else {
        Err(format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        ))
    }
}

/// The push lock's holder while a merger runs: a push still on the lock path waits and prints it.
pub const MERGER_LOCK_HOLDER: &str =
    "merge-queue (pull origin main: your push binary predates the merge queue)";

/// Takes the push lock for the merger: over a lock a previous merger left (its holder is
/// [`MERGER_LOCK_HOLDER`]), else by waiting for the current holder.
fn take_lock(dir: &Path, remote: &str, auth: &[String]) -> Result<String, String> {
    if let Some((holder, _, sha)) = crate::push::read_lock(dir, remote, auth)?
        && holder == MERGER_LOCK_HOLDER
    {
        return crate::push::renew(
            dir,
            remote,
            auth,
            MERGER_LOCK_HOLDER,
            &sha,
            crate::push::LOCK_LEASE_SECS,
            unix_now(),
        );
    }
    // Every second: lock pushers poll every 10 s, so a merger waiting behind them takes the lock
    // as soon as it is released.
    let start = unix_now();
    let mut last = String::new();
    loop {
        match crate::push::try_acquire(
            dir,
            remote,
            auth,
            MERGER_LOCK_HOLDER,
            crate::push::LOCK_LEASE_SECS,
            unix_now(),
        ) {
            Ok(Ok(commit)) => return Ok(commit),
            Ok(Err((who, _))) => {
                if who != last {
                    eprintln!("merge-queue: waiting for the push lock ({who})");
                    last = who;
                }
            }
            Err(e) => eprintln!("merge-queue: reading the push lock failed: {e}"),
        }
        if unix_now().saturating_sub(start) > 45 * 60 {
            return Err("merge-queue: the push lock stayed held for 45 minutes".into());
        }
        std::thread::sleep(std::time::Duration::from_secs(1));
    }
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let once = args.iter().any(|a| a == "--once");
    let remote = args
        .iter()
        .position(|a| a == "--remote")
        .and_then(|i| args.get(i + 1))
        .cloned()
        .unwrap_or_else(|| "origin".into());
    let dir = crate::util::repo_root();
    let auth = auth_options();
    // The merger holds the push lock for its whole run, renewed with the heartbeat: pushes left
    // on the lock path (a binary from before the queue) wait and print its holder, which tells
    // them to pull, and the merger's landings never wait. A lock a previous merger left is taken
    // over.
    // The lock commit we hold ("" while we hold none): the heartbeat thread renews it.
    let lock = std::sync::Arc::new(std::sync::Mutex::new(String::new()));
    let held = |lock: &std::sync::Mutex<String>| lock.lock().map(|l| l.clone()).unwrap_or_default();
    // The heartbeat renews every minute on its own thread, from the start: a round (a batch's
    // check) or the wait for the lock takes longer than the 3 minutes after which pushers stop
    // queueing.
    {
        let (dir, remote, auth, lock) = (dir.clone(), remote.clone(), auth.clone(), lock.clone());
        std::thread::spawn(move || {
            loop {
                beat(&dir, &remote, &auth);
                let ours = held(&lock);
                if !ours.is_empty() {
                    let renewed = crate::push::renew(
                        &dir,
                        &remote,
                        &auth,
                        MERGER_LOCK_HOLDER,
                        &ours,
                        crate::push::LOCK_LEASE_SECS,
                        unix_now(),
                    );
                    if let Err(e) = &renewed {
                        eprintln!(
                            "merge-queue: renewing the push lock failed ({e}); taking it again"
                        );
                    }
                    if let Ok(mut l) = lock.lock() {
                        *l = renewed.unwrap_or_default();
                    }
                }
                std::thread::sleep(std::time::Duration::from_secs(60));
            }
        });
    }
    loop {
        if held(&lock).is_empty() {
            let c = take_lock(&dir, &remote, &auth)?;
            if let Ok(mut l) = lock.lock() {
                *l = c;
            }
        }
        let base = format!("{remote}/main");
        let check = |d: &Path, s: &[String]| pre_push_check(d, s, &base);
        let retry = |d: &Path, r: &str| pre_push_retry(d, r, &base);
        match round(&dir, &remote, &auth, &check, &retry, true) {
            Ok(Round::Idle) => {
                if once {
                    let ours = lock.lock().map(|l| l.clone()).unwrap_or_default();
                    release(&dir, &remote, &auth, &ours);
                    return Ok(());
                }
                std::thread::sleep(std::time::Duration::from_secs(10));
            }
            Ok(Round::Moved) => eprintln!("merge-queue: main moved under the batch; merging again"),
            Ok(Round::Done { landed, rejected }) => {
                for (r, at) in &landed {
                    println!("merge-queue: {r} landed as {}", &at[..12.min(at.len())]);
                }
                for r in &rejected {
                    println!("merge-queue: {r} rejected");
                }
            }
            Err(e) => {
                eprintln!("merge-queue: {e}");
                if once {
                    return Err(e);
                }
                std::thread::sleep(std::time::Duration::from_secs(30));
            }
        }
    }
}

/// The landed and rejected outcomes of `holder`'s queued pushes, printed and deleted; the
/// rejections' count.
pub fn report_outcomes(dir: &Path, remote: &str, auth: &[String], holder: &str) -> usize {
    let holder = sanitize(holder);
    let mut rejected = 0;
    let mut delete: Vec<String> = vec![];
    for (prefix, landed) in [(LANDED_PREFIX, true), (REJECTED_PREFIX, false)] {
        let Ok(out) = ls_remote(dir, remote, auth, &format!("{prefix}{holder}/*")) else {
            continue;
        };
        for e in parse_refs(&out, prefix) {
            if landed {
                println!(
                    "push: queue/{holder}/{} landed: {} is on {remote}/main",
                    e.seq,
                    &e.commit[..12.min(e.commit.len())]
                );
            } else {
                let mut f: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
                f.extend(["fetch", "-q", remote, &e.refname]);
                let _ = git_out(dir, &f);
                let msg =
                    git_out(dir, &["log", "-1", "--format=%B", &e.commit]).unwrap_or_default();
                println!(
                    "push: queue/{holder}/{} was REJECTED by the merge queue: {msg}",
                    e.seq
                );
                rejected += 1;
            }
            delete.push(format!(":{}", e.refname));
        }
    }
    let _ = push_refs(dir, remote, auth, &delete);
    rejected
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::push::git;

    /// spec 004 FR13: a failing batch whose errors name the crates of one push only rejects that
    /// push after one more check (the batch without it), with no bisect.
    #[test]
    fn a_push_the_errors_name_is_rejected_without_a_bisect() {
        assert_eq!(
            crates_named("error[E0425]: x\n --> crates/slean-b/src/y.rs:1:1\ncrates/ and crates/x"),
            ["crates/slean-b".to_string()].into_iter().collect()
        );
        let base = std::env::temp_dir().join(format!("slean-mq-named-{}", std::process::id()));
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
        std::fs::write(a.join("README"), "0\n").unwrap();
        run(&a, &["add", "README"]);
        run(&a, &["commit", "-q", "-m", "init"]);
        run(&a, &["push", "-q", "origin", "HEAD:main"]);
        let queue = |name: &str, file: &str, seq: u64| {
            let d = clone(name);
            std::fs::create_dir_all(d.join(file).parent().unwrap()).unwrap();
            std::fs::write(d.join(file), "x\n").unwrap();
            run(&d, &["add", file]);
            run(&d, &["commit", "-q", "-m", name]);
            run(
                &d,
                &[
                    "push",
                    "-q",
                    "origin",
                    &format!("HEAD:{}", queue_ref(name, seq)),
                ],
            );
        };
        queue("q1", "crates/slean-a/x.rs", 1);
        queue("q2", "crates/slean-b/y.rs", 2);
        queue("q3", "crates/slean-c/z.rs", 3);
        queue("q4", "crates/slean-d/w.rs", 4);
        let m = clone("merger");
        let checks = std::cell::Cell::new(0);
        let check = |dir: &Path, _: &[String]| -> Result<(), String> {
            checks.set(checks.get() + 1);
            if dir.join("crates/slean-b/y.rs").exists() {
                Err("error[E0308]: mismatched types\n --> crates/slean-b/y.rs:1:1".into())
            } else {
                Ok(())
            }
        };
        let r = round(&m, "origin", &[], &check, &|_, _| Ok(()), false).unwrap();
        let Round::Done { landed, rejected } = r else {
            panic!("{r:?}");
        };
        assert_eq!(rejected, vec!["refs/heads/queue/q2/2"]);
        assert_eq!(landed.len(), 3);
        // The batch, then the batch without q2 (a bisect of four would check twice more).
        assert_eq!(checks.get(), 2);
    }

    /// spec 004 FR13: queued pushes are taken oldest first; holder names become ref components.
    #[test]
    fn the_queue_is_ordered_by_sequence() {
        let ls = "bbb\trefs/heads/queue/tactics/20\naaa\trefs/heads/queue/oracle/10\nccc\trefs/heads/queue/frontend/20\nddd\trefs/heads/other\n";
        let q = parse_refs(ls, QUEUE_PREFIX);
        let names: Vec<(&str, u64)> = q.iter().map(|e| (e.holder.as_str(), e.seq)).collect();
        assert_eq!(
            names,
            vec![("oracle", 10), ("frontend", 20), ("tactics", 20)]
        );
        assert_eq!(
            queue_ref("elaborator core", 7),
            "refs/heads/queue/elaborator-core/7"
        );
        assert!(heartbeat_fresh("queue-merger: alive at 1000", 1100));
        assert!(!heartbeat_fresh(
            "queue-merger: alive at 1000",
            1000 + HEARTBEAT_STALE_SECS
        ));
        assert!(!heartbeat_fresh("something else", 1000));
    }

    /// spec 004 FR13: a round lands every queued push that passes, in order, rejects a push that
    /// conflicts and, when the batch fails its check, only the push that makes it fail; each
    /// outcome is a ref its pusher's next push reports.
    #[test]
    fn the_merge_queue_lands_batches_and_rejects_only_culprits() {
        let base = std::env::temp_dir().join(format!("slean-mq-{}", std::process::id()));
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
        std::fs::write(a.join("shared"), "0\n").unwrap();
        run(&a, &["add", "shared"]);
        run(&a, &["commit", "-q", "-m", "init"]);
        run(&a, &["push", "-q", "origin", "HEAD:main"]);
        // Four pushers queue on the same main: two clean, one that conflicts with the first
        // (both rewrite `shared`), one whose file the check refuses.
        let queue = |name: &str, file: &str, content: &str, seq: u64| {
            let d = clone(name);
            std::fs::write(d.join(file), content).unwrap();
            run(&d, &["add", file]);
            run(&d, &["commit", "-q", "-m", name]);
            run(
                &d,
                &[
                    "push",
                    "-q",
                    "origin",
                    &format!("HEAD:{}", queue_ref(name, seq)),
                ],
            );
        };
        queue("p1", "shared", "1\n", 1);
        queue("p2", "two", "2\n", 2);
        queue("p3", "shared", "3\n", 3);
        queue("p4", "bad", "x\n", 4);
        let m = clone("merger");
        let seen_sides = std::cell::RefCell::new(Vec::<Vec<String>>::new());
        let check = |dir: &Path, sides: &[String]| -> Result<(), String> {
            seen_sides.borrow_mut().push(sides.to_vec());
            if dir.join("bad").exists() {
                Err("error: `bad` is not allowed".into())
            } else {
                Ok(())
            }
        };
        let r = round(&m, "origin", &[], &check, &|_, _| Ok(()), false).unwrap();
        let Round::Done { landed, rejected } = r else {
            panic!("{r:?}");
        };
        assert_eq!(
            landed.iter().map(|(r, _)| r.as_str()).collect::<Vec<_>>(),
            vec!["refs/heads/queue/p1/1", "refs/heads/queue/p2/2"]
        );
        assert_eq!(
            rejected,
            vec!["refs/heads/queue/p3/3", "refs/heads/queue/p4/4"]
        );
        // The batch's check got its sides: what landed since the pushes' checks (nothing: all
        // pushed on the same main), then each applied push; the bisect checked the prefix p1, p2.
        {
            let seen = seen_sides.borrow();
            assert_eq!(seen.iter().map(Vec::len).collect::<Vec<_>>(), vec![4, 3, 3]);
            let (a, b) = seen[0][0].split_once("..").unwrap();
            assert_eq!(a, b, "{:?}", seen[0]);
            assert!(
                seen[0][1..]
                    .iter()
                    .all(|r| r.split_once("..").is_some_and(|(x, y)| x != y))
            );
        }
        // Main has p1 then p2 on top of init; the queue is empty; outcomes are refs.
        run(&m, &["fetch", "-q", "origin", "main"]);
        let log = git_out(&m, &["log", "--format=%s", "origin/main"]).unwrap();
        assert_eq!(log.lines().collect::<Vec<_>>(), vec!["p2", "p1", "init"]);
        assert!(
            ls_remote(&m, "origin", &[], "refs/heads/queue/*")
                .unwrap()
                .trim()
                .is_empty()
        );
        let rej = ls_remote(&m, "origin", &[], "refs/heads/rejected/*").unwrap();
        assert!(
            rej.contains("rejected/p3/3") && rej.contains("rejected/p4/4"),
            "{rej}"
        );
        // p4's pusher sees why; the refs are cleared once reported.
        let p4 = base.join("p4");
        assert_eq!(report_outcomes(&p4, "origin", &[], "p4"), 1);
        assert!(
            !ls_remote(&m, "origin", &[], "refs/heads/rejected/*")
                .unwrap()
                .contains("p4")
        );
        assert_eq!(
            round(&m, "origin", &[], &check, &|_, _| Ok(()), false).unwrap(),
            Round::Idle
        );
        // A push through the lock lands during the batch's check: the batch is rebased onto it
        // and rechecked for what came in (the retry, with that range), not started over.
        queue("p5", "five", "5\n", 5);
        let a2 = base.join("a");
        let pushed = std::cell::Cell::new(false);
        let check_and_push = |dir: &Path, s: &[String]| -> Result<(), String> {
            if !pushed.replace(true) {
                run(&a2, &["pull", "-q", "--rebase", "origin", "main"]);
                std::fs::write(a2.join("six"), "6\n").unwrap();
                run(&a2, &["add", "six"]);
                run(&a2, &["commit", "-q", "-m", "through the lock"]);
                run(&a2, &["push", "-q", "origin", "HEAD:main"]);
            }
            check(dir, s)
        };
        let ranges = std::cell::RefCell::new(vec![]);
        let retry = |_: &Path, range: &str| -> Result<(), String> {
            ranges.borrow_mut().push(range.to_string());
            Ok(())
        };
        let r = round(&m, "origin", &[], &check_and_push, &retry, false).unwrap();
        assert!(
            matches!(&r, Round::Done { landed, .. } if landed.len() == 1),
            "{r:?}"
        );
        assert_eq!(ranges.borrow().len(), 1);
        run(&m, &["fetch", "-q", "origin", "main"]);
        let log = git_out(&m, &["log", "--format=%s", "-3", "origin/main"]).unwrap();
        assert_eq!(
            log.lines().collect::<Vec<_>>(),
            vec!["p5", "through the lock", "p2"]
        );
    }
}
