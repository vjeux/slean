//! The lander (spec 004 FR16/FR16): agents `cargo xtask submit` their gated HEAD to
//! `land/<holder>`; one `cargo xtask lander` loop composes every ready branch onto main in a
//! warm persistent worktree, checks the union once (an incremental build, through `cargo xtask
//! push`, which also takes the push lock for the push itself), lands it, and bounces
//! a branch that conflicts or fails (`bounced/<holder>`, the error in its message).

use std::path::{Path, PathBuf};
use std::process::Command;

fn git(dir: &Path, args: &[&str]) -> Result<(bool, String), String> {
    // Fetches and pushes authenticate like `cargo xtask push` (the GitHub CLI's token).
    let mut full: Vec<String> = vec![];
    if matches!(args.first(), Some(&"push") | Some(&"fetch")) {
        full.extend(crate::push::auth_options());
    }
    full.extend(crate::push::both_names(args).iter().map(|a| a.to_string()));
    let refs: Vec<&str> = full.iter().map(String::as_str).collect();
    if let Some(r) = crate::relay::intercept(dir, &refs) {
        let (ok, out, err) = r?;
        return Ok((ok, out + &err));
    }
    let o = Command::new("git")
        .args(&full)
        .current_dir(dir)
        .output()
        .map_err(|e| format!("git {}: {e}", crate::relay::shown(args)))?;
    let mut s = String::from_utf8_lossy(&o.stdout).to_string();
    s.push_str(&String::from_utf8_lossy(&o.stderr));
    Ok((o.status.success(), s))
}

fn holder() -> Result<String, String> {
    std::env::var("SLEAN_PUSH_HOLDER")
        .ok()
        .map(|h| h.trim().replace([' ', '/'], "-"))
        .filter(|h| !h.is_empty())
        .ok_or_else(|| "set SLEAN_PUSH_HOLDER".to_string())
}

/// spec 004 FR19, spec 006 FR7: the commits the lander and `cargo xtask push` make themselves
/// (deduplicated manifests, a rewritten Cargo.lock) carry the checkout's own
/// git identity, never one written in the repository. Err, naming the fix, when `dir` has no
/// `user.name` or `user.email`: those commits would fail, and the lander's are best effort.
pub fn commit_identity(dir: &Path) -> Result<(), String> {
    commit_identity_with(dir, &[])
}

/// [`commit_identity`] with extra environment for git (tests: no global configuration).
fn commit_identity_with(dir: &Path, envs: &[(&str, &std::ffi::OsStr)]) -> Result<(), String> {
    for key in ["user.name", "user.email"] {
        let o = Command::new("git")
            .args(["config", "--get", key])
            .envs(envs.iter().copied())
            .current_dir(dir)
            .output()
            .map_err(|e| format!("git config --get {key}: {e}"))?;
        if !o.status.success() || String::from_utf8_lossy(&o.stdout).trim().is_empty() {
            return Err(format!(
                "no git {key} in {}: set one (`git config {key} <value>`) for the commits the lander and push make",
                dir.display()
            ));
        }
    }
    Ok(())
}

/// `cargo xtask submit [--status]`: push HEAD (gated by the agent) to `land/<holder>`, or print
/// that branch's state.
pub fn submit(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let dir = std::env::current_dir().map_err(|e| e.to_string())?;
    let h = holder()?;
    if args.iter().any(|a| a == "--status") {
        let _ = git(
            &dir,
            &[
                // Pattern refspecs with --prune: a landed (deleted) branch disappears locally too (an
                // exact refspec for a missing branch failed the whole fetch, IR Dec 10).
                "fetch",
                "-q",
                "--prune",
                "origin",
                "+refs/heads/main:refs/remotes/origin/main",
                "+refs/heads/land/*:refs/remotes/origin/land/*",
                "+refs/heads/bounced/*:refs/remotes/origin/bounced/*",
            ],
        );
        let (b, msg) = git(
            &dir,
            &["log", "-1", "--format=%B", &format!("origin/bounced/{h}")],
        )?;
        if b {
            println!("bounced: {}", msg.trim());
        }
        let (l, tip) = git(&dir, &["rev-parse", &format!("origin/land/{h}")])?;
        if l {
            println!("pending: land/{h} at {}", tip.trim());
        } else {
            println!("no land/{h} branch (landed, bounced or never submitted)");
        }
        // spec 004 FR19: what the lander is doing (its lander-status branch, updated each minute).
        let _ = git(
            &dir,
            &[
                "fetch",
                "-q",
                "origin",
                "+refs/heads/lander-status:refs/remotes/origin/lander-status",
            ],
        );
        if let Ok((true, s)) = git(&dir, &["show", "origin/lander-status:status.txt"]) {
            print!("{s}");
        }
        return Ok(());
    }
    // (Whoever rebases here the next time has the driver .gitattributes names.)
    crate::merge_lines::register(&dir)?;
    pre_submit_checks(&dir, !args.iter().any(|a| a == "--no-check"), &h)?;
    let (ok, out) = git(
        &dir,
        &["push", "-f", "origin", &format!("HEAD:refs/heads/land/{h}")],
    )?;
    if !ok {
        return Err(format!("submit: {out}"));
    }
    let _ = git(
        &dir,
        &["push", "origin", &format!(":refs/heads/bounced/{h}")],
    );
    // spec 004 FR16: the tree's last landing gate (target/landing-gate.txt, when it tested these
    // sources) rides to the lander's summary as `gate/<holder>`: a commit (HEAD's tree) whose
    // message is the verdict line and the tip it was submitted with. No gate is enforced.
    let key = crate::util::source_key(&dir).unwrap_or_default();
    // The gate of these sources from any worktree on this machine (by source key), else this
    // tree's last.
    let gate = std::env::var_os("HOME")
        .and_then(|h| {
            std::fs::read_to_string(
                std::path::PathBuf::from(h).join(format!(".cache/slean/landing-gates/{key}.txt")),
            )
            .ok()
        })
        .or_else(|| std::fs::read_to_string(dir.join("target/landing-gate.txt")).ok())
        .unwrap_or_default();
    let gate = if !gate.is_empty() && gate.contains(&format!("source={key} ")) {
        gate.trim().to_string()
    } else {
        "none recorded for these sources".to_string()
    };
    let tip = git(&dir, &["rev-parse", "HEAD"])?.1.trim().to_string();
    if let Ok((true, c)) = git(
        &dir,
        &[
            "commit-tree",
            "HEAD^{tree}",
            "-m",
            &format!("landing gate: {gate}\ntip: {tip}"),
        ],
    ) {
        let _ = git(
            &dir,
            &[
                "push",
                "-f",
                "origin",
                &format!("{}:refs/heads/gate/{h}", c.trim()),
            ],
        );
    }
    println!("submit: landing gate: {gate}");
    println!("submit: HEAD is on land/{h}; the lander lands it (cargo xtask submit --status)");
    Ok(())
}

/// Whole words (case-insensitive) that mark a commit as a bug fix requiring a `Sweep:` line
/// naming the audited sibling sites (spec 006 FR14).
const BUG_FIX_WORDS: &[&str] = &[
    "fix",
    "fixes",
    "fixed",
    "fixing",
    "bug",
    "bugs",
    "regression",
    "regressions",
    "crash",
    "crashes",
    "crashed",
    "crashing",
    "leak",
    "leaks",
    "leaked",
    "leaking",
    "panic",
    "panics",
    "panicked",
    "panicking",
    "deadlock",
    "deadlocks",
    "deadlocked",
    "deadlocking",
];

/// Whether commit message `msg` names a bug fix (spec 006 FR14): matches any word of
/// [`BUG_FIX_WORDS`] as a whole ASCII-alphanumeric word (so `prefix`/`suffix`/`fixture` do not
/// trigger `fix`).
fn is_bug_fix_message(msg: &str) -> bool {
    msg.split(|c: char| !c.is_ascii_alphanumeric())
        .any(|w| !w.is_empty() && BUG_FIX_WORDS.contains(&w.to_ascii_lowercase().as_str()))
}

/// Whether commit message `msg` carries a non-empty `Sweep:` line (spec 006 FR14).
fn has_sweep_line(msg: &str) -> bool {
    msg.lines().any(|l| {
        l.trim_start()
            .strip_prefix("Sweep:")
            .is_some_and(|rest| !rest.trim().is_empty())
    })
}

/// Returns a formatted diagnostic for each non-documentation bug-fix commit in `commits`
/// `(short_sha, message, is_doc_only)` that lacks a non-empty `Sweep:` line (spec 006 FR14).
fn missing_sweep_commits(commits: &[(String, String, bool)]) -> Vec<String> {
    commits
        .iter()
        .filter(|(_, msg, doc_only)| !doc_only && is_bug_fix_message(msg) && !has_sweep_line(msg))
        .map(|(sha, msg, _)| {
            let subject = msg.lines().next().unwrap_or("").trim();
            format!("{sha}: {}", slean_oracle::slean::truncate(subject, 100))
        })
        .collect()
}

/// spec 035 FR35: the directories whose bug fixes say whether they fix soundness.
const SOUNDNESS_DIRS: [&str; 2] = ["engines/slean-kernel/", "ports/slean-kernel-lean/"];

/// Whether a commit changing `files` (one path per line) changes the kernel crates (spec 035
/// FR35).
fn touches_kernel(files: &str) -> bool {
    files
        .lines()
        .any(|f| SOUNDNESS_DIRS.iter().any(|d| f.starts_with(d)))
}

/// Returns a diagnostic for each bug-fix commit of the kernel crates in `commits` `(short_sha,
/// message)` whose message has no `Soundness-Fix:` line (spec 035 FR35: `Soundness-Fix: #N`, the
/// issue it fixes, or `Soundness-Fix: none`), which the release gate reads to keep every soundness
/// fix on every released version.
fn missing_soundness_commits(commits: &[(String, String)]) -> Vec<String> {
    commits
        .iter()
        .filter(|(_, msg)| {
            is_bug_fix_message(msg)
                && !msg.lines().any(|l| {
                    l.trim_start()
                        .strip_prefix(crate::release_gate::TRAILER)
                        .is_some_and(|rest| !rest.trim().is_empty())
                })
        })
        .map(|(sha, msg)| {
            let subject = msg.lines().next().unwrap_or("").trim();
            format!("{sha}: {}", slean_oracle::slean::truncate(subject, 100))
        })
        .collect()
}

/// spec 004 FR32, FR72: this machine's list of refused terms: the file `SLEAN_DENY_TERMS` names, else
/// `~/.config/slean/deny-terms.txt`. It is private: what it refuses is itself no public matter.
pub fn deny_terms_path() -> PathBuf {
    match std::env::var_os("SLEAN_DENY_TERMS") {
        Some(file) => PathBuf::from(file),
        None => PathBuf::from(std::env::var_os("HOME").unwrap_or_default())
            .join(".config/slean/deny-terms.txt"),
    }
}

/// The term a test build refuses, in place of the machine's list.
pub(crate) const TEST_TERM: &str = "zorbled";

/// spec 004 FR72: the terms the commits of a push are checked for. `Err` when this machine has no list
/// of them: what goes straight to GitHub is not pushed unchecked.
pub(crate) fn refused_terms() -> Result<Vec<String>, String> {
    if cfg!(test) {
        return Ok(vec![TEST_TERM.to_string()]);
    }
    terms_of(&deny_terms_path())
}

/// The terms of the list at `path`, which must have some.
fn terms_of(path: &Path) -> Result<Vec<String>, String> {
    let terms = deny_terms(path);
    if terms.is_empty() {
        return Err(format!(
            "no list of refused names at {} (SLEAN_DENY_TERMS names another file, spec 004 FR72)",
            path.display()
        ));
    }
    Ok(terms)
}

/// spec 004 FR32: the terms of a deny-rules file: its non-empty lines not starting with `#`,
/// trimmed and lowercased (matching ignores case); none when there is no such file.
pub fn deny_terms(path: &Path) -> Vec<String> {
    std::fs::read_to_string(path)
        .unwrap_or_default()
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(str::to_lowercase)
        .collect()
}

/// What git answers in `dir`: an error when it fails, not an empty answer. What a check asks of commits
/// it goes through this: a range git cannot read holds what nobody looked at.
fn asked(dir: &Path, args: &[&str]) -> Result<String, String> {
    match git(dir, args)? {
        (true, out) => Ok(out),
        (false, out) => Err(format!("git {}: {}", args.join(" "), out.trim())),
    }
}

/// spec 004 FR32: the places where a submission matches a local deny rule: an added line of
/// `diff` (`git diff -U0`) as `file:line`, an added or changed file name (`names`, one per line),
/// the branch names and a commit message line. Places only: never the rule, nor a name that
/// holds it (a file whose name matches is named by its position among `names`).
pub fn deny_hits(
    terms: &[String],
    diff: &str,
    names: &str,
    branches: &[&str],
    messages: &str,
) -> Vec<String> {
    if terms.is_empty() {
        return vec![];
    }
    let hit = |s: &str| {
        let l = s.to_lowercase();
        terms.iter().any(|t| l.contains(t.as_str()))
    };
    let names: Vec<&str> = names.lines().filter(|n| !n.is_empty()).collect();
    let shown = |f: &str| -> String {
        if hit(f) {
            match names.iter().position(|n| *n == f) {
                Some(k) => format!("changed file #{}", k + 1),
                None => "a changed file".to_string(),
            }
        } else {
            f.to_string()
        }
    };
    let mut out = vec![];
    let (mut file, mut line) = (String::new(), 0usize);
    for l in diff.lines() {
        if let Some(f) = l.strip_prefix("+++ ") {
            file = f.strip_prefix("b/").unwrap_or(f).to_string();
            continue;
        }
        if l.starts_with("--- ") {
            continue;
        }
        if let Some(h) = l.strip_prefix("@@ ") {
            line = h
                .split_whitespace()
                .find_map(|p| p.strip_prefix('+'))
                .and_then(|p| p.split(',').next())
                .and_then(|n| n.parse().ok())
                .unwrap_or(0);
            continue;
        }
        if let Some(added) = l.strip_prefix('+') {
            if hit(added) {
                out.push(format!("{}:{line}", shown(&file)));
            }
            line += 1;
        } else if l.starts_with(' ') {
            line += 1;
        }
    }
    for (k, n) in names.iter().enumerate() {
        if hit(n) {
            out.push(format!("the name of changed file #{}", k + 1));
        }
    }
    if branches.iter().any(|b| hit(b)) {
        out.push("the branch name".to_string());
    }
    for (i, l) in messages.lines().enumerate() {
        if hit(l) {
            out.push(format!("a commit message (line {} of the log)", i + 1));
        }
    }
    out
}

/// spec 004 FR32: where the commits `base..tip` match this machine's deny rules (none without
/// rules).
pub(crate) fn range_deny_hits(
    dir: &Path,
    base: &str,
    tip: &str,
    branches: &[&str],
    terms: &[String],
) -> Result<Vec<String>, String> {
    range_deny_hits_with(
        dir,
        base,
        tip,
        branches,
        terms,
        crate::lean_src::STDLIB_DIGEST,
    )
}

/// [`range_deny_hits`] with `terms`, and with `stdlib/` taken for Lean's own sources when its tree at
/// `tip` has the digest `stdlib_digest`: then its files' lines and names are not checked (spec 036
/// FR7: they are upstream's public text byte for byte, which may hold a word a rule names; the
/// coordinator, Dec 15 2026, approving it). A tree with any other byte is checked like any file.
fn range_deny_hits_with(
    dir: &Path,
    base: &str,
    tip: &str,
    branches: &[&str],
    terms: &[String],
    stdlib_digest: &str,
) -> Result<Vec<String>, String> {
    if terms.is_empty() {
        return Ok(vec![]);
    }
    let mut hits = range_hits(dir, base, tip, branches, terms, stdlib_digest)?;
    if !hits.is_empty() {
        return Ok(hits);
    }
    // What one commit adds and a later one takes out is not in the range's diff, but is pushed.
    let range = format!("{base}..{tip}");
    let commits = asked(dir, &["log", "--no-merges", "--format=%H", &range])?;
    let commits: Vec<&str> = commits.lines().filter(|c| !c.is_empty()).collect();
    if commits.len() > 1 {
        for c in commits {
            let of = range_hits(dir, &format!("{c}^"), c, &[], terms, stdlib_digest)?;
            let of = of
                .into_iter()
                .map(|h| format!("{h} in {}", &c[..c.len().min(9)]));
            hits.extend(of);
        }
    }
    Ok(hits)
}

/// The places where `base..tip` matches a rule, by what it changes from the one to the other.
fn range_hits(
    dir: &Path,
    base: &str,
    tip: &str,
    branches: &[&str],
    terms: &[String],
    stdlib_digest: &str,
) -> Result<Vec<String>, String> {
    let range = format!("{base}..{tip}");
    let diff = asked(dir, &["diff", "-U0", "--no-color", &range])?;
    let names = asked(dir, &["diff", "--name-only", "--diff-filter=AMRC", &range])?;
    let messages = asked(dir, &["log", "--format=%B", &range])?;
    let prefix = format!("{}/", crate::lean_src::STDLIB);
    let vendored = names.lines().any(|n| n.starts_with(&prefix));
    let (diff, names) = if vendored && vendored_is_upstream(dir, tip, stdlib_digest) {
        let names: Vec<&str> = names.lines().filter(|n| !n.starts_with(&prefix)).collect();
        (without_files_under(&diff, &prefix), names.join("\n"))
    } else {
        (diff, names)
    };
    let mut hits = deny_hits(terms, &diff, &names, branches, &messages);
    // A commit's people are as public as its text, and a new clone takes the machine's own address.
    let people = asked(dir, &["log", "--format=%an <%ae> %cn <%ce>", &range])?.to_lowercase();
    if terms.iter().any(|t| people.contains(t)) {
        let how = "set `git config user.email`, then `git commit --amend --reset-author`";
        hits.push(format!("a commit's author or committer ({how})"));
    }
    // A diff shows nothing of a binary file (an `.olean` holds the paths of the machine that made it).
    let changes = asked(dir, &["diff", "--numstat", "--diff-filter=AMRC", &range])?;
    for file in changes.lines().filter_map(|l| l.strip_prefix("-\t-\t")) {
        let bytes = Command::new("git")
            .args(["cat-file", "blob", &format!("{tip}:{file}")])
            .current_dir(dir)
            .output()
            .map_err(|e| format!("git cat-file: {e}"))?;
        if !bytes.status.success() {
            return Err(format!(
                "git cat-file: {}",
                String::from_utf8_lossy(&bytes.stderr).trim()
            ));
        }
        let text = String::from_utf8_lossy(&bytes.stdout).to_lowercase();
        if terms.iter().any(|t| text.contains(t)) {
            let n = names.lines().position(|f| f == file).map_or(0, |n| n + 1);
            hits.push(format!("changed file #{n}, a binary one"));
        }
    }
    Ok(hits)
}

/// Whether the commit `rev`'s `stdlib/` is the tree whose digest is `digest` (spec 036 FR7).
fn vendored_is_upstream(dir: &Path, rev: &str, digest: &str) -> bool {
    crate::lean_src::files_at(dir, rev, crate::lean_src::STDLIB)
        .is_ok_and(|f| !f.is_empty() && crate::lean_src::tree_digest(f) == digest)
}

/// `diff` (`git diff -U0`) without the sections of the files whose new path starts with `prefix`.
fn without_files_under(diff: &str, prefix: &str) -> String {
    let mut out = String::new();
    let mut skip = false;
    for l in diff.lines() {
        if let Some(paths) = l.strip_prefix("diff --git ") {
            skip = paths
                .rsplit(" b/")
                .next()
                .is_some_and(|new| new.starts_with(prefix));
        }
        if !skip {
            out.push_str(l);
            out.push('\n');
        }
    }
    out
}

/// Why the public repository must not have branch `b`'s commits: they hold a refused term (spec 004 FR32,
/// FR72), named by its places only. A branch git cannot be asked about stays: push asks again.
pub(crate) fn refused(dir: &Path, b: &Branch, terms: &[String]) -> Option<String> {
    let base = git(dir, &["merge-base", "origin/main", &b.tip])
        .map(|(_, s)| s.trim().to_string())
        .unwrap_or_default();
    if let Ok(Some(why)) = crate::internal_names::outputs(dir, &base, &b.tip) {
        return Some(why);
    }
    let land = format!("land/{}", b.holder);
    match range_deny_hits(dir, &base, &b.tip, &[&land], terms) {
        Ok(h) if !h.is_empty() => Some(format!("it holds a refused name at {}", h.join(", "))),
        Ok(_) => None,
        Err(e) => {
            eprintln!("lander: land/{}'s names: {e}", b.holder);
            None
        }
    }
}

/// spec 004 FR32, FR72: a [`refused`] branch leaves the queue without a record of its content (no
/// `bounced/` copy, and the push log names only the kinds of rule).
fn drop_refused(dir: &Path, b: &Branch, why: &str) {
    delete_land(dir, &b.holder, &b.tip);
    println!(
        "lander: bounced land/{}: {}",
        b.holder,
        why.replace("\n  ", " | ")
    );
    crate::push::append_push_log(
        dir,
        "origin",
        &crate::push::auth_options(),
        &format!(
            "lander: bounced {} [{}] (a local deny rule or an internal name)",
            b.holder,
            &b.tip[..12.min(b.tip.len())]
        ),
    );
}

/// spec 004 FR19: what `cargo xtask submit` checks before it pushes, so that what would bounce
/// at the lander is refused here, in seconds to minutes, instead of 40 minutes later (vjeux, Dec
/// 13): no internal name in the added lines, new files' names or commit messages (FR72), then (unless the
/// commits change only documentation, the lander's fast lane) the lander's own pre-push checks
/// against the commits' base on main: fmt, build, spec-check, unsafe-report,
/// byname-check, env-check and abi-verify. `--no-check` skips those (not the hostname
/// check).
pub(crate) fn pre_submit_checks(dir: &Path, pre_push: bool, holder: &str) -> Result<(), String> {
    let _ = git(
        dir,
        &[
            "fetch",
            "-q",
            "origin",
            "+refs/heads/main:refs/remotes/origin/main",
        ],
    );
    let (ok, base) = git(dir, &["merge-base", "HEAD", "origin/main"])?;
    if !ok {
        return Err(format!(
            "submit: HEAD has no common commit with origin/main: {base}"
        ));
    }
    let base = base.trim().to_string();
    let range = format!("{base}..HEAD");
    if let Some(why) = unapproved(dir, &base, "HEAD") {
        return Err(format!("submit: {why}"));
    }
    // spec 006 FR14: every non-documentation bug-fix commit must carry a `Sweep:` line naming
    // the sibling sites audited.
    let raw_commits = asked(
        dir,
        &["log", "--no-merges", "--format=%h%x1f%B%x1e", &range],
    )?;
    let mut commits = Vec::new();
    let mut kernel_commits = Vec::new();
    for rec in raw_commits.split('\x1e') {
        let rec = rec.trim_matches(['\n', '\r']);
        if rec.is_empty() {
            continue;
        }
        let Some((sha, msg)) = rec.split_once('\x1f') else {
            continue;
        };
        let files = asked(
            dir,
            &["diff-tree", "--no-commit-id", "--name-only", "-r", sha],
        )?;
        let doc_only = !files.trim().is_empty() && files.lines().all(is_doc_path);
        if touches_kernel(&files) {
            kernel_commits.push((sha.to_string(), msg.to_string()));
        }
        commits.push((sha.to_string(), msg.to_string(), doc_only));
    }
    let missing = missing_sweep_commits(&commits);
    if !missing.is_empty() {
        return Err(format!(
            "submit: refused, nothing pushed: bug-fix commit(s) missing a `Sweep:` line (spec 006 FR14; amend the commit message with `Sweep: <sibling sites audited>`):\n  {}",
            missing.join("\n  ")
        ));
    }
    // spec 035 FR35: a bug fix of the kernel crates says whether it fixes soundness.
    let missing = missing_soundness_commits(&kernel_commits);
    if !missing.is_empty() {
        return Err(format!(
            "submit: refused, nothing pushed: kernel bug-fix commit(s) missing a `Soundness-Fix:` line (spec 035 FR35; amend the commit message with `Soundness-Fix: #<issue>` for a soundness fix, which every release must then carry, or `Soundness-Fix: none`):\n  {}",
            missing.join("\n  ")
        ));
    }
    if let Some(why) = crate::internal_names::outputs(dir, &base, "HEAD")? {
        return Err(format!("submit: refused, nothing pushed: {why}"));
    }
    // spec 004 FR32, FR72: this machine's list of refused terms, over the same commits and the branch
    // names. The lander has the list too: a machine without one says that it did not check.
    match refused_terms() {
        Err(why) => eprintln!(
            "submit: NOT CHECKED for names the public repository must not have: {why}. The lander checks them, and drops the branch when it finds one."
        ),
        Ok(terms) => {
            let (_, current) = git(dir, &["rev-parse", "--abbrev-ref", "HEAD"])?;
            let land = format!("land/{holder}");
            let hits = range_deny_hits(dir, &base, "HEAD", &[&land, current.trim()], &terms)?;
            if !hits.is_empty() {
                return Err(format!(
                    "submit: refused, nothing pushed: the commits hold names the public repository must not (spec 004 FR72; edit the line, or the message) at:\n  {}",
                    hits.join("\n  ")
                ));
            }
        }
    }
    if !pre_push {
        eprintln!("submit: --no-check: no pre-push checks");
        return Ok(());
    }
    let (_, names) = git(dir, &["diff", "--name-only", &range])?;
    if !names.trim().is_empty() && names.lines().all(is_doc_path) {
        eprintln!("submit: documentation only: the lander's fast lane, no pre-push checks");
        return Ok(());
    }
    eprintln!("submit: the lander's pre-push checks first (cargo xtask pre-push against {base})");
    // as the lander runs them: its build step type-checks (SLEAN_CHECK_ONLY, spec 004 FR19), so a
    // submission is refused for what the lander would bounce, not for a link only agents' gates
    // and CI make (a full `cargo build` refused every submission on Dec 13 for links main itself
    // failed)
    let st = Command::new("cargo")
        .args(["xtask", "pre-push", "--no-fetch", "--base", &base])
        .env("SLEAN_CHECK_ONLY", "1")
        .current_dir(dir)
        .status()
        .map_err(|e| format!("cargo xtask pre-push: {e}"))?;
    if !st.success() {
        return Err(
            "submit: refused, nothing pushed: the pre-push checks failed (above), as they would at the lander (--no-check skips them)"
                .into(),
        );
    }
    Ok(())
}

/// `cargo xtask submit` and `cargo xtask lander`.
pub const USAGE: &str = "  submit [--no-check] [--status]
      Hands HEAD's commits to the lander (spec 004 FR19), as land/<SLEAN_PUSH_HOLDER>, after its own
      checks on them: internal names, the commits' `Sweep:` and `Soundness-Fix:` lines, then the
      lander's pre-push checks (--no-check skips those last). --status says what the lander does and
      why it bounced the last submission, and submits nothing.
  lander [--once]
      Lands the land/* branches of origin on main, in unions, one attempt at a time, until
      ~/.cache/slean/lander-stop appears (spec 004 FR19, FR20); --once: one round.
";

pub(crate) struct Branch {
    pub(crate) holder: String,
    pub(crate) tip: String,
    pub(crate) time: u64,
}

fn ready(dir: &Path) -> Result<Vec<Branch>, String> {
    git(
        dir,
        &[
            "fetch",
            "-q",
            "--prune",
            "origin",
            "+refs/heads/main:refs/remotes/origin/main",
            "+refs/heads/land/*:refs/remotes/origin/land/*",
            "+refs/heads/gate/*:refs/remotes/origin/gate/*",
        ],
    )?;
    let (_, list) = git(
        dir,
        &[
            "for-each-ref",
            "--format=%(refname:strip=4) %(objectname) %(committerdate:unix)",
            "refs/remotes/origin/land/",
        ],
    )?;
    let mut out = vec![];
    for l in list.lines() {
        let f: Vec<&str> = l.split_whitespace().collect();
        if f.len() < 3 {
            continue;
        }
        let (holder, tip) = (f[0].to_string(), f[1].to_string());
        let landed = git(dir, &["merge-base", "--is-ancestor", &tip, "origin/main"])?.0;
        if landed {
            self::landed(dir, &holder, &tip);
            continue;
        }
        out.push(Branch {
            holder,
            tip,
            time: f[2].parse().unwrap_or(0),
        });
    }
    out.sort_by_key(|b| b.time);
    Ok(out)
}

fn delete_land(dir: &Path, holder: &str, tip: &str) {
    let _ = git(
        dir,
        &[
            "push",
            &format!("--force-with-lease=refs/heads/land/{holder}:{tip}"),
            "origin",
            &format!(":refs/heads/land/{holder}"),
        ],
    );
}

/// spec 004 FR16: a landed holder's records go with its branch, so finished submissions leave no
/// branches behind (the coordinator, Dec 14: 93 `gate/*` and 10 `bounced/*` had piled up on origin):
/// `gate/<holder>` only while it is still the one this round fetched (a resubmission's new verdict
/// stays), and `bounced/<holder>`, an earlier bounce's.
fn delete_records(dir: &Path, holder: &str) {
    if let Ok((true, sha)) = git(
        dir,
        &[
            "rev-parse",
            "--verify",
            "-q",
            &format!("refs/remotes/origin/gate/{holder}"),
        ],
    ) {
        let _ = git(
            dir,
            &[
                "push",
                &format!("--force-with-lease=refs/heads/gate/{holder}:{}", sha.trim()),
                "origin",
                &format!(":refs/heads/gate/{holder}"),
            ],
        );
    }
    let _ = git(
        dir,
        &["push", "origin", &format!(":refs/heads/bounced/{holder}")],
    );
}

/// A holder whose branch is on main: its branch and its records go.
fn landed(dir: &Path, holder: &str, tip: &str) {
    delete_land(dir, holder, tip);
    delete_records(dir, holder);
}

/// spec 004 FR16: the log line of a landing names each branch with the tip it landed: a branch
/// pushed again while its union was checked lands the tip the round fetched and keeps the rest
/// for the next round (Dec 20: perf-elab-kernel read "landed perf-elab-kernel" as all of its
/// branch when only the older tip had landed).
fn landed_line(set: &[&Branch], main: &str) -> String {
    let branches: Vec<String> = set
        .iter()
        .map(|b| format!("{}@{}", b.holder, &b.tip[..b.tip.len().min(9)]))
        .collect();
    format!("lander: landed {} as {main}", branches.join(", "))
}

/// spec 004 FR16: SLEAN_LANDER_TIPS for a union's push (`<holder>=<tip>` for each branch), which
/// lands it only while every branch still holds its composed tip (`push::withdrawn`).
fn tips_env(set: &[&Branch]) -> String {
    let tips: Vec<String> = set
        .iter()
        .map(|b| format!("{}={}", b.holder, b.tip))
        .collect();
    tips.join(" ")
}

/// spec 004 FR19: a union's pre-push budget (vjeux, Dec 20 15:10 PT: "I thought I said to have
/// less than 5min prepush").
const PREPUSH_BUDGET_S: u64 = 300;

/// spec 004 FR19: the lander's line for a pre-push over [`PREPUSH_BUDGET_S`], from its phases'
/// seconds (`setup=0 fmt=1 spec=0 build=289 lake-smoke=63 …`, target/prepush-timings.txt); None
/// within it.
fn slow_prepush(phases: &str) -> Option<String> {
    let total: u64 = phases
        .split_whitespace()
        .filter_map(|p| p.split_once('='))
        .filter_map(|(_, s)| s.parse::<u64>().ok())
        .sum();
    (total > PREPUSH_BUDGET_S).then(|| {
        format!(
            "lander: ⚠ pre-push took {total} s, over its {PREPUSH_BUDGET_S} s budget (spec 004 FR19): {phases}"
        )
    })
}

fn bounce(dir: &Path, b: &Branch, why: &str) {
    let tail: String = why
        .lines()
        .rev()
        .take(40)
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect::<Vec<_>>()
        .join("\n");
    let msg = format!(
        "bounced by the lander: land/{} at {}\n\n{tail}",
        b.holder, b.tip
    );
    if let Ok((true, c)) = git(
        dir,
        &[
            "commit-tree",
            &format!("{}^{{tree}}", b.tip),
            "-p",
            &b.tip,
            "-m",
            &msg,
        ],
    ) {
        let _ = git(
            dir,
            &[
                "push",
                "-f",
                "origin",
                &format!("{}:refs/heads/bounced/{}", c.trim(), b.holder),
            ],
        );
    }
    delete_land(dir, &b.holder, &b.tip);
    println!(
        "lander: bounced land/{}: {}",
        b.holder,
        why.lines().last().unwrap_or("")
    );
    crate::push::append_push_log(
        dir,
        "origin",
        &crate::push::auth_options(),
        &format!(
            "lander: bounced {} [{}]",
            b.holder,
            &b.tip[..12.min(b.tip.len())]
        ),
    );
}

/// Composes `set` onto origin/main in `dir`; the branch whose rebase stops on a conflict, with
/// git's output.
fn compose(dir: &Path, set: &[&Branch]) -> Result<(), (usize, String)> {
    let e = |s: String| (usize::MAX, s);
    let _ = git(dir, &["rebase", "--abort"]);
    git(dir, &["checkout", "-q", "-f", "--detach", "origin/main"]).map_err(e)?;
    // Untracked leftovers of an interrupted attempt (a check killed midway) go too, so the
    // union starts from main exactly (Dec 11: a dirty tree failed every later push's rebase).
    let _ = git(
        dir,
        &[
            "clean", "-fdq", "--", "crates", "engines", "ports", "xtask", "specs",
        ],
    );
    for (i, b) in set.iter().enumerate() {
        let head = git(dir, &["rev-parse", "HEAD"])
            .map_err(e)?
            .1
            .trim()
            .to_string();
        git(dir, &["branch", "-f", "lander-tmp", &b.tip]).map_err(e)?;
        // Upstream origin/main, not the merge base: rebase then skips the commits whose patch is
        // already on main (a resubmit that bundles landed commits: elab-decl, runtime).
        if let Err(out) = crate::push::rebase_with(
            dir,
            &["rebase", "-q", "--onto", &head, "origin/main", "lander-tmp"],
        ) {
            let _ = git(dir, &["rebase", "--abort"]);
            return Err((i, conflict_note(&out)));
        }
        git(dir, &["checkout", "-q", "--detach", "lander-tmp"]).map_err(e)?;
    }
    Ok(())
}

/// spec 004 FR20: a bounce for a rebase conflict leads with the files that conflicted (the reason
/// it bounced), then git's output (the coordinator, Dec 12: olean/db's batch 16 read as an
/// exports.rs bounce, where specs/002 and a ports.txt line were the conflicts).
fn conflict_note(out: &str) -> String {
    let files: Vec<&str> = out
        .lines()
        .filter_map(|l| l.split_once("Merge conflict in ").map(|(_, f)| f.trim()))
        .collect();
    if files.is_empty() {
        return out.to_string();
    }
    format!(
        "conflict(s), the reason for the bounce: {}\n\n{out}",
        files.join(", ")
    )
}

/// Lands `set` (composed, checked and pushed by `cargo xtask push`), bisecting by halves on a
/// failure; the number of branches landed.
fn attempt(dir: &Path, set: Vec<&Branch>) -> usize {
    if set.is_empty() {
        return 0;
    }
    let _ = git(
        dir,
        &[
            "fetch",
            "-q",
            "origin",
            "+refs/heads/main:refs/remotes/origin/main",
        ],
    );
    let t_compose = std::time::Instant::now();
    set_phase(&set, "compose", 600);
    match compose(dir, &set) {
        Err((i, why)) if i < set.len() => {
            bounce(
                dir,
                set[i],
                &format!("source conflict with main or an earlier branch:\n{why}"),
            );
            let rest: Vec<&Branch> = set
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, b)| *b)
                .collect();
            return attempt(dir, rest);
        }
        Err((_, why)) => {
            println!("lander: composing failed: {why}");
            return 0;
        }
        Ok(()) => {}
    }
    let names: Vec<&str> = set.iter().map(|b| b.holder.as_str()).collect();
    println!(
        "lander: checking and pushing the union of {}",
        names.join(", ")
    );
    let compose_s = t_compose.elapsed().as_secs();
    // The same dependency line added on both sides of a merge at different places is doubled,
    // which cargo refuses (olean/db, Dec 10: eight crates' `slean-data` keys): keep the first.
    if dedupe_manifests(dir) {
        let _ = git(dir, &["add", "-u"]);
        let _ = git(
            dir,
            &[
                "commit",
                "-q",
                "-m",
                "Cargo.toml keys a merge doubled verbatim, deduplicated (lander)",
            ],
        );
    }
    let t_push = std::time::Instant::now();
    set_phase(&set, "push", 5400);
    let o = run_with_budget(
        Command::new("cargo")
            .args(["xtask", "push"])
            .env("SLEAN_PUSH_HOLDER", "lander")
            .env("SLEAN_CHECK_ONLY", "1")
            .env("SLEAN_LANDER_TIPS", tips_env(&set))
            .current_dir(dir),
        std::time::Duration::from_secs(5400),
    )
    .map(|(o, in_time)| {
        if !in_time {
            println!(
                "lander: the push overran its 90-minute budget and was killed (spec 004 FR19)"
            );
        }
        o
    });
    let push_s = t_push.elapsed().as_secs();
    // The coordinator's per-union phases: compose (apply/rebase), then pre-push's (setup, fmt,
    // build, spec, tests) and the whole push (lock wait, push).
    let phases = std::fs::read_to_string(dir.join("target/prepush-timings.txt"))
        .ok()
        .and_then(|t| t.lines().last().map(str::to_string))
        .unwrap_or_default();
    let (ok, out) = match o {
        Ok(o) => (
            o.status.success(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            ),
        ),
        Err(e) => (false, e.to_string()),
    };
    // spec 004 FR16: each branch's landing gate as its submit recorded it (gate/<holder>): the
    // verdict and wall time, and whether it was for the tip being landed.
    let gates: Vec<String> = set
        .iter()
        .map(|b| {
            let msg = git(
                dir,
                &[
                    "log",
                    "-1",
                    "--format=%B",
                    &format!("origin/gate/{}", b.holder),
                ],
            )
            .ok()
            .filter(|r| r.0)
            .map(|r| r.1)
            .unwrap_or_default();
            let line = msg
                .lines()
                .next()
                .unwrap_or("")
                .trim_start_matches("landing gate: ");
            let field = |k: &str| {
                line.split_whitespace()
                    .find_map(|w| w.strip_prefix(&format!("{k}=")).map(String::from))
            };
            let same_tip = msg.contains(&format!("tip: {}", b.tip));
            match (field("verdict"), field("wall_s")) {
                (Some(v), Some(w)) => format!(
                    "{} {v} {}/{}/{} {w} s{}",
                    b.holder,
                    field("pass").unwrap_or_default(),
                    field("fail").unwrap_or_default(),
                    field("other").unwrap_or_default(),
                    if same_tip { "" } else { " (older tip)" }
                ),
                _ => format!("{} none", b.holder),
            }
        })
        .collect();
    let summary = format!(
        "lander-summary: {} branch(es) ({}); compose {compose_s} s; pre-push {phases}; push {push_s} s; {}; gates: {}",
        set.len(),
        names.join(", "),
        if ok { "landed" } else { "failed" },
        gates.join(", ")
    );
    println!("{summary}");
    set_last(&summary);
    crate::push::append_push_log(dir, "origin", &crate::push::auth_options(), &summary);
    if let Some(l) = slow_prepush(&phases) {
        println!("{l}");
        crate::push::append_push_log(dir, "origin", &crate::push::auth_options(), &l);
    }
    // spec 004 FR16: a branch withdrawn or rewritten during the check is nobody's failure: the
    // next round composes the branches as they stand.
    if !ok && out.contains(crate::push::WITHDRAWN) {
        for l in out.lines().filter(|l| l.contains(crate::push::WITHDRAWN)) {
            println!("lander: {l}");
        }
        return 0;
    }
    if !ok {
        // The first compiler errors with their locations (the tail alone showed only "could not
        // compile … due to 19 previous errors", IR Dec 10), then the tail.
        let mut first = vec![];
        let lines: Vec<&str> = out.lines().collect();
        for (i, l) in lines.iter().enumerate() {
            if l.starts_with("error[")
                || (l.starts_with("error: ") && !l.contains("could not compile"))
            {
                first.extend(lines[i..lines.len().min(i + 4)].iter().copied());
                if first.len() >= 24 {
                    break;
                }
            }
        }
        for l in first {
            println!("lander:   ! {l}");
        }
        let tail: Vec<&str> = out.lines().rev().take(15).collect();
        for l in tail.into_iter().rev() {
            println!("lander:   | {l}");
        }
    }
    if ok {
        for b in &set {
            landed(dir, &b.holder, &b.tip);
        }
        let main = git(dir, &["rev-parse", "--short=12", "HEAD"])
            .map(|r| r.1.trim().to_string())
            .unwrap_or_default();
        let line = landed_line(&set, &main);
        println!("{line}");
        crate::push::append_push_log(dir, "origin", &crate::push::auth_options(), &line);
        return set.len();
    }
    // The composed tree itself is broken (a manifest a merge left invalid, xtask failing to build):
    // the branches' fault, like a failed check (Dec 10: olean-db's Cargo.toml got a duplicate
    // `slean-data` key and was retried every cycle).
    let broken = out.contains("failed to load manifest")
        || out.contains("duplicate key")
        || out.contains("could not compile `xtask`");
    let failed = out.contains("pre-push failed") || broken;
    // spec 004 FR19: a failure whose output names its branch bounces that branch at once instead
    // of bisecting with a full check per step (Dec 11: the tails guard and a spec-check error
    // each cost two 20-minute attempts).
    if failed && set.len() > 1 {
        let culprits: Vec<&Branch> = if out.contains("error: spec ") {
            spec_culprits(dir, &set, &out)
        } else {
            vec![]
        };
        if !culprits.is_empty() && culprits.len() < set.len() {
            for c in &culprits {
                println!(
                    "lander: {} named by the failure: bounced without a bisection",
                    c.holder
                );
                bounce(dir, c, &out);
            }
            let rest: Vec<&Branch> = set
                .iter()
                .copied()
                .filter(|b| !culprits.iter().any(|c| c.holder == b.holder))
                .collect();
            return attempt(dir, rest);
        }
    }
    if !failed {
        // spec 004 FR19's circuit breaker: the same set failing the same way (not a branch's
        // fault) twice is never attempted a third time unchanged: split it, or bounce a lone branch.
        let kind = failure_kind(&out);
        if note_non_branch_failure(&set, &kind) >= 2 {
            println!(
                "lander: the same set failed the same way twice ({kind}): splitting (spec 004 FR19)"
            );
            if set.len() == 1 {
                bounce(
                    dir,
                    set[0],
                    &format!("failed twice the same way, not landed: {kind}\n{out}"),
                );
                return 0;
            }
            let half = set.len() / 2;
            let (a, b) = (set[..half].to_vec(), set[half..].to_vec());
            return attempt(dir, a) + attempt(dir, b);
        }
    }
    if set.len() == 1 {
        if !failed {
            // Not the branch's fault (the lock stayed reserved, main kept moving, a network
            // error): it stays ready for the next cycle.
            println!(
                "lander: the push did not land ({}); retrying next cycle",
                out.lines().last().unwrap_or("")
            );
            return 0;
        }
        // spec 004 FR20: two different branches failing alone with the same signature on the same
        // main is main's fault, not theirs: neither is bounced (the earlier one is restored), both
        // wait until main changes (Dec 12: main's FR17 gen-check break bounced five branches).
        let sig = failure_signature(&out);
        let main = git(dir, &["rev-parse", "origin/main"])
            .map(|r| r.1.trim().to_string())
            .unwrap_or_default();
        let prev = LAST_SOLO_FAILURE.lock().ok().and_then(|g| g.clone());
        if let Some((h, tip, s, m)) = prev
            && h != set[0].holder
            && !sig.is_empty()
            && s == sig
            && m == main
        {
            println!(
                "lander: {} and {h} failed alone the same way on main {}: main's fault, not bounced ({sig})",
                set[0].holder,
                &main[..12.min(main.len())]
            );
            if git(dir, &["rev-parse", "--verify", &format!("origin/land/{h}")]).is_ok_and(|r| !r.0)
            {
                let _ = git(
                    dir,
                    &[
                        "push",
                        "-q",
                        "origin",
                        &format!("{tip}:refs/heads/land/{h}"),
                    ],
                );
                println!("lander: restored land/{h} at {tip}");
            }
            if let Ok(mut held) = MAIN_HOLDS.lock() {
                if held.0 != main {
                    *held = (main.clone(), vec![]);
                }
                for x in [h.clone(), set[0].holder.clone()] {
                    if !held.1.contains(&x) {
                        held.1.push(x);
                    }
                }
            }
            return 0;
        }
        if let Ok(mut g) = LAST_SOLO_FAILURE.lock() {
            *g = Some((set[0].holder.clone(), set[0].tip.clone(), sig, main));
        }
        bounce(dir, set[0], &out);
        return 0;
    }
    if !failed {
        println!(
            "lander: the push did not land ({}); retrying next cycle",
            out.lines().last().unwrap_or("")
        );
        return 0;
    }
    let half = set.len() / 2;
    // A formatting failure names its files ("Diff in <file>:<line>"): bounce the branches that
    // changed them instead of bisecting (each bisection step is a full check; Dec 10: one
    // unformatted porting.rs held up a union of 12).
    let fmt_files: Vec<String> = out
        .lines()
        .filter_map(|l| l.trim().strip_prefix("Diff in "))
        .filter_map(|r| r.rsplit_once(':').map(|(f, _)| f.trim().to_string()))
        .map(|f| {
            f.strip_prefix(&format!("{}/", dir.display()))
                .unwrap_or(&f)
                .to_string()
        })
        .collect();
    if out.contains("cargo fmt --all --check` failed") && !fmt_files.is_empty() {
        let culprits: Vec<&Branch> = set
            .iter()
            .copied()
            .filter(|b| {
                git(
                    dir,
                    &["diff", "--name-only", &format!("origin/main...{}", b.tip)],
                )
                .map(|(_, d)| d.lines().any(|f| fmt_files.iter().any(|x| x == f)))
                .unwrap_or(false)
            })
            .collect();
        if !culprits.is_empty() && culprits.len() < set.len() {
            for c in &culprits {
                bounce(
                    dir,
                    c,
                    &format!(
                        "`cargo fmt --all --check` fails in your files: {}\n{out}",
                        fmt_files.join(", ")
                    ),
                );
            }
            let rest: Vec<&Branch> = set
                .iter()
                .copied()
                .filter(|b| !culprits.iter().any(|c| c.holder == b.holder))
                .collect();
            return attempt(dir, rest);
        }
    }
    let halves = [set[..half].to_vec(), set[half..].to_vec()];
    in_turn(halves, || waits_first(dir, &set), |part| attempt(dir, part))
}

/// Lands the parts of a failed union one after the other, `land` each, until `first` names a branch
/// that lands before them (spec 004 FR20): the rest is tried again after it.
fn in_turn<T>(
    parts: impl IntoIterator<Item = T>,
    first: impl Fn() -> Option<String>,
    mut land: impl FnMut(T) -> usize,
) -> usize {
    let mut landed = 0;
    for part in parts {
        if let Some(h) = first() {
            println!("lander: the split stops for {h} (lander-first.txt)");
            break;
        }
        landed += land(part);
    }
    landed
}

const MAIN_FAILS: &str = "main fails the same check";

/// The branches of `all` that wait, with what for: those `lander-hold.txt` names (spec 004 FR20), a
/// change of the kernel where the machine cannot check it (`missing`, FR66), what adds to DIFFERENCES.md
/// without approval (FR80), and a commit that has not passed its full checks or was read by nobody
/// (FR79). A reason given in the hold list says more.
fn waiting(dir: &Path, all: &[Branch], missing: Option<&str>) -> Vec<Listed> {
    let mut held = read_list("lander-hold.txt");
    let kernel = without_kernel_checks(all, missing, |b| {
        let range = format!("origin/main...{}", b.tip);
        git(dir, &["diff", "--name-only", &range]).map_or(String::new(), |r| r.1)
    });
    let why = "this machine cannot run the kernel's checks";
    held.extend(kernel.iter().map(|h| listed(h, why)));
    let more: Vec<Listed> = all
        .iter()
        .filter_map(|b| Some(listed(&b.holder, &unapproved(dir, "origin/main", &b.tip)?)))
        .chain(unchecked(
            all,
            &read_list("lander-checked.txt"),
            |b| docs_only(dir, b),
            |b| to_read(dir, b),
        ))
        .collect();
    for l in more {
        if !held.iter().any(|h| h.holder == l.holder) {
            held.push(l);
        }
    }
    held
}

/// The branch out of `set` that is ready and lands first, asked of the origin now.
fn waits_first(dir: &Path, set: &[&Branch]) -> Option<String> {
    let all = ready(dir).ok()?;
    let first = read_list("lander-first.txt");
    let missing = crate::tcb::missing(dir);
    let mut held = waiting(dir, &all, missing.as_deref());
    held.extend(main_held(dir).iter().map(|h| listed(h, MAIN_FAILS)));
    let b = first_of(&all, &first, &held)?;
    (!set.iter().any(|s| s.holder == b.holder)).then(|| b.holder.clone())
}

/// spec 004 FR20: the branch of `all` that `first` names earliest and `held` does not.
fn first_of<'a>(all: &'a [Branch], first: &[Listed], held: &[Listed]) -> Option<&'a Branch> {
    all.iter()
        .filter(|b| waits(held, b).is_none())
        .filter_map(|b| Some((first.iter().position(|f| f.holder == b.holder)?, b)))
        .min_by_key(|(at, _)| *at)
        .map(|(_, b)| b)
}

/// A holder that one of the lander's lists names, and why: the rest of its line, after a `#`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Listed {
    holder: String,
    why: String,
}

/// What `b` waits for, when `held` names it.
fn waits<'a>(held: &'a [Listed], b: &Branch) -> Option<&'a Listed> {
    held.iter().find(|h| h.holder == b.holder)
}

/// The holders `~/.cache/slean/<name>` lists (spec 004 FR20).
fn read_list(name: &str) -> Vec<Listed> {
    let text = std::env::var_os("HOME").and_then(|h| {
        std::fs::read_to_string(std::path::PathBuf::from(h).join(".cache/slean").join(name)).ok()
    });
    parse_list(&text.unwrap_or_default())
}

/// One holder a line, with why after a `#`; a line that starts with `#` is a comment.
fn parse_list(text: &str) -> Vec<Listed> {
    text.lines()
        .map(|l| l.split_once('#').unwrap_or((l, "")))
        .map(|(holder, why)| listed(holder.trim(), why.trim()))
        .filter(|l| !l.holder.is_empty())
        .collect()
}

fn listed(holder: &str, why: &str) -> Listed {
    Listed {
        holder: holder.to_string(),
        why: why.to_string(),
    }
}

/// spec 004 FR79: the branches of `all` whose head is not one that passed its full checks, by itself or
/// in a union that holds it, or that nobody but its holder has read (`what` says what the reader looks
/// at). `lander-checked.txt` names each as `<holder> <commit> <reader>`, so a later push of the branch
/// waits for checks of its own. One that changes only documentation (`docs`) needs none.
fn unchecked(
    all: &[Branch],
    checked: &[Listed],
    docs: impl Fn(&Branch) -> bool,
    what: impl Fn(&Branch) -> String,
) -> Vec<Listed> {
    let waits_for = |b: &Branch| {
        let readers: Vec<Option<&str>> = checked
            .iter()
            .filter_map(|c| {
                let mut words = c.holder.split_whitespace();
                let (holder, commit) = (words.next()?, words.next()?);
                (holder == b.holder && commit.len() >= 9 && b.tip.starts_with(commit))
                    .then(|| words.next().filter(|reader| *reader != b.holder))
            })
            .collect();
        if readers.is_empty() {
            Some("is not listed as checked".to_string())
        } else if readers.iter().all(Option::is_none) {
            Some(format!("{}, and is listed without who read it", what(b)))
        } else {
            None
        }
    };
    all.iter()
        .filter(|b| !docs(b))
        .filter_map(|b| {
            let tip = &b.tip[..9.min(b.tip.len())];
            Some(listed(&b.holder, &format!("{tip} {}", waits_for(b)?)))
        })
        .collect()
}

/// spec 004 FR79: what somebody other than its author looks at in `b` before it lands. Every change of code
/// is read; the reader tries to break one that says it fixes a soundness bug (spec 035 FR35's
/// `Soundness-Fix:` line), or that changes or takes out lines of a check there is, which could make a
/// wrong answer pass.
fn to_read(dir: &Path, b: &Branch) -> String {
    let messages = git(
        dir,
        &["log", "--format=%B", &format!("origin/main..{}", b.tip)],
    );
    if !matches!(messages, Ok((true, m)) if !crate::release_gate::is_soundness_fix(&m)) {
        return "fixes a soundness bug".to_string();
    }
    let since = format!("origin/main...{}", b.tip);
    let checks = [
        "diff",
        "--numstat",
        &since,
        "--",
        "tests",
        "xtask",
        "engines/slean-oracle",
        "engines/slean-test-env",
        ":(glob)engines/*/tests/**",
        ":(glob)ports/*/tests/**",
    ];
    let changed = match git(dir, &checks) {
        Ok((true, numstat)) => weakened(&numstat),
        _ => vec!["checks that cannot be read".to_string()],
    };
    if changed.is_empty() {
        "changes code".to_string()
    } else {
        format!("changes checks ({})", changed.join(", "))
    }
}

/// The files of a `git diff --numstat` of checks that may ask for less than before: one that loses
/// lines (or is not text), and a list of what the oracle lets differ that gains one.
fn weakened(numstat: &str) -> Vec<String> {
    let less = |l: &str| {
        let mut words = l.splitn(3, '\t');
        let (added, out, file) = (words.next()?, words.next()?, words.next()?);
        let list = file.starts_with("engines/slean-oracle/data/") && added != "0";
        (out != "0" || list).then(|| file.to_string())
    };
    numstat.lines().filter_map(less).collect()
}

/// The line of a commit message that says who approved what it adds to DIFFERENCES.md, and when.
const APPROVED: &str = "Difference-Approved: ";

/// spec 004 FR80: what is wrong when a commit of `base..tip` adds a line to DIFFERENCES.md and its
/// message does not say that the difference is approved ([`APPROVED`]); taking lines out needs no word.
pub(crate) fn unapproved(dir: &Path, base: &str, tip: &str) -> Option<String> {
    let range = format!("{base}..{tip}");
    let args = [
        "log",
        "--no-merges",
        "--numstat",
        "--format=%x1e%h%x1f%B%x1f",
        &range,
        "--",
        "DIFFERENCES.md",
    ];
    let log = match git(dir, &args) {
        Ok((true, log)) => log,
        Ok((false, e)) | Err(e) => return Some(format!("DIFFERENCES.md cannot be checked: {e}")),
    };
    let without: Vec<&str> = log
        .split('\x1e')
        .filter_map(|record| {
            let mut parts = record.splitn(3, '\x1f');
            let (commit, message, counts) = (parts.next()?, parts.next()?, parts.next()?);
            let adds = counts.trim().split('\t').next().is_some_and(|n| n != "0");
            let word = |l: &str| {
                l.strip_prefix(APPROVED)
                    .is_some_and(|w| !w.trim().is_empty())
            };
            (adds && !message.lines().any(word)).then_some(commit)
        })
        .collect();
    (!without.is_empty()).then(|| {
        format!(
            "{} adds to DIFFERENCES.md without a `{APPROVED}<who, when>` line in its message (spec 004 FR80)",
            without.join(", ")
        )
    })
}

/// spec 004 FR66: the branches of `all` that wait because this machine lacks something the kernel's
/// checks need (`missing`): those whose files, asked of `files`, touch the kernel.
fn without_kernel_checks(
    all: &[Branch],
    missing: Option<&str>,
    files: impl Fn(&Branch) -> String,
) -> Vec<String> {
    if missing.is_none() {
        return vec![];
    }
    all.iter()
        .filter(|b| touches_kernel(&files(b)))
        .map(|b| b.holder.clone())
        .collect()
}

/// `cargo xtask lander [--once]`: the loop, run in a warm persistent checkout (its target
/// directory makes every union build incremental).
pub fn lander(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let dir = std::env::current_dir().map_err(|e| e.to_string())?;
    commit_identity(&dir).map_err(|e| format!("lander: {e}"))?;
    // spec 004 FR72: a machine without the list of refused names lands nothing.
    let terms = refused_terms().map_err(|e| format!("lander: {e}"))?;
    // spec 004 FR19: target/lander-status.txt every 30 s, the lander-status branch on change.
    status_thread(dir.clone());
    loop {
        // One attempt per pass, then a fresh snapshot of the ready branches (spec 004 FR19: a
        // branch arriving during a long build no longer waits for a whole cycle).
        let mut attempted = false;
        match ready(&dir) {
            Ok(all) if !all.is_empty() => {
                // Holders in ~/.cache/slean/lander-hold.txt wait; holders in lander-first.txt
                // land first, each alone (spec 004 FR20).
                // Also the branches waiting because main itself failed them (spec 004 FR20).
                let missing = crate::tcb::missing(&dir);
                let mut held = waiting(&dir, &all, missing.as_deref());
                let red = main_held(&dir);
                held.extend(red.iter().map(|h| listed(h, MAIN_FAILS)));
                if let Some(why) = &missing {
                    println!("lander: the kernel's checks cannot run here: {why}");
                }
                let first = read_list("lander-first.txt");
                let held_now: Vec<Listed> = all
                    .iter()
                    .filter_map(|b| waits(&held, b).cloned())
                    .collect();
                let set: Vec<Branch> = all
                    .into_iter()
                    .filter(|b| waits(&held, b).is_none())
                    .collect();
                // spec 004 FR32, FR72: a branch the public repository must not have leaves the queue.
                let set: Vec<Branch> = set
                    .into_iter()
                    .filter(|b| {
                        let why = refused(&dir, b, &terms);
                        if let Some(why) = &why {
                            drop_refused(&dir, b, why);
                        }
                        why.is_none()
                    })
                    .collect();
                if let Ok(mut s) = STATUS.lock() {
                    let s = s.get_or_insert_with(Status::default);
                    s.ready = set.iter().map(|b| b.holder.clone()).collect();
                    s.held = held_now.clone();
                    s.kernel_checks = missing.clone();
                }
                println!(
                    "lander: {} ready branch(es): {}{}",
                    set.len(),
                    set.iter()
                        .map(|b| b.holder.as_str())
                        .collect::<Vec<_>>()
                        .join(", "),
                    if held_now.is_empty() {
                        String::new()
                    } else {
                        let names: Vec<&str> = held_now.iter().map(|h| h.holder.as_str()).collect();
                        format!(" (held: {})", names.join(", "))
                    }
                );
                if !set.is_empty() {
                    let n = if let Some(b) = first_of(&set, &first, &held) {
                        println!("lander: {} first (lander-first.txt)", b.holder);
                        attempt(&dir, vec![b])
                    } else if let Some(b) = set.iter().find(|b| docs_only(&dir, b)) {
                        // spec 004 FR19: documentation only: no build, ahead of any union.
                        println!(
                            "lander: {} changes only documentation: the fast lane",
                            b.holder
                        );
                        attempt_docs(&dir, b)
                    } else {
                        // Unions of at most five, oldest first (spec 004 FR19: a short union build).
                        let mut plain: Vec<&Branch> = set.iter().collect();
                        plain.sort_by_key(|b| b.time);
                        plain.truncate(5);
                        attempt(&dir, plain)
                    };
                    attempted = true;
                    println!("lander: {n} landed");
                }
                set_phase(&[], "idle", 0);
            }
            Ok(_) => {
                if let Ok(mut s) = STATUS.lock() {
                    let s = s.get_or_insert_with(Status::default);
                    s.ready.clear();
                    s.set.clear();
                }
            }
            Err(e) => println!("lander: {e}"),
        }
        if args.iter().any(|a| a == "--once") {
            return Ok(());
        }
        // A graceful stop between attempts (`touch ~/.cache/slean/lander-stop`): a restart never
        // kills an attempt midway, whose children would go on in their own process groups.
        if let Some(stop) = std::env::var_os("HOME")
            .map(|h| std::path::PathBuf::from(h).join(".cache/slean/lander-stop"))
            && stop.exists()
        {
            let _ = std::fs::remove_file(&stop);
            println!("lander: stopping between attempts (lander-stop)");
            return Ok(());
        }
        if !attempted {
            std::thread::sleep(std::time::Duration::from_secs(60));
        }
    }
}

/// Lands a documentation-only branch (spec 004 FR19): composed alone and pushed, pre-push
/// reducing itself to spec-check (it checks the diff again).
fn attempt_docs(dir: &Path, b: &Branch) -> usize {
    let _ = git(
        dir,
        &[
            "fetch",
            "-q",
            "origin",
            "+refs/heads/main:refs/remotes/origin/main",
        ],
    );
    set_phase(&[b], "compose", 600);
    if let Err((_, why)) = compose(dir, &[b]) {
        bounce(dir, b, &format!("source conflict with main:\n{why}"));
        return 0;
    }
    set_phase(&[b], "push", 900);
    let o = run_with_budget(
        Command::new("cargo")
            .args(["xtask", "push"])
            .env("SLEAN_PUSH_HOLDER", "lander")
            .env("SLEAN_CHECK_ONLY", "1")
            .env("SLEAN_LANDER_TIPS", tips_env(&[b]))
            .current_dir(dir),
        std::time::Duration::from_secs(900),
    );
    let (ok, out) = match o {
        Ok((o, _)) => (
            o.status.success(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            ),
        ),
        Err(e) => (false, e.to_string()),
    };
    let summary = format!(
        "lander-summary: 1 branch(es) ({}); documentation fast lane; {}",
        b.holder,
        if ok { "landed" } else { "failed" }
    );
    println!("{summary}");
    set_last(&summary);
    crate::push::append_push_log(dir, "origin", &crate::push::auth_options(), &summary);
    if ok {
        landed(dir, &b.holder, &b.tip);
        println!("lander: landed {} (documentation)", b.holder);
        return 1;
    }
    if out.contains("pre-push failed") {
        bounce(dir, b, &out);
    } else {
        println!(
            "lander: the push did not land ({}); retrying",
            out.lines().last().unwrap_or("")
        );
    }
    0
}

/// Drops repeated identical lines (the same `key = value`) within a TOML section of every
/// crate's Cargo.toml; whether any file changed.
fn dedupe_manifests(dir: &Path) -> bool {
    let mut changed = false;
    let Ok(rd) = crate::util::read_crate_dirs(&dir) else {
        return false;
    };
    for e in rd.flatten() {
        let p = e.path().join("Cargo.toml");
        let Ok(text) = std::fs::read_to_string(&p) else {
            continue;
        };
        let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut out = String::new();
        let mut dropped = false;
        for l in text.lines() {
            let t = l.trim();
            if t.starts_with('[') {
                seen.clear();
            } else if t.contains('=') && !t.starts_with('#') && !seen.insert(t.to_string()) {
                dropped = true;
                continue;
            }
            out.push_str(l);
            out.push('\n');
        }
        if dropped && std::fs::write(&p, out).is_ok() {
            changed = true;
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    /// spec 004 FR20: a rebase-conflict bounce leads with the files that conflicted (positive
    /// control: an output naming none is kept as is).
    #[test]
    fn conflict_bounces_lead_with_the_conflicted_files() {
        let out = "CONFLICT (content): Merge conflict in ports/slean-lean/src/lean_globals.rs\nCONFLICT (content): Merge conflict in ports/slean-lean/src/module_init.rs\nerror: could not apply 544bd48";
        let n = super::conflict_note(out);
        assert!(
            n.starts_with(
                "conflict(s), the reason for the bounce: ports/slean-lean/src/lean_globals.rs, ports/slean-lean/src/module_init.rs\n"
            ),
            "{n}"
        );
        assert!(n.ends_with(out), "{n}");
        let none = "error: cannot rebase\n";
        assert_eq!(super::conflict_note(none), none);
    }

    /// spec 004 FR20: identical lines a merge doubled within a crate's Cargo.toml section are
    /// deduplicated in the composed union; distinct lines stay (positive control: a clean tree
    /// changes nothing).
    #[test]
    fn doubled_manifest_keys_are_deduplicated() {
        let root = std::env::temp_dir().join(format!("lander-dedupe-{}", std::process::id()));
        let c = root.join("crates/x");
        std::fs::create_dir_all(&c).unwrap();
        std::fs::write(
            c.join("Cargo.toml"),
            "[package]\nname = \"x\"\n\n[dependencies]\nslean-data = { path = \"../slean-data\" }\nlean-obj = { path = \"../lean-obj\" }\nslean-data = { path = \"../slean-data\" }\n",
        )
        .unwrap();
        assert!(super::dedupe_manifests(&root));
        let toml = std::fs::read_to_string(c.join("Cargo.toml")).unwrap();
        assert_eq!(toml.matches("slean-data =").count(), 1, "{toml}");
        assert!(toml.contains("lean-obj ="));
        assert!(!super::dedupe_manifests(&root));
        let _ = std::fs::remove_dir_all(&root);
    }
}

// ---- spec 004 FR19: the lander is observable and bounded ----

/// Runs `c` in its own process group with inherited output, killing the group (TERM, then
/// KILL) when it outlives `budget`: its exit status, or an error naming the budget.
pub fn wait_with_budget(
    c: &mut Command,
    budget: std::time::Duration,
) -> Result<std::process::ExitStatus, String> {
    let mut child = crate::util::own_process_group(c)
        .spawn()
        .map_err(|e| e.to_string())?;
    let start = std::time::Instant::now();
    loop {
        if let Some(s) = child.try_wait().map_err(|e| e.to_string())? {
            return Ok(s);
        }
        if start.elapsed() > budget {
            kill_group(child.id());
            let _ = child.wait();
            return Err(format!(
                "over its {} s budget: killed (spec 004 FR19)",
                budget.as_secs()
            ));
        }
        std::thread::sleep(std::time::Duration::from_millis(500));
    }
}

/// Runs `c` in its own process group capturing its output, killing the group when it outlives
/// `budget`: the output and whether it finished in time.
pub(crate) fn run_with_budget(
    c: &mut Command,
    budget: std::time::Duration,
) -> std::io::Result<(std::process::Output, bool)> {
    use std::io::Read;
    let mut child = crate::util::own_process_group(c)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()?;
    let mut so = child.stdout.take().expect("piped stdout");
    let mut se = child.stderr.take().expect("piped stderr");
    let to = std::thread::spawn(move || {
        let mut v = vec![];
        let _ = so.read_to_end(&mut v);
        v
    });
    let te = std::thread::spawn(move || {
        let mut v = vec![];
        let _ = se.read_to_end(&mut v);
        v
    });
    let start = std::time::Instant::now();
    let mut in_time = true;
    let status = loop {
        if let Some(s) = child.try_wait()? {
            break s;
        }
        if start.elapsed() > budget {
            in_time = false;
            kill_group(child.id());
            break child.wait()?;
        }
        std::thread::sleep(std::time::Duration::from_millis(500));
    };
    let stdout = to.join().unwrap_or_default();
    let stderr = te.join().unwrap_or_default();
    Ok((
        std::process::Output {
            status,
            stdout,
            stderr,
        },
        in_time,
    ))
}

fn kill_group(pid: u32) {
    let _ = Command::new("kill")
        .args(["-TERM", &format!("-{pid}")])
        .status();
    std::thread::sleep(std::time::Duration::from_secs(5));
    let _ = Command::new("kill")
        .args(["-KILL", &format!("-{pid}")])
        .status();
}

/// A path the documentation fast lane accepts (spec 004 FR19): a Markdown file, but for one that a test
/// may read. A gate's numbers (`perf/startup-gate.txt`) and a check's lists (`specs/*/*.tsv`) are no
/// documentation.
pub fn is_doc_path(p: &str) -> bool {
    let p = p.trim();
    p.ends_with(".md") && !p.starts_with("tests/") && !p.contains("/tests/")
}

/// The lander's state for `target/lander-status.txt` and the `lander-status` branch.
#[derive(Default)]
struct Status {
    ready: Vec<String>,
    held: Vec<Listed>,
    /// What the kernel's checks lack on this machine (spec 004 FR66).
    kernel_checks: Option<String>,
    set: Vec<String>,
    phase: String,
    since: u64,
    budget: u64,
    last: String,
}

/// spec 004 FR20: the branches that wait, a line each with what for.
fn held_text(held: &[Listed]) -> String {
    let line = |h: &Listed| match h.why.as_str() {
        "" => format!("held: {}, for no reason given\n", h.holder),
        why => format!("held: {}: {why}\n", h.holder),
    };
    held.iter().map(line).collect()
}

static STATUS: std::sync::Mutex<Option<Status>> = std::sync::Mutex::new(None);

fn now_s() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

fn set_phase(set: &[&Branch], phase: &str, budget: u64) {
    if let Ok(mut s) = STATUS.lock() {
        let s = s.get_or_insert_with(Status::default);
        s.set = set.iter().map(|b| b.holder.clone()).collect();
        s.phase = phase.to_string();
        s.since = now_s();
        s.budget = budget;
    }
}

fn set_last(line: &str) {
    if let Ok(mut s) = STATUS.lock() {
        s.get_or_insert_with(Status::default).last = line.to_string();
    }
}

fn status_text(dir: &Path) -> String {
    let main = git(dir, &["rev-parse", "--short=12", "origin/main"])
        .map(|r| r.1.trim().to_string())
        .unwrap_or_default();
    let s = STATUS.lock().ok();
    let Some(s) = s.as_ref().and_then(|s| s.as_ref()) else {
        return format!(
            "lander status at {}: starting, main {main}\n",
            chrono_like(now_s())
        );
    };
    let mut t = format!(
        "lander status at {} (unix {}), main {main}\n",
        chrono_like(now_s()),
        now_s()
    );
    t.push_str(&format!(
        "ready ({}): {}\n",
        s.ready.len(),
        s.ready.join(", ")
    ));
    t.push_str(&held_text(&s.held));
    if let Some(why) = &s.kernel_checks {
        t.push_str(&format!(
            "the kernel's checks cannot run here, so its branches wait: {why}\n"
        ));
    }
    if s.set.is_empty() {
        t.push_str("attempting: nothing\n");
    } else {
        let el = now_s().saturating_sub(s.since);
        t.push_str(&format!(
            "attempting ({}): {}\nphase: {} for {} min {} s (budget {} min)\n",
            s.set.len(),
            s.set.join(", "),
            s.phase,
            el / 60,
            el % 60,
            s.budget / 60
        ));
        if s.phase == "push"
            && let Ok(p) = std::fs::read_to_string(dir.join("target/prepush-phase.txt"))
        {
            let f: Vec<&str> = p.split_whitespace().collect();
            if let [name, start, budget] = f.as_slice() {
                let el = now_s().saturating_sub(start.parse().unwrap_or(0));
                t.push_str(&format!(
                    "pre-push phase: {name} for {} min {} s (budget {} min)\n",
                    el / 60,
                    el % 60,
                    budget.parse::<u64>().unwrap_or(0) / 60
                ));
            }
        }
    }
    if !s.last.is_empty() {
        t.push_str(&format!("last: {}\n", s.last));
    }
    t
}

/// `YYYY-MM-DD HH:MM UTC` of a unix time, without a date crate.
fn chrono_like(t: u64) -> String {
    let days = t / 86400;
    let (h, m) = ((t % 86400) / 3600, (t % 3600) / 60);
    // Civil date from days since 1970-01-01 (Howard Hinnant's algorithm).
    let z = days as i64 + 719468;
    let era = z.div_euclid(146097);
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let mo = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if mo <= 2 { y + 1 } else { y };
    format!("{y:04}-{mo:02}-{d:02} {h:02}:{m:02} UTC")
}

/// Every 30 s: `target/lander-status.txt`; when it changed (at most each minute) or every 5
/// minutes, the `lander-status` branch, which `cargo xtask submit --status` shows.
fn status_thread(dir: std::path::PathBuf) {
    std::thread::spawn(move || {
        let (mut pushed, mut last_push) = (String::new(), 0u64);
        loop {
            let t = status_text(&dir);
            let _ = std::fs::write(dir.join("target/lander-status.txt"), &t);
            let key: String = t
                .lines()
                .filter(|l| !l.starts_with("lander status at"))
                .collect();
            if ((key != pushed && now_s() >= last_push + 60) || now_s() >= last_push + 300)
                && publish_status(&dir, &t)
            {
                pushed = key;
                last_push = now_s();
            }
            std::thread::sleep(std::time::Duration::from_secs(30));
        }
    });
}

fn publish_status(dir: &Path, text: &str) -> bool {
    use std::io::Write;
    let piped = |args: &[&str], input: String| -> Option<String> {
        let mut c = Command::new("git")
            .args(args)
            .current_dir(dir)
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .ok()?;
        c.stdin.take()?.write_all(input.as_bytes()).ok()?;
        let o = c.wait_with_output().ok()?;
        Some(String::from_utf8_lossy(&o.stdout).trim().to_string())
    };
    let Some(blob) = piped(&["hash-object", "-w", "--stdin"], text.to_string()) else {
        return false;
    };
    let Some(tree) = piped(&["mktree"], format!("100644 blob {blob}\tstatus.txt\n")) else {
        return false;
    };
    let Ok((true, commit)) = git(dir, &["commit-tree", &tree, "-m", "lander status"]) else {
        return false;
    };
    git(
        dir,
        &[
            "push",
            "-q",
            "-f",
            "origin",
            &format!("{}:refs/heads/lander-status", commit.trim()),
        ],
    )
    .is_ok_and(|r| r.0)
}

/// The branches a spec-check failure names (`error: spec <id> FR<n>: `<what>`: …`): the one that adds
/// a line of that spec with that requirement and what is wrong in it; when no branch does, every
/// branch that touches the spec (Dec 21: a branch was bounced for another's line of the same spec).
fn spec_culprits<'a>(dir: &Path, set: &[&'a Branch], out: &str) -> Vec<&'a Branch> {
    let failures = spec_failures(out);
    if failures.is_empty() {
        return vec![];
    }
    let diffs: Vec<(&'a Branch, String)> = set
        .iter()
        .map(|b| {
            let range = format!("origin/main...{}", b.tip);
            let d = git(dir, &["diff", "-U0", &range, "--", "specs"]);
            (*b, d.map_or(String::new(), |r| r.1))
        })
        .collect();
    let of = |by: &dyn Fn(&str, &SpecFailure) -> bool| -> Vec<&'a Branch> {
        diffs
            .iter()
            .filter(|(_, d)| failures.iter().any(|f| by(d, f)))
            .map(|(b, _)| *b)
            .collect()
    };
    let wrote = of(&|d, f| adds_the_failing_line(d, f));
    if wrote.is_empty() {
        of(&|d, f| d.contains(&format!("+++ b/specs/{}", f.spec)))
    } else {
        wrote
    }
}

/// What a spec-check error names: its spec, its requirement and the entry that is wrong.
struct SpecFailure {
    spec: String,
    requirement: Option<String>,
    entry: Option<String>,
}

fn spec_failures(out: &str) -> Vec<SpecFailure> {
    out.lines()
        .filter_map(|l| l.split_once("error: spec "))
        .filter_map(|(_, r)| {
            let (at, why) = r.split_once(": ")?;
            let mut words = at.split_whitespace();
            Some(SpecFailure {
                spec: words.next()?.to_string(),
                requirement: words.next().map(str::to_string),
                entry: why
                    .strip_prefix('`')
                    .and_then(|w| w.split_once('`'))
                    .map(|(e, _)| e.to_string()),
            })
        })
        .collect()
}

/// Whether `diff` adds a line of `f`'s spec that names its requirement and holds its entry.
fn adds_the_failing_line(diff: &str, f: &SpecFailure) -> bool {
    let (Some(requirement), Some(entry)) = (&f.requirement, &f.entry) else {
        return false;
    };
    let mut here = false;
    diff.lines().any(|l| {
        if let Some(file) = l.strip_prefix("+++ b/") {
            here = file.starts_with(&format!("specs/{}", f.spec));
            return false;
        }
        here && l.starts_with('+')
            && l.split(|c: char| !c.is_ascii_alphanumeric())
                .any(|w| w == requirement)
            && l.contains(&format!("`{entry}`"))
    })
}

/// spec 004 FR19's circuit breaker: how often a set (holders at their tips) failed one way that
/// is not a branch's fault.
static NON_BRANCH_FAILURES: std::sync::Mutex<Vec<(String, u32)>> = std::sync::Mutex::new(vec![]);

fn note_non_branch_failure(set: &[&Branch], kind: &str) -> u32 {
    let mut key: Vec<String> = set
        .iter()
        .map(|b| format!("{}@{}", b.holder, b.tip))
        .collect();
    key.sort();
    let key = format!("{} | {kind}", key.join(","));
    let Ok(mut v) = NON_BRANCH_FAILURES.lock() else {
        return 1;
    };
    if let Some(e) = v.iter_mut().find(|(k, _)| *k == key) {
        e.1 += 1;
        return e.1;
    }
    v.push((key, 1));
    1
}

/// Whether a branch changes only documentation since it left main (spec 004 FR19's fast lane).
fn docs_only(dir: &Path, b: &Branch) -> bool {
    git(
        dir,
        &["diff", "--name-only", &format!("origin/main...{}", b.tip)],
    )
    .is_ok_and(|(ok, d)| ok && !d.trim().is_empty() && d.lines().all(is_doc_path))
}

#[cfg(test)]
mod fr19_tests {
    /// spec 004 FR19: a command outliving its phase's budget is killed (positive control: one
    /// within it finishes normally).
    #[test]
    fn a_command_over_its_budget_is_killed() {
        let t = std::time::Instant::now();
        let r = super::wait_with_budget(
            std::process::Command::new("sleep").arg("30"),
            std::time::Duration::from_secs(1),
        );
        assert!(r.is_err(), "{r:?}");
        assert!(t.elapsed() < std::time::Duration::from_secs(20));
        let ok = super::wait_with_budget(
            &mut std::process::Command::new("true"),
            std::time::Duration::from_secs(10),
        );
        assert!(ok.is_ok_and(|s| s.success()));
    }

    /// spec 004 FR19: the documentation fast lane takes Markdown, and no code, gate's numbers, check's
    /// list or test's input.
    #[test]
    fn documentation_paths_are_told_apart() {
        for p in [
            "specs/004-gates-and-benchmarks/spec.md",
            "README.md",
            "porting/owner-splits.md",
            "perf/OPPORTUNITIES.md",
            "ports/slean-lean/README.md",
        ] {
            assert!(super::is_doc_path(p), "{p}");
        }
        for p in [
            "xtask/src/lander.rs",
            "Cargo.toml",
            "crates/x/Cargo.lock",
            "xtask/src/abi/updates.txt",
            "engines/lean-abi/import-handles.txt",
            ".cargo/config.toml",
            "perf/startup-gate.rs",
            "perf/startup-gate.txt",
            "specs/044-session-isolated-refs/send-sync.tsv",
            "tests/lsp-edits/notes.md",
            "engines/slean-oracle/tests/data/a.md",
        ] {
            assert!(!super::is_doc_path(p), "{p}");
        }
    }

    /// spec 004 FR19: a branch that only moves code to a documentation name is no documentation: it
    /// takes the old file out (gruszka-verify, Dec 21: such a branch needed no check, no reader and no
    /// build). One that only moves a Markdown file is (positive control).
    #[test]
    fn code_moved_to_a_documentation_name_is_code() {
        let dir = std::env::temp_dir().join(format!("slean-doc-moves-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("engines/k/src")).unwrap();
        let git = |args: &[&str]| {
            let who = ["-c", "user.name=t", "-c", "user.email=t@example.com"];
            let (ok, out) = super::git(&dir, &[&who[..], args].concat()).unwrap();
            assert!(ok, "{args:?}: {out}");
            out.trim().to_string()
        };
        let text = "pub fn check() -> bool {\n    true\n}\n".repeat(20);
        std::fs::write(dir.join("engines/k/src/lib.rs"), &text).unwrap();
        std::fs::write(dir.join("notes.md"), &text).unwrap();
        git(&["init", "-q", "-b", "main", "."]);
        git(&["add", "-A"]);
        git(&["commit", "-q", "-m", "first"]);
        git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
        let docs = |from: &str, to: &str| {
            git(&["mv", from, to]);
            git(&["commit", "-q", "-m", "moved"]);
            let tip = git(&["rev-parse", "HEAD"]);
            let b = super::Branch {
                holder: "x".into(),
                tip,
                time: 0,
            };
            let docs = super::docs_only(&dir, &b);
            git(&["reset", "-q", "--hard", "HEAD~1"]);
            docs
        };
        assert!(!docs("engines/k/src/lib.rs", "engines/k/src/lib.md"));
        assert!(docs("notes.md", "more-notes.md"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR19: the status file's clock (no date crate).
    #[test]
    fn status_times_are_civil_dates() {
        assert_eq!(super::chrono_like(0), "1970-01-01 00:00 UTC");
        assert_eq!(super::chrono_like(1796978161), "2026-12-11 08:36 UTC");
    }
}

/// The last branch that failed alone: holder, tip, failure signature, main.
static LAST_SOLO_FAILURE: std::sync::Mutex<Option<(String, String, String, String)>> =
    std::sync::Mutex::new(None);

/// Branches waiting for main to change (main, holders): their failure was main's.
static MAIN_HOLDS: std::sync::Mutex<(String, Vec<String>)> =
    std::sync::Mutex::new((String::new(), vec![]));

/// A failure's signature: its first specific error line and the detail line after it (not the
/// generic push wrapper, nor the reports every pre-push prints, such as unsafe-report's
/// `slean-kernel: 11 unsafe blocks (budget 11)`: the coordinator, Dec 12, IR's direct-calls
/// failure and perf-jit's byname-check failure matched on those and IR was held as main's
/// fault three times), with paths and hashes as they are, so two branches hitting one main
/// problem match.
fn failure_signature(out: &str) -> String {
    let lines: Vec<&str> = out
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .filter(|l| {
            !l.contains("pre-push failed")
                && !l.starts_with("Finished")
                && !l.starts_with("Compiling")
                && !l.starts_with("Running")
        })
        .collect();
    if let Some(i) = lines.iter().position(|l| l.starts_with("error")) {
        return lines[i..]
            .iter()
            .take(2)
            .copied()
            .collect::<Vec<_>>()
            .join(" | ");
    }
    lines
        .iter()
        .filter(|l| l.contains("error") || l.starts_with("slean-") || l.starts_with("lean-"))
        .take(2)
        .copied()
        .collect::<Vec<_>>()
        .join(" | ")
}

/// spec 004 FR19: what a failure that isn't a branch's is called in the circuit breaker and in a
/// lone branch's bounce: its signature, else its last non-empty line, never empty (Dec 13: a
/// trailing blank line bounced tactics with no reason at all).
fn failure_kind(out: &str) -> String {
    let s = failure_signature(out);
    if !s.is_empty() {
        return s;
    }
    out.lines()
        .map(str::trim)
        .rfind(|l| !l.is_empty())
        .unwrap_or("the push failed without output")
        .to_string()
}

/// The holders held because main itself fails (empty once main has moved).
fn main_held(dir: &Path) -> Vec<String> {
    let main = git(dir, &["rev-parse", "origin/main"])
        .map(|r| r.1.trim().to_string())
        .unwrap_or_default();
    match MAIN_HOLDS.lock() {
        Ok(h) if h.0 == main => h.1.clone(),
        _ => vec![],
    }
}

#[cfg(test)]
mod main_fault_tests {
    fn branch(holder: &str) -> super::Branch {
        super::Branch {
            holder: holder.to_string(),
            tip: format!("tip-{holder}"),
            time: 0,
        }
    }

    /// spec 004 FR20: of the ready branches the one `lander-first.txt` names earliest goes first, but
    /// for one that waits in `lander-hold.txt`; with none of them ready, none does.
    #[test]
    fn the_first_list_picks_the_earliest_ready_branch_that_is_not_held() {
        let all = [branch("a"), branch("b"), branch("c")];
        let list = |names: &[&str]| super::parse_list(&names.join("\n"));
        let pick = |first: &[&str], held: &[&str]| {
            super::first_of(&all, &list(first), &list(held)).map(|b| b.holder.clone())
        };
        assert_eq!(pick(&["x", "c", "a"], &[]).as_deref(), Some("c"));
        assert_eq!(pick(&["x", "c", "a"], &["c"]).as_deref(), Some("a"));
        assert_eq!(pick(&["x"], &[]), None);
        assert_eq!(pick(&[], &[]), None);
    }

    /// spec 004 FR20: a held branch's line says what it waits for, which the status repeats; one
    /// without says so, and a commented line names nobody.
    #[test]
    fn a_held_branch_says_what_it_waits_for() {
        let held = super::parse_list("a  # the Mathlib check, about 18:25\n\nb\n# c\n");
        assert_eq!(held.len(), 2);
        assert!(super::waits(&held, &branch("a")).is_some());
        assert!(super::waits(&held, &branch("c")).is_none());
        assert_eq!(
            super::held_text(&held),
            "held: a: the Mathlib check, about 18:25\nheld: b, for no reason given\n"
        );
    }

    /// spec 004 FR79: a branch lands only when its head is listed as checked: another holder's line, an
    /// earlier head's and a commit cut too short are not its own; documentation needs no line. The line
    /// says who read it, somebody other than its holder. What the reader tries to break is a line taken
    /// out of a check there is, not a new check.
    #[test]
    fn only_a_checked_commit_lands() {
        let mut all = [branch("a"), branch("b"), branch("docs")];
        for b in &mut all {
            b.tip = format!("{:0<40}", b.holder);
        }
        let tip = &all[0].tip;
        let checks = |list: &str| {
            let docs = |b: &super::Branch| b.holder == "docs";
            let what = |_: &super::Branch| "changes code".to_string();
            let waiting = super::unchecked(&all, &super::parse_list(list), docs, what);
            waiting.into_iter().map(|l| l.holder).collect::<Vec<_>>()
        };
        assert_eq!(checks(""), ["a", "b"]);
        let line = format!("a {}", &tip[..9]);
        assert_eq!(
            checks(&format!("{line} someone  # shared build C5\n")),
            ["b"]
        );
        assert_eq!(checks(&format!("{line}  # read by nobody\n")), ["a", "b"]);
        assert_eq!(checks(&format!("{line}\n{line} someone\n")), ["b"]);
        assert_eq!(checks(&format!("b {}\n", all[1].tip)), ["a", "b"]);
        assert_eq!(checks(&format!("b {} someone\n", all[1].tip)), ["a"]);
        assert_eq!(checks(&format!("b {tip} x\nc {tip} x\n")), ["a", "b"]);
        assert_eq!(checks(&format!("a {} x\na\n", &tip[..8])), ["a", "b"]);
        assert_eq!(checks(&format!("{line} a\n")), ["a", "b"], "its own holder");
        let list = "engines/slean-oracle/data/differences.txt";
        let numstat = format!(
            "12\t0\ttests/new.lean\n3\t1\txtask/src/lake.rs\n-\t-\ttests/pack.bin\n1\t0\t{list}\n"
        );
        assert_eq!(
            super::weakened(&numstat),
            ["xtask/src/lake.rs", "tests/pack.bin", list]
        );
    }

    /// spec 004 FR80: a commit that adds a line to DIFFERENCES.md names who approved it and when, or
    /// waits; one that only takes lines out, and one that leaves the file alone, need no word.
    #[test]
    fn a_new_difference_needs_approval() {
        let dir = std::env::temp_dir().join(format!("slean-differences-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let git = |args: &[&str]| {
            let who = ["-c", "user.name=t", "-c", "user.email=t@example.com"];
            let args = [&who[..], args].concat();
            let (ok, out) = super::git(&dir, &args).unwrap();
            assert!(ok, "{args:?}: {out}");
        };
        let commit = |file: &str, text: &str, message: &str| {
            std::fs::write(dir.join(file), text).unwrap();
            git(&["add", "-A"]);
            git(&["commit", "-q", "-m", message]);
        };
        let last = || super::unapproved(&dir, "HEAD~1", "HEAD");
        git(&["init", "-q", "."]);
        commit("DIFFERENCES.md", "one\n", "first");
        commit("DIFFERENCES.md", "one\ntwo\n", "two differ");
        assert!(last().is_some_and(|w| w.contains("Difference-Approved")));
        commit(
            "DIFFERENCES.md",
            "one\ntwo\n3\n",
            "3\n\nDifference-Approved: \n",
        );
        assert!(last().is_some());
        commit(
            "DIFFERENCES.md",
            "one\ntwo\n3\n4\n",
            "4\n\nDifference-Approved: coordinator, Dec 22\n",
        );
        assert_eq!(last(), None);
        commit("DIFFERENCES.md", "one\n", "gone");
        assert_eq!(last(), None);
        commit("other.md", "x\n", "other");
        assert_eq!(last(), None);
        assert!(super::unapproved(&dir, "HEAD~5", "HEAD").is_some());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR20: the halves of a failed union stop for a branch that lands first, and what has
    /// landed counts; with none waiting, every half is tried (positive control).
    #[test]
    fn a_split_stops_for_a_branch_that_lands_first() {
        let tried = std::cell::RefCell::new(vec![]);
        let land = |n: usize| {
            tried.borrow_mut().push(n);
            n
        };
        assert_eq!(super::in_turn([1, 2], || None, land), 3);
        assert_eq!(*tried.borrow(), [1, 2]);
        tried.borrow_mut().clear();
        let first = || (!tried.borrow().is_empty()).then(|| "fix".to_string());
        assert_eq!(super::in_turn([1, 2], first, land), 1);
        assert_eq!(*tried.borrow(), [1]);
    }

    /// spec 004 FR19: a spec-check failure is the branch's that wrote the failing entry of the failing
    /// requirement, not another's that touches the same spec; a failure that names no entry leaves
    /// the choice to the files (positive control).
    #[test]
    fn a_spec_failure_is_the_branchs_that_wrote_it() {
        let out = "lander: \nerror: spec 027-meta-arena FR20: `let`: no #[test] function or doctest named \"let\"\nerror: spec-check: 1 error(s)\nerror: spec 031-lake: no Intent\n";
        let f = super::spec_failures(out);
        assert_eq!(f.len(), 2);
        let diff =
            |line: &str| format!("+++ b/specs/027-meta-arena/spec.md\n@@ -1 +1 @@\n{line}\n");
        let wrote = |line: &str| super::adds_the_failing_line(&diff(line), &f[0]);
        assert!(wrote("+| FR20 | `a_test` (`let`s stay `let`) | unit |"));
        assert!(!wrote("+| FR20 | `another_test` | unit |"));
        assert!(!wrote("+| FR201 | `let` | unit |"));
        assert!(!wrote("-| FR20 | `let` | unit |"));
        let other = diff("+| FR20 | `let` | unit |").replace("027-meta-arena", "031-lake");
        assert!(!super::adds_the_failing_line(&other, &f[0]));
        assert!(f[1].entry.is_none() && !super::adds_the_failing_line(&diff("+x"), &f[1]));
    }

    /// spec 004 FR66: on a machine that lacks what the kernel's checks need, the branches that touch
    /// the kernel wait and no other does; on one that lacks nothing, none waits (positive control).
    #[test]
    fn a_kernel_change_waits_for_a_machine_that_can_check_it() {
        let all = [branch("kernel"), branch("bridge"), branch("lake")];
        let files = |b: &super::Branch| {
            let f = match b.holder.as_str() {
                "kernel" => "engines/slean-kernel/src/lib.rs",
                "bridge" => "README.md\nports/slean-kernel-lean/src/nbe_bridge.rs",
                _ => "ports/slean-lake/src/lib.rs",
            };
            f.to_string()
        };
        let waiting = super::without_kernel_checks(&all, Some("no Lean sources"), files);
        assert_eq!(waiting, ["kernel", "bridge"]);
        assert!(super::without_kernel_checks(&all, None, files).is_empty());
    }

    /// spec 004 FR32, spec 036 FR7: a commit's author is checked too, and the vendored Lean sources' lines
    /// and names are left out of the deny check only while `stdlib/` is, at the submitted commit, the tree of the pinned digest:
    /// a hit in any other file is still refused, and one byte changed in `stdlib/` brings its
    /// lines back under the rules.
    #[test]
    fn vendored_upstream_sources_skip_the_deny_rules_only_byte_for_byte() {
        let repo = std::env::temp_dir().join(format!("slean-deny-vendored-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&repo);
        std::fs::create_dir_all(repo.join("stdlib/src")).unwrap();
        let run = |args: &[&str]| {
            let (ok, out) = super::git(&repo, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
            out.trim().to_string()
        };
        run(&["init", "-q"]);
        run(&["config", "user.name", "t"]);
        run(&["config", "user.email", "t@t"]);
        std::fs::write(repo.join("README"), "base\n").unwrap();
        run(&["add", "."]);
        run(&["commit", "-q", "-m", "base"]);
        let base = run(&["rev-parse", "HEAD"]);
        std::fs::write(repo.join("stdlib/src/A.lean"), "-- a Zorbled word\n").unwrap();
        std::fs::write(repo.join("notes.txt"), "zorbled too\n").unwrap();
        run(&["add", "."]);
        run(&["commit", "-q", "-m", "vendor"]);
        let terms = vec!["zorbled".to_string()];
        let digest = crate::lean_src::tree_digest(
            crate::lean_src::files_at(&repo, "HEAD", "stdlib").unwrap(),
        );
        let hits = super::range_deny_hits_with(&repo, &base, "HEAD", &[], &terms, &digest).unwrap();
        assert_eq!(hits, ["notes.txt:1"], "the vendored file is upstream's");
        let other = super::range_deny_hits_with(&repo, &base, "HEAD", &[], &terms, "0").unwrap();
        assert_eq!(other.len(), 2, "{other:?}");
        std::fs::write(
            repo.join("stdlib/src/A.lean"),
            "-- a Zorbled word, edited\n",
        )
        .unwrap();
        run(&["commit", "-q", "-am", "edit"]);
        let edited =
            super::range_deny_hits_with(&repo, &base, "HEAD", &[], &terms, &digest).unwrap();
        assert_eq!(
            edited.len(),
            2,
            "an edited vendored tree is checked: {edited:?}"
        );
        // Who wrote a commit is as public as what it says.
        let mine = run(&["rev-parse", "HEAD"]);
        let author = "--author=A <a@Zorbled.example>";
        run(&["commit", "-q", "--allow-empty", "-m", "an address", author]);
        let of = |tip: &str| super::range_deny_hits(&repo, &mine, tip, &[], &terms).unwrap();
        assert!(
            of("HEAD")[0].starts_with("a commit's author"),
            "{:?}",
            of("HEAD")
        );
        assert!(of(&mine).is_empty());
        let _ = std::fs::remove_dir_all(&repo);
    }

    /// spec 004 FR32: a local deny-rules file's terms (comments and blank lines left out, case
    /// ignored) are refused in a submission's added lines, file names, branch names and commit
    /// messages, each named by its place only, never by the rule or a name holding it (positive
    /// controls: no file, or a submission without the terms, refuses nothing).
    #[test]
    fn local_deny_rules_refuse_by_place_only() {
        let dir = std::env::temp_dir().join(format!("slean-deny-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let rules = dir.join("deny-terms.txt");
        assert!(super::deny_terms(&rules).is_empty());
        // spec 004 FR72: no list, or an empty one, is an error for what pushes to GitHub.
        assert!(super::terms_of(&rules).is_err());
        std::fs::write(&rules, "# nothing yet\n").unwrap();
        assert!(super::terms_of(&rules).is_err());
        std::fs::write(
            &rules,
            "# a comment\n\n  Secret_Codename_XYZ  \nother_dummy_term\n",
        )
        .unwrap();
        let terms = super::deny_terms(&rules);
        assert_eq!(super::terms_of(&rules).as_ref(), Ok(&terms));
        assert_eq!(terms, ["secret_codename_xyz", "other_dummy_term"]);
        let diff = "diff --git a/src/a.rs b/src/a.rs\n--- a/src/a.rs\n+++ b/src/a.rs\n@@ -3,0 +4,2 @@\n+let ok = 1;\n+// SECRET_CODENAME_XYZ here\ndiff --git a/notes/other_dummy_term.md b/notes/other_dummy_term.md\n--- /dev/null\n+++ b/notes/other_dummy_term.md\n@@ -0,0 +1 @@\n+other_dummy_term\n";
        let names = "src/a.rs\nnotes/other_dummy_term.md\n";
        let hits = super::deny_hits(
            &terms,
            diff,
            names,
            &["land/x"],
            "fix\n\nmentions secret_codename_xyz\n",
        );
        assert_eq!(
            hits,
            [
                "src/a.rs:5",
                "changed file #2:1",
                "the name of changed file #2",
                "a commit message (line 3 of the log)"
            ]
        );
        assert!(
            hits.iter()
                .all(|h| !h.to_lowercase().contains("codename") && !h.contains("dummy"))
        );
        let hits = super::deny_hits(&terms, "", "", &["land/secret_codename_xyz"], "");
        assert_eq!(hits, ["the branch name"]);
        assert!(
            super::deny_hits(
                &terms,
                "+++ b/x.rs\n@@ -1 +1 @@\n+fine\n",
                "x.rs\n",
                &["land/x"],
                "fine"
            )
            .is_empty()
        );
        assert!(super::deny_hits(&[], diff, names, &["land/x"], "secret_codename_xyz").is_empty());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 035 FR35: submit refuses a bug-fix commit of the kernel crates (engines/slean-kernel,
    /// ports/slean-kernel-lean) without a `Soundness-Fix:` line naming the issue it fixes or
    /// `none`; other commits need none.
    #[test]
    fn kernel_bug_fixes_say_whether_they_fix_soundness() {
        assert!(super::touches_kernel(
            "README.md\nengines/slean-kernel/src/tc.rs\n"
        ));
        assert!(super::touches_kernel("ports/slean-kernel-lean/src/lib.rs"));
        assert!(!super::touches_kernel(
            "engines/slean-kernel-x/src/lib.rs\nREADME.md"
        ));
        let c = |msg: &str| vec![("deadbeef".to_string(), msg.to_string())];
        assert_eq!(
            super::missing_soundness_commits(&c("slean-kernel: fix a binder\n\nSweep: x\n")).len(),
            1
        );
        assert_eq!(
            super::missing_soundness_commits(&c("slean-kernel: fix\n\nSoundness-Fix:  \n")).len(),
            1
        );
        assert!(
            super::missing_soundness_commits(&c("slean-kernel: fix\n\nSoundness-Fix: #30\n"))
                .is_empty()
        );
        assert!(
            super::missing_soundness_commits(&c("slean-kernel: fix\n\nSoundness-Fix: none\n"))
                .is_empty()
        );
        assert!(super::missing_soundness_commits(&c("slean-kernel: faster binders")).is_empty());
    }

    /// spec 006 FR14: submit refuses non-doc bug-fix commits (`fix`/`bug`/`regression`/`crash`/
    /// `leak`/`panic`/`deadlock` and inflections, matched as whole words) lacking a non-empty
    /// `Sweep:` line, and accepts them once `Sweep:` is present as well as non-bug-fix commits
    /// (including words containing `fix` as a substring like `prefix`/`fixture`) and doc-only
    /// commits.
    #[test]
    fn bug_fix_submissions_require_a_sweep_line() {
        for kw in [
            "fix",
            "fixes",
            "fixed",
            "bug",
            "regression",
            "crash",
            "leak",
            "panic",
            "deadlock",
        ] {
            let commits = vec![(
                "deadbeef".to_string(),
                format!("slean-lean: {kw} in simp"),
                false,
            )];
            let missing = super::missing_sweep_commits(&commits);
            assert_eq!(missing.len(), 1, "keyword {kw} must require Sweep:");
            let with_empty = vec![(
                "deadbeef".to_string(),
                format!("slean-lean: {kw} in simp\n\nSweep:   \n"),
                false,
            )];
            assert_eq!(
                super::missing_sweep_commits(&with_empty).len(),
                1,
                "empty Sweep: must still be refused for {kw}"
            );
            let with_sweep = vec![(
                "deadbeef".to_string(),
                format!("slean-lean: {kw} in simp\n\nSweep: audited all 9 sibling sites"),
                false,
            )];
            assert!(
                super::missing_sweep_commits(&with_sweep).is_empty(),
                "non-empty Sweep: must satisfy {kw}"
            );
        }
        // Whole-word matching: substring words (`prefix`, `suffix`, `fixture`) and doc-only commits
        // do not require `Sweep:`.
        let ok = vec![
            (
                "1111111".to_string(),
                "slean-lake: add prefix and suffix fixture helper".to_string(),
                false,
            ),
            (
                "2222222".to_string(),
                "perf/OPPORTUNITIES (docs only): note fix candidate".to_string(),
                true,
            ),
        ];
        assert!(super::missing_sweep_commits(&ok).is_empty());
    }

    /// spec 004 FR19, spec 006 FR7: the commits the lander and push make themselves use the
    /// checkout's git identity, none written in the repository; without one they are refused up
    /// front, naming the missing key (positive control: with both keys set it passes).
    #[test]
    fn tool_commits_need_the_checkouts_own_identity() {
        let d = std::env::temp_dir().join(format!("slean-identity-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let home = d.join("home");
        let repo = d.join("repo");
        std::fs::create_dir_all(&home).unwrap();
        std::fs::create_dir_all(&repo).unwrap();
        let env: [(&str, &std::ffi::OsStr); 4] = [
            ("HOME", home.as_os_str()),
            ("XDG_CONFIG_HOME", home.as_os_str()),
            ("GIT_CONFIG_NOSYSTEM", std::ffi::OsStr::new("1")),
            ("GIT_CONFIG_GLOBAL", std::ffi::OsStr::new("/dev/null")),
        ];
        let git = |args: &[&str]| {
            let st = std::process::Command::new("git")
                .args(args)
                .envs(env.iter().copied())
                .current_dir(&repo)
                .status()
                .unwrap();
            assert!(st.success(), "git {args:?}");
        };
        git(&["init", "-q"]);
        let e = super::commit_identity_with(&repo, &env).unwrap_err();
        assert!(e.contains("user.name"), "{e}");
        git(&["config", "user.name", "t"]);
        let e = super::commit_identity_with(&repo, &env).unwrap_err();
        assert!(e.contains("user.email"), "{e}");
        git(&["config", "user.email", "t@example.com"]);
        assert_eq!(super::commit_identity_with(&repo, &env), Ok(()));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 004 FR19: a union's pre-push over 300 s, summed over its phases, gets the lander's
    /// warning line naming them; one within the budget gets none (positive control), nor do
    /// phases it cannot read.
    #[test]
    fn a_prepush_over_five_minutes_is_reported() {
        let slow = "setup=1 fmt=13 spec=0 build=283 lake-smoke=339 elab-smoke=0 tests=0";
        let l = super::slow_prepush(slow).unwrap();
        assert!(l.contains("pre-push took 636 s"), "{l}");
        assert!(l.contains("lake-smoke=339"), "{l}");
        assert_eq!(
            super::slow_prepush("setup=0 fmt=1 spec=0 build=150 lake-smoke=20 tests=0"),
            None
        );
        assert_eq!(super::slow_prepush(""), None);
    }

    /// spec 004 FR16: a landing's line names each branch with the tip the round landed, short as
    /// git's (9 hex digits), so a branch pushed again during its check shows which tip landed;
    /// a branch's other commits are not named (positive control: the holders and main appear).
    #[test]
    fn a_landed_line_names_each_branchs_tip() {
        let b = |holder: &str, tip: &str| super::Branch {
            holder: holder.into(),
            tip: tip.into(),
            time: 0,
        };
        let elab = b(
            "perf-elab-kernel",
            "b8a7c3c78a1b2c3d4e5f60718293a4b5c6d7e8f9",
        );
        let ir = b("ir", "6f034c3e3fbd00112233445566778899aabbccdd");
        assert_eq!(
            super::landed_line(&[&elab, &ir], "7b917dc4ed6e"),
            "lander: landed perf-elab-kernel@b8a7c3c78, ir@6f034c3e3 as 7b917dc4ed6e"
        );
        assert_eq!(
            super::landed_line(&[&b("frontend", "abc")], "13db3664dddd"),
            "lander: landed frontend@abc as 13db3664dddd"
        );
        // The union's push carries each branch's full composed tip (`push::withdrawn` compares
        // the branches' refs with them before pushing).
        assert_eq!(
            super::tips_env(&[&elab, &ir]),
            "perf-elab-kernel=b8a7c3c78a1b2c3d4e5f60718293a4b5c6d7e8f9 ir=6f034c3e3fbd00112233445566778899aabbccdd"
        );
    }

    /// spec 004 FR16: a landed holder's `gate/` and `bounced/` branches are deleted; a `gate/`
    /// branch that moved since the round fetched it (a resubmission's verdict) stays (positive
    /// control).
    #[test]
    fn a_landed_holders_records_are_deleted() {
        let base = std::env::temp_dir().join(format!("slean-lander-rec-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |d: &std::path::Path, a: &[&str]| {
            // Through the guarded runner (spec 004 FR69): it clones, fetches and pushes.
            let (ok, out) = super::git(d, a).unwrap();
            assert!(ok, "git {a:?}: {out}");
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
        let lander = clone("lander");
        std::fs::write(lander.join("f"), "1").unwrap();
        run(&lander, &["add", "f"]);
        run(&lander, &["commit", "-q", "-m", "one"]);
        for r in ["main", "gate/x", "bounced/x", "gate/y"] {
            run(
                &lander,
                &["push", "-q", "origin", &format!("HEAD:refs/heads/{r}")],
            );
        }
        run(
            &lander,
            &[
                "fetch",
                "-q",
                "origin",
                "+refs/heads/gate/*:refs/remotes/origin/gate/*",
            ],
        );
        // y resubmits after the round's fetch: its gate verdict moves.
        let agent = clone("agent");
        run(&agent, &["commit", "-q", "--allow-empty", "-m", "verdict"]);
        run(
            &agent,
            &["push", "-q", "-f", "origin", "HEAD:refs/heads/gate/y"],
        );
        super::delete_records(&lander, "x");
        super::delete_records(&lander, "y");
        let heads = run(&lander, &["ls-remote", "--heads", "origin"]);
        assert!(
            !heads.contains("refs/heads/gate/x") && !heads.contains("refs/heads/bounced/x"),
            "{heads}"
        );
        assert!(
            heads.contains("refs/heads/gate/y") && heads.contains("refs/heads/main"),
            "{heads}"
        );
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 004 FR19: a failure that isn't a branch's is never named by an empty line: its
    /// signature, else its last non-empty line.
    #[test]
    fn failure_kinds_are_never_empty() {
        let out = "    Finished `xtask` profile\nerror: push: rebasing on origin/main failed (a conflict to resolve by hand):\nerror: cannot rebase: You have unstaged changes.\n\n";
        let k = super::failure_kind(out);
        assert!(k.contains("cannot rebase") || k.contains("rebasing"), "{k}");
        assert_eq!(super::failure_kind("lock busy\n\n"), "lock busy");
        assert!(!super::failure_kind("").is_empty());
    }

    /// spec 004 FR20: two branches' failures on one main problem share a signature; the generic
    /// wrapper lines don't count (positive control: a different error differs).
    #[test]
    fn failure_signatures_match_across_branches() {
        let a = "error: gen-check: `cargo xtask abi-gen --safe` failed:\n  slean-sym: Lean.Meta.Sym.Simp.instInhabitedMethods.default\nerror: push: pre-push failed; nothing was pushed";
        let b = "    Finished `xtask` profile\nerror: gen-check: `cargo xtask abi-gen --safe` failed:\n  slean-sym: Lean.Meta.Sym.Simp.instInhabitedMethods.default\nerror: push: pre-push failed; nothing was pushed";
        assert_eq!(super::failure_signature(a), super::failure_signature(b));
        assert!(!super::failure_signature(a).is_empty());
        let c = "error[E0425]: cannot find function `x` in module `y`";
        assert_ne!(super::failure_signature(a), super::failure_signature(c));
        // The reports every pre-push prints before its error don't make two failures alike.
        let reports = "slean-kernel: 11 unsafe blocks (budget 11)\nslean-term: 37 unsafe blocks (budget 37)\n";
        let d = format!(
            "{reports}error: env-check: not listed in specs/007:\n  SLEAN_FOO_BAR (engines/slean-cli/src/main.rs:145)\nerror: push: pre-push failed; nothing was pushed"
        );
        let e = format!(
            "{reports}error: byname-check: by-name lookups whose names cannot be enumerated statically:\n  engines/slean-ir/tests/plugin_shim.rs:72 lookup_native some\nerror: push: pre-push failed; nothing was pushed"
        );
        assert_ne!(super::failure_signature(&d), super::failure_signature(&e));
        assert!(super::failure_signature(&d).contains("SLEAN_FOO_BAR"));
        assert!(super::failure_signature(&e).contains("plugin_shim.rs:72"));
    }
}
