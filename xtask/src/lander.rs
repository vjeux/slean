//! The lander (spec 004 FR16/FR17): agents `cargo xtask submit` their gated HEAD to
//! `land/<holder>`; one `cargo xtask lander` loop composes every ready branch onto main in a
//! warm persistent worktree, checks the union once (incremental regeneration and build, through
//! `cargo xtask push`, which also takes the push lock for the push itself), lands it, and bounces
//! a branch that conflicts or fails (`bounced/<holder>`, the error in its message).

use std::path::{Path, PathBuf};
use std::process::Command;

fn git(dir: &Path, args: &[&str]) -> Result<(bool, String), String> {
    // Fetches and pushes authenticate like `cargo xtask push` (the GitHub CLI's token).
    let mut full: Vec<String> = vec![];
    if matches!(args.first(), Some(&"push") | Some(&"fetch")) {
        full.extend(crate::push::auth_options());
    }
    full.extend(args.iter().map(|a| a.to_string()));
    let o = Command::new("git")
        .args(&full)
        .current_dir(dir)
        .output()
        .map_err(|e| format!("git {args:?}: {e}"))?;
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
/// (deduplicated manifests, regenerated files, a rewritten Cargo.lock) carry the checkout's own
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

/// What the repository must never hold (AGENTS.md: no hostnames or internal links), checked in
/// the lines a submission adds and in its commit messages, and over every tracked file
/// (`the_repository_holds_nothing_internal`, all but the home-directory needle).
/// (Spelled in pieces, so that this file's own lines don't hold them.)
pub const INTERNAL_NEEDLES: &[&str] = &[
    concat!("dev", "vm"),
    concat!(".face", "book.com"),
    concat!("/ho", "me/"),
    concat!(".internal", "meta.com"),
    concat!("fb", "source"),
    concat!("fb", "code"),
    concat!("fwd", "proxy"),
    concat!("agent", "cloud"),
    concat!("meta", "mate"),
    concat!("sand", "castle"),
    concat!("met", "armor"),
];

/// The internal hostnames and paths in a diff's added lines (`git diff -U0`) and in commit
/// messages, one entry per hit (file, needle and the line).
fn internal_hits(diff: &str, messages: &str) -> Vec<String> {
    let mut hits = vec![];
    let mut file = String::new();
    for l in diff.lines() {
        if let Some(f) = l.strip_prefix("+++ b/") {
            file = f.to_string();
            continue;
        }
        if l.starts_with("+++") || !l.starts_with('+') {
            continue;
        }
        for n in INTERNAL_NEEDLES.iter().filter(|n| l.contains(*n)) {
            hits.push(format!(
                "{file}: {n:?} in {:?}",
                slean_oracle::slean::truncate(l, 120)
            ));
        }
    }
    for l in messages.lines() {
        for n in INTERNAL_NEEDLES.iter().filter(|n| l.contains(*n)) {
            hits.push(format!(
                "a commit message: {n:?} in {:?}",
                slean_oracle::slean::truncate(l, 120)
            ));
        }
    }
    hits
}

/// spec 004 FR32: this machine's local deny rules, `~/.config/slean/deny-terms.txt`.
pub fn deny_terms_path() -> PathBuf {
    PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".config/slean/deny-terms.txt")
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
fn range_deny_hits(
    dir: &Path,
    base: &str,
    tip: &str,
    branches: &[&str],
) -> Result<Vec<String>, String> {
    range_deny_hits_with(
        dir,
        base,
        tip,
        branches,
        &deny_terms(&deny_terms_path()),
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
    let range = format!("{base}..{tip}");
    let (_, diff) = git(dir, &["diff", "-U0", "--no-color", &range])?;
    let (_, names) = git(dir, &["diff", "--name-only", "--diff-filter=AMRC", &range])?;
    let (_, messages) = git(dir, &["log", "--format=%B", &range])?;
    let prefix = format!("{}/", crate::lean_src::STDLIB);
    let (diff, names) = if vendored_is_upstream(dir, tip, stdlib_digest) {
        let names: Vec<&str> = names.lines().filter(|n| !n.starts_with(&prefix)).collect();
        (without_files_under(&diff, &prefix), names.join("\n"))
    } else {
        (diff, names)
    };
    Ok(deny_hits(terms, &diff, &names, branches, &messages))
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

/// spec 004 FR32: a branch matching a local deny rule leaves the queue without a record of its
/// content (no `bounced/` copy, and the push log names only the rule's kind).
fn drop_denied(dir: &Path, b: &Branch, hits: &[String]) {
    delete_land(dir, &b.holder, &b.tip);
    println!(
        "lander: bounced land/{}: it matches a local deny rule at {}",
        b.holder,
        hits.join(", ")
    );
    crate::push::append_push_log(
        dir,
        "origin",
        &crate::push::auth_options(),
        &format!(
            "lander: bounced {} [{}] (a local deny rule)",
            b.holder,
            &b.tip[..12.min(b.tip.len())]
        ),
    );
}

/// spec 004 FR19: each generator gen-check ran and its time (`<name> <seconds> s`), from its
/// output's `gen-check: <name> (cargo xtask …)` and `gen-check: ok in <n> s` lines.
pub fn generator_timings(out: &str) -> Vec<String> {
    let mut res = vec![];
    let mut current: Option<&str> = None;
    for l in out.lines() {
        let Some(rest) = l.strip_prefix("gen-check: ") else {
            continue;
        };
        if let Some(secs) = rest.strip_prefix("ok in ") {
            if let Some(name) = current.take() {
                res.push(format!("{name} {}", secs.trim()));
            }
        } else if let Some((name, _)) = rest.split_once(" (cargo xtask ") {
            current = Some(name);
        }
    }
    res
}

/// spec 004 FR19: what `cargo xtask submit` checks before it pushes, so that what would bounce
/// at the lander is refused here, in seconds to minutes, instead of 40 minutes later (vjeux, Dec
/// 13): no internal hostname or path in the added lines or the commit messages, then (unless the
/// commits change only documentation, the lander's fast lane) the lander's own pre-push checks
/// against the commits' base on main: fmt, gen-check, build, spec-check, unsafe-report,
/// byname-check, direct-calls and ports-check. `--no-check` skips those (not the hostname check).
fn pre_submit_checks(dir: &Path, pre_push: bool, holder: &str) -> Result<(), String> {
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
    let (_, diff) = git(dir, &["diff", "-U0", "--no-color", &range])?;
    let (_, messages) = git(dir, &["log", "--format=%B", &range])?;
    let hits = internal_hits(&diff, &messages);
    if !hits.is_empty() {
        return Err(format!(
            "submit: refused, nothing pushed: the commits hold internal hostnames or paths (AGENTS.md):\n  {}",
            hits.join("\n  ")
        ));
    }
    // spec 004 FR32: this machine's local deny rules, over the same commits and the branch names.
    let (_, current) = git(dir, &["rev-parse", "--abbrev-ref", "HEAD"])?;
    let land = format!("land/{holder}");
    let hits = range_deny_hits(dir, &base, "HEAD", &[&land, current.trim()])?;
    if !hits.is_empty() {
        return Err(format!(
            "submit: refused, nothing pushed: the commits match a local deny rule (~/.config/slean/deny-terms.txt) at:\n  {}",
            hits.join("\n  ")
        ));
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

struct Branch {
    holder: String,
    tip: String,
    time: u64,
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

/// Composes `set` onto origin/main in `dir` (main's side for generated-only conflicts); the
/// branch whose rebase stops on a source conflict, with git's output.
fn compose(dir: &Path, set: &[&Branch]) -> Result<bool, (usize, String)> {
    let e = |s: String| (usize::MAX, s);
    // Whether a generated conflict took main's side, which only a regeneration makes right.
    let mut generated_conflict = false;
    let _ = git(dir, &["rebase", "--abort"]);
    git(dir, &["checkout", "-q", "-f", "--detach", "origin/main"]).map_err(e)?;
    // Untracked leftovers of an interrupted attempt (a regeneration killed midway) go too, so the
    // union starts from main exactly (Dec 11: a dirty tree failed every later push's rebase).
    let _ = git(dir, &["clean", "-fdq", "--", "crates", "xtask", "specs"]);
    for (i, b) in set.iter().enumerate() {
        let head = git(dir, &["rev-parse", "HEAD"])
            .map_err(e)?
            .1
            .trim()
            .to_string();
        git(dir, &["branch", "-f", "lander-tmp", &b.tip]).map_err(e)?;
        match crate::push::rebase_collect(
            dir,
            // Upstream origin/main, not the merge base: rebase then skips the commits whose patch
            // is already on main (a resubmit that bundles landed commits: elab-decl, runtime).
            &["rebase", "-q", "--onto", &head, "origin/main", "lander-tmp"],
            // Generated conflicts take main's side without regenerating here: the union's check
            // (pre-push's gen-check) regenerates once for all of them, and push commits the drift
            // (elab-decl's union spent 727 s composing with a regeneration per conflict).
            false,
        ) {
            Err(out) => {
                let _ = git(dir, &["rebase", "--abort"]);
                return Err((i, conflict_note(&out)));
            }
            Ok((pending, files)) => {
                generated_conflict |= !pending.is_empty() || !files.is_empty();
                // Main's side of a generated conflict is only right if the union regenerates it.
                // A toolchain-only box (no Lean build: target/slean/obj) cannot run the exports
                // generators, so main's side would silently drop the branch's exports (Dec 11:
                // frontend's elabAppFn entries): the branch rebases and regenerates instead.
                let blocked: Vec<&str> = pending
                    .iter()
                    .filter(|g| g.args.iter().any(|a| a == "--exports"))
                    .map(|g| g.name.as_str())
                    .collect();
                if !blocked.is_empty() && !dir.join("target/slean/obj").is_dir() {
                    return Err((
                        i,
                        format!(
                            "a rebase conflict in generated files ({}) needs {} to regenerate, which the lander's box cannot run (no Lean build): rebase onto main and regenerate them (spec 004 FR20)",
                            files.join(", "),
                            blocked.join(", ")
                        ),
                    ));
                }
            }
        }
        git(dir, &["checkout", "-q", "--detach", "lander-tmp"]).map_err(e)?;
    }
    Ok(generated_conflict)
}

/// spec 004 FR20: a bounce for a rebase conflict leads with the hand-written files that
/// conflicted (the reason it bounced), the generated ones marked as regenerated (the lander takes
/// main's side of a generated-only conflict and regenerates), then git's output (the coordinator,
/// Dec 12: olean/db's batch 16 read as an exports.rs bounce, where specs/002 and a ports.txt line
/// were the hand conflicts).
fn conflict_note(out: &str) -> String {
    let files: Vec<&str> = out
        .lines()
        .filter_map(|l| l.split_once("Merge conflict in ").map(|(_, f)| f.trim()))
        .collect();
    let generated = |f: &str| f.contains("/src/gen/") || f.starts_with("crates/lean-calls/");
    let hand: Vec<&str> = files.iter().copied().filter(|f| !generated(f)).collect();
    let regen: Vec<&str> = files.iter().copied().filter(|f| generated(f)).collect();
    if hand.is_empty() {
        return out.to_string();
    }
    format!(
        "hand-written conflict(s), the reason for the bounce: {}{}\n\n{out}",
        hand.join(", "),
        if regen.is_empty() {
            String::new()
        } else {
            format!(
                "\n(generated, the lander would have regenerated them: {})",
                regen.join(", ")
            )
        }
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
    let generated_conflict = match compose(dir, &set) {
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
        Ok(c) => c,
    };
    let names: Vec<&str> = set.iter().map(|b| b.holder.as_str()).collect();
    println!(
        "lander: checking and pushing the union of {}",
        names.join(", ")
    );
    let compose_s = t_compose.elapsed().as_secs();
    // Unions always drift (each branch regenerated against its own base): regenerate once and
    // commit, then check once with the generation step skipped for exactly that commit (the
    // coordinator: check → drift → commit → recheck ran the regeneration twice per union).
    let t_gen = std::time::Instant::now();
    // Hand-written lines after a generated block's end marker must survive the regeneration
    // (tactic-do, Dec 10: the derived-instances regeneration rewrote slean-data's ports.txt from
    // its marker to the end of the file and silently dropped 7 hand-written lines).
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
                "Cargo.toml keys and ports.txt entries a merge doubled verbatim, deduplicated (lander)",
            ],
        );
    }
    let tails = ports_tails(dir);
    set_phase(&set, "regenerate", 1200);
    // A union changing generator code regenerates everything (`gen-check --all`): which outputs a
    // generator change affects is not knowable from the changed files (Dec 11: gen1's union
    // re-ran the exports but not the new closed constants on 11 crates, leaving 360 constants
    // unexported).
    let mut gen_args = vec!["xtask", "gen-check", "--base", "origin/main"];
    if set.iter().any(|b| touches_generator(dir, b)) {
        gen_args.push("--all");
    }
    // spec 004 DEC-7 (vjeux, Dec 16: every land in under two minutes): one branch whose rebase
    // took no generated file's side, changing no generator code, where main's commits since the
    // branch left it and the branch's own do not both touch a generator's inputs or outputs,
    // lands with the generated sources it brought: each side's stay what that side regenerated,
    // and a regeneration (7 to 11 minutes) would only reproduce them.
    let skip_regen = set.len() == 1
        && !generated_conflict
        && !touches_generator(dir, set[0])
        && generated_sides_disjoint(dir, set[0]);
    let regen = if skip_regen {
        println!(
            "lander: the regeneration is skipped: one branch, no generated conflict, and no generator input changed on both sides (spec 004 DEC-7)"
        );
        None
    } else {
        Some(
            run_with_budget(
                Command::new("cargo").args(&gen_args).current_dir(dir),
                std::time::Duration::from_secs(1200),
            )
            .map(|(o, in_time)| {
                if !in_time {
                    println!("lander: the regeneration overran its 20-minute budget and was killed (spec 004 FR19)");
                }
                o
            }),
        )
    };
    let gen_out = regen
        .as_ref()
        .and_then(|r| r.as_ref().ok())
        .map(|o| {
            format!(
                "{}{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            )
        })
        .unwrap_or_default();
    let gen_ok = regen
        .as_ref()
        .is_none_or(|r| r.as_ref().is_ok_and(|o| o.status.success()));
    // spec 004 FR19: where the regeneration's time went, generator by generator (the coordinator,
    // Dec 15: a union that touches ports.txt regenerates for 7 to 9 minutes).
    let timings = generator_timings(&gen_out);
    if !timings.is_empty() {
        println!("lander: regeneration: {}", timings.join(", "));
    }
    let drift = gen_out.contains("differ from the commit once regenerated");
    let mut gen_checked = String::new();
    let mut pre_fail: Option<String> = None;
    let dropped = dropped_tail_lines(dir, &tails);
    if pre_fail.is_none() && !dropped.is_empty() {
        let msg = format!(
            "pre-push failed: the regeneration would drop hand-written lines inside or after a generated block (move them above the block's header): {}",
            dropped.join("; ")
        );
        println!("lander: {msg}");
        let _ = git(dir, &["checkout", "--", "."]);
        pre_fail = Some(msg);
    }
    if pre_fail.is_none() && !gen_ok && !drift {
        // The regeneration itself failed: its output is the union's failure (never a dirty tree
        // handed to the push, whose rebase would then fail for every branch: Dec 11, IR).
        let tail: Vec<&str> = gen_out.lines().rev().take(40).collect();
        let tail: Vec<&str> = tail.into_iter().rev().collect();
        let msg = format!(
            "pre-push failed: the lander's regeneration (gen-check) failed:\n{}",
            tail.join("\n")
        );
        println!("lander: the regeneration failed");
        let _ = git(dir, &["checkout", "-q", "-f", "--", "."]);
        let _ = git(dir, &["clean", "-fdq", "--", "crates"]);
        pre_fail = Some(msg);
    }
    if pre_fail.is_none() && (gen_ok || drift) {
        let changed = git(dir, &["status", "--porcelain", "--", "crates"])
            .map(|r| r.1)
            .unwrap_or_default();
        if !changed.trim().is_empty() {
            // New generated files (a crate's first constants.rs) as well as changed ones.
            let _ = git(dir, &["add", "-u"]);
            let _ = git(dir, &["add", "-A", "--", "crates"]);
            let _ = git(
                dir,
                &[
                    "commit",
                    "-q",
                    "-m",
                    "generated files regenerated for the lander's union (generated)",
                ],
            );
        }
        gen_checked = git(dir, &["rev-parse", "HEAD"])
            .map(|r| r.1.trim().to_string())
            .unwrap_or_default();
    }
    let gen_s = t_gen.elapsed().as_secs();
    let t_push = std::time::Instant::now();
    let o = match &pre_fail {
        Some(m) => Err(std::io::Error::other(m.clone())),
        None => {
            set_phase(&set, "push", 5400);
            run_with_budget(
                Command::new("cargo")
                    .args(["xtask", "push"])
                    .env("SLEAN_PUSH_HOLDER", "lander")
                    .env("SLEAN_GEN_CHECKED", &gen_checked)
                    .env("SLEAN_CHECK_ONLY", "1")
                    .current_dir(dir),
                std::time::Duration::from_secs(5400),
            )
            .map(|(o, in_time)| {
                if !in_time {
                    println!("lander: the push overran its 90-minute budget and was killed (spec 004 FR19)");
                }
                o
            })
        }
    };
    let push_s = t_push.elapsed().as_secs();
    // The coordinator's per-union phases: compose (apply/rebase), then pre-push's (setup, fmt,
    // gen = regeneration, build, spec, tests) and the whole push (lock wait, push).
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
        "lander-summary: {} branch(es) ({}); compose {compose_s} s; regenerate {gen_s} s; pre-push {phases}; push {push_s} s; {}; gates: {}",
        set.len(),
        names.join(", "),
        if ok { "landed" } else { "failed" },
        gates.join(", ")
    );
    println!("{summary}");
    set_last(&summary);
    crate::push::append_push_log(dir, "origin", &crate::push::auth_options(), &summary);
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
        println!("lander: landed {} as {main}", names.join(", "));
        crate::push::append_push_log(
            dir,
            "origin",
            &crate::push::auth_options(),
            &format!(
                "lander: landed {} branch(es) ({}) as {main}",
                set.len(),
                names.join(", ")
            ),
        );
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
        let culprits: Vec<&Branch> = if out.contains("would drop hand-written lines") {
            tail_culprits(dir, &set)
        } else if out.contains("error: spec ") {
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
    let (a, b) = (set[..half].to_vec(), set[half..].to_vec());
    attempt(dir, a) + attempt(dir, b)
}

/// `cargo xtask lander [--once]`: the loop, run in a warm persistent checkout (its target
/// directory makes every union build incremental).
pub fn lander(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let dir = std::env::current_dir().map_err(|e| e.to_string())?;
    commit_identity(&dir).map_err(|e| format!("lander: {e}"))?;
    // spec 004 FR19: target/lander-status.txt every 30 s, the lander-status branch on change.
    status_thread(dir.clone());
    let read_list = |name: &str| -> Vec<String> {
        std::env::var_os("HOME")
            .and_then(|h| {
                std::fs::read_to_string(std::path::PathBuf::from(h).join(".cache/slean").join(name))
                    .ok()
            })
            .unwrap_or_default()
            .lines()
            .map(|l| l.split('#').next().unwrap_or("").trim().to_string())
            .filter(|l| !l.is_empty())
            .collect()
    };
    loop {
        // One attempt per pass, then a fresh snapshot of the ready branches (spec 004 FR19: a
        // branch arriving during a long build no longer waits for a whole cycle).
        let mut attempted = false;
        match ready(&dir) {
            Ok(all) if !all.is_empty() => {
                // Holders in ~/.cache/slean/lander-hold.txt wait; holders in lander-first.txt
                // land first, each alone (spec 004 FR20).
                // Also the branches waiting because main itself failed them (spec 004 FR20).
                let mut held = read_list("lander-hold.txt");
                held.extend(main_held(&dir));
                let first = read_list("lander-first.txt");
                let held_now: Vec<String> = all
                    .iter()
                    .filter(|b| held.contains(&b.holder))
                    .map(|b| b.holder.clone())
                    .collect();
                let set: Vec<Branch> = all
                    .into_iter()
                    .filter(|b| !held.contains(&b.holder))
                    .collect();
                // spec 004 FR32: a branch matching a local deny rule leaves the queue, unrecorded.
                let set: Vec<Branch> = set
                    .into_iter()
                    .filter(|b| {
                        let base = git(&dir, &["merge-base", "origin/main", &b.tip])
                            .map(|(_, s)| s.trim().to_string())
                            .unwrap_or_default();
                        let land = format!("land/{}", b.holder);
                        match range_deny_hits(&dir, &base, &b.tip, &[&land]) {
                            Ok(h) if !h.is_empty() => {
                                drop_denied(&dir, b, &h);
                                false
                            }
                            _ => true,
                        }
                    })
                    .collect();
                if let Ok(mut s) = STATUS.lock() {
                    let s = s.get_or_insert_with(Status::default);
                    s.ready = set.iter().map(|b| b.holder.clone()).collect();
                    s.held = held_now.clone();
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
                        format!(" (held: {})", held_now.join(", "))
                    }
                );
                if !set.is_empty() {
                    let n = if let Some(b) = first
                        .iter()
                        .find_map(|h| set.iter().find(|b| &b.holder == h))
                    {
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
                        // The Lean ABI generator's own code lands alone (spec 004 DEC-7,
                        // `forces_solo`); every other branch goes in unions of at most five,
                        // oldest first (spec 004 FR19: a short union build). The older of the
                        // two queues goes first.
                        let (mut generator, mut plain): (Vec<&Branch>, Vec<&Branch>) =
                            set.iter().partition(|b| forces_solo(&dir, b));
                        plain.sort_by_key(|b| b.time);
                        generator.sort_by_key(|b| b.time);
                        let generator_first = match (generator.first(), plain.first()) {
                            (Some(g), Some(p)) => g.time < p.time,
                            (Some(_), None) => true,
                            _ => false,
                        };
                        if generator_first {
                            attempt(&dir, vec![generator[0]])
                        } else {
                            plain.truncate(5);
                            attempt(&dir, plain)
                        }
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

/// Generator code (not its data tables, which owners change and which regenerate only the crates
/// they affect: spec 016 FR40).
const GENERATOR_SOURCES: &[&str] = &[
    "crates/lean-abi-gen/src/",
    "xtask/src/gen_check.rs",
    "xtask/src/abi_gen.rs",
    "xtask/src/rt.rs",
    "xtask/src/grammar_gen.rs",
];

/// Whether a branch changes generator code since it left main.
fn touches_generator(dir: &Path, b: &Branch) -> bool {
    git(
        dir,
        &["diff", "--name-only", &format!("origin/main...{}", b.tip)],
    )
    .map(|(_, out)| {
        out.lines()
            .any(|f| GENERATOR_SOURCES.iter().any(|p| f.starts_with(p)))
    })
    .unwrap_or(false)
}

/// spec 004 DEC-7 (vjeux, Dec 16): whether a branch lands alone, outside any union: only for a
/// change to the Lean ABI generator itself (`crates/lean-abi-gen/src/`), whose regeneration of
/// everything a failure would charge to every branch beside it; the generator's xtask drivers
/// join unions (which then regenerate everything, `touches_generator`).
fn forces_solo(dir: &Path, b: &Branch) -> bool {
    git(
        dir,
        &["diff", "--name-only", &format!("origin/main...{}", b.tip)],
    )
    .map(|(_, out)| solo_files(&out.lines().collect::<Vec<_>>()))
    .unwrap_or(false)
}

/// spec 004 DEC-7: whether changed `files` make a branch land alone ([`forces_solo`]).
pub fn solo_files(files: &[&str]) -> bool {
    files
        .iter()
        .any(|f| f.starts_with("crates/lean-abi-gen/src/"))
}

/// spec 004 DEC-7: whether main's commits since `b` left it and `b`'s own do not both concern a
/// generator (an input or an output of one): then each side's generated sources stay what that
/// side regenerated, and the union needs no regeneration.
fn generated_sides_disjoint(dir: &Path, b: &Branch) -> bool {
    let Ok((true, base)) = git(dir, &["merge-base", "origin/main", &b.tip]) else {
        return false;
    };
    let base = base.trim();
    let files = |range: String| -> Vec<String> {
        git(dir, &["diff", "--name-only", &range])
            .map(|(_, s)| s.lines().map(String::from).collect())
            .unwrap_or_default()
    };
    let main_side = files(format!("{base}..origin/main"));
    let branch_side = files(format!("{base}..{}", b.tip));
    sides_disjoint(
        &crate::gen_check::generators(dir),
        &main_side.iter().map(String::as_str).collect::<Vec<_>>(),
        &branch_side.iter().map(String::as_str).collect::<Vec<_>>(),
    )
}

/// spec 004 DEC-7: whether at most one of two sides' changed files concerns any of `generators`.
pub fn sides_disjoint(
    generators: &[crate::gen_check::Generator],
    main_side: &[&str],
    branch_side: &[&str],
) -> bool {
    crate::gen_check::selected(generators, main_side).is_empty()
        || crate::gen_check::selected(generators, branch_side).is_empty()
}

/// The lines after `# ---- end of …` markers in every crate's ports.txt: hand-written lines that a
/// generated block's regeneration must keep.
fn ports_tails(dir: &Path) -> Vec<(std::path::PathBuf, Vec<String>)> {
    let mut out = vec![];
    let Ok(rd) = std::fs::read_dir(dir.join("crates")) else {
        return out;
    };
    for e in rd.flatten() {
        let p = e.path().join("ports.txt");
        let Ok(t) = std::fs::read_to_string(&p) else {
            continue;
        };
        // Hand lines a regeneration would drop: after a generated block's end marker, and inside
        // the block (anything not of its generated `NAME = derived::fn` form: Dec 11, 80 module and
        // initFn lines placed under the header vanished in a union's regeneration).
        let (mut after, mut inside) = (false, false);
        let mut lines = vec![];
        let mut kept = vec![];
        for l in t.lines() {
            if l.starts_with("# ---- end of ") {
                inside = false;
                after = true;
                kept.append(&mut lines);
                continue;
            }
            if l.starts_with("# ---- ") && l.contains("generated") {
                inside = true;
                after = false;
                kept.append(&mut lines);
                continue;
            }
            if inside && !l.trim().is_empty() && !is_generated_line(l) {
                kept.push(l.to_string());
            }
            if after && !l.trim().is_empty() {
                lines.push(l.to_string());
            }
        }
        lines.append(&mut kept);
        if !lines.is_empty() {
            out.push((p, lines));
        }
    }
    out
}

/// The recorded tail lines a regeneration removed (file: first lines).
fn dropped_tail_lines(_dir: &Path, tails: &[(std::path::PathBuf, Vec<String>)]) -> Vec<String> {
    let mut out = vec![];
    for (p, lines) in tails {
        let now = std::fs::read_to_string(p).unwrap_or_default();
        let have: std::collections::HashSet<&str> = now.lines().collect();
        let gone: Vec<&String> = lines
            .iter()
            .filter(|l| !have.contains(l.as_str()))
            .collect();
        if !gone.is_empty() {
            out.push(format!(
                "{}: {} line(s), e.g. {}",
                p.display(),
                gone.len(),
                gone[0]
            ));
        }
    }
    out
}

/// Drops repeated identical lines (the same `key = value`) within a TOML section of every
/// crate's Cargo.toml; whether any file changed.
fn dedupe_manifests(dir: &Path) -> bool {
    let mut changed = false;
    let Ok(rd) = std::fs::read_dir(dir.join("crates")) else {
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
    // A ports.txt entry repeated verbatim (the same key, path and state) is one entry twice: a
    // branch re-adding entries main already has (IR's six PushProj lines next to kernel's, Dec 10)
    // made the generated export! define their module twice. Comment lines are left alone.
    let Ok(rd) = std::fs::read_dir(dir.join("crates")) else {
        return changed;
    };
    for e in rd.flatten() {
        let p = e.path().join("ports.txt");
        let Ok(text) = std::fs::read_to_string(&p) else {
            continue;
        };
        let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut out = String::new();
        let mut dropped = false;
        for l in text.lines() {
            let t = l.trim();
            if !t.is_empty()
                && !t.starts_with('#')
                && t.contains(" = ")
                && !seen.insert(t.to_string())
            {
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
    /// spec 004 FR20: a rebase-conflict bounce leads with the hand-written files and marks the
    /// generated ones as regenerated (positive control: a generated-only output is kept as is).
    #[test]
    fn conflict_bounces_lead_with_the_hand_written_files() {
        let out = "CONFLICT (content): Merge conflict in crates/slean-lean/src/data/gen/exports.rs\nCONFLICT (content): Merge conflict in crates/slean-lean/ports.txt\nerror: could not apply 544bd48";
        let n = super::conflict_note(out);
        assert!(
            n.starts_with(
                "hand-written conflict(s), the reason for the bounce: crates/slean-lean/ports.txt\n(generated, the lander would have regenerated them: crates/slean-lean/src/data/gen/exports.rs)"
            ),
            "{n}"
        );
        assert!(n.ends_with(out), "{n}");
        let gen_only = "CONFLICT (content): Merge conflict in crates/x/src/gen/exports.rs\n";
        assert_eq!(super::conflict_note(gen_only), gen_only);
    }

    /// spec 004 FR20: identical lines a merge doubled within a crate's Cargo.toml section, and
    /// ports.txt entries repeated verbatim, are deduplicated in the composed union; distinct lines
    /// and comments stay (positive control: a clean tree changes nothing).
    #[test]
    fn doubled_manifest_keys_and_port_entries_are_deduplicated() {
        let root = std::env::temp_dir().join(format!("lander-dedupe-{}", std::process::id()));
        let c = root.join("crates/x");
        std::fs::create_dir_all(&c).unwrap();
        std::fs::write(
            c.join("Cargo.toml"),
            "[package]\nname = \"x\"\n\n[dependencies]\nslean-data = { path = \"../slean-data\" }\nlean-obj = { path = \"../lean-obj\" }\nslean-data = { path = \"../slean-data\" }\n",
        )
        .unwrap();
        std::fs::write(
            c.join("ports.txt"),
            "# a comment\nLean.A.f = a::f\n# a comment\nLean.A.g = a::g\nLean.A.f = a::f\n",
        )
        .unwrap();
        assert!(super::dedupe_manifests(&root));
        let toml = std::fs::read_to_string(c.join("Cargo.toml")).unwrap();
        assert_eq!(toml.matches("slean-data =").count(), 1, "{toml}");
        assert!(toml.contains("lean-obj ="));
        let ports = std::fs::read_to_string(c.join("ports.txt")).unwrap();
        assert_eq!(ports.matches("Lean.A.f = a::f").count(), 1, "{ports}");
        assert_eq!(ports.matches("# a comment").count(), 2, "{ports}");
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
fn run_with_budget(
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

/// A path the documentation fast lane accepts (spec 004 FR19): specs, Markdown, porting/ and
/// perf/ notes; never Rust, a Cargo file, ports.txt, calls*.txt, handles.txt, lean-patches/ or
/// .cargo/.
pub fn is_doc_path(p: &str) -> bool {
    let p = p.trim();
    let name = p.rsplit('/').next().unwrap_or(p);
    let docs = p.starts_with("specs/")
        || p.ends_with(".md")
        || p.starts_with("porting/")
        || p.starts_with("perf/");
    let code = p.ends_with(".rs")
        || name.starts_with("Cargo.")
        || name == "ports.txt"
        || (name.starts_with("calls") && name.ends_with(".txt"))
        || name == "handles.txt"
        || name.ends_with("-handles.txt")
        || p.starts_with(".cargo/")
        || p.contains("/.cargo/");
    !p.is_empty() && docs && !code
}

/// The lander's state for `target/lander-status.txt` and the `lander-status` branch.
#[derive(Default)]
struct Status {
    ready: Vec<String>,
    held: Vec<String>,
    set: Vec<String>,
    phase: String,
    since: u64,
    budget: u64,
    last: String,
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
    if !s.held.is_empty() {
        t.push_str(&format!("held: {}\n", s.held.join(", ")));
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

/// The branches whose own ports.txt files carry hand lines after a generated block's end
/// marker (what the regeneration would drop): the tails guard's culprits.
fn tail_culprits<'a>(dir: &Path, set: &[&'a Branch]) -> Vec<&'a Branch> {
    // Hand lines at risk: after a generated block's end marker, or inside the block in any form
    // other than its generated `NAME = derived::fn` lines.
    let tail = |text: &str| -> Vec<String> {
        let (mut inside, mut after) = (false, false);
        let mut out = vec![];
        for l in text.lines() {
            if l.starts_with("# ---- end of ") {
                inside = false;
                after = true;
                continue;
            }
            if l.starts_with("# ---- ") && l.contains("generated") {
                inside = true;
                after = false;
                continue;
            }
            if !l.trim().is_empty() && (after || (inside && !is_generated_line(l))) {
                out.push(l.to_string());
            }
        }
        out
    };
    set.iter()
        .copied()
        .filter(|b| {
            let files = git(
                dir,
                &["diff", "--name-only", &format!("origin/main...{}", b.tip)],
            )
            .map(|r| r.1)
            .unwrap_or_default();
            files.lines().filter(|f| f.ends_with("ports.txt")).any(|f| {
                let theirs = git(dir, &["show", &format!("{}:{f}", b.tip)])
                    .map(|r| r.1)
                    .unwrap_or_default();
                let main = git(dir, &["show", &format!("origin/main:{f}")])
                    .map(|r| r.1)
                    .unwrap_or_default();
                let (t, m) = (tail(&theirs), tail(&main));
                t.iter().any(|l| !m.contains(l))
            })
        })
        .collect()
}

/// The branches touching the spec a spec-check failure names (`error: spec <id> FR<n>: …`).
fn spec_culprits<'a>(dir: &Path, set: &[&'a Branch], out: &str) -> Vec<&'a Branch> {
    let ids: Vec<String> = out
        .lines()
        .filter_map(|l| l.trim().strip_prefix("error: spec "))
        .filter_map(|r| r.split_whitespace().next().map(str::to_string))
        .filter(|id| !id.ends_with(':'))
        .collect();
    if ids.is_empty() {
        return vec![];
    }
    set.iter()
        .copied()
        .filter(|b| {
            git(
                dir,
                &["diff", "--name-only", &format!("origin/main...{}", b.tip)],
            )
            .map(|r| {
                r.1.lines()
                    .any(|f| ids.iter().any(|id| f.starts_with(&format!("specs/{id}"))))
            })
            .unwrap_or(false)
        })
        .collect()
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

    /// spec 004 FR19: the documentation fast lane takes specs, Markdown and porting/perf notes,
    /// and no Rust, Cargo, ports, calls, handles, lean-patches or .cargo file.
    #[test]
    fn documentation_paths_are_told_apart() {
        for p in [
            "specs/004-gates/spec.md",
            "PLAN.md",
            "porting/owner-splits.md",
            "perf/OPPORTUNITIES.md",
            "crates/slean-lean/README.md",
        ] {
            assert!(super::is_doc_path(p), "{p}");
        }
        for p in [
            "xtask/src/lander.rs",
            "Cargo.toml",
            "crates/x/Cargo.lock",
            "crates/x/ports.txt",
            "crates/lean-abi-gen/calls-aux.txt",
            "crates/lean-abi-gen/import-handles.txt",
            ".cargo/config.toml",
            "perf/startup-gate.rs",
        ] {
            assert!(!super::is_doc_path(p), "{p}");
        }
    }

    /// spec 004 FR19: the status file's clock (no date crate).
    #[test]
    fn status_times_are_civil_dates() {
        assert_eq!(super::chrono_like(0), "1970-01-01 00:00 UTC");
        assert_eq!(super::chrono_like(1796978161), "2026-12-11 08:36 UTC");
    }
}

#[cfg(test)]
mod tails_tests {
    /// spec 004 FR20: hand lines inside a generated block (not of its `= derived::` form) are at
    /// risk like those after its end marker; the block's generated lines are not (Dec 11: 80
    /// module and initFn lines under the header vanished in a union's regeneration).
    #[test]
    fn hand_lines_inside_a_generated_block_are_guarded() {
        let dir = std::env::temp_dir().join(format!("lander-tails-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("crates/c")).unwrap();
        std::fs::write(
            dir.join("crates/c/ports.txt"),
            "A = a::f\n\
             # ---- derived instances: generated by `cargo xtask abi-gen --safe` (spec 002 FR17); do not edit ----\n\
             Lean.M = module\n\
             X.instBEqY.beq = derived::x_beq\n\
             # pending (init! would interpret): X.instBEqY = derived::x_inst\n\
             # ---- end of derived instances ----\n\
             # ---- generated constants ----\n\
             Y.c = gen_constants::c_y\n\
             # pending (generated constants, interpreted): Y.d = gen_constants::c_d\n\
             # ---- end of generated constants ----\n\
             B = b::g\n",
        )
        .unwrap();
        let tails = super::ports_tails(&dir);
        let lines: Vec<&String> = tails.iter().flat_map(|(_, l)| l).collect();
        assert!(lines.iter().any(|l| *l == "Lean.M = module"), "{lines:?}");
        assert!(lines.iter().any(|l| *l == "B = b::g"), "{lines:?}");
        // Positive control: the generated lines and the hand line above the header are not at risk.
        assert!(
            !lines
                .iter()
                .any(|l| l.contains("derived::") || l.contains("gen_constants::")),
            "{lines:?}"
        );
        assert!(!lines.iter().any(|l| *l == "A = a::f"), "{lines:?}");
        // A regeneration that drops the inside line is reported.
        std::fs::write(
            dir.join("crates/c/ports.txt"),
            "A = a::f\n\
             # ---- derived instances: generated by `cargo xtask abi-gen --safe` (spec 002 FR17); do not edit ----\n\
             X.instBEqY.beq = derived::x_beq\n\
             # ---- end of derived instances ----\n\
             B = b::g\n",
        )
        .unwrap();
        let dropped = super::dropped_tail_lines(&dir, &tails);
        assert_eq!(dropped.len(), 1, "{dropped:?}");
        assert!(dropped[0].contains("Lean.M = module"), "{dropped:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// A line a generated ports.txt block writes itself: `NAME = derived::fn` (spec 002 FR17's derived
/// instances) or `NAME = gen_constants::c_…` (spec 016's generated constants), pending forms
/// included. Anything else inside a block is hand-written, and a regeneration would drop it.
fn is_generated_line(l: &str) -> bool {
    l.contains(" = derived::") || l.contains(" = gen_constants::") || l.contains(" = gen_")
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
    /// spec 004 FR19: the lander names each generator the regeneration ran and its time
    /// (positive control: output without generators names none).
    #[test]
    fn the_regeneration_is_timed_by_generator() {
        let out = "gen-check: safe views and glue (cargo xtask abi-gen --safe)\nnoise\ngen-check: ok in 312 s\ngen-check: port exports (cargo xtask abi-gen --exports --force)\ngen-check: ok in 71 s\n";
        assert_eq!(
            super::generator_timings(out),
            ["safe views and glue 312 s", "port exports 71 s"]
        );
        assert!(
            super::generator_timings(
                "gen-check: the pushed commits touch no generator's inputs or outputs\n"
            )
            .is_empty()
        );
    }

    /// spec 004 FR32, spec 036 FR7: the vendored Lean sources' lines and names are left out of the
    /// deny check only while `stdlib/` is, at the submitted commit, the tree of the pinned digest:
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
        let _ = std::fs::remove_dir_all(&repo);
    }

    /// spec 004 DEC-7: only the Lean ABI generator's own code lands alone, and a land needs no
    /// regeneration when at most one side touches a generator's inputs or outputs (positive
    /// control: both sides changing a ports.txt regenerate).
    #[test]
    fn lands_skip_the_work_that_cannot_change_anything() {
        assert!(super::solo_files(&["crates/lean-abi-gen/src/lib.rs"]));
        assert!(!super::solo_files(&[
            "xtask/src/abi_gen.rs",
            "xtask/src/lander.rs"
        ]));
        let g = vec![crate::gen_check::Generator {
            name: "port exports".into(),
            args: vec![],
            inputs: vec!["/ports.txt".into()],
            outputs: vec!["/src/gen/exports.rs".into()],
        }];
        assert!(super::sides_disjoint(
            &g,
            &["crates/a/ports.txt"],
            &["crates/b/src/lib.rs"]
        ));
        assert!(super::sides_disjoint(
            &g,
            &["specs/x.md"],
            &["crates/b/ports.txt"]
        ));
        assert!(!super::sides_disjoint(
            &g,
            &["crates/a/ports.txt"],
            &["crates/b/ports.txt"]
        ));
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
        std::fs::write(
            &rules,
            "# a comment\n\n  Secret_Codename_XYZ  \nother_dummy_term\n",
        )
        .unwrap();
        let terms = super::deny_terms(&rules);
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

    /// spec 004 FR19: submit refuses internal hostnames and paths in added lines and commit
    /// messages, not in removed lines or context (positive control: a clean diff passes).
    #[test]
    fn submissions_with_internal_hostnames_are_refused() {
        let host = format!(
            "{}1234{}",
            super::INTERNAL_NEEDLES[0],
            super::INTERNAL_NEEDLES[1]
        );
        let home = format!("{}someone/x", super::INTERNAL_NEEDLES[2]);
        let diff = format!(
            "diff --git a/perf/x.txt b/perf/x.txt\n--- a/perf/x.txt\n+++ b/perf/x.txt\n@@ -1 +1 @@\n-measured on {host}\n+measured on a quiet box\n"
        );
        assert!(super::internal_hits(&diff, "perf: a clean message").is_empty());
        let added = format!("+++ b/perf/y.txt\n@@ -0,0 +1 @@\n+run at {home}\n");
        let hits = super::internal_hits(&added, "");
        assert_eq!(hits.len(), 1, "{hits:?}");
        assert!(hits[0].starts_with("perf/y.txt: "), "{hits:?}");
        let hits = super::internal_hits("", &format!("timings from {host}"));
        assert_eq!(hits.len(), 2, "{hits:?}");
        assert!(hits.iter().all(|h| h.starts_with("a commit message")));
    }

    /// spec 006 FR7: no tracked file holds an internal hostname or tool name: the needles of
    /// [`super::INTERNAL_NEEDLES`] but the home-directory one, which public paths hold (GitHub's
    /// runners, test fixtures). Positive control: the same search finds this test's own text. A
    /// tree that isn't a git checkout skips.
    #[test]
    fn the_repository_holds_nothing_internal() {
        let root = crate::util::repo_root();
        let grep = |needles: &[&str]| {
            let mut cmd = std::process::Command::new("git");
            cmd.arg("-C").arg(&root).args(["grep", "-I", "-n", "-F"]);
            for n in needles {
                cmd.args(["-e", n]);
            }
            cmd.output().ok()
        };
        let Some(control) = grep(&["fn the_repository_holds_nothing_internal"]) else {
            return;
        };
        if control.status.code() == Some(128) {
            return;
        }
        assert!(
            String::from_utf8_lossy(&control.stdout).contains("xtask/src/lander.rs"),
            "the positive control found nothing: {}",
            String::from_utf8_lossy(&control.stderr)
        );
        let needles: Vec<&str> = super::INTERNAL_NEEDLES
            .iter()
            .copied()
            .filter(|n| !n.contains('/'))
            .collect();
        let o = grep(&needles).expect("git grep");
        let out = String::from_utf8_lossy(&o.stdout);
        assert!(
            out.trim().is_empty(),
            "internal names in tracked files (spec 006 FR7):\n{out}"
        );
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

    /// spec 004 FR16: a landed holder's `gate/` and `bounced/` branches are deleted; a `gate/`
    /// branch that moved since the round fetched it (a resubmission's verdict) stays (positive
    /// control).
    #[test]
    fn a_landed_holders_records_are_deleted() {
        let base = std::env::temp_dir().join(format!("slean-lander-rec-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |d: &std::path::Path, a: &[&str]| {
            let o = std::process::Command::new("git")
                .args(a)
                .current_dir(d)
                .output()
                .unwrap();
            assert!(
                o.status.success(),
                "git {a:?}: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            String::from_utf8_lossy(&o.stdout).to_string()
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
            "{reports}error: direct-calls --check: over budget:\n  slean-cli: 145 lean-calls crossings into Lean/Lake, budget 144\nerror: push: pre-push failed; nothing was pushed"
        );
        let e = format!(
            "{reports}error: byname-check: by-name lookups whose names cannot be enumerated statically:\n  crates/slean-ir/tests/plugin_shim.rs:72 lookup_native some\nerror: push: pre-push failed; nothing was pushed"
        );
        assert_ne!(super::failure_signature(&d), super::failure_signature(&e));
        assert!(super::failure_signature(&d).contains("slean-cli: 145"));
        assert!(super::failure_signature(&e).contains("plugin_shim.rs:72"));
    }
}
