//! The lander (spec 004 FR16/FR17): agents `cargo xtask submit` their gated HEAD to
//! `land/<holder>`; one `cargo xtask lander` loop composes every ready branch onto main in a
//! warm persistent worktree, checks the union once (incremental regeneration and build, through
//! `cargo xtask push`, which also takes the push lock for the push itself), lands it, and bounces
//! a branch that conflicts or fails (`bounced/<holder>`, the error in its message).

use std::path::Path;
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
        return Ok(());
    }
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
            delete_land(dir, &holder, &tip);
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
fn compose(dir: &Path, set: &[&Branch]) -> Result<(), (usize, String)> {
    let e = |s: String| (usize::MAX, s);
    let _ = git(dir, &["rebase", "--abort"]);
    git(dir, &["checkout", "-q", "-f", "--detach", "origin/main"]).map_err(e)?;
    for (i, b) in set.iter().enumerate() {
        let head = git(dir, &["rev-parse", "HEAD"])
            .map_err(e)?
            .1
            .trim()
            .to_string();
        git(dir, &["branch", "-f", "lander-tmp", &b.tip]).map_err(e)?;
        if let Err(out) = crate::push::rebase_collect(
            dir,
            // Upstream origin/main, not the merge base: rebase then skips the commits whose patch
            // is already on main (a resubmit that bundles landed commits: elab-decl, runtime).
            &["rebase", "-q", "--onto", &head, "origin/main", "lander-tmp"],
            // Generated conflicts take main's side without regenerating here: the union's check
            // (pre-push's gen-check) regenerates once for all of them, and push commits the drift
            // (elab-decl's union spent 727 s composing with a regeneration per conflict).
            false,
        ) {
            let _ = git(dir, &["rebase", "--abort"]);
            return Err((i, out));
        }
        git(dir, &["checkout", "-q", "--detach", "lander-tmp"]).map_err(e)?;
    }
    Ok(())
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
                "-c",
                "user.name=Christopher Chedeau",
                "-c",
                "user.email=vjeuxx@gmail.com",
                "commit",
                "-q",
                "-m",
                "Cargo.toml keys and ports.txt entries a merge doubled verbatim, deduplicated (lander)",
            ],
        );
    }
    let tails = ports_tails(dir);
    let regen = Command::new("cargo")
        .args(["xtask", "gen-check", "--base", "origin/main"])
        .current_dir(dir)
        .output();
    let gen_out = regen
        .as_ref()
        .map(|o| {
            format!(
                "{}{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            )
        })
        .unwrap_or_default();
    let gen_ok = regen.as_ref().is_ok_and(|o| o.status.success());
    let drift = gen_out.contains("differ from the commit once regenerated");
    let mut gen_checked = String::new();
    let mut pre_fail: Option<String> = None;
    let dropped = dropped_tail_lines(dir, &tails);
    if !dropped.is_empty() {
        let msg = format!(
            "pre-push failed: the regeneration would drop hand-written lines after a generated block's end marker (move them above the block): {}",
            dropped.join("; ")
        );
        println!("lander: {msg}");
        let _ = git(dir, &["checkout", "--", "."]);
        pre_fail = Some(msg);
    }
    if pre_fail.is_none() && (gen_ok || drift) {
        let changed = git(dir, &["status", "--porcelain", "--untracked-files=no"])
            .map(|r| r.1)
            .unwrap_or_default();
        if !changed.trim().is_empty() {
            let _ = git(dir, &["add", "-u"]);
            let _ = git(
                dir,
                &[
                    "-c",
                    "user.name=Christopher Chedeau",
                    "-c",
                    "user.email=vjeuxx@gmail.com",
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
        None => Command::new("cargo")
            .args(["xtask", "push"])
            .env("SLEAN_PUSH_HOLDER", "lander")
            .env("SLEAN_GEN_CHECKED", &gen_checked)
            .current_dir(dir)
            .output(),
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
            delete_land(dir, &b.holder, &b.tip);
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
    loop {
        match ready(&dir) {
            Ok(set) if !set.is_empty() => {
                let names: Vec<String> = set.iter().map(|b| b.holder.clone()).collect();
                println!(
                    "lander: {} ready branch(es): {}",
                    set.len(),
                    names.join(", ")
                );
                // A branch changing generator code forces a full serial regeneration (~20 min): it lands
                // alone, after the plain branches, so it holds up no one else (the coordinator, Dec 10).
                // Holders listed in ~/.cache/slean/lander-first.txt land first, each alone, before any
                // other union of the cycle (the coordinator: IR's registry, bounced three times by
                // branches that landed ahead of it).
                let first: Vec<String> = std::env::var_os("HOME")
                    .and_then(|h| {
                        std::fs::read_to_string(
                            std::path::PathBuf::from(h).join(".cache/slean/lander-first.txt"),
                        )
                        .ok()
                    })
                    .unwrap_or_default()
                    .lines()
                    .map(|l| l.trim().to_string())
                    .filter(|l| !l.is_empty() && !l.starts_with('#'))
                    .collect();
                let mut n = 0;
                // Holders listed in ~/.cache/slean/lander-hold.txt wait (the coordinator's holds).
                let held: Vec<String> = std::env::var_os("HOME")
                    .and_then(|h| {
                        std::fs::read_to_string(
                            std::path::PathBuf::from(h).join(".cache/slean/lander-hold.txt"),
                        )
                        .ok()
                    })
                    .unwrap_or_default()
                    .lines()
                    .map(|l| l.split('#').next().unwrap_or("").trim().to_string())
                    .filter(|l| !l.is_empty())
                    .collect();
                for h in &held {
                    if set.iter().any(|b| &b.holder == h) {
                        println!("lander: {h} held (lander-hold.txt)");
                    }
                }
                let set: Vec<Branch> = set
                    .into_iter()
                    .filter(|b| !held.contains(&b.holder))
                    .collect();
                for h in &first {
                    if let Some(b) = set.iter().find(|b| &b.holder == h) {
                        println!("lander: {h} first (lander-first.txt)");
                        n += attempt(&dir, vec![b]);
                    }
                }
                let rest: Vec<&Branch> =
                    set.iter().filter(|b| !first.contains(&b.holder)).collect();
                let (generator, plain): (Vec<&Branch>, Vec<&Branch>) =
                    rest.into_iter().partition(|b| touches_generator(&dir, b));
                n += attempt(&dir, plain);
                for g in generator {
                    n += attempt(&dir, vec![g]);
                }
                println!("lander: {n} of {} landed", set.len());
            }
            Ok(_) => {}
            Err(e) => println!("lander: {e}"),
        }
        if args.iter().any(|a| a == "--once") {
            return Ok(());
        }
        std::thread::sleep(std::time::Duration::from_secs(60));
    }
}

/// Generator code (not its data tables, which owners change and which regenerate only the crates
/// they affect: spec 016 FR40).
const GENERATOR_SOURCES: &[&str] = &[
    "crates/lean-abi-gen/src/",
    "xtask/src/gen_check.rs",
    "xtask/src/abi_gen.rs",
    "xtask/src/rt.rs",
    "xtask/src/grammar_gen.rs",
    "lean-patches/",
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
        let mut after = false;
        let mut lines = vec![];
        for l in t.lines() {
            if l.starts_with("# ---- end of ") {
                after = true;
                lines.clear();
                continue;
            }
            if after && !l.trim().is_empty() {
                lines.push(l.to_string());
            }
        }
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
