//! `cargo xtask verify` (spec 004 FR67): an agent's own check of its change before `submit`, run
//! on its own box so the lander never waits on it. Correctness comes first (spec 006 FR16; vjeux,
//! Dec 21: "Can we ask all the agents to add a test plan to show what they did to verify
//! correctness and the gate to enforce it?", then "Tests should be for all diffs").
//!
//! A pushed range (linear: a merge commit is refused) is cut into changes (`segments`): a change
//! ends at a commit carrying a `Test-Receipt:` (or at the range's last commit), and a commit of
//! documentation alone that starts a change is a change of its own. `verify` tests the change
//! ending at HEAD: every package it touches runs its `cargo test` (a code file outside every
//! package: the workspace's), the elaborator's files add the elaborator's smoke check, Lake's and
//! the packs' the Lake smoke check, slean-ir's the executables check against stock Lean,
//! tests/lean's their slean-tests and proofs/'s the proof check. On success it prints a
//! `Test Plan:` block followed by the trailer
//!
//! ```text
//! Test-Receipt: change=<id> suites=<list> status=PASS
//! ```
//!
//! `<id>` names the change's code: a hash of its pinned `git diff -U0` (the same on every machine,
//! whatever its git configuration or environment), raw bytes, without line numbers or blob ids, so
//! the lander's rebases keep it and any edited line or binary changes it. The commit also carries
//! `Adversarial-Review: change=<id> verdict=PASS reviewer=<the review>` once an independent
//! reviewer found nothing that breaks the change (spec 006 FR17). Pre-push checks both on every
//! code change it pushes, with the same cuts.

use crate::util::{Args, repo_root};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

pub const USAGE: &str = "  verify [--base REF] [--dry-run] [--amend]
      spec 004 FR67: runs the suites the change ending at HEAD requires (its packages' `cargo
      test`, the workspace's for a code file outside every package, the elaborator's and Lake's
      smoke checks, slean-ir's executables check, tests/lean's slean-tests, proofs/'s proof
      check) on a clean tree, and prints the `Test Plan:` block with its
      `Test-Receipt: change=<id> suites=<list> status=PASS` trailer; the independent review adds
      `Adversarial-Review: change=<id> verdict=PASS reviewer=<the review>` (spec 006 FR17).
      --base REF (default origin/main); --dry-run lists the suites; --amend replaces the block in
      HEAD's commit message (the message only, nothing else in it).
";

/// The trailer naming a change's passed suites.
pub const RECEIPT: &str = "Test-Receipt:";
/// The trailer naming a change's passed independent adversarial review.
pub const REVIEW: &str = "Adversarial-Review:";
/// The line opening a change's test plan.
const PLAN: &str = "Test Plan:";

/// The elaborator's files, by prefix (directories and their module files: `meta` covers
/// `meta.rs`, `meta/`, `meta_match/`).
const ELAB_PREFIXES: &[&str] = &[
    "ports/slean-meta-arena/",
    "ports/slean-lean/src/elab",
    "ports/slean-lean/src/meta",
    "ports/slean-lean/src/simp",
    "ports/slean-lean/src/tactic",
    "ports/slean-lean/src/grind",
];

/// Lake's and the packs' directories.
const LAKE_PREFIXES: &[&str] = &[
    "ports/slean-lake/",
    "engines/slean-pack/",
    "engines/slean-olean/",
];

/// slean-ir's directory.
const IR_PREFIXES: &[&str] = &["engines/slean-ir/"];

/// slean-tests' inputs.
const SLEAN_TESTS_PREFIX: &str = "tests/lean/";

/// The proofs' directory.
const PROOFS_PREFIX: &str = "proofs/";

/// The suite of a code file no other suite covers: the workspace's tests.
const WORKSPACE: &str = "cargo-test:workspace";

/// The `git` configuration and `git diff` options a change id reads: every machine's diff the same
/// whatever its own configuration (algorithm, prefixes, order, text conversion, quoting,
/// attributes file, large-file threshold, submodules, signatures); binary files count by their
/// blobs (`change_id`).
const PINNED_CONFIG: &[&str] = &[
    "-c",
    "core.quotePath=true",
    "-c",
    "core.attributesFile=/dev/null",
    "-c",
    "core.bigFileThreshold=512m",
    "-c",
    "diff.noprefix=false",
    "-c",
    "diff.mnemonicPrefix=false",
    "-c",
    "diff.relative=false",
    "-c",
    "diff.submodule=short",
    "-c",
    "diff.ignoreSubmodules=none",
    "-c",
    "log.showSignature=false",
    "--literal-pathspecs",
];
const PINNED_DIFF: &[&str] = &[
    "diff",
    "--text",
    "--ignore-submodules=none",
    "--no-color",
    "--no-ext-diff",
    "--no-textconv",
    "--no-renames",
    "--diff-algorithm=myers",
    "--indent-heuristic",
    "--inter-hunk-context=0",
    "-U0",
    "--src-prefix=a/",
    "--dst-prefix=b/",
    "-O/dev/null",
];

/// The code files among `files` (the rest are documentation).
fn code_files<'a>(files: &[&'a str]) -> Vec<&'a str> {
    files
        .iter()
        .copied()
        .filter(|f| !crate::lander::is_doc_path(f))
        .collect()
}

/// A file's package directory (`crates/<n>`, `engines/<n>`, `ports/<n>` or `xtask`), whether or
/// not it holds a manifest.
fn package_dir(f: &str) -> Option<String> {
    let mut parts = f.split('/');
    match (parts.next(), parts.next(), parts.next()) {
        (Some(top @ ("crates" | "engines" | "ports")), Some(name), Some(_)) => {
            Some(format!("{top}/{name}"))
        }
        (Some("xtask"), Some(_), _) => Some("xtask".to_string()),
        _ => None,
    }
}

/// The suites a change of `files` requires, in a fixed order: `cargo-test:<package>` per touched
/// package (or `cargo-test:workspace` when a code file lies outside every package), then
/// `elab-smoke`, `lake-smoke`, `executables`, `slean-tests`, `proof-check` as their files are
/// touched. Documentation requires nothing. `package(dir)` names the package a directory's
/// `Cargo.toml` declares in the change's own tree (none: no manifest, or one without `[package]`).
pub fn required_suites(files: &[&str], package: &dyn Fn(&str) -> Option<String>) -> Vec<String> {
    let code = code_files(files);
    if code.is_empty() {
        return vec![];
    }
    let under = |prefixes: &[&str]| {
        code.iter()
            .any(|f| prefixes.iter().any(|p| f.starts_with(p)))
    };
    let mut packages: Vec<String> = Vec::new();
    let mut outside = false;
    for f in &code {
        if f.starts_with(SLEAN_TESTS_PREFIX) || f.starts_with(PROOFS_PREFIX) {
            continue;
        }
        match package_dir(f).and_then(|d| package(&d)) {
            Some(name) => {
                if !packages.contains(&name) {
                    packages.push(name);
                }
            }
            None => outside = true,
        }
    }
    let mut out: Vec<String> = if outside {
        vec![WORKSPACE.to_string()]
    } else {
        packages
            .into_iter()
            .map(|p| format!("cargo-test:{p}"))
            .collect()
    };
    if under(ELAB_PREFIXES) {
        out.push("elab-smoke".into());
    }
    if under(LAKE_PREFIXES) {
        out.push("lake-smoke".into());
    }
    if under(IR_PREFIXES) {
        out.push("executables".into());
    }
    if under(&[SLEAN_TESTS_PREFIX]) {
        out.push("slean-tests".into());
    }
    if under(&[PROOFS_PREFIX]) {
        out.push("proof-check".into());
    }
    out
}

/// `required_suites` with the manifests of `rev`'s tree.
fn required_at(root: &Path, rev: &str, files: &[&str]) -> Vec<String> {
    let seen: std::cell::RefCell<BTreeMap<String, Option<String>>> = Default::default();
    required_suites(files, &|dir: &str| {
        if let Some(known) = seen.borrow().get(dir) {
            return known.clone();
        }
        let name = git(root, &["show", &format!("{rev}:{dir}/Cargo.toml")])
            .ok()
            .and_then(|m| package_name(&m));
        seen.borrow_mut().insert(dir.to_string(), name.clone());
        name
    })
}

/// The `name` in a manifest's `[package]` table.
fn package_name(manifest: &str) -> Option<String> {
    let mut in_package = false;
    for line in manifest.lines() {
        let l = line.trim();
        if l.starts_with('[') {
            in_package = l == "[package]";
            continue;
        }
        if !in_package {
            continue;
        }
        if let Some(value) = l
            .strip_prefix("name")
            .map(str::trim_start)
            .and_then(|r| r.strip_prefix('='))
        {
            return Some(value.trim().trim_matches('"').to_string());
        }
    }
    None
}

/// The files changed between `from` and `to` (NUL-separated, so no path is quoted).
fn files_changed(root: &Path, from: &str, to: &str) -> Result<Vec<String>, String> {
    let mut args: Vec<&str> = PINNED_CONFIG.to_vec();
    args.extend([
        "diff",
        "--name-only",
        "-z",
        "--no-renames",
        "--ignore-submodules=none",
        from,
        to,
    ]);
    let out = git(root, &args)?;
    Ok(out
        .split('\0')
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .collect())
}

/// A commit's message, as written (no signature or other decoration).
fn message(root: &Path, rev: &str) -> Result<String, String> {
    let mut args: Vec<&str> = PINNED_CONFIG.to_vec();
    args.extend(["log", "-1", "--format=%B", rev]);
    git(root, &args)
}

/// The identity of `diff` (a pinned `git diff --text -U0`, raw bytes): its lines without the hunk
/// headers (a separator stands for each, so neither line numbers nor function context count) or
/// the index lines, so a clean rebase keeps it and any edited line changes it. Binary files are in
/// it as text (`--text`): no compressed patch, whose bytes would depend on the zlib build and
/// `core.compression`, and no `binary` setting can turn a text file into a blob hash.
pub fn id_of_diff(diff: &[u8]) -> String {
    let mut h = blake3::Hasher::new();
    for line in diff.split(|&b| b == b'\n') {
        if line.starts_with(b"index ") {
            continue;
        }
        if line.starts_with(b"@@") {
            h.update(b"@@\n");
            continue;
        }
        h.update(line);
        h.update(b"\n");
    }
    h.finalize().to_hex()[..16].to_string()
}

/// The change id of `from..to`'s code (its documentation left out), or `None` when it changes
/// documentation alone.
pub fn change_id(root: &Path, from: &str, to: &str) -> Result<Option<String>, String> {
    let files = files_changed(root, from, to)?;
    let all: Vec<&str> = files.iter().map(String::as_str).collect();
    let code = code_files(&all);
    if code.is_empty() {
        return Ok(None);
    }
    let mut args: Vec<&str> = PINNED_CONFIG.to_vec();
    args.extend(PINNED_DIFF);
    args.push(from);
    args.push(to);
    args.push("--");
    args.extend(code.iter().copied());
    let diff = git_bytes(root, &args, &[])?;
    // Code files listed but no diff: the two git runs disagree (a path git converted, a
    // submodule); an empty diff's id would be the same for every such change.
    if diff.is_empty() {
        return Err(format!(
            "verify: git lists {} changed code file(s) between {from} and {to} but diffs none",
            code.len()
        ));
    }
    Ok(Some(id_of_diff(&diff)))
}

/// The last paragraph of `message`: where its trailers are.
fn last_paragraph(message: &str) -> Vec<&str> {
    let lines: Vec<&str> = message.trim_end().lines().collect();
    let start = lines
        .iter()
        .rposition(|l| l.trim().is_empty())
        .map_or(0, |k| k + 1);
    lines[start..].to_vec()
}

/// A `Test-Receipt:` or `Adversarial-Review:` trailer's fields, from the message's last paragraph.
fn trailer<'a>(message: &'a str, name: &str) -> Option<Vec<(&'a str, &'a str)>> {
    last_paragraph(message).into_iter().rev().find_map(|l| {
        l.strip_prefix(name).map(|rest| {
            rest.split_whitespace()
                .filter_map(|kv| kv.split_once('='))
                .collect()
        })
    })
}

fn field<'a>(fields: &[(&'a str, &'a str)], key: &str) -> Option<&'a str> {
    fields.iter().find(|(k, _)| *k == key).map(|(_, v)| *v)
}

/// What is wrong with one change's trailers (spec 004 FR67, spec 006 FR17): `message` is its last
/// commit's message, `id` its change id, `required` its required suites. The problems never name
/// the expected id: only `cargo xtask verify` should write it.
pub fn trailer_problems(message: &str, id: &str, required: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    match trailer(message, RECEIPT) {
        None => out.push(format!(
            "no `{RECEIPT}` trailer (run `cargo xtask verify`; or an earlier commit without one was folded into this change)"
        )),
        Some(f) => {
            if field(&f, "change") != Some(id) {
                out.push(format!(
                    "its `{RECEIPT}` does not name this change (edited after `cargo xtask verify`?)"
                ));
            }
            if field(&f, "status") != Some("PASS") {
                out.push(format!("its `{RECEIPT}` is not status=PASS"));
            }
            let suites: Vec<&str> = field(&f, "suites")
                .map(|s| s.split(',').collect())
                .unwrap_or_default();
            let missing: Vec<&str> = required
                .iter()
                .map(String::as_str)
                .filter(|r| !suites.contains(r))
                .collect();
            if !missing.is_empty() {
                out.push(format!(
                    "its `{RECEIPT}` lacks the suites {} that its files require",
                    missing.join(", ")
                ));
            }
        }
    }
    if !message.lines().any(|l| l.trim() == PLAN) {
        out.push(format!("no `{PLAN}` block"));
    }
    match trailer(message, REVIEW) {
        None => out.push(format!(
            "no `{REVIEW}` trailer (an independent adversarial review, spec 006 FR17)"
        )),
        Some(f) => {
            if field(&f, "change") != Some(id)
                || field(&f, "verdict") != Some("PASS")
                || field(&f, "reviewer").is_none_or(str::is_empty)
            {
                out.push(format!(
                    "its `{REVIEW}` does not name this change with verdict=PASS and its reviewer"
                ));
            }
        }
    }
    out
}

/// One change of a pushed range: the commits after `from` up to `to`.
#[derive(Debug, PartialEq)]
pub struct Segment {
    pub from: String,
    pub to: String,
}

/// The changes of `base..HEAD` (spec 004 FR67), from the merge base of `base` and HEAD: a change
/// ends at a commit carrying a `Test-Receipt:` or at the last commit; a commit without one that
/// changes documentation alone and starts a change (its parent ended the previous one) is a change
/// of its own and is left out, so a documentation branch in a lander union needs no receipt and
/// joins no one's change. A merge commit in the range is refused: changes are cut on a line.
pub fn segments(root: &Path, base: &str) -> Result<Vec<Segment>, String> {
    let start = git(root, &["merge-base", base, "HEAD"])?.trim().to_string();
    let range = format!("{start}..HEAD");
    let merges = git(root, &["rev-list", "--min-parents=2", &range])?;
    if let Some(m) = merges.lines().next() {
        return Err(format!(
            "{}: a merge commit; rebase onto {base} instead (changes are cut on a line, and the lander drops merges)",
            &m[..m.len().min(9)]
        ));
    }
    let commits = git(root, &["rev-list", "--reverse", &range])?;
    let commits: Vec<&str> = commits.lines().collect();
    let mut out = Vec::new();
    let mut from = start;
    for (k, c) in commits.iter().enumerate() {
        let message = message(root, c)?;
        if trailer(&message, RECEIPT).is_none() {
            let parent = git(root, &["rev-parse", &format!("{c}^")])?
                .trim()
                .to_string();
            if parent == from && change_id(root, &parent, c)?.is_none() {
                from = c.to_string();
                continue;
            }
            if k + 1 < commits.len() {
                continue;
            }
        }
        out.push(Segment {
            from: from.clone(),
            to: c.to_string(),
        });
        from = c.to_string();
    }
    Ok(out)
}

/// The result of checking a pushed range's trailers.
pub struct Checked {
    /// The changes of code checked.
    pub changes: usize,
    /// What is wrong, each naming its change's last commit.
    pub problems: Vec<String>,
}

/// spec 004 FR67: the trailers of every code change pushed onto `base`.
pub fn check(root: &Path, base: &str) -> Result<Checked, String> {
    let mut checked = Checked {
        changes: 0,
        problems: Vec::new(),
    };
    for s in segments(root, base)? {
        let Some(id) = change_id(root, &s.from, &s.to)? else {
            continue;
        };
        checked.changes += 1;
        let files = files_changed(root, &s.from, &s.to)?;
        let files: Vec<&str> = files.iter().map(String::as_str).collect();
        let message = message(root, &s.to)?;
        // A change of several commits names them: one without a receipt may be another branch's,
        // folded into this one (the lander's branch boundaries cut them apart in phase 2).
        let commits = git(
            root,
            &["rev-list", "--reverse", &format!("{}..{}", s.from, s.to)],
        )?;
        let commits: Vec<&str> = commits.lines().map(|c| &c[..c.len().min(9)]).collect();
        let spans = if commits.len() > 1 {
            format!(
                " (this change spans {} commits: {})",
                commits.len(),
                commits.join(", ")
            )
        } else {
            String::new()
        };
        for p in trailer_problems(&message, &id, &required_at(root, &s.to, &files)) {
            checked
                .problems
                .push(format!("{}: {p}{spans}", &s.to[..s.to.len().min(9)]));
        }
    }
    Ok(checked)
}

/// Whether `paragraph` is the plan block `verify` writes: `Test Plan:`, then `- …` lines only.
fn is_written_plan(paragraph: &[&str]) -> bool {
    paragraph.first().map(|l| l.trim()) == Some(PLAN)
        && paragraph.len() > 1
        && paragraph[1..].iter().all(|l| l.starts_with("- "))
}

/// `message` without the block `verify` wrote: its receipt and review lines, and the plan
/// paragraph right before them when it is `verify`'s own; everything else (a hand-written plan,
/// other trailers, prose) stays where it was.
fn without_receipt(message: &str) -> String {
    let paragraphs: Vec<Vec<&str>> = message
        .trim_end()
        .split("\n\n")
        .map(|p| p.lines().collect())
        .collect();
    let is_ours = |l: &&str| l.starts_with(RECEIPT) || l.starts_with(REVIEW);
    let mut kept: Vec<Vec<&str>> = Vec::new();
    for (k, p) in paragraphs.iter().enumerate() {
        let next_is_receipt = paragraphs
            .get(k + 1)
            .and_then(|n| n.first())
            .is_some_and(|l| l.starts_with(RECEIPT));
        if is_written_plan(p) && next_is_receipt {
            continue;
        }
        let rest: Vec<&str> = p.iter().copied().filter(|l| !is_ours(l)).collect();
        if !rest.is_empty() {
            kept.push(rest);
        }
    }
    kept.iter()
        .map(|p| p.join("\n"))
        .collect::<Vec<_>>()
        .join("\n\n")
}

fn git(root: &Path, args: &[&str]) -> Result<String, String> {
    let out = git_bytes(root, &crate::push::both_names(args), &[])?;
    Ok(String::from_utf8_lossy(&out).into_owned())
}

/// Runs `git` with `args` (and `stdin`), without the environment's diff options.
fn git_bytes(root: &Path, args: &[&str], stdin: &[u8]) -> Result<Vec<u8>, String> {
    let mut child = Command::new("git")
        .args(args)
        .current_dir(root)
        .env_remove("GIT_DIFF_OPTS")
        .env_remove("GIT_EXTERNAL_DIFF")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
    if let Some(mut w) = child.stdin.take() {
        w.write_all(stdin)
            .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
    }
    let o = child
        .wait_with_output()
        .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
    if !o.status.success() {
        return Err(format!(
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(o.stdout)
}

/// Runs `cargo` with `args` in `root`, its output shown.
fn cargo(root: &Path, args: &[&str]) -> Result<(), String> {
    let st = Command::new("cargo")
        .args(args)
        .current_dir(root)
        // spec 004 FR69: the suites never see the relay to the real repository.
        .env_remove("SLEAN_GIT_RELAY")
        .env_remove("SLEAN_GIT_RELAY_REPO")
        // spec 004 FR71: a suite whose tests may skip proves nothing.
        .env_remove(slean_test_env::MAY_SKIP)
        .status()
        .map_err(|e| format!("cargo {}: {e}", args.join(" ")))?;
    if st.success() {
        Ok(())
    } else {
        Err(format!("cargo {} failed", args.join(" ")))
    }
}

/// Whether an oracle run's report (`results[].id`) checked exactly the `filters`' tests: every
/// changed test, and nothing else; for the whole corpus (`filters` empty), something.
fn checked_exactly(report: &str, filters: &[String]) -> Result<usize, String> {
    let v: serde_json::Value =
        serde_json::from_str(report).map_err(|e| format!("verify: slean-tests' report: {e}"))?;
    let mut ids: Vec<String> = v["results"]
        .as_array()
        .map(|r| {
            r.iter()
                .filter_map(|x| x["id"].as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default();
    ids.sort();
    let mut want: Vec<String> = filters.to_vec();
    want.sort();
    if (filters.is_empty() && ids.is_empty()) || (!filters.is_empty() && ids != want) {
        return Err(format!(
            "verify: slean-tests checked [{}], not the changed tests [{}]",
            ids.join(", "),
            want.join(", ")
        ));
    }
    Ok(ids.len())
}

/// Builds this tree's toolchain unless it is built from this tree already.
fn ensure_toolchain(root: &Path) -> Result<(), String> {
    let toolchain = root.join("target/slean-toolchain");
    let fresh = crate::util::source_key(root)
        .and_then(|k| crate::util::check_build_stamp(&toolchain, &k))
        .is_ok();
    if fresh {
        Ok(())
    } else {
        cargo(root, &["xtask", "slean"])
    }
}

/// The slean-tests a change of `files` runs: `Some(filters)` (each changed test still present),
/// or `None` for the whole corpus (any other changed or deleted input under tests/lean: a file a
/// test may read); an empty list when the change only deletes tests.
fn slean_tests_filters(root: &Path, files: &[&str]) -> Option<Vec<String>> {
    let mut filters = Vec::new();
    for f in files.iter().filter(|f| f.starts_with(SLEAN_TESTS_PREFIX)) {
        if !f.ends_with(".lean") {
            return None;
        }
        if root.join(f).is_file() {
            filters.push(f.to_string());
        }
    }
    Some(filters)
}

/// Runs the change's suites in `root` and returns the plan's lines.
fn run_suites(root: &Path, suites: &[String], files: &[&str]) -> Result<Vec<String>, String> {
    let mut plan = Vec::new();
    let mut a = vec!["test"];
    if suites.iter().any(|s| s == WORKSPACE) {
        a.push("--workspace");
    } else {
        for s in suites {
            if let Some(p) = s.strip_prefix("cargo-test:") {
                a.push("-p");
                a.push(p);
            }
        }
    }
    if a.len() > 1 {
        cargo(root, &a)?;
        plan.push(format!("- `cargo {}`: PASS", a.join(" ")));
    }
    for s in suites.iter().filter(|s| !s.starts_with("cargo-test:")) {
        match s.as_str() {
            "elab-smoke" => {
                ensure_toolchain(root)?;
                crate::elab_smoke::pre_push(root, files)?.map_or(Ok(()), Err)?;
            }
            "lake-smoke" => crate::lake_smoke::run(root)?,
            "executables" => {
                ensure_toolchain(root)?;
                let src = crate::oracle::work_dir(None).join("src").join("lean4");
                if !src.join("tests").join("compile_bench").is_dir() {
                    return Err(format!(
                        "verify: executables: no lean4 checkout at {} (run the oracle once)",
                        src.display()
                    ));
                }
                let src = src.to_string_lossy().to_string();
                let out = Command::new("cargo")
                    .args(["xtask", "aot-bench", "--lean-src", &src, "--runs", "1"])
                    .current_dir(root)
                    .output()
                    .map_err(|e| format!("cargo xtask aot-bench: {e}"))?;
                let report = format!(
                    "{}{}",
                    String::from_utf8_lossy(&out.stdout),
                    String::from_utf8_lossy(&out.stderr)
                );
                let failing = crate::post_merge::aot_failures(&report);
                if !failing.is_empty() {
                    return Err(format!(
                        "verify: executables: {} program(s) did not run as stock Lean's: {}",
                        failing.len(),
                        failing.join(", ")
                    ));
                }
            }
            "slean-tests" => match slean_tests_filters(root, files) {
                Some(filters) if filters.is_empty() => {
                    plan.push(
                        "- slean-tests: nothing to run (the change only deletes tests)".into(),
                    );
                    continue;
                }
                filters => {
                    ensure_toolchain(root)?;
                    let report = std::env::temp_dir().join(format!(
                        "slean-verify-slean-tests-{}.json",
                        std::process::id()
                    ));
                    let report_s = report.to_string_lossy().to_string();
                    let mut a = vec![
                        "xtask",
                        "oracle",
                        "slean-tests",
                        "--strict",
                        "--no-latest",
                        "--json",
                        &report_s,
                    ];
                    let filters = filters.unwrap_or_default();
                    for f in &filters {
                        a.push("--filter");
                        a.push(f);
                    }
                    let _ = std::fs::remove_file(&report);
                    cargo(root, &a)?;
                    // The run must have checked exactly the changed tests (or, for the whole
                    // corpus, something): a filter that selects nothing certifies nothing.
                    let text = std::fs::read_to_string(&report)
                        .map_err(|e| format!("verify: slean-tests' report {report_s}: {e}"))?;
                    let _ = std::fs::remove_file(&report);
                    let n = checked_exactly(&text, &filters)?;
                    plan.push(format!(
                        "- slean-tests ({n} item(s): {}): PASS",
                        if filters.is_empty() {
                            "the whole corpus".to_string()
                        } else {
                            filters.join(", ")
                        }
                    ));
                    continue;
                }
            },
            "proof-check" => crate::proof_check::pre_push(root, files)?.map_or(Ok(()), Err)?,
            other => return Err(format!("verify: unknown suite {other}")),
        }
        plan.push(format!("- {s}: PASS"));
    }
    Ok(plan)
}

/// The suites' runner: the change's suites, its files; returns the plan's lines.
type Runner<'a> = &'a dyn Fn(&Path, &[String], &[&str]) -> Result<Vec<String>, String>;

/// `verify` in `root`: the change ending at HEAD (on a clean tree) runs its suites with `runner`;
/// returns its receipt block, also put in HEAD's message with `amend` (the message only).
fn verify_in(
    root: &Path,
    base: &str,
    dry_run: bool,
    amend: bool,
    runner: Runner,
) -> Result<Option<String>, String> {
    // The suites run on the working tree, and the receipt certifies HEAD: they must be the same,
    // including files git was told to stop looking at (assume-unchanged, skip-worktree).
    let status = || {
        git(
            root,
            &[
                "status",
                "--porcelain",
                "--untracked-files=normal",
                "--ignore-submodules=none",
            ],
        )
    };
    let dirty = status()?;
    if !dry_run && !dirty.trim().is_empty() {
        return Err(format!(
            "verify: the working tree differs from HEAD (commit or stash first; the receipt certifies HEAD):\n{}",
            dirty.trim_end()
        ));
    }
    let hidden: Vec<String> = git(root, &["ls-files", "-v"])?
        .lines()
        .filter(|l| l.starts_with(|c: char| c.is_ascii_lowercase() || c == 'S'))
        .map(str::to_string)
        .collect();
    if !dry_run && !hidden.is_empty() {
        return Err(format!(
            "verify: git hides {} file(s) from `git status` (assume-unchanged or skip-worktree; `git update-index --no-assume-unchanged --no-skip-worktree` them): {}",
            hidden.len(),
            hidden
                .iter()
                .take(5)
                .cloned()
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    let head = git(root, &["rev-parse", "HEAD"])?.trim().to_string();
    let Some(change) = segments(root, base)?.into_iter().find(|s| s.to == head) else {
        println!("verify: no change of code ends at HEAD: no suite, no receipt needed");
        return Ok(None);
    };
    let Some(id) = change_id(root, &change.from, &head)? else {
        println!("verify: the change touches documentation alone: no suite, no receipt needed");
        return Ok(None);
    };
    let files = files_changed(root, &change.from, &head)?;
    let files: Vec<&str> = files.iter().map(String::as_str).collect();
    let suites = required_at(root, &head, &files);
    println!(
        "verify: change {id} ({}..HEAD): {}",
        &change.from[..change.from.len().min(9)],
        suites.join(", ")
    );
    if dry_run {
        return Ok(None);
    }
    let plan = runner(root, &suites, &files)?;
    if plan
        .iter()
        .any(|l| !l.starts_with("- ") || l.contains('\n'))
    {
        return Err(format!(
            "verify: a suite's plan line is not one `- …` line: {plan:?}"
        ));
    }
    // The receipt names what ran on this exact change: nothing may have moved since.
    if git(root, &["rev-parse", "HEAD"])?.trim() != head || !status()?.trim().is_empty() {
        return Err(
            "verify: the tree moved while the suites ran (HEAD or a tracked or unignored file); run it again"
                .into(),
        );
    }
    let mut block = format!(
        "{PLAN}\n{}\n\n{RECEIPT} change={id} suites={} status=PASS",
        plan.join("\n"),
        suites.join(",")
    );
    if amend {
        let raw = git_bytes(root, &["cat-file", "commit", "HEAD"], &[])?;
        if std::str::from_utf8(&raw).is_err() {
            return Err(
                "verify: HEAD's message is not UTF-8; --amend would re-encode it (print the block with plain `verify` and add it yourself)"
                    .into(),
            );
        }
        let message = message(root, "HEAD")?;
        // A review of this very change (a rebase that kept its id) stays valid.
        if let Some(line) = last_paragraph(&message).into_iter().rev().find(|l| {
            trailer(l, REVIEW).is_some_and(|f| {
                field(&f, "change") == Some(id.as_str())
                    && field(&f, "verdict") == Some("PASS")
                    && field(&f, "reviewer").is_some_and(|r| !r.is_empty())
            })
        }) {
            block = format!("{block}\n{line}");
        }
        let amended = format!("{}\n\n{block}\n", without_receipt(&message));
        replace_message(root, &head, &amended)?;
        // Read back what was written: the receipt must be the message's trailer as verified.
        let written = self::message(root, "HEAD")?;
        let problems = trailer_problems(&written, &id, &suites);
        if problems
            .iter()
            .any(|p| p.contains(RECEIPT) || p.contains(PLAN))
        {
            return Err(format!(
                "verify: HEAD's message does not carry the receipt as written: {}",
                problems.join("; ")
            ));
        }
    }
    Ok(Some(block))
}

/// HEAD (`head`, one parent) with `message` instead of its own: the same tree, parent and author,
/// written with `commit-tree` so no hook or `commit.cleanup` touches the message, and HEAD moved
/// only if it is still `head`.
fn replace_message(root: &Path, head: &str, message: &str) -> Result<(), String> {
    // One parent only (`segments` refuses merges already): a merge's other parents would be lost.
    let parents = git(root, &["rev-parse", &format!("{head}^@")])?;
    if parents.lines().count() != 1 {
        return Err(format!(
            "verify: {head} has {} parents; --amend rewrites a commit with exactly one",
            parents.lines().count()
        ));
    }
    let author = git(
        root,
        &[
            "log",
            "-1",
            "--date=raw",
            "--format=%an%x00%ae%x00%ad",
            head,
        ],
    )?;
    let mut author = author.trim_end_matches('\n').split('\0');
    let (name, email, date) = (
        author.next().unwrap_or_default().to_string(),
        author.next().unwrap_or_default().to_string(),
        author.next().unwrap_or_default().to_string(),
    );
    let mut child = Command::new("git")
        .args([
            "commit-tree",
            &format!("{head}^{{tree}}"),
            "-p",
            &format!("{head}^"),
            "-F",
            "-",
        ])
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", name)
        .env("GIT_AUTHOR_EMAIL", email)
        .env("GIT_AUTHOR_DATE", date)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("git commit-tree: {e}"))?;
    if let Some(mut w) = child.stdin.take() {
        w.write_all(message.as_bytes())
            .map_err(|e| format!("git commit-tree: {e}"))?;
    }
    let o = child
        .wait_with_output()
        .map_err(|e| format!("git commit-tree: {e}"))?;
    if !o.status.success() {
        return Err(format!(
            "git commit-tree failed: {}",
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    let new = String::from_utf8_lossy(&o.stdout).trim().to_string();
    git(
        root,
        &["update-ref", "-m", "verify --amend", "HEAD", &new, head],
    )?;
    Ok(())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["base"])?;
    let base = args.value("base").unwrap_or("origin/main").to_string();
    let amend = args.has("amend");
    let Some(block) = verify_in(&repo_root(), &base, args.has("dry-run"), amend, &run_suites)?
    else {
        return Ok(());
    };
    println!("\n{block}\n");
    if amend {
        println!("verify: replaced the Test Plan and its receipt in HEAD's message");
    }
    println!(
        "Then an independent reviewer that sees only the diff, this Test Plan and the stock sources tries to break the change (spec 006 FR17); add its verdict and a link to it on the line after the receipt:\n{REVIEW} change=<the receipt's change> verdict=<PASS|FAIL> reviewer=<its session or artifact>"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicUsize, Ordering};

    fn in_checkout(dir: &str) -> Option<String> {
        std::fs::read_to_string(repo_root().join(dir).join("Cargo.toml"))
            .ok()
            .and_then(|m| package_name(&m))
    }

    /// spec 004 FR67: each touched package requires its `cargo test`, a code file outside every
    /// package the workspace's, the elaborator's, Lake's, slean-ir's, tests/lean's and proofs/'s
    /// files their suites; documentation, even inside a package, requires nothing.
    #[test]
    fn a_change_requires_the_suites_of_what_it_touches() {
        let req = |f: &[&str]| required_suites(f, &in_checkout);
        assert!(req(&["README.md", "engines/slean-kernel/README.md"]).is_empty());
        assert_eq!(
            req(&[
                "engines/slean-kernel/src/lib.rs",
                "engines/slean-kernel/NOTES.md"
            ]),
            vec!["cargo-test:slean-kernel"]
        );
        assert_eq!(
            req(&[
                "ports/slean-lean/src/meta.rs",
                "engines/slean-ir/src/lib.rs"
            ]),
            vec![
                "cargo-test:slean-lean",
                "cargo-test:slean-ir",
                "elab-smoke",
                "executables"
            ]
        );
        assert_eq!(
            req(&["engines/slean-pack/src/lib.rs"]),
            vec!["cargo-test:slean-pack", "lake-smoke"]
        );
        assert_eq!(req(&["Cargo.lock"]), vec![WORKSPACE]);
        assert_eq!(
            req(&[".cargo/config.toml", "engines/slean-kernel/src/lib.rs"]),
            vec![WORKSPACE]
        );
        assert_eq!(req(&["tests/lean/meta/x.lean"]), vec!["slean-tests"]);
        // A package's manifest is read in the change's own tree: a package that tree lacks is a
        // file outside every package.
        assert_eq!(
            required_suites(&["engines/slean-kernel/src/lib.rs"], &|_| None),
            vec![WORKSPACE]
        );
        // The package is the one its manifest names, not its directory.
        assert_eq!(
            required_suites(&["engines/kernel/src/lib.rs"], &|_| Some(
                "slean-kernel".into()
            )),
            vec!["cargo-test:slean-kernel"]
        );
        assert_eq!(
            package_name(
                "[workspace]\nmembers = []\n\n[package]\nversion = \"1\"\nname = \"x-y\"\n"
            ),
            Some("x-y".into())
        );
        assert_eq!(package_name("[workspace]\nname = \"w\"\n"), None);
    }

    /// spec 004 FR67: an oracle run's item count is read from its `checking N items` line, so a
    /// slean-tests filter that selects nothing is caught.
    #[test]
    fn a_filter_that_selects_nothing_is_caught() {
        let report = |ids: &[&str]| {
            serde_json::json!({ "results": ids.iter().map(|i| serde_json::json!({ "id": i })).collect::<Vec<_>>() })
                .to_string()
        };
        let two = vec![
            "tests/lean/a.lean".to_string(),
            "tests/lean/b.lean".to_string(),
        ];
        assert_eq!(
            checked_exactly(&report(&["tests/lean/b.lean", "tests/lean/a.lean"]), &two),
            Ok(2)
        );
        assert!(checked_exactly(&report(&["tests/lean/a.lean"]), &two).is_err());
        assert!(
            checked_exactly(&report(&["tests/lean/a.lean", "tests/lean/c.lean"]), &two).is_err()
        );
        assert!(checked_exactly(&report(&[]), &[]).is_err());
        assert_eq!(checked_exactly(&report(&["tests/lean/a.lean"]), &[]), Ok(1));
        let r = Repo::new();
        r.write("tests/lean/a.lean", "#check 1\n");
        r.write("tests/lean/data.txt", "x\n");
        assert_eq!(
            slean_tests_filters(&r.0, &["tests/lean/a.lean", "tests/lean/gone.lean"]),
            Some(vec!["tests/lean/a.lean".to_string()])
        );
        assert_eq!(slean_tests_filters(&r.0, &["tests/lean/data.txt"]), None);
        // A deleted input a test may read reruns the whole corpus.
        assert_eq!(slean_tests_filters(&r.0, &["tests/lean/gone.txt"]), None);
        assert_eq!(
            slean_tests_filters(&r.0, &["tests/lean/gone.lean"]),
            Some(vec![])
        );
    }

    /// spec 004 FR67: a change id survives a rebase (other line numbers and blobs) and changes with
    /// any edited line, a hunk split, or bytes that are not UTF-8.
    #[test]
    fn a_change_id_survives_a_rebase_and_not_an_edit() {
        let d: &[u8] = b"diff --git a/x.rs b/x.rs\nindex 1..2 100644\n--- a/x.rs\n+++ b/x.rs\n@@ -10,0 +11 @@ fn f\n+    g();\n";
        let rebased: &[u8] = b"diff --git a/x.rs b/x.rs\nindex 3..4 100644\n--- a/x.rs\n+++ b/x.rs\n@@ -40,0 +41 @@ fn other\n+    g();\n";
        let edited = String::from_utf8_lossy(d).replace("g();", "h();");
        let regrouped: &[u8] = b"diff --git a/x.rs b/x.rs\nindex 1..2 100644\n--- a/x.rs\n+++ b/x.rs\n@@ -10,0 +11 @@ fn f\n+    g();\n@@ -12,0 +14 @@ fn f\n+    g();\n";
        assert_eq!(id_of_diff(d), id_of_diff(rebased));
        assert_ne!(id_of_diff(d), id_of_diff(edited.as_bytes()));
        assert_ne!(id_of_diff(d), id_of_diff(regrouped));
        assert_ne!(
            id_of_diff(b"+\xff\xfe\n"),
            id_of_diff(b"+\xfe\xff\n"),
            "bytes that are not UTF-8 are hashed as they are"
        );
    }

    /// spec 004 FR67, spec 006 FR17: a change passes with a matching receipt covering its suites, a
    /// Test Plan and a matching review naming its reviewer; each missing or stale piece is named,
    /// without the expected id; trailers count only in the message's last paragraph.
    #[test]
    fn a_change_needs_its_receipt_plan_and_review() {
        let req = vec!["cargo-test:slean-kernel".to_string()];
        let good = "fix x\n\nTest Plan:\n- cargo test -p slean-kernel: PASS\n\nTest-Receipt: change=abc suites=cargo-test:slean-kernel status=PASS\nAdversarial-Review: change=abc verdict=PASS reviewer=s1\n";
        assert!(trailer_problems(good, "abc", &req).is_empty());
        let stale = trailer_problems(good, "abd", &req);
        assert_eq!(stale.len(), 2);
        assert!(stale.iter().all(|p| !p.contains("abd")), "{stale:?}");
        let partial = good.replace("suites=cargo-test:slean-kernel", "suites=elab-smoke");
        assert_eq!(trailer_problems(&partial, "abc", &req).len(), 1);
        let anonymous = good.replace(" reviewer=s1", "");
        assert_eq!(trailer_problems(&anonymous, "abc", &req).len(), 1);
        let placeholder = good.replace("verdict=PASS", "verdict=<PASS|FAIL>");
        assert_eq!(trailer_problems(&placeholder, "abc", &req).len(), 1);
        assert_eq!(trailer_problems("fix x\n", "abc", &req).len(), 3);
        let quoted = "fix x: the format is\nTest-Receipt: change=abc suites=cargo-test:slean-kernel status=PASS\n\nmore prose\n";
        assert!(trailer(quoted, RECEIPT).is_none());
    }

    /// spec 004 FR67: `--amend` replaces only the block `verify` wrote; a hand-written plan, other
    /// trailers and prose stay.
    #[test]
    fn amending_keeps_what_the_agent_wrote() {
        let written = "fix x\n\nTest Plan:\n- ran it by hand on Mathlib\n- watched the logs\n\nCo-authored-by: someone\n\nTest Plan:\n- `cargo test -p slean-kernel`: PASS\n\nTest-Receipt: change=abc suites=cargo-test:slean-kernel status=PASS\nAdversarial-Review: change=abc verdict=PASS reviewer=s1\n";
        assert_eq!(
            without_receipt(written),
            "fix x\n\nTest Plan:\n- ran it by hand on Mathlib\n- watched the logs\n\nCo-authored-by: someone"
        );
        let hand_only = "fix x\n\nTest Plan:\n- ran it by hand\n\nReviewed-by: someone";
        assert_eq!(without_receipt(hand_only), hand_only);
    }

    static N: AtomicUsize = AtomicUsize::new(0);

    /// A scratch git repository for the fixture tests.
    struct Repo(PathBuf);

    impl Repo {
        fn new() -> Repo {
            let dir = std::env::temp_dir().join(format!(
                "slean-verify-test-{}-{}",
                std::process::id(),
                N.fetch_add(1, Ordering::SeqCst)
            ));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            let r = Repo(dir);
            r.git(&["init", "-q", "-b", "main"]);
            r.git(&["config", "user.name", "t"]);
            r.git(&["config", "user.email", "t@example.com"]);
            r.write(
                "engines/slean-kernel/Cargo.toml",
                "[package]\nname = \"slean-kernel\"\n",
            );
            r.write("engines/slean-kernel/src/lib.rs", "fn a() {}\n");
            r.write("README.md", "# r\n");
            r.commit("base");
            r
        }
        fn git(&self, args: &[&str]) -> String {
            git(&self.0, args).unwrap()
        }
        fn head(&self) -> String {
            self.git(&["rev-parse", "HEAD"]).trim().to_string()
        }
        fn write(&self, path: &str, text: &str) {
            let p = self.0.join(path);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, text).unwrap();
        }
        fn commit(&self, message: &str) -> String {
            self.git(&["add", "-A"]);
            self.git(&["commit", "-q", "-m", message]);
            self.head()
        }
        /// Verifies HEAD's change with a runner that runs nothing, amending its message, then adds
        /// the review line unless a review of this change is there already.
        fn verify(&self, base: &str) -> Result<Option<String>, String> {
            let ran: Runner =
                &|_, suites, _| Ok(suites.iter().map(|s| format!("- {s}: PASS")).collect());
            let block = verify_in(&self.0, base, false, true, ran)?;
            if block.is_some() {
                let message = self.git(&["log", "-1", "--format=%B"]);
                let id = trailer(&message, RECEIPT)
                    .and_then(|f| field(&f, "change").map(str::to_string))
                    .unwrap();
                if trailer(&message, REVIEW).is_none() {
                    let m = format!(
                        "{}\n{REVIEW} change={id} verdict=PASS reviewer=t\n",
                        message.trim_end()
                    );
                    self.git(&[
                        "commit",
                        "-q",
                        "--amend",
                        "--only",
                        "--cleanup=verbatim",
                        "-m",
                        &m,
                    ]);
                }
            }
            Ok(block)
        }
    }

    impl Drop for Repo {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// spec 004 FR67: a lander union of a verified change, a documentation branch and another
    /// verified change passes, the documentation joining no one's change; a branch with two
    /// receipts passes; editing code after its receipt is caught; re-verifying replaces the block
    /// once.
    #[test]
    fn a_union_is_cut_into_its_changes() {
        let r = Repo::new();
        let base = r.head();
        r.write("engines/slean-kernel/src/lib.rs", "fn a() {}\nfn b() {}\n");
        r.commit("a");
        r.verify(&base).unwrap().unwrap();
        let a = r.head();
        r.write("README.md", "# r\nmore\n");
        let docs = r.commit("docs");
        r.write(
            "engines/slean-kernel/src/lib.rs",
            "fn a() {}\nfn b() {}\nfn c() {}\n",
        );
        r.commit("c");
        r.verify(&base).unwrap().unwrap();
        let c = r.head();
        let checked = check(&r.0, &base).unwrap();
        assert_eq!(checked.changes, 2);
        assert!(checked.problems.is_empty(), "{:?}", checked.problems);
        assert_eq!(
            segments(&r.0, &base).unwrap(),
            vec![
                Segment {
                    from: base.clone(),
                    to: a
                },
                Segment { from: docs, to: c },
            ]
        );
        // Re-verifying replaces the block, once, and keeps the review of this same change.
        r.verify(&base).unwrap().unwrap();
        let message = r.git(&["log", "-1", "--format=%B"]);
        assert_eq!(message.matches(RECEIPT).count(), 1, "{message}");
        assert_eq!(message.matches(PLAN).count(), 1, "{message}");
        assert_eq!(message.matches(REVIEW).count(), 1, "{message}");
        assert!(check(&r.0, &base).unwrap().problems.is_empty());
        r.write(
            "engines/slean-kernel/src/lib.rs",
            "fn a() {}\nfn b() {}\nfn c2() {}\n",
        );
        r.commit("unverified edit");
        let checked = check(&r.0, &base).unwrap();
        assert_eq!(checked.problems.len(), 3, "{:?}", checked.problems);
        // A later commit verified alone folds the unverified one in: its problems name both.
        let edit = r.head();
        r.write(
            "engines/slean-kernel/src/lib.rs",
            "fn a() {}\nfn b() {}\nfn c2() {}\nfn d() {}\n",
        );
        r.commit("verified alone");
        r.verify(&edit).unwrap().unwrap();
        let checked = check(&r.0, &base).unwrap();
        assert!(
            !checked.problems.is_empty()
                && checked
                    .problems
                    .iter()
                    .all(|p| p.contains("this change spans 2 commits")),
            "{:?}",
            checked.problems
        );
    }

    /// spec 004 FR67: a branch behind main is cut from its merge base, so main's newer commits are
    /// not part of its change; a merge commit is refused.
    #[test]
    fn a_branch_behind_main_is_its_own_change() {
        let r = Repo::new();
        let base = r.head();
        r.git(&["checkout", "-q", "-b", "work"]);
        r.write("engines/slean-kernel/src/lib.rs", "fn a() {}\nfn b() {}\n");
        r.commit("work");
        r.verify(&base).unwrap().unwrap();
        r.git(&["checkout", "-q", "main"]);
        r.write("engines/slean-kernel/src/other.rs", "fn z() {}\n");
        r.commit("main moved");
        r.git(&["checkout", "-q", "work"]);
        let checked = check(&r.0, "main").unwrap();
        assert_eq!(checked.changes, 1);
        assert!(checked.problems.is_empty(), "{:?}", checked.problems);
        r.git(&["merge", "-q", "--no-edit", "main"]);
        r.git(&["checkout", "-q", "main"]);
        r.write("engines/slean-kernel/src/third.rs", "fn y() {}\n");
        r.commit("main moved again");
        r.git(&["checkout", "-q", "work"]);
        let refused = check(&r.0, "main").err().unwrap_or_default();
        assert!(refused.contains("a merge commit"), "{refused}");
    }

    /// spec 004 FR67: a renamed file counts at both paths whatever `diff.renames` says: a move
    /// between packages requires both packages' tests, and a move of code to a documentation path
    /// is a change of code.
    #[test]
    fn a_rename_counts_at_both_paths() {
        let r = Repo::new();
        r.write(
            "engines/slean-other/Cargo.toml",
            "[package]\nname = \"slean-other\"\n",
        );
        r.write("engines/slean-other/src/lib.rs", "fn o() {}\n");
        r.write(
            "engines/slean-kernel/src/moved.rs",
            "fn moved() {}\nfn more() {}\n",
        );
        r.commit("packages");
        r.git(&["config", "diff.renames", "copies"]);
        let base = r.head();
        r.git(&[
            "mv",
            "engines/slean-kernel/src/moved.rs",
            "engines/slean-other/src/moved.rs",
        ]);
        r.commit("move between packages");
        let files = files_changed(&r.0, &base, "HEAD").unwrap();
        let files: Vec<&str> = files.iter().map(String::as_str).collect();
        assert_eq!(
            required_at(&r.0, "HEAD", &files),
            vec!["cargo-test:slean-kernel", "cargo-test:slean-other"]
        );
        let moved = r.head();
        std::fs::create_dir_all(r.0.join("specs")).unwrap();
        r.git(&["mv", "engines/slean-other/src/moved.rs", "specs/moved.md"]);
        r.commit("code to a documentation path");
        assert!(change_id(&r.0, &moved, "HEAD").unwrap().is_some());
    }

    /// spec 004 FR67: `--amend` writes the message as given, whatever the repository's
    /// `commit.cleanup` or hooks (a `#` line stays), keeps the author, and leaves a receipt
    /// `check()` accepts.
    #[test]
    fn amending_writes_the_message_as_given() {
        let r = Repo::new();
        let base = r.head();
        r.write("engines/slean-kernel/src/lib.rs", "fn a() {}\nfn b() {}\n");
        r.git(&["add", "-A"]);
        r.git(&[
            "-c",
            "user.name=Someone Else",
            "commit",
            "-q",
            "--date=1700000000 +0530",
            "-m",
            "fix x\n\n# Heading kept\nbody",
        ]);
        r.git(&["config", "commit.cleanup", "strip"]);
        r.verify(&base).unwrap().unwrap();
        let message = r.git(&["log", "-1", "--format=%B"]);
        assert!(message.contains("# Heading kept"), "{message}");
        assert_eq!(r.git(&["log", "-1", "--format=%an"]).trim(), "Someone Else");
        assert_eq!(
            r.git(&["log", "-1", "--date=raw", "--format=%ad"]).trim(),
            "1700000000 +0530"
        );
        assert!(check(&r.0, &base).unwrap().problems.is_empty());
    }

    /// spec 004 FR67: `verify` refuses a tree that differs from HEAD (an untracked or staged file),
    /// since the receipt certifies HEAD.
    #[test]
    fn verify_refuses_a_dirty_tree() {
        let r = Repo::new();
        let base = r.head();
        r.write("engines/slean-kernel/src/lib.rs", "fn a() {}\nfn b() {}\n");
        r.commit("a");
        r.write("engines/slean-kernel/src/new.rs", "fn n() {}\n");
        let untracked = r.verify(&base).err().unwrap_or_default();
        assert!(untracked.contains("differs from HEAD"), "{untracked}");
        r.git(&["add", "engines/slean-kernel/src/new.rs"]);
        let staged = r.verify(&base).err().unwrap_or_default();
        assert!(staged.contains("differs from HEAD"), "{staged}");
        r.git(&["reset", "-q", "engines/slean-kernel/src/new.rs"]);
        std::fs::remove_file(r.0.join("engines/slean-kernel/src/new.rs")).unwrap();
        // A file git was told to stop looking at is refused too.
        r.write(
            "engines/slean-kernel/src/lib.rs",
            "fn a() {}\nfn b() {}\nfn hidden() {}\n",
        );
        r.git(&[
            "update-index",
            "--assume-unchanged",
            "engines/slean-kernel/src/lib.rs",
        ]);
        let hidden = r.verify(&base).err().unwrap_or_default();
        assert!(hidden.contains("hides 1 file(s)"), "{hidden}");
        r.git(&[
            "update-index",
            "--no-assume-unchanged",
            "engines/slean-kernel/src/lib.rs",
        ]);
        r.git(&["checkout", "-q", "--", "engines/slean-kernel/src/lib.rs"]);
        assert!(r.verify(&base).unwrap().is_some());
        assert!(check(&r.0, &base).unwrap().problems.is_empty());
    }

    /// spec 004 FR67: a change id is the same whatever the machine's git configuration or
    /// environment, and a binary file's change moves it.
    #[test]
    fn a_change_id_ignores_git_configuration_and_sees_binaries() {
        let r = Repo::new();
        let base = r.head();
        r.write(
            "engines/slean-kernel/src/lib.rs",
            "fn a() {}\n\nfn b() {\n    x();\n}\n",
        );
        std::fs::write(r.0.join("engines/slean-kernel/data.bin"), [0u8, 1, 2, 255]).unwrap();
        std::fs::write(r.0.join("engines/slean-kernel/data2.bin"), [0u8, 9, 9, 255]).unwrap();
        r.write("engines/slean-kernel/src/[x].rs", "fn glob() {}\n");
        r.write("engines/slean-kernel/src/\u{e9} x\"q.rs", "fn odd() {}\n");
        r.commit("change");
        let id = change_id(&r.0, &base, "HEAD").unwrap();
        for (k, v) in [
            ("diff.noprefix", "true"),
            ("diff.mnemonicPrefix", "true"),
            ("diff.algorithm", "histogram"),
            ("diff.interHunkContext", "8"),
            ("core.quotePath", "false"),
            ("core.bigFileThreshold", "1"),
            ("core.compression", "9"),
            ("core.loosecompression", "0"),
            ("diff.srcPrefix", "x/"),
            ("diff.dstPrefix", "y/"),
            ("diff.orderFile", "/dev/null"),
            ("diff.indentHeuristic", "false"),
            ("diff.default.binary", "true"),
            ("diff.default.xfuncname", "^x"),
            ("core.abbrev", "12"),
        ] {
            r.git(&["config", k, v]);
        }
        assert_eq!(change_id(&r.0, &base, "HEAD").unwrap(), id);
        std::fs::write(r.0.join("engines/slean-kernel/data.bin"), [0u8, 1, 3, 255]).unwrap();
        r.git(&["commit", "-q", "-a", "--amend", "--no-edit"]);
        assert_ne!(change_id(&r.0, &base, "HEAD").unwrap(), id);
    }
}
