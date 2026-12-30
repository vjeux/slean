//! The release gate (spec 035 DEC-19, FR34–FR37): what must hold before `release cut` starts a
//! release's builds and before `release publish` creates or publishes its GitHub release.
//!
//! - FR34: the gate workflow (`release-gate.yml`) passed on the release's Linux archive, at the
//!   release's commit: Lean's tests with no unexplained failure, the adversarial soundness corpus
//!   against stock Lean, stock Lean's `leanchecker` on the archive's library, stock Lean's exports in it (FR10), a `lake build` in
//!   which some modules end in the middle ([`crate::errors_alone`]), what the training left as slow as it was, or made slower
//!   (`xtask op-bench --untrained`), and what got slower since the release before (`xtask op-bench --older`, `small-modules-over-mathlib --many`).
//!   `release gate` runs each check and writes its verdict; `--merge` joins the
//!   gate jobs' verdicts into the one `release publish --finalize` reads.
//! - FR35: every soundness fix on main is on the release's commit, or marked inapplicable there.
//! - FR36: the release notes claim only issues the release's commit fixes.
//!
//! FR37 is the other half: GitHub runs these release workflows and nothing else, so no general
//! CI run is asked for here. The sweep and the whole runs are the behaviour evidence.

use crate::release::{gh, git, parse_archive_name};
use crate::util::{self, Args};
use serde::{Deserialize, Serialize};
use slean_base::names::Name;
use slean_base::part::Part;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

pub const USAGE: &str = "  release gate ARCHIVE [--checks stock-leanchecker,stock-exports,soundness-corpus,errors-alone,own-files,training,older-operations,older-modules,lean-tests]
               [--shard I/N] [--stock DIR] [--untrained DIR] [--older DIR] [--mathlib DIR] [--out DIR]
  release gate --merge DIR --tag TAG --commit SHA [--out DIR]
      spec 035 FR34: the release gate's checks, each verdict written as OUT/<name>.json (OUT:
      target/slean-gate). ARCHIVE (a Linux release archive) is unpacked and checked: stock Lean's leanchecker accepts every module
      of its core.slean written as .olean files (stock-leanchecker), its libleanshared exports
      what stock Lean's does (stock-exports: `xtask stock-exports`), the adversarial soundness
      corpus matches stock Lean (soundness-corpus: `oracle soundness-corpus`), a module that ends in
      the middle fails alone (errors-alone: `cargo xtask errors-alone`), no file that slean leaves holds
      addresses (own-files: `cargo xtask own-files-check`), nothing that the training didn't run is slower than in a build without one
      (training: `cargo xtask op-bench --untrained`, beside --untrained DIR, by default target/slean-ordinary, which is built where it
      isn't there), no operation got much slower since slean's release before (older-operations: `cargo xtask op-bench --older`), nor did
      a build of 1,000 small modules over Mathlib, nor of 3,000 that `import Lean` alone, with all processors (older-modules:
      `small-modules-over-mathlib --many`, over
      --mathlib DIR, by default the oracle's), both beside that release for the same Lean as it's published, --older DIR, by default
      downloaded, or taken from the directory with its archive that SLEAN_RELEASE_BEFORE names; and Lean's tests
      pass or decline only for a standing or documented reason (lean-tests: `oracle lean-tests
      --strict`, --shard I/N for one part). --stock DIR names stock Lean of the
      archive's version (default: elan's, installed if missing). --merge joins the verdicts in DIR
      into OUT/slean-gate-TAG.json and fails unless every check ran at SHA and passed: the verdict
      `release publish --finalize` requires (release-gate.yml uploads it as an artifact). A check that is wrong by what it holds itself
      runs again in a checkout of the commit above the release's that corrects it, which its line in the verdict names.
";

/// spec 035 FR34: the checks of an archive (`release gate ARCHIVE`), in the order they run: a release's verdict must hold
/// every one, passed.
pub const CHECKS: [&str; 9] = [
    "stock-leanchecker",
    "stock-exports",
    "soundness-corpus",
    "errors-alone",
    "own-files",
    "training",
    "older-operations",
    "older-modules",
    "lean-tests",
];

/// The gate workflow, which `release publish --finalize` finds by its runs' names.
pub const WORKFLOW: &str = "release-gate.yml";

/// One check's outcome.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Check {
    pub name: String,
    pub ok: bool,
    pub seconds: u64,
    pub detail: String,
    /// The commit whose check it was, where that isn't the archive's: one above it, which corrects a check and has the same programs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub at: Option<String>,
}

/// A gate job's checks of a release's commit (spec 035 FR34).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Verdict {
    pub tag: String,
    pub commit: String,
    /// The SHA-256 of the archive the checks ran on. The crates' tests have none: they run on the
    /// commit's sources.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub archive: Option<String>,
    pub checks: Vec<Check>,
}

/// The name of the merged verdict's file (without `.json`) and of its artifact.
pub fn verdict_name(tag: &str) -> String {
    format!("slean-gate-{tag}")
}

/// The name of the gate workflow's run for `tag` at `commit` (release-gate.yml's `run-name`).
pub fn run_name(tag: &str, commit: &str) -> String {
    format!("gate {tag} at {commit}")
}

/// spec 035 FR34: whether `v` lets `tag` be published at `commit`: it names them, and each of
/// `required` ran and passed, every time that it ran: a check that failed and then passed has a
/// failure that somebody has to explain, and to delete.
pub fn verdict_holds(
    v: &Verdict,
    tag: &str,
    commit: &str,
    required: &[&str],
) -> Result<(), String> {
    if v.tag != tag {
        return Err(format!("the gate's verdict is {}'s, not {tag}'s", v.tag));
    }
    if v.commit != commit {
        return Err(format!(
            "the gate checked {}, not {tag}'s commit {commit}",
            v.commit
        ));
    }
    for r in required {
        let mut runs = v.checks.iter().filter(|c| c.name == *r).peekable();
        if runs.peek().is_none() {
            return Err(format!("the gate did not run {r} at {commit}"));
        }
        if let Some(c) = runs.find(|c| !c.ok) {
            return Err(format!("the gate's {r} failed at {commit}: {}", c.detail));
        }
    }
    if v.archive.is_none() {
        return Err("the gate's verdict does not say which archive it checked".into());
    }
    Ok(())
}

/// spec 035 FR34: whether `v`'s checks ran on the release's own Linux archive, whose SHA-256 is
/// `ships`, and not on another build of the same commit.
pub fn checked_what_ships(v: &Verdict, ships: &str) -> Result<(), String> {
    match v.archive.as_deref() {
        Some(a) if a == ships => Ok(()),
        a => Err(format!(
            "the gate checked {}, and the release's Linux archive is sha256:{ships}",
            a.map_or("no archive that it names".into(), |a| format!("sha256:{a}"))
        )),
    }
}

/// spec 035 FR34: the gate jobs' verdicts joined into one for `tag` at `commit`: every check of
/// each (a verdict of another tag or commit fails it, and so do checks of two archives, or of one
/// that isn't named), and Lean's tests' parts (`lean-tests I/N`) as one `lean-tests` check, passed
/// when every part of the split ran and passed.
pub fn merge(tag: &str, commit: &str, parts: &[Verdict]) -> Verdict {
    let mut checks: Vec<Check> = Vec::new();
    let mut shards: BTreeMap<u32, Check> = BTreeMap::new();
    let mut total: Option<u32> = None;
    let mut problems = Vec::new();
    let mut archives: BTreeSet<&str> = BTreeSet::new();
    for p in parts {
        if p.tag != tag || p.commit != commit {
            problems.push(format!("a verdict of {} at {}", p.tag, p.commit));
            continue;
        }
        archives.extend(p.archive.as_deref());
        if p.archive.is_none()
            && let Some(c) = p.checks.first()
        {
            problems.push(format!("{} does not say which archive it checked", c.name));
        }
        for c in &p.checks {
            match parse_shard(&c.name) {
                Some((i, n)) => {
                    if total.is_some_and(|t| t != n) {
                        problems.push(format!("parts of {n} and of {} splits", total.unwrap()));
                    }
                    total = Some(n);
                    // (of a part that ran twice, the run that failed)
                    if shards.get(&i).is_none_or(|before| before.ok) {
                        shards.insert(i, c.clone());
                    }
                }
                None => checks.push(c.clone()),
            }
        }
    }
    if let Some(n) = total {
        let missing: Vec<String> = (1..=n)
            .filter(|i| !shards.contains_key(i))
            .map(|i| format!("{i}/{n}"))
            .collect();
        let failed: Vec<String> = shards
            .values()
            .filter(|c| !c.ok)
            .map(|c| format!("{}: {}", c.name, c.detail))
            .collect();
        let ok = missing.is_empty() && failed.is_empty() && problems.is_empty();
        let mut detail = if ok {
            format!("{n} part(s) passed")
        } else {
            String::new()
        };
        if !missing.is_empty() {
            detail.push_str(&format!("part(s) {} did not run; ", missing.join(", ")));
        }
        detail.push_str(&failed.join("; "));
        // (a check for each commit whose part it was, so that each of them is looked at)
        let mut ats: BTreeSet<Option<String>> = shards.values().map(|c| c.at.clone()).collect();
        if ats.is_empty() {
            ats.insert(None);
        }
        checks.extend(ats.into_iter().map(|at| Check {
            name: "lean-tests".into(),
            ok,
            seconds: shards.values().map(|c| c.seconds).max().unwrap_or(0),
            detail: detail.trim_end_matches("; ").to_string(),
            at,
        }));
    }
    if archives.len() > 1 {
        let all: Vec<&str> = archives.iter().copied().collect();
        problems.push(format!("checks of different archives: {}", all.join(", ")));
    }
    if !problems.is_empty() {
        for c in &mut checks {
            c.ok = false;
        }
        checks.push(Check {
            name: "verdicts".into(),
            ok: false,
            seconds: 0,
            detail: problems.join("; "),
            at: None,
        });
    }
    Verdict {
        tag: tag.into(),
        commit: commit.into(),
        archive: match archives.len() {
            1 => archives.first().map(|a| a.to_string()),
            _ => None,
        },
        checks,
    }
}

/// spec 035 FR34: the commit that an unpacked archive's manifest (`slean-release.json`) says it was built at, if it's `tag`'s: `commit`, which
/// is checked out, or one below it with the same programs (`is_below`), as where a check that was wrong by what it holds itself is corrected
/// above a release.
pub fn archive_is(
    manifest: &str,
    tag: &str,
    commit: &str,
    is_below: impl Fn(&str) -> bool,
) -> Result<String, String> {
    let m: serde_json::Value =
        serde_json::from_str(manifest).map_err(|e| format!("slean-release.json: {e}"))?;
    let (t, c) = (m["tag"].as_str(), m["commit"].as_str());
    match c {
        Some(c) if t == Some(tag) && (c == commit || is_below(c)) => Ok(c.to_string()),
        _ => Err(format!(
            "the archive is {} built at {}, not {tag} at {commit} nor at a commit below it with the same programs: the gate checks the \
             archive of the commit it checks out",
            t.unwrap_or("an archive of no tag"),
            c.unwrap_or("no commit")
        )),
    }
}

/// spec 035 FR34: of a verdict on `commit`, a line for each commit above it whose checks some of it goes by, with the files that differ; an
/// error where one of them isn't above it or has other programs (`same_programs`).
fn corrected_above(
    v: &Verdict,
    same_programs: impl Fn(&str) -> Option<Vec<String>>,
) -> Result<Vec<String>, String> {
    let ats: BTreeSet<&String> = v.checks.iter().filter_map(|c| c.at.as_ref()).collect();
    let line = |at: &String| {
        let of = v.checks.iter().filter(|c| c.at.as_ref() == Some(at));
        let names: Vec<&str> = of.map(|c| &*c.name).collect();
        let files = same_programs(at).ok_or_else(|| {
            format!(
                "the gate's {} ran at {at}, which isn't above {} with the same programs",
                names.join(", "),
                v.commit
            )
        })?;
        Ok(format!(
            "the gate's {}: passed at {at}, which has the same programs and other files: {}",
            names.join(", "),
            files.join(", ")
        ))
    };
    ats.into_iter().map(line).collect()
}

/// `lean-tests 2/4` → `(2, 4)`.
fn parse_shard(name: &str) -> Option<(u32, u32)> {
    let (i, n) = name.strip_prefix("lean-tests ")?.split_once('/')?;
    let (i, n) = (i.parse().ok()?, n.parse().ok()?);
    (1..=n).contains(&i).then_some((i, n))
}

/// The trailer a soundness fix's commit carries on main (spec 035 FR35): `Soundness-Fix: #12`;
/// `Soundness-Fix: none` says a kernel bug fix is not one (`cargo xtask pre-push` asks every bug fix
/// of the kernel crates for one or the other).
pub const TRAILER: &str = "Soundness-Fix:";

/// The id of a [`TRAILER`] that names no soundness fix.
pub const NO_FIX: &str = "none";

/// The trailer that marks a soundness fix inapplicable to a version branch, with why.
pub const INAPPLICABLE: &str = "Soundness-Fix-Inapplicable:";

/// The trailer that says of a soundness fix of main that this release goes without it: its id, and what the release's
/// notes tell the users about it, word for word.
pub const LATER: &str = "Soundness-Fix-Later:";

/// The words of a release-notes line about an issue the release does not fix (spec 035 FR36).
pub const NOT_FIXED: &str = "not fixed in this release";

/// spec 035 FR35: the soundness fixes main held before the trailer existed (soundness-redteam's
/// list, Dec 21: a GitHub issue, else a key), by the subjects of the commits that make each (a
/// version branch's cherry-pick keeps them). A fix is on a branch whose history holds every one
/// of its subjects.
pub const SEEDED: &[(&str, &str)] = &[
    (
        "S-arg-masks",
        "slean-kernel (spec 014 FR17, FR20): isolate overlay and own arg_masks from cross-session cache",
    ),
    (
        "S-meta-nat-bounds",
        "slean-meta-arena (spec 027 FR20, FR27): fix Nat.shiftLeft zero/large shift false rejections and Nat.pow/Int.pow u32 truncation and hang",
    ),
    (
        "#9",
        "slean-kernel (spec 014 FR20, FR23): reject overlay NameIds and LevelsIds as ClosedValues keys",
    ),
    (
        "S-exprid-none",
        "slean-kernel (spec 014 FR20): reject ExprId::NONE in declaration types and values without panicking",
    ),
    (
        "S-pack-bounds",
        "slean-pack, slean-frontend (spec 017 FR51): validate term table indices in pack constant, value, and list rows",
    ),
    (
        "#10",
        "slean-kernel (spec 014 FR20): fix premature Pi binder close in type_of and nested Prop aux recursor large-elim check",
    ),
    (
        "#11",
        "slean-kernel (spec 014 FR20): fix premature Pi binder close in type_of and nested Prop aux recursor large-elim check",
    ),
    (
        "#13",
        "slean-kernel-lean, slean-kernel (spec 014 FR20, FR23, FR41): isolate speculative ClosedValues, block SpecEnv overwrites, and fix ANONYMOUS_STAND_IN prefix stripping",
    ),
    (
        "#14",
        "slean-kernel-lean, slean-kernel (spec 014 FR20, FR23, FR41): isolate speculative ClosedValues, block SpecEnv overwrites, and fix ANONYMOUS_STAND_IN prefix stripping",
    ),
    (
        "#4",
        "slean-kernel (spec 014 FR15, FR42): fix BlockTc::whnf MData/eta order, anonymous placeholder missed-lookup decline, and unused-arg Nat.pow refusal",
    ),
    (
        "#16",
        "slean-kernel (spec 014 FR15, FR42): fix BlockTc::whnf MData/eta order, anonymous placeholder missed-lookup decline, and unused-arg Nat.pow refusal",
    ),
    (
        "#17",
        "slean-kernel (spec 014 FR15, FR42): fix BlockTc::whnf MData/eta order, anonymous placeholder missed-lookup decline, and unused-arg Nat.pow refusal",
    ),
    (
        "#18",
        "slean-kernel (spec 014 FR15, FR42): fix BlockTc::whnf MData/eta order, anonymous placeholder missed-lookup decline, and unused-arg Nat.pow refusal",
    ),
    (
        "#6",
        "slean-meta-arena, slean-lean (spec 027 FR20): refuse oversized Nat.shiftLeft shifts cleanly instead of recursively unfolding",
    ),
    (
        "S-compile-kernel",
        "slean-kernel (spec 014 FR20, FR23, DEC-13): enforce base-store cache keys, scoped binder variables, and structural large-elim at compile time",
    ),
    (
        "S-compile-bridge",
        "slean-kernel-lean, slean-lean (spec 014 FR15, FR20, FR23, FR41): compile-time speculative cache isolation and collision-free NUL-escaping Name bijection",
    ),
    (
        "#24",
        "slean-kernel (spec 014 FR20): validate universe-level arity in Vk::mk_sub before subst_level",
    ),
    (
        "#19",
        "slean-kernel-lean (spec 014 FR15, FR20, FR31, FR41): stop swallowing rejections via synthetic_sorry and validate speculative environment/imported-const identities",
    ),
    (
        "#20",
        "slean-kernel-lean (spec 014 FR15, FR20, FR31, FR41): stop swallowing rejections via synthetic_sorry and validate speculative environment/imported-const identities",
    ),
    (
        "#28",
        "slean-kernel (spec 014 FR20): forbid Query mode from writing Memo::checked",
    ),
    (
        "#26",
        "slean-kernel, slean-kernel-lean (spec 014 FR15, FR20): syntactic MData-preserving BlockTc::whnf and MData-exact expr_eqv/KvTable",
    ),
    (
        "#27",
        "slean-kernel, slean-kernel-lean (spec 014 FR15, FR20): syntactic MData-preserving BlockTc::whnf and MData-exact expr_eqv/KvTable",
    ),
    (
        "F6",
        "slean-kernel, slean-kernel-lean (spec 014 FR15, FR20): syntactic MData-preserving BlockTc::whnf and MData-exact expr_eqv/KvTable",
    ),
];

/// A commit as the gate reads it: its subject and the rest of its message.
#[derive(Clone, Debug, PartialEq)]
pub struct Commit {
    pub subject: String,
    pub body: String,
}

/// `git log`'s format for [`parse_log`].
pub const LOG_FORMAT: &str = "--format=%s%x1f%b%x1e";

/// The commits of `git log` [`LOG_FORMAT`] output.
pub fn parse_log(text: &str) -> Vec<Commit> {
    text.split('\x1e')
        .filter_map(|r| {
            let (subject, body) = r.trim_start_matches(['\n', '\r']).split_once('\x1f')?;
            Some(Commit {
                subject: subject.to_string(),
                body: body.to_string(),
            })
        })
        .collect()
}

/// The ids of the commit's `key` trailers (`Soundness-Fix: #12` → `#12`).
fn trailer_ids<'a>(c: &'a Commit, key: &'a str) -> impl Iterator<Item = &'a str> + 'a {
    ids_in(&c.body, key)
}

fn ids_in<'a>(message: &'a str, key: &'a str) -> impl Iterator<Item = &'a str> + 'a {
    message
        .lines()
        .filter_map(move |l| l.trim().strip_prefix(key))
        .filter_map(|rest| rest.split_whitespace().next())
}

/// spec 035 FR35: the soundness fixes main holds: its commits' trailers, and the seeded ones.
pub fn soundness_fixes(main: &[Commit]) -> BTreeSet<String> {
    let mut ids: BTreeSet<String> = SEEDED.iter().map(|(id, _)| id.to_string()).collect();
    for c in main {
        ids.extend(
            trailer_ids(c, TRAILER)
                .filter(|id| *id != NO_FIX)
                .map(String::from),
        );
    }
    ids
}

/// spec 035 FR35: whether `history` (a release commit and its ancestors) holds the soundness fix
/// `id`: a commit with its trailer, a commit marking it inapplicable or saying that it comes later
/// ([`untold`]), or for a seeded fix every commit making it.
pub fn holds_fix(history: &[Commit], id: &str) -> bool {
    let trailer = |key| history.iter().any(|c| trailer_ids(c, key).any(|i| i == id));
    if trailer(TRAILER) || trailer(INAPPLICABLE) || trailer(LATER) {
        return true;
    }
    let subjects: Vec<&str> = SEEDED
        .iter()
        .filter(|(i, _)| *i == id)
        .map(|(_, s)| *s)
        .collect();
    !subjects.is_empty()
        && subjects
            .iter()
            .all(|s| history.iter().any(|c| c.subject == *s))
}

/// spec 035 FR35: main's soundness fixes `history` lacks.
pub fn missing_fixes(main: &[Commit], history: &[Commit]) -> Vec<String> {
    soundness_fixes(main)
        .into_iter()
        .filter(|id| !holds_fix(history, id))
        .collect()
}

/// The issue references (`#12`) of `text`: `#` and digits, not inside a word or an HTML entity.
pub fn issue_refs(text: &str) -> Vec<String> {
    let b = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'#' && (i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'&')) {
            let digits = b[i + 1..].iter().take_while(|c| c.is_ascii_digit()).count();
            let end = i + 1 + digits;
            if digits > 0 && b.get(end).is_none_or(|c| !c.is_ascii_alphanumeric()) {
                out.push(text[i..end].to_string());
            }
            i = end.max(i + 1);
        } else {
            i += 1;
        }
    }
    out
}

/// spec 035 FR36: the issues release notes `notes` name that `history` (the release commit and
/// its ancestors) does not back: a soundness fix of main ([`soundness_fixes`]) it does not hold,
/// or another issue none of its commits names. A line that says the issue is [`NOT_FIXED`] claims
/// nothing.
pub fn unbacked_issues(notes: &str, main: &[Commit], history: &[Commit]) -> Vec<String> {
    let fixes = soundness_fixes(main);
    let named: BTreeSet<String> = history
        .iter()
        .flat_map(|c| {
            issue_refs(&c.subject)
                .into_iter()
                .chain(issue_refs(&c.body))
        })
        .collect();
    let mut out = BTreeSet::new();
    for line in notes.lines() {
        if line.to_lowercase().contains(NOT_FIXED) {
            continue;
        }
        for r in issue_refs(line) {
            let backed = if fixes.contains(&r) {
                holds_fix(history, &r)
            } else {
                named.contains(&r)
            };
            if !backed {
                out.insert(r);
            }
        }
    }
    out.into_iter().collect()
}

/// spec 035 FR35: the soundness fixes that a commit of `history` puts off ([`LATER`]) and that `notes` don't tell the users
/// about in that commit's words, each with these. One that `history` holds after all needs none.
pub fn untold(notes: &str, history: &[Commit]) -> Vec<String> {
    let words = |t: &str| t.split_whitespace().collect::<Vec<_>>().join(" ");
    let notes = words(notes);
    let later = history.iter().flat_map(|c| c.body.lines());
    let later = later.filter_map(|l| l.trim().strip_prefix(LATER));
    let mut out = Vec::new();
    for line in later.map(words) {
        let (id, told) = line.split_once(' ').unwrap_or((&line, ""));
        let held = history
            .iter()
            .any(|c| trailer_ids(c, TRAILER).any(|i| i == id));
        if !held && (told.is_empty() || !notes.contains(told)) {
            out.push(format!("{id}: \"{told}\""));
        }
    }
    out
}

/// The commits of `rev` and its ancestors in the checkout at `root`.
pub fn log(root: &Path, rev: &str) -> Result<Vec<Commit>, String> {
    Ok(parse_log(&git(root, &["log", LOG_FORMAT, rev])?))
}

/// spec 035 FR35: the commit whose soundness fixes a release has to have, in the checkout at `root`: `cut`, where main was
/// when the release was cut, else main as it is. What main got after the cut can't be in the release.
pub fn main_at_the_cut(root: &Path, cut: Option<&str>) -> Result<String, String> {
    let Some(rev) = cut else {
        return Ok(MAIN.to_string());
    };
    let commit = git(
        root,
        &["rev-parse", "--verify", &format!("{rev}^{{commit}}")],
    )?;
    git(root, &["merge-base", "--is-ancestor", &commit, MAIN])
        .map_err(|_| format!("--main {rev}: main never was at that commit"))?;
    Ok(commit)
}

const MAIN: &str = "origin/main";

/// spec 035 FR35: the soundness fixes that main has by now and `commit` (a release) lacks, each with what its commit says it is.
pub fn fixed_since(root: &Path, commit: &str) -> Result<Vec<String>, String> {
    let (main, history) = (log(root, MAIN)?, log(root, commit)?);
    let of = |id: String| {
        let is_its = |c: &&Commit| trailer_ids(c, TRAILER).any(|i| i == id);
        let subject = main.iter().find(is_its).map(|c| c.subject.as_str());
        format!("{id} ({})", subject.unwrap_or("no commit names it"))
    };
    Ok(missing_fixes(&main, &history).into_iter().map(of).collect())
}

/// spec 035 FR35: refuses `commit` (a release of `tag`) when it lacks one of main's soundness
/// fixes; main is `main_ref` in the checkout at `root`.
pub fn soundness_covered(
    root: &Path,
    main_ref: &str,
    tag: &str,
    commit: &str,
) -> Result<(), String> {
    let missing = missing_fixes(&log(root, main_ref)?, &log(root, commit)?);
    if missing.is_empty() {
        return Ok(());
    }
    Err(format!(
        "{tag} at {commit} lacks main's soundness fix(es) {} (spec 035 FR35): cherry-pick them \
         onto its branch, or mark one inapplicable there with a commit whose message has \
         `{INAPPLICABLE} <id> <why>`, or, if the release is to go without it, with `{LATER} <id> <what \
         the release's notes say of it>`",
        missing.join(", ")
    ))
}

/// spec 035 FR35, FR36: refuses release notes `notes` of `tag` at `commit` that name an issue the
/// commit does not fix, or say nothing of a soundness fix that it puts off.
pub fn notes_backed(
    root: &Path,
    main_ref: &str,
    tag: &str,
    commit: &str,
    notes: &str,
) -> Result<(), String> {
    let history = log(root, commit)?;
    let untold = untold(notes, &history);
    if !untold.is_empty() {
        return Err(format!(
            "{tag}'s release notes say nothing of a soundness fix that {commit} puts off (spec 035 FR35); they're to \
             have its commit's words: {}",
            untold.join("; ")
        ));
    }
    let unbacked = unbacked_issues(notes, &log(root, main_ref)?, &history);
    if unbacked.is_empty() {
        return Ok(());
    }
    Err(format!(
        "{tag}'s release notes name {} that {commit} does not fix (spec 035 FR36): write each \
         version's notes from its own commits (`git log --oneline <previous release>..{commit}`), \
         or say on the issue's line that it is {NOT_FIXED}",
        unbacked.join(", ")
    ))
}

/// What's asked of a release's commit ([`of_its_commit`]).
#[derive(Default)]
pub struct Said {
    /// What whoever publishes it is told.
    pub notes: Vec<String>,
    /// What it's refused for.
    pub wrong: Vec<String>,
}

/// spec 035 FR34 to FR36: all that a release of `tag` made of `commit` is refused for by what this clone at `root` and the records of the checks say, whatever
/// GitHub has of it: a check that wasn't right, random numbers without an answer, one of main's soundness fixes that it lacks (`main`), and, of its `notes`,
/// an issue that it doesn't fix. (On Dec 28 `--finalize` said one reason at a time, with all archives there.)
pub fn of_its_commit(
    root: &Path,
    main: &str,
    tag: &str,
    commit: &str,
    notes: Option<&str>,
) -> Said {
    let mut said = Said::default();
    let mut take = |of: Result<Vec<String>, String>| match of {
        Ok(more) => said.notes.extend(more),
        Err(why) => said.wrong.push(why),
    };
    if !crate::checks::is_published(root, commit) {
        take(Err(format!(
            "{commit} is on none of origin's published branches (`main` and `lean-*`)"
        )));
    }
    // `main` gets commits that only some of the checks ran on (spec 004 FR79); a release's had all of them.
    take(
        crate::checks::releasable(root, commit)
            .map_err(|e| format!("{e}\n  (the records lie in target/full-check)")),
    );
    take(crate::checks::reds::answered(root, commit).map(|said| vec![said]));
    take(soundness_covered(root, main, tag, commit).map(|()| vec![]));
    take(known_to_itself(root, tag, commit).map(|()| vec![]));
    if let Some(notes) = notes {
        take(notes_backed(root, main, tag, commit, notes).map(|()| vec![]));
    }
    said
}

/// Where slean's programs have the versions of Lean that its releases are for, [`slean_base::releases::LEANS`].
const LEANS_FILE: &str = "engines/slean-base/src/releases.rs";

/// Those versions, by the text of that file.
fn leans_in(text: &str) -> Vec<&str> {
    let list = text
        .split_once("pub const LEANS")
        .and_then(|(_, rest)| rest.split_once("= ["));
    let list = list.and_then(|(_, rest)| rest.split_once("];"));
    list.map_or(vec![], |(list, _)| {
        list.split('"').skip(1).step_by(2).collect()
    })
}

/// spec 031 FR145: refuses a release of `tag` at `commit` whose own programs don't have its Lean among those that slean's releases are for. The other versions' have the
/// same list then, and `lake update` would take a project that moves on to this Lean away from slean.
fn known_to_itself(root: &Path, tag: &str, commit: &str) -> Result<(), String> {
    let text = git(root, &["show", &format!("{commit}:{LEANS_FILE}")]).unwrap_or_default();
    let release = slean_base::releases::Release::of_tag(tag);
    let leans = leans_in(&text);
    match release.is_some_and(|release| leans.contains(&release.lean)) {
        true => Ok(()),
        false => Err(format!(
            "{tag} isn't for one of slean's versions of Lean, as {LEANS_FILE} has them at {commit}: {leans:?} (spec 031 FR145)"
        )),
    }
}

/// spec 035 FR34: refuses to publish `tag` at `commit` with the Linux archive whose SHA-256 is
/// `ships` unless the gate passed on that archive: the merged verdict holds every required check.
/// It is the one in the file `here` when the gate ran on a machine of ours, else a passing run's
/// of the gate workflow.
pub fn gated(
    repo: &str,
    tag: &str,
    commit: &str,
    ships: &str,
    here: Option<&Path>,
) -> Result<(), String> {
    let holds = |v: &Verdict| {
        verdict_holds(v, tag, commit, &CHECKS).and_then(|()| checked_what_ships(v, ships))?;
        // (whoever joined the verdicts said that; it's asked of Git once more here)
        let root = util::repo_root();
        let above = |at: &str| crate::checks::same_programs(&root, commit, at);
        let said = corrected_above(v, above)?;
        said.iter().for_each(|line| println!("{line}"));
        Ok::<(), String>(())
    };
    if let Some(file) = here {
        return read_verdict(file).and_then(|v| holds(&v)).map_err(|e| {
            format!(
                "{tag} at {commit} has not passed the release gate (spec 035 FR34): {}: {e}",
                file.display()
            )
        });
    }
    let name = run_name(tag, commit);
    let runs: serde_json::Value = serde_json::from_str(&gh(&[
        "run",
        "list",
        "--repo",
        repo,
        "--workflow",
        WORKFLOW,
        "--limit",
        "100",
        "--json",
        "databaseId,displayTitle,conclusion",
    ])?)
    .map_err(|e| format!("gh run list: {e}"))?;
    let mut why = Vec::new();
    for r in runs.as_array().into_iter().flatten() {
        if r["displayTitle"].as_str() != Some(name.as_str()) {
            continue;
        }
        let id = r["databaseId"].as_u64().unwrap_or_default().to_string();
        if r["conclusion"].as_str() != Some("success") {
            why.push(format!(
                "run {id}: {}",
                r["conclusion"].as_str().unwrap_or("not finished")
            ));
            continue;
        }
        let dir = std::env::temp_dir().join(format!("slean-gate-{}-{id}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let artifact = verdict_name(tag);
        let got = gh(&[
            "run",
            "download",
            &id,
            "--repo",
            repo,
            "--name",
            &artifact,
            "--dir",
            &dir.to_string_lossy(),
        ])
        .and_then(|_| read_verdict(&dir.join(format!("{artifact}.json"))));
        let _ = std::fs::remove_dir_all(&dir);
        match got.and_then(|v| holds(&v)) {
            Ok(()) => return Ok(()),
            Err(e) => why.push(format!("run {id}: {e}")),
        }
    }
    Err(format!(
        "{tag} at {commit} has not passed the release gate (spec 035 FR34){}: the release \
         workflow's linux job starts {WORKFLOW} when its archive is verified, and --gate FILE \
         names the verdict of a gate that ran here",
        if why.is_empty() {
            format!(": no {WORKFLOW} run named \"{name}\"")
        } else {
            format!(" ({})", why.join("; "))
        }
    ))
}

fn read_verdict(path: &Path) -> Result<Verdict, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))
}

/// Whether `f` is a gate job's part of `tag`'s verdict: not the joined one, nor a JSON file of an
/// archive that a gate unpacked beside its verdict.
fn is_part(f: &Path, tag: &str) -> bool {
    let whole = verdict_name(tag);
    f.extension().is_some_and(|x| x == "json")
        && f.file_stem()
            .and_then(|s| s.to_str())
            .and_then(|s| s.strip_prefix(&whole))
            .is_some_and(|part| part.starts_with('-'))
}

fn write_verdict(out: &Path, name: &str, v: &Verdict) -> Result<PathBuf, String> {
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let path = out.join(format!("{name}.json"));
    let text = serde_json::to_string_pretty(v).map_err(|e| e.to_string())?;
    std::fs::write(&path, text + "\n").map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(path)
}

/// Runs `cmd`, its output passed through; `Err` with its exit status when it fails.
pub(crate) fn run_check(mut cmd: Command) -> Result<(), String> {
    let st = cmd.status().map_err(|e| format!("{cmd:?}: {e}"))?;
    if st.success() {
        Ok(())
    } else {
        Err(format!("{cmd:?}: {st}"))
    }
}

fn timed(name: &str, f: impl FnOnce() -> Result<String, String>) -> Check {
    let t = Instant::now();
    println!("release gate: {name}");
    let r = f();
    let check = Check {
        name: name.into(),
        ok: r.is_ok(),
        seconds: t.elapsed().as_secs(),
        detail: r.unwrap_or_else(|e| e),
        at: None,
    };
    println!(
        "release gate: {name}: {} in {} s: {}",
        if check.ok { "passed" } else { "FAILED" },
        check.seconds,
        check.detail
    );
    check
}

/// Stock Lean v`lean` for the archive checks: `--stock DIR`, else elan's, installed when missing. Either is
/// asked whether it is (spec 004 FR71): slean's own `leanchecker` on its own core would say nothing.
fn stock_lean(args: &Args, lean: &str) -> Result<PathBuf, String> {
    if let Some(dir) = crate::util::stock_option(args, lean)? {
        return Ok(dir);
    }
    let elan_home = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))
        .ok_or("release gate: no ELAN_HOME or HOME for elan's stock Lean")?;
    let dir = elan_home.join(format!("toolchains/leanprover--lean4---v{lean}"));
    if !dir.join("bin/lean").exists() {
        let mut cmd = Command::new("elan");
        cmd.args(["toolchain", "install", &format!("leanprover/lean4:v{lean}")]);
        run_check(cmd)?;
    }
    slean_test_env::is_stock_of(&dir, lean).map(|()| dir)
}

/// spec 004 FR84, FR91: slean's release before, for the same Lean: `--older DIR`, or as it's published ([`release_before`]).
fn older(root: &Path, args: &Args) -> Result<PathBuf, String> {
    match args.value("older") {
        Some(dir) => std::path::absolute(dir).map_err(|e| format!("{dir}: {e}")),
        None => release_before(root, &root.join("target/slean-release-before")),
    }
}

/// spec 004 FR21: a toolchain of this commit into which no training went: `--untrained DIR`, or the ordinary one that a release's
/// machine has built for its library, or one that's built now.
fn untrained(root: &Path, args: &Args) -> Result<PathBuf, String> {
    if let Some(dir) = args.value("untrained") {
        return std::path::absolute(dir).map_err(|e| format!("{dir}: {e}"));
    }
    let ordinary = root.join(crate::every_platform::ORDINARY);
    if crate::every_platform::is_ordinary(&ordinary, &util::source_key(root)?) {
        return Ok(ordinary);
    }
    let mut slean = Command::new(std::env::current_exe().map_err(|e| e.to_string())?);
    run_check({
        slean.arg("slean").current_dir(root);
        slean
    })?;
    Ok(root.join("target/slean-toolchain"))
}

/// slean's release before what's checked out here, for the same Lean: the last whose line `rebuilds`, slean-base's `rebuilds.txt`, has with something after it.
/// (A release's own commit ends with that release's line.)
fn number_before(rebuilds: &str) -> Option<&str> {
    let lines: Vec<&str> = slean_base::made::lines(rebuilds).collect();
    let before = lines.split_last().map(|(_, before)| before)?;
    before.iter().rev().find_map(|l| l.strip_prefix("release "))
}

/// The toolchain of slean's release before, in `dir`: as it's published, from GitHub or, where `SLEAN_RELEASE_BEFORE` names it, from a directory with its archive
/// (`slean-4.36.0-slean.1.27.0-linux.tar.zst`). It's unpacked anew where another one lies there.
fn release_before(root: &Path, dir: &Path) -> Result<PathBuf, String> {
    let file = root.join("engines/slean-base/rebuilds.txt");
    let rebuilds =
        std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    let number =
        number_before(&rebuilds).ok_or_else(|| format!("{}: no release before", file.display()))?;
    let lean = slean_base::lean_release::VERSION;
    let release = slean_base::releases::Release { lean, number };
    let is_it = |dir: &Path| {
        let manifest = std::fs::read_to_string(dir.join(slean_base::releases::MANIFEST)).ok()?;
        let tag = slean_base::json::Tree::of(&manifest).ok()?;
        (tag.get("tag")?.as_str()? == release.tag()).then_some(())
    };
    if is_it(dir).is_some() {
        return Ok(dir.to_path_buf());
    }
    crate::corpus::prepare::remove(dir)?;
    let platform = slean_install::platform().ok_or("slean has no release for this machine")?;
    let stem = slean_install::stem(&release.tag(), platform);
    let archive = format!("{stem}.tar.zst");
    let at = match std::env::var_os("SLEAN_RELEASE_BEFORE") {
        Some(there) => PathBuf::from(there).join(&archive),
        None => {
            let at = dir.with_file_name(&archive);
            let from = format!(
                "https://github.com/{}/releases/download/{}",
                slean_base::releases::REPO,
                release.tag()
            );
            let curl = Path::new("curl");
            let sums = dir.with_file_name(format!("{stem}.sums"));
            slean_pack::cdn::curl(curl, &format!("{from}/SHA256SUMS"), &sums, false)?;
            let said = std::fs::read_to_string(&sums).map_err(|e| e.to_string())?;
            let want = slean_install::sums_entry(&said, &archive)
                .ok_or_else(|| format!("{from}/SHA256SUMS: no {archive}"))?;
            let check = |at: &Path| match slean_install::sha256_file(at)? {
                got if got == want => Ok(()),
                got => Err(format!(
                    "{archive}: sha256 {got}, but SHA256SUMS says {want}"
                )),
            };
            if !at.is_file() || check(&at).is_err() {
                slean_pack::cdn::download(
                    curl,
                    &format!("{from}/{archive}"),
                    &at,
                    None,
                    None,
                    &check,
                )?;
            }
            at
        }
    };
    // (beside its place first: a run that ends in the middle leaves no toolchain there that says which it is and lacks its last files)
    let part = dir.with_added_extension("part");
    crate::corpus::prepare::remove(&part)?;
    std::fs::create_dir_all(&part).map_err(|e| format!("{}: {e}", part.display()))?;
    slean_install::unpack_archive(&at, &part, &stem)?;
    is_it(&part).ok_or_else(|| format!("{}: isn't {}", at.display(), release.tag()))?;
    std::fs::rename(&part, dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    Ok(dir.to_path_buf())
}

/// spec 035 FR34: stock Lean's `leanchecker` on the toolchain `tc`'s core: every module of its
/// `lib/lean/core.slean` written as Lean's `.olean` files (each part) into a directory that is the
/// checker's own toolchain, beside stock Lean's shared libraries and `leanchecker` binary, so the
/// checker reads only those files; then `leanchecker` on every module, one at a time, its
/// constants replayed on stock Lean's kernel over its imports. One process for a whole package
/// (`leanchecker Lean`) holds over 24 GB with stock Lean's own core (Dec 21), more than a runner
/// has.
pub fn stock_leanchecker(tc: &Path, stock: &Path, work: &Path) -> Result<String, String> {
    let core = tc.join("lib/lean").join(slean_pack::install::CORE);
    let pack = slean_pack::install::open(&core).map_err(|e| e.to_string())?;
    let names = slean_pack::adapter::module_names(&pack).map_err(|e| format!("{e}"))?;
    let root = work.join("stock-checker");
    let _ = std::fs::remove_dir_all(&root);
    let lib = root.join("lib/lean");
    let bin = root.join("bin");
    std::fs::create_dir_all(&lib).map_err(|e| format!("{}: {e}", lib.display()))?;
    std::fs::create_dir_all(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    // Stock Lean's shared libraries, which its leanchecker loads (no module file of stock Lean's).
    let stock_lib = stock.join("lib/lean");
    for e in std::fs::read_dir(&stock_lib).map_err(|e| format!("{}: {e}", stock_lib.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let name = e.file_name().to_string_lossy().into_owned();
        let shared = [".so", ".dylib", ".dll"]
            .iter()
            .any(|x| name.ends_with(x) || name.contains(&format!("{x}.")));
        if shared && e.file_type().map_err(|e| e.to_string())?.is_file() {
            std::fs::copy(e.path(), lib.join(&name)).map_err(|e| format!("{name}: {e}"))?;
        }
    }
    let checker = bin.join("leanchecker");
    std::fs::copy(stock.join("bin/leanchecker"), &checker)
        .map_err(|e| format!("{}: {e}", stock.join("bin/leanchecker").display()))?;
    // Every module's part files at once: one decoding of the pack's tables serves them all.
    let mut written = 0usize;
    for (info, bytes) in slean_pack::adapter::module_files(&pack).map_err(|e| format!("{e}"))? {
        let name = names
            .get(info.module as usize)
            .ok_or_else(|| format!("{}: a part of module row {}", core.display(), info.module))?;
        let Some(part) = Part::of_level(info.level).filter(|p| Part::DATA.contains(p)) else {
            continue;
        };
        let to = slean_base::modname::path(&lib, name, part);
        if let Some(parent) = to.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        std::fs::write(&to, bytes).map_err(|e| format!("{}: {e}", to.display()))?;
        written += 1;
    }
    // `leanchecker T` checks every module whose name T prefixes: a module with modules under it
    // (`Init`, `Lean.Elab`) is checked through an alias, its files again under a one-component
    // name of their own in a directory of the checker's search path, so each module is checked
    // once, by itself.
    let alias_dir = root.join("alias");
    std::fs::create_dir_all(&alias_dir).map_err(|e| format!("{}: {e}", alias_dir.display()))?;
    let set: BTreeSet<&Name> = names.iter().collect();
    let mut targets = Vec::new();
    for (k, name) in names.iter().enumerate() {
        // (a name stands right before those that begin with it)
        let after = (Bound::Excluded(&name), Bound::Unbounded);
        let next = set.range::<&Name, _>(after).next();
        let has_children = next.is_some_and(|n| name.is_prefix_of(n));
        if !has_children {
            targets.push(name.to_string());
            continue;
        }
        let alias = format!("SleanGateAlias{k}");
        for part in Part::DATA {
            let from = slean_base::modname::path(&lib, name, part);
            if from.exists() {
                std::fs::hard_link(&from, part.at(alias_dir.join(&alias)))
                    .map_err(|e| format!("{}: {e}", from.display()))?;
            }
        }
        targets.push(alias);
    }
    // One module a process, a few side by side: stock Lean's leanchecker given two modules one of
    // which imports the other crashes (`leanchecker Lake.All Lake.Build.Actions`, SIGSEGV with
    // stock Lean's own core too, Dec 21).
    let parallel = slean_oracle::room::at_once(2 * slean_oracle::room::GIB, 16);
    let batches: Vec<Vec<String>> = targets.iter().map(|t| vec![t.clone()]).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let failed = std::sync::Mutex::new(Vec::new());
    slean_base::sync::scope(|scope| {
        for _ in 0..parallel {
            scope.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(batch) = batches.get(i) else {
                        break;
                    };
                    let out = Command::new(&checker)
                        .args(batch)
                        .current_dir(work)
                        .env("LEAN_SYSROOT", &root)
                        .env("LEAN_PATH", &alias_dir)
                        .env_remove("SLEAN_TUNE")
                        .output();
                    let problem = match out {
                        Ok(o) if o.status.success() => None,
                        Ok(o) => {
                            let text = format!(
                                "{}{}",
                                String::from_utf8_lossy(&o.stdout),
                                String::from_utf8_lossy(&o.stderr)
                            );
                            let tail: Vec<&str> = text.lines().rev().take(5).collect();
                            Some(format!(
                                "{}: {}: {}",
                                batch.join(" "),
                                o.status,
                                tail.into_iter().rev().collect::<Vec<_>>().join(" | ")
                            ))
                        }
                        Err(e) => Some(format!("{}: {e}", checker.display())),
                    };
                    if let Some(p) = problem {
                        failed.lock().unwrap_or_else(|e| e.into_inner()).push(p);
                    }
                }
            });
        }
    });
    let failed = failed.into_inner().unwrap_or_else(|e| e.into_inner());
    if !failed.is_empty() {
        return Err(format!(
            "stock leanchecker refused {} of the core's {} modules: {}",
            failed.len(),
            batches.len(),
            failed.join("; ")
        ));
    }
    Ok(format!(
        "stock leanchecker accepted every module of the core: {} modules ({written} files, {} \
         through aliases)",
        names.len(),
        targets
            .iter()
            .filter(|t| t.starts_with("SleanGateAlias"))
            .count()
    ))
}

/// `release gate` (spec 035 FR34).
pub fn gate(args: &Args) -> Result<(), String> {
    let root = util::repo_root();
    // (absolute, as the checks start the unpacked programs in directories of their own)
    let absolute = |p: &Path| std::path::absolute(p).map_err(|e| format!("{}: {e}", p.display()));
    let out = absolute(Path::new(args.value("out").unwrap_or("target/slean-gate")))?;
    if let Some(dir) = args.value("merge") {
        let tag = args.value("tag").ok_or("release gate --merge: --tag TAG")?;
        let commit = args
            .value("commit")
            .ok_or("release gate --merge: --commit SHA")?;
        let mut parts = Vec::new();
        let mut files = Vec::new();
        util::walk(Path::new(dir), &mut files);
        files.sort();
        for f in files.iter().filter(|f| is_part(f, tag)) {
            parts.push(read_verdict(f)?);
        }
        let v = merge(tag, commit, &parts);
        let path = write_verdict(&out, &verdict_name(tag), &v)?;
        println!("release gate: {}", path.display());
        return verdict_holds(&v, tag, commit, &CHECKS);
    }
    let here = git(&root, &["rev-parse", "HEAD"])?;
    let changed = git(&root, &["status", "--porcelain", "--untracked-files=no"])?;
    if !changed.is_empty() {
        return Err(format!(
            "release gate: {} differs from {here}, which the verdict would name:\n{changed}",
            root.display()
        ));
    }
    let archive = PathBuf::from(
        args.positional
            .first()
            .ok_or("release gate: name the archive (or --merge DIR)")?,
    );
    let name = archive
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or_default()
        .to_string();
    let (tag, platform) = parse_archive_name(&name)
        .ok_or_else(|| format!("{name}: not a release archive's name (spec 035 FR3)"))?;
    let wanted: Vec<String> = match args.value("checks") {
        Some(list) => list.split(',').map(|s| s.trim().to_string()).collect(),
        None => CHECKS.iter().map(|s| s.to_string()).collect(),
    };
    if let Some(bad) = wanted.iter().find(|c| !CHECKS.contains(&c.as_str())) {
        return Err(format!(
            "release gate: --checks: {bad}? ({})",
            CHECKS.join(", ")
        ));
    }
    let shard = args.value("shard");
    if let Some(s) = shard
        && parse_shard(&format!("lean-tests {s}")).is_none()
    {
        return Err(format!("release gate: --shard {s}: I/N with 1 <= I <= N"));
    }
    let checked = crate::release::sha256_file(&archive)?;
    let work = out.join(format!("work-{}", tag.name()));
    let _ = std::fs::remove_dir_all(&work);
    let dest = work.join("toolchain");
    std::fs::create_dir_all(&dest).map_err(|e| format!("{}: {e}", dest.display()))?;
    let mut zstd = Command::new("zstd")
        .args(["-dc", "--no-progress"])
        .arg(&archive)
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("zstd: {e}"))?;
    let unpacked = crate::release::unpack_like_elan(
        std::io::BufReader::with_capacity(1 << 20, zstd.stdout.take().unwrap()),
        &dest,
        &tag.stem(platform),
    );
    let st = zstd.wait().map_err(|e| e.to_string())?;
    unpacked?;
    if !st.success() {
        return Err(format!("zstd -d: {st}"));
    }
    let manifest = dest.join(crate::release::MANIFEST);
    let commit = archive_is(
        &std::fs::read_to_string(&manifest).map_err(|e| format!("{}: {e}", manifest.display()))?,
        &tag.name(),
        &here,
        |built| crate::checks::same_programs(&root, built, &here).is_some(),
    )?;
    let stock = absolute(&stock_lean(args, &tag.lean)?)?;
    let xtask = std::env::current_exe().map_err(|e| e.to_string())?;
    let lean = dest.join("bin/lean");
    let mut checks = Vec::new();
    for c in &wanted {
        checks.push(match c.as_str() {
            "stock-leanchecker" => timed(c, || stock_leanchecker(&dest, &stock, &work)),
            "stock-exports" => timed(c, || {
                let lib = |d: &Path| d.join("lib/lean").join(crate::shared_lib::soname());
                crate::stock_exports::check(&lib(&stock), &lib(&dest))
                    .map(|_| "libleanshared exports what stock Lean's does".into())
            }),
            "soundness-corpus" => timed(c, || {
                let mut cmd = Command::new(&xtask);
                cmd.args(["oracle", "soundness-corpus", "--slean"])
                    .arg(&dest)
                    .arg("--stock")
                    .arg(&stock)
                    .current_dir(&root);
                run_check(cmd).map(|_| "the soundness corpus matches stock Lean".into())
            }),
            "errors-alone" => timed(c, || {
                crate::errors_alone::check(&dest, &stock, &work.join("errors-alone"))
            }),
            "own-files" => timed(c, || {
                let mut cmd = Command::new(&xtask);
                cmd.args(["own-files-check", "--slean"])
                    .arg(&lean)
                    .env("LEAN_SYSROOT", &stock)
                    .current_dir(&root);
                run_check(cmd).map(|_| "no other file than the known ones holds addresses".into())
            }),
            "training" => timed(c, || {
                let mut cmd = Command::new(&xtask);
                cmd.args(["op-bench", "--rounds", "3", "--untrained"])
                    .arg(untrained(&root, args)?)
                    .arg("--toolchain")
                    .arg(&dest)
                    .env("LEAN_SYSROOT", &stock)
                    .current_dir(&root);
                run_check(cmd).map(|_| "no operation is slower than without a training".into())
            }),
            // (the archive's own programs, as a user has both: a build without a training looks slower than it is)
            "older-operations" => timed(c, || {
                let mut cmd = Command::new(&xtask);
                cmd.args(["op-bench", "--older"])
                    .arg(older(&root, args)?)
                    .arg("--toolchain")
                    .arg(&dest)
                    .env("LEAN_SYSROOT", &stock)
                    .current_dir(&root);
                run_check(cmd)
                    .map(|_| "no operation got much slower since the release before".into())
            }),
            "older-modules" => timed(c, || {
                let mut cmd = Command::new(&xtask);
                cmd.args(["small-modules-over-mathlib", "--many", "--older"])
                    .arg(older(&root, args)?)
                    .arg("--toolchain")
                    .arg(&dest)
                    .env("LEAN_SYSROOT", &stock)
                    .current_dir(&root);
                if let Some(mathlib) = args.value("mathlib") {
                    cmd.arg("--mathlib").arg(mathlib);
                }
                run_check(cmd).map(|_| {
                    "1,000 small modules over Mathlib, and 3,000 that import Lean alone, take no longer than with the release before".into()
                })
            }),
            _ => {
                let name = match shard {
                    Some(s) => format!("lean-tests {s}"),
                    None => "lean-tests 1/1".into(),
                };
                timed(&name, || {
                    let mut cmd = Command::new(&xtask);
                    cmd.args(["oracle", "lean-tests", "--strict", "--no-latest"])
                        .arg("--slean")
                        .arg(&lean)
                        .arg("--reference")
                        .arg(&stock)
                        .current_dir(&root);
                    if let Some(s) = shard {
                        cmd.args(["--shard", s]);
                    }
                    run_check(cmd).map(|_| {
                        "every test passed or declined for a standing or documented reason".into()
                    })
                })
            }
        });
    }
    if commit != here {
        checks.iter_mut().for_each(|c| c.at = Some(here.clone()));
    }
    let v = Verdict {
        tag: tag.name(),
        commit,
        archive: Some(checked),
        checks,
    };
    // (named by the checks it holds: the workflow runs them a job each, and the verdict job
    // gathers every part into one directory, where one name for all of them would keep one)
    let part = match args.value("shard") {
        Some(s) => format!("archive-{}", s.replace('/', "-of-")),
        None => {
            let names: Vec<_> = v.checks.iter().map(|c| c.name.as_str()).collect();
            format!("archive-{}", names.join("-").replace([' ', '/'], "-"))
        }
    };
    let path = write_verdict(&out, &format!("{}-{part}", verdict_name(&v.tag)), &v)?;
    println!("release gate: {}", path.display());
    let failed: Vec<&str> = v
        .checks
        .iter()
        .filter(|c| !c.ok)
        .map(|c| c.name.as_str())
        .collect();
    if failed.is_empty() {
        Ok(())
    } else {
        Err(format!("release gate: {} failed", failed.join(", ")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn commit(subject: &str, body: &str) -> Commit {
        Commit {
            subject: subject.into(),
            body: body.into(),
        }
    }

    fn check(name: &str, ok: bool) -> Check {
        Check {
            name: name.into(),
            ok,
            seconds: 1,
            detail: if ok { "fine".into() } else { "broke".into() },
            at: None,
        }
    }

    /// spec 035 FR35: a branch holds main's soundness fix through its trailer, a commit marking it
    /// inapplicable, or for a seeded fix the commits making it; 1.9.0's lean-4.34.1 held #9 and
    /// none of #10, #11, #13, #14.
    #[test]
    fn a_release_lacking_one_of_mains_soundness_fixes_is_refused() {
        let main = vec![
            commit("slean-kernel: fix a thing", "Why.\n\nSoundness-Fix: #30\n"),
            commit("slean-kernel: fix another", "Soundness-Fix: #31\n"),
            commit("README: words", ""),
            commit("slean-kernel: fix a slow path", "Soundness-Fix: none\n"),
        ];
        let seeded = |id: &str| {
            SEEDED
                .iter()
                .filter(|(i, _)| *i == id)
                .map(|(_, s)| commit(s, ""))
                .collect::<Vec<_>>()
        };
        let mut branch = vec![
            commit(
                "slean-kernel: fix a thing (adapted)",
                "Soundness-Fix: #30\n",
            ),
            commit(
                "slean-kernel: 4.34.1 has no overlay",
                "Soundness-Fix-Inapplicable: #31 the overlay is newer than this branch\n",
            ),
        ];
        branch.extend(seeded("#9"));
        let missing = missing_fixes(&main, &branch);
        assert!(!missing.contains(&"#30".to_string()) && !missing.contains(&"#31".to_string()));
        assert!(!missing.contains(&"#9".to_string()), "{missing:?}");
        assert!(!missing.contains(&NO_FIX.to_string()), "{missing:?}");
        for id in ["#10", "#11", "#13", "#14", "#4", "#16", "#17", "#18"] {
            assert!(missing.contains(&id.to_string()), "{id}: {missing:?}");
        }
        // Main itself holds every fix it has.
        let mut whole = main.clone();
        for (_, s) in SEEDED {
            whole.push(commit(s, ""));
        }
        assert!(missing_fixes(&main, &whole).is_empty());
        // A trailer naming another issue, or a mention in the subject, is not a fix.
        let near = vec![commit("mention #30 in passing", "Soundness-Fix: #300\n")];
        assert!(!holds_fix(&near, "#30"));
    }

    /// spec 035 FR35: a release goes without one of main's soundness fixes only when a commit of its says so, and its notes
    /// have that commit's words.
    #[test]
    fn a_soundness_fix_that_is_put_off_is_in_the_notes() {
        let main = [commit("slean-lean: fix", "Soundness-Fix: a-key\n")];
        let words = "A file with its old time can be taken for the one it was. Restart the editor.";
        let later = |said: &str| commit("say it", &format!("Why.\n\n{LATER} a-key {said}\n"));
        let branch = [later(words)];
        assert!(!missing_fixes(&main, &branch).contains(&"a-key".to_string()));
        let notes = format!(
            "### Known problems\n- {}\n",
            words.replace(" the ", "\n  the ")
        );
        assert!(untold(&notes, &branch).is_empty());
        for silent in ["", "### Known problems\n- a-key\n"] {
            assert_eq!(untold(silent, &branch), [format!("a-key: \"{words}\"")]);
        }
        // Without words there's nothing that the notes could have; with the fix itself there's nothing to say.
        assert_eq!(untold(&notes, &[later("")]), ["a-key: \"\""]);
        assert!(untold("", &[later(words), main[0].clone()]).is_empty());
    }

    /// spec 035 FR35: what main got after a release was cut doesn't hold the release up; where main never was is no cut.
    #[test]
    fn a_release_has_mains_soundness_fixes_as_of_the_cut() {
        let d = std::env::temp_dir().join(format!("slean-main-at-the-cut-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let commit = |message: &str| {
            let who = ["-c", "user.name=t", "-c", "user.email=t@t"];
            let what = ["commit", "-q", "--allow-empty", "-m", message];
            git(&d, &[&who[..], &what[..]].concat()).unwrap();
            git(&d, &["rev-parse", "HEAD"]).unwrap()
        };
        git(&d, &["init", "-q", "-b", "main", "."]).unwrap();
        let seeded: Vec<&str> = SEEDED.iter().map(|(_, subject)| *subject).collect();
        for subject in seeded {
            commit(subject);
        }
        let cut = commit("slean-kernel: fix a thing\n\nSoundness-Fix: #30");
        let later = commit("slean-ir: fix another\n\nSoundness-Fix: #31");
        git(&d, &["update-ref", "refs/remotes/origin/main", &later]).unwrap();
        git(&d, &["checkout", "-q", "-b", "lean-4.34.1", &cut]).unwrap();
        let release = commit("slean-base: the release's last line");
        let covered = |main: &str| soundness_covered(&d, main, "v4.34.1-slean.1.12.0", &release);

        let now = main_at_the_cut(&d, None).unwrap();
        let said = covered(&now).unwrap_err();
        assert!(said.contains("#31") && !said.contains("#30"), "{said}");
        assert_eq!(main_at_the_cut(&d, Some(&cut[..10])).unwrap(), cut);
        assert_eq!(covered(&cut), Ok(()));
        let since = fixed_since(&d, &release).unwrap();
        assert_eq!(since, ["#31 (slean-ir: fix another)"]);
        assert!(fixed_since(&d, &later).unwrap().is_empty());
        // (the release's own commit isn't one of main's, and nothing is called `nowhere`)
        let said = main_at_the_cut(&d, Some(&release)).unwrap_err();
        assert!(said.contains("main never was"), "{said}");
        assert!(main_at_the_cut(&d, Some("nowhere")).is_err());
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR34: what a commit is refused for as a release is all said at once, before there's a draft: that nobody else has it, the checks that
    /// weren't right, the random numbers that can't be asked for, the soundness fixes that it lacks, and an issue that its notes claim.
    #[test]
    fn all_that_a_release_is_refused_for_is_said_at_once() {
        let r = crate::checks::tests::of_this_lean("refused");
        let w = r.dir();
        let git = |args: &[&str]| crate::commits::tests::git(&w, args);
        let hidden = git(&["rev-parse", "HEAD"]);
        let of = |commit: &str, notes: Option<&str>| {
            of_its_commit(&w, "HEAD", "v4.0.0-slean.1.0.0", commit, notes).wrong
        };
        let wrong = of(&hidden, Some("- a crash (#7)\n"));
        let whats = [
            "published branches",
            "it did not run",
            "state.json",
            "versions of Lean",
            "release notes name #7",
        ];
        for what in whats {
            assert_eq!(
                wrong.iter().filter(|w| w.contains(what)).count(),
                1,
                "{what}: {wrong:?}"
            );
        }
        r.commit_as(
            "k.txt",
            "k\n",
            "slean-kernel: fix a thing\n\nSoundness-Fix: #30\n",
        );
        let lacks = |wrong: &[String]| {
            let mut of_fixes = wrong.iter().filter(|w| w.contains("lacks main's"));
            of_fixes.any(|w| w.contains("#30"))
        };
        assert!(lacks(&of(&hidden, None)));
        let list = w.join(LEANS_FILE);
        std::fs::create_dir_all(list.parent().unwrap()).unwrap();
        r.commit_as(
            LEANS_FILE,
            "pub const LEANS: [&str; 2] = [\n    \"3.9.0\",\n    \"4.0.0\",\n];\n",
            "slean-base: a list",
        );
        // (one that's published, with that fix, for a Lean of slean's, and no notes)
        let now = crate::checks::tests::head(&w);
        let wrong = of(&now, None);
        assert!(!lacks(&wrong), "{wrong:?}");
        for what in [whats[0], whats[3], whats[4]] {
            assert!(!wrong.iter().any(|w| w.contains(what)), "{what}: {wrong:?}");
        }
    }

    /// spec 031 FR145: the gate reads the versions of Lean that slean's releases are for as the programs have them, and the README names the same.
    #[test]
    fn slean_s_versions_of_lean_are_the_readme_s() {
        let root = util::repo_root();
        let read = |file: &str| std::fs::read_to_string(root.join(file)).unwrap();
        let leans = slean_base::releases::LEANS;
        assert_eq!(leans_in(&read(LEANS_FILE)), leans);
        assert!(leans_in("pub const OTHERS: [&str; 1] = [\"4.36.0\"];").is_empty());
        let readme = read("README.md");
        let line = readme.lines().find(|line| line.contains(" across Lean `v"));
        let named = line.unwrap().split("`v").skip(1);
        let named: Vec<&str> = named
            .filter_map(|rest| Some(rest.split_once('`')?.0))
            .collect();
        assert_eq!(named, leans);
    }

    /// spec 035 FR36: release notes may name an issue only when the release's commit fixes it:
    /// a soundness fix it holds, or an issue one of its commits names; a line saying the issue is
    /// not fixed in this release claims nothing.
    #[test]
    fn release_notes_naming_an_issue_the_commit_does_not_fix_are_refused() {
        let main = vec![commit("slean-kernel: fix", "Soundness-Fix: #30\n")];
        let history = vec![
            commit("lake: a read-only home works (GitHub #3)", ""),
            commit("slean-kernel: fix", "Soundness-Fix: #30\n"),
        ];
        let notes = "### Fixes\n- `lake build` works with a read-only `$HOME` (#3).\n\
                     - The kernel fix (#30).\n- #10 and #11 are not fixed in this release.\n\
                     - Colors: &#35; and a#4 are not issues.\n";
        assert_eq!(
            unbacked_issues(notes, &main, &history),
            Vec::<String>::new()
        );
        let claims = "- Fixed (#10, #6).\n- Soundness (#30).\n";
        assert_eq!(
            unbacked_issues(claims, &main, &history[..1]),
            vec!["#10", "#30", "#6"]
        );
        assert_eq!(issue_refs("(#2, #13) x#4 #5a &#35; #"), vec!["#2", "#13"]);
    }

    /// spec 004 FR84, FR91: the release before is the last one with something after its line: on a release's own commit not that release.
    #[test]
    fn the_release_before_is_not_this_one() {
        let main = "# what\nrelease 1.27.0\n2026-12-28\nrelease 1.28.0\n2026-12-29\n";
        assert_eq!(number_before(main), Some("1.28.0"));
        let its_own = "release 1.27.0\n2026-12-28\nrelease 1.28.0\n";
        assert_eq!(number_before(its_own), Some("1.27.0"));
        assert_eq!(
            number_before("release 1.27.0\nrelease 1.28.0\n"),
            Some("1.27.0")
        );
        assert_eq!(number_before("release 1.0.0\n"), None);
        assert_eq!(number_before(""), None);
        // (every branch's own file has one)
        let here = include_str!("../../engines/slean-base/rebuilds.txt");
        assert!(number_before(here).is_some());
    }

    /// spec 035 FR34: a release's verdict lets it be published only when it names the release's tag
    /// and commit and every required check ran and passed; Lean's tests' parts join into one
    /// check that passes only when every part ran and passed.
    #[test]
    fn a_release_is_published_only_from_a_passing_gate_of_its_commit() {
        let (tag, sha) = ("v4.36.0-slean.1.10.0", "a".repeat(40));
        // The SHA-256 of the archive that ships, and of another build of the same commit.
        let (ships, another) = ("d".repeat(64), "e".repeat(64));
        let part = |checks: Vec<Check>| Verdict {
            tag: tag.into(),
            commit: sha.clone(),
            archive: Some(ships.clone()),
            checks,
        };
        let parts = vec![
            part(vec![check("stock-leanchecker", true)]),
            part(vec![
                check("stock-exports", true),
                check("soundness-corpus", true),
                check("errors-alone", true),
                check("own-files", true),
                check("training", true),
                check("older-operations", true),
                check("older-modules", true),
            ]),
            part(vec![check("lean-tests 1/2", true)]),
            part(vec![check("lean-tests 2/2", true)]),
        ];
        let v = merge(tag, &sha, &parts);
        assert_eq!(verdict_holds(&v, tag, &sha, &CHECKS), Ok(()));
        assert!(verdict_holds(&v, tag, &"b".repeat(40), &CHECKS).is_err());
        assert!(verdict_holds(&v, "v4.35.0-slean.1.10.0", &sha, &CHECKS).is_err());
        // A missing part, a failed part, a missing check, a verdict of another commit.
        let v = merge(tag, &sha, &parts[..3]);
        let e = verdict_holds(&v, tag, &sha, &CHECKS).unwrap_err();
        assert!(e.contains("lean-tests") && e.contains("2/2"), "{e}");
        let mut failing = parts.clone();
        failing[3] = part(vec![check("lean-tests 2/2", false)]);
        assert!(verdict_holds(&merge(tag, &sha, &failing), tag, &sha, &CHECKS).is_err());
        let v = merge(tag, &sha, &parts[1..]);
        let e = verdict_holds(&v, tag, &sha, &CHECKS).unwrap_err();
        assert!(e.contains("did not run stock-leanchecker"), "{e}");
        let mut unchecked = parts.clone();
        unchecked[1].checks.retain(|c| c.name != "stock-exports");
        let e = verdict_holds(&merge(tag, &sha, &unchecked), tag, &sha, &CHECKS);
        assert!(e.unwrap_err().contains("did not run stock-exports"));
        let mut other = parts.clone();
        other[0].commit = "c".repeat(40);
        assert!(verdict_holds(&merge(tag, &sha, &other), tag, &sha, &CHECKS).is_err());
        assert_eq!(parse_shard("lean-tests 3/2"), None);
        // A check that failed, and passed when it was repeated, has failed: whichever file is read
        // first, and for a part of Lean's tests too.
        for name in ["soundness-corpus", "lean-tests 1/2"] {
            for (first, again) in [(true, false), (false, true)] {
                let mut twice = parts.clone();
                for p in &mut twice {
                    p.checks.retain(|c| c.name != name);
                }
                twice.retain(|p| !p.checks.is_empty());
                let run = |ok| Verdict {
                    archive: Some(ships.clone()),
                    ..part(vec![check(name, ok)])
                };
                twice.insert(0, run(first));
                twice.push(run(again));
                let e = verdict_holds(&merge(tag, &sha, &twice), tag, &sha, &CHECKS);
                assert!(e.is_err(), "{name}: {first}, then {again}");
            }
        }
        // The checks ran on the archive that ships: not on another build of its commit, not each on
        // its own, and none leaves open on which.
        let v = merge(tag, &sha, &parts);
        assert_eq!(checked_what_ships(&v, &ships), Ok(()));
        let e = checked_what_ships(&v, &another).unwrap_err();
        assert!(e.contains(&ships) && e.contains(&another), "{e}");
        for archive in [Some(another.clone()), None] {
            let mut mixed = parts.clone();
            mixed[2].archive = archive;
            let v = merge(tag, &sha, &mixed);
            assert!(verdict_holds(&v, tag, &sha, &CHECKS).is_err());
        }
        let mut unnamed = merge(tag, &sha, &parts);
        unnamed.archive = None;
        assert!(verdict_holds(&unnamed, tag, &sha, &CHECKS).is_err());
        assert!(checked_what_ships(&unnamed, &ships).is_err());
        // A gate that ran here is read from its file, by the same rules; an older verdict, which
        // names no archive, is refused.
        let dir = std::env::temp_dir().join(format!("slean-gate-here-{}", std::process::id()));
        let file = write_verdict(&dir, &verdict_name(tag), &merge(tag, &sha, &parts)).unwrap();
        assert_eq!(gated("no/repo", tag, &sha, &ships, Some(&file)), Ok(()));
        assert!(gated("no/repo", tag, &sha, &another, Some(&file)).is_err());
        assert!(gated("no/repo", tag, &"b".repeat(40), &ships, Some(&file)).is_err());
        let text = std::fs::read_to_string(&file).unwrap();
        std::fs::write(&file, text.replace("\"archive\"", "\"an_older_field\"")).unwrap();
        assert!(gated("no/repo", tag, &sha, &ships, Some(&file)).is_err());
        assert!(gated("no/repo", tag, &sha, &ships, Some(&dir.join("none.json"))).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
        // The parts of a verdict are told from the joined one and from an archive's own files.
        for (name, part) in [
            (
                "slean-gate-v4.36.0-slean.1.10.0-archive-own-files.json",
                true,
            ),
            ("slean-gate-v4.36.0-slean.1.10.0-archive-1-of-4.json", true),
            ("slean-gate-v4.36.0-slean.1.10.0.json", false),
            (
                "slean-gate-v4.35.0-slean.1.10.0-archive-own-files.json",
                false,
            ),
            (
                "work-v4.36.0-slean.1.10.0/toolchain/slean-release.json",
                false,
            ),
        ] {
            assert_eq!(is_part(Path::new(name), tag), part, "{name}");
        }
        // The archive the gate checks is the commit's own, or that of one below it with the same programs; which of its checks ran above
        // it is in the verdict, and is asked of Git again.
        let manifest = format!("{{\"tag\": \"{tag}\", \"commit\": \"{sha}\"}}");
        let above = "b".repeat(40);
        let below = |c: &str| c == sha;
        assert_eq!(archive_is(&manifest, tag, &sha, |_| false), Ok(sha.clone()));
        assert!(archive_is(&manifest, tag, &above, |_| false).is_err());
        assert_eq!(archive_is(&manifest, tag, &above, below), Ok(sha.clone()));
        assert!(archive_is(&manifest, "v4.35.0-slean.1.10.0", &sha, below).is_err());
        assert!(archive_is("{}", tag, &sha, below).is_err());
        let list = |_: &str| Some(vec!["engines/slean-oracle/data/a.txt".to_string()]);
        let own = merge(tag, &sha, &parts);
        assert_eq!(corrected_above(&own, |_| None), Ok(vec![]));
        let mut mixed = parts.clone();
        mixed[2].checks[0].at = Some(above.clone());
        let v = merge(tag, &sha, &mixed);
        assert_eq!(verdict_holds(&v, tag, &sha, &CHECKS), Ok(()));
        let said = corrected_above(&v, list).unwrap();
        assert!(
            said.len() == 1 && said[0].contains(&above) && said[0].ends_with("data/a.txt"),
            "{said:?}"
        );
        let e = corrected_above(&v, |_| None).unwrap_err();
        assert!(e.contains("isn't above"), "{e}");
        assert_eq!(run_name(tag, &sha), format!("gate {tag} at {sha}"));
    }

    /// spec 035 FR35: `git log` [`LOG_FORMAT`] output reads back as its commits, bodies with
    /// their trailers.
    #[test]
    fn a_log_reads_back_as_its_commits() {
        let text = "first\x1fbody one\n\nSoundness-Fix: #1\n\x1e\nsecond\x1f\x1e\n";
        let log = parse_log(text);
        assert_eq!(log.len(), 2);
        assert_eq!(log[0].subject, "first");
        assert_eq!(
            trailer_ids(&log[0], TRAILER).collect::<Vec<_>>(),
            vec!["#1"]
        );
        assert_eq!(log[1], commit("second", ""));
    }
}
