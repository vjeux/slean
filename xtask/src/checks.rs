//! spec 004 FR82: every task of xtask's and every corpus of the oracle's, and what runs it. A check no
//! cycle ran could be wrong for weeks (Dec 21: 22 such checks, 6 of them failing): one that is in no
//! row of [`TABLE`] fails this module's test.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

/// What runs a task.
#[derive(Debug, PartialEq)]
pub(crate) enum Runs {
    /// This file of xtask's, in every cycle, before every push or before every release.
    In(&'static str),
    /// [`run_due`], every so many cycles, about so many minutes on 192 processors.
    Every(u64, u64),
    /// Whoever needs it: it makes, measures or pushes something.
    Tool,
    /// Nobody, though it checks something: why.
    No(&'static str),
}
use Runs::{Every, In, No, Tool};

const CYCLE: Runs = In("post_merge.rs");
const PRE_PUSH: Runs = In("prepush.rs");

type Table = &'static [(&'static str, Runs)];

/// The tasks with their arguments, a task's several checks a row each, but for the corpora of the other
/// Lean versions, which their own branches run. In a check that [`run_due`] runs, `{toolchain}` is the
/// cycle's toolchain, `{lean}` its `lean`, `{stock}` stock Lean's toolchain, `{lean4}` a checkout of
/// Lean's sources, `{repl}` the community's REPL ([`community_repl`]), and `{seed}` a number no cycle had
/// before.
pub(crate) const TABLE: Table = &[
    // The cycle's own steps, and what every push runs.
    ("oracle lean-tests", CYCLE),
    ("oracle slean-tests", CYCLE),
    ("oracle heartbeats", CYCLE),
    ("oracle mathlib-modules", CYCLE),
    ("oracle soundness-corpus", CYCLE),
    ("oracle soundness-fuzz", CYCLE),
    ("oracle ir-ownership", CYCLE),
    ("oracle kernel-fuzz", CYCLE),
    ("oracle export-fuzz", CYCLE),
    ("aot-bench", CYCLE),
    ("canary", CYCLE),
    ("ide-smoke", CYCLE),
    ("incr-check", CYCLE),
    ("lake-slean-check", CYCLE),
    ("lake-tests-check", CYCLE),
    ("lsp-replay", CYCLE),
    ("mathlib-edit-check", CYCLE),
    ("perf", CYCLE),
    ("session-stress", CYCLE),
    ("slean", CYCLE),
    ("startup", In("oracle.rs")),
    ("abi-verify", PRE_PUSH),
    ("builtin-attrs", PRE_PUSH),
    ("byname-check", PRE_PUSH),
    ("concurrency-check", PRE_PUSH),
    ("const-check", PRE_PUSH),
    ("elab-smoke", PRE_PUSH),
    ("env-check", PRE_PUSH),
    ("global-state", PRE_PUSH),
    ("lake-smoke", PRE_PUSH),
    ("lossy-check", PRE_PUSH),
    ("one-answer", PRE_PUSH),
    ("panic-positions", PRE_PUSH),
    ("spec-check", PRE_PUSH),
    ("stage5-ratchet", PRE_PUSH),
    ("unsafe-report", PRE_PUSH),
    // On a release's archive: the cycle's toolchain is of another profile.
    ("errors-alone", In("release_gate.rs")),
    ("stock-exports", In("release_gate.rs")),
    // The cycle's others, by [`run_due`].
    // Lean's compiled tests as slean compiles them from their IR: `oracle lean-tests` compiles their C.
    (
        "aot-bench --lean-src {lean4} --toolchain {toolchain} --pile compile --runs 1",
        Every(1, 5),
    ),
    ("alloc-stress --sanitizer address", Every(1, 2)),
    ("compiler-diff --slean {lean} --sample 3000", Every(1, 2)),
    // (Its sources and Mathlib's cache are GitHub's: a machine without it takes them from another's work directory.)
    (
        "corpus run --tier papers --out-of-the-box --jobs 64 --slean {toolchain} --reference {stock}",
        Every(1, 30),
    ),
    ("export-diff", Every(1, 3)),
    ("grammar-gen --check", Every(1, 1)),
    ("ir-heartbeats --slean {lean}", Every(1, 1)),
    ("lake-archive-check", Every(1, 1)),
    ("lake-catalog-check", Every(1, 1)),
    ("lake-cdn-check", Every(1, 1)),
    ("lake-custom-check", Every(1, 1)),
    (
        "lake-plan-check --toolchain {toolchain} --stock {stock} --fuzz 60 --seed {seed} --strace",
        Every(1, 4),
    ),
    ("lake-precompile-check", Every(1, 2)),
    ("lake-ram-check", Every(1, 1)),
    ("lake-repeats --lean-src {lean4}", Every(1, 3)),
    (
        "lake-upgrade",
        No("it needs the release before: whoever cuts the next one runs it (RELEASE.md)"),
    ),
    // (Stock Lean's kernel does not end on the two left out, and either answer would do.)
    (
        "oracle arena --strict --no-latest --exclude eta-struct-major --slean {lean}",
        Every(1, 3),
    ),
    ("oracle calls Init,Std --slean {lean}", Every(1, 15)),
    ("oracle calls Init,Std,Lean --slean {lean}", Every(8, 30)),
    (
        "oracle calls Init,Std,Lean --slean {lean} --slean-env SLEAN_JIT=1 \
         --slean-env SLEAN_TUNE=jit-threshold=1",
        Every(8, 30),
    ),
    (
        "oracle edits --strict --no-latest --slean {lean}",
        Every(1, 5),
    ),
    (
        "oracle elab-fuzz --strict --no-latest --slean {lean} --seed {seed}",
        Every(1, 1),
    ),
    (
        "oracle ir-fuzz --slean {toolchain} --stock {stock} --seed {seed} --cases 540 --jobs 20",
        Every(1, 5),
    ),
    // What slean keeps, or answers a quicker way than Lean, is looked at once more, and another answer ends the
    // process. (In the two left out the kernel says that its second look decided nothing.)
    (
        "oracle lean-tests --no-latest --slean {lean} --slean-env SLEAN_DEBUG=recheck \
         --exclude kernel_is_def_eq_equiv_manager",
        Every(1, 4),
    ),
    (
        "oracle slean-tests --no-latest --slean {lean} --slean-env SLEAN_DEBUG=recheck",
        Every(1, 3),
    ),
    (
        "oracle lean-bench --strict --no-latest --slean {lean}",
        Every(1, 5),
    ),
    (
        "oracle lean-core --strict --no-latest --slean {lean}",
        Every(1, 3),
    ),
    ("oracle kernel-rules --stock {stock}", Every(1, 8)),
    // Lean's programs interpreted, and with every function compiled at its first call: a cycle's run of all of
    // Lean's tests compiles only what runs some thousand times.
    (
        "oracle lean-tests --filter tests/compile --strict --no-latest --slean {lean} --slean-env SLEAN_JIT=0",
        Every(1, 1),
    ),
    (
        "oracle lean-tests --filter tests/compile --strict --no-latest --slean {lean} \
         --slean-env SLEAN_TUNE=jit-threshold=1",
        Every(1, 1),
    ),
    // (The same with each of the two ways to count references in every batch: a function's size decides otherwise. One
    // of them has Cranelift's verifier look at the code, the other compiles a function at its third call, together with
    // those that it has called: at the first it has called none. slean's own programs run once more so in `oracle
    // soundness-corpus`.)
    (
        "oracle lean-tests --filter tests/compile/ --strict --no-latest --slean {lean} \
         --slean-env SLEAN_TUNE=jit-threshold=1,jit-rc-inline-max=0 --slean-env SLEAN_DEBUG=cranelift-verify",
        Every(1, 1),
    ),
    (
        "oracle lean-tests --filter tests/compile/ --strict --no-latest --slean {lean} \
         --slean-env SLEAN_TUNE=jit-threshold=3,jit-rc-inline-max=1000000000",
        Every(1, 1),
    ),
    ("oracle library --slean {lean}", Every(1, 1)),
    ("op-bench --toolchain {toolchain}", Every(1, 4)),
    ("proof-check", Every(1, 1)),
    ("rt-tests --lean-src {lean4}", Every(1, 1)),
    (
        "rt-tests --lean-src {lean4} --dir engines/slean-rt/tests/lean",
        Every(1, 1),
    ),
    (
        "sessions-shuffled target/lake-tests/package --lean {lean}",
        Every(1, 8),
    ),
    ("slean-format-check", Every(1, 1)),
    ("snapshot test", Every(1, 1)),
    ("stale-code-check", Every(1, 3)),
    ("own-files-check", Every(1, 1)),
    ("stale-native-check --toolchain {toolchain}", Every(1, 4)),
    ("stock-names --check --stock {stock}", Every(1, 1)),
    ("c-functions --check --stock {stock}", Every(1, 1)),
    ("repl diff --repl {repl}", Every(1, 3)),
    ("verify-batch test --slean {lean}", Every(1, 1)),
    // What no cycle runs.
    (
        "batch-check",
        No("the cycle runs its parts: Lean's tests, lean-bench, Mathlib and the memory checker"),
    ),
    (
        "border-check",
        No("it needs packages of each Lean version: olean/db runs it before a release"),
    ),
    (
        "cdn-consumer-check",
        No("it reads the public packs: the release workflow runs it"),
    ),
    (
        "core-modules",
        No("`oracle library` compares the same modules, and more of them"),
    ),
    (
        "corpus",
        No(
            "the other tiers' packages come from GitHub: perf-corpus-lake runs them before a release",
        ),
    ),
    (
        "damage-check",
        No("it needs packages of each Lean version: olean/db runs it before a release"),
    ),
    (
        "oracle grh",
        No("its project comes from GitHub, and Mathlib covers it"),
    ),
    ("oracle lean-tests-smoke", No("part of `lean-tests`")),
    (
        "oracle mathlib",
        No("stock's kernel alone takes over an hour: the cycle runs slean's on stock's export"),
    ),
    ("oracle mathlib-slice", No("part of `mathlib-modules`")),
    (
        "port-drift",
        No(
            "it compares a port with the next Lean version's sources: whoever moves a branch runs it",
        ),
    ),
    (
        "pantograph",
        No("a benchmark of another project's program, which it needs built"),
    ),
    ("oracle tc-unifier-traces", No("part of `lean-tests`")),
    (
        "perf-tests",
        No("it measures speed, on an idle machine; `perf` watches the same code"),
    ),
    // What makes, measures or pushes something.
    ("abi-gen", Tool),
    ("cdn", Tool),
    ("ci-watch", Tool),
    ("coverage", Tool),
    ("dead-code", Tool),
    ("elab-prof", Tool),
    ("externs", Tool),
    ("fast-gate", Tool),
    ("grammar-gen", Tool),
    ("kbench", Tool),
    ("kbench-build", Tool),
    ("lander", Tool),
    ("lean-src", Tool),
    ("lowering-diff", Tool),
    ("lsp-open", Tool),
    ("merge-lines", Tool),
    ("module-ab", Tool),
    ("nightly", Tool),
    ("pack-convert", Tool),
    ("pack-package", Tool),
    ("pack-stats", Tool),
    ("pack-unpack", Tool),
    ("post-merge", Tool),
    ("pre-push", Tool),
    ("push", Tool),
    ("push-branch", Tool),
    ("undone", In("internal_names.rs")),
    ("record-report", Tool),
    ("release", Tool),
    ("rt-bench", Tool),
    ("slean-pack-toolchain", Tool),
    ("submit", Tool),
    ("sync-engines", Tool),
    ("tactic-prof", Tool),
    ("upstream-audit", Tool),
];

/// Whether `task` may compare slean with stock Lean: every one in [`TABLE`] that is no tool.
pub(crate) fn compares(task: &str) -> bool {
    let of = |row: &str| row.split(' ').next() == Some(task);
    TABLE
        .iter()
        .any(|(row, runs)| of(row) && *runs != Tool && task != "slean")
}

/// What a cycle last found of a check [`run_due`] ran.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct Ran {
    /// The number of the cycle, and the commit it checked.
    cycle: u64,
    head: String,
    secs: u64,
    passed: bool,
}

/// The checks due in the cycle numbered `cycle`, by what earlier ones found (`ran`): one never run, one
/// that failed, and one whose cycles are over.
fn due(table: Table, ran: &BTreeMap<String, Ran>, cycle: u64) -> Vec<(&'static str, u64)> {
    let of = |(name, runs): &(&'static str, Runs)| match runs {
        Every(cycles, minutes) => {
            let last = ran.get(*name);
            last.is_none_or(|r| !r.passed || cycle >= r.cycle + cycles)
                .then_some((*name, *minutes))
        }
        _ => None,
    };
    table.iter().filter_map(of).collect()
}

/// Where a cycle's checks find what they compare ([`TABLE`]).
struct Places {
    toolchain: PathBuf,
    stock: PathBuf,
    lean4: PathBuf,
    repl: PathBuf,
    seed: u64,
}

/// The community's REPL for Lean v4.36.0, which `repl diff` compares slean's with.
const REPL: (&str, &str) = (
    "https://github.com/leanprover-community/repl",
    "1b9fdf8ab81e52ba8651207c07e405129de2ffbe",
);

/// [`REPL`] in `dir`, built once by stock Lean's toolchain `stock`.
fn community_repl(dir: &Path, stock: &Path, logs: &Path) -> Result<(), String> {
    slean_oracle::fetch::git_checkout(REPL.0, REPL.1, dir, logs)?;
    if dir.join(".lake/build/bin/repl").is_file() {
        return Ok(());
    }
    let path = std::env::var_os("PATH").unwrap_or_default();
    let path = std::iter::once(stock.join("bin")).chain(std::env::split_paths(&path));
    let out = slean_oracle::toolchain::users_command(&stock.join("bin").join("lake"))
        .arg("build")
        .env(
            "PATH",
            std::env::join_paths(path).map_err(|e| e.to_string())?,
        )
        .current_dir(dir)
        .output()
        .map_err(|e| format!("lake build of the community's REPL: {e}"))?;
    if out.status.success() {
        return Ok(());
    }
    Err(format!(
        "stock Lean did not build the community's REPL: {}",
        slean_oracle::slean::truncate(&String::from_utf8_lossy(&out.stdout), 600)
    ))
}

impl Places {
    /// `row`'s task and arguments, each `{…}` filled in.
    fn args(&self, row: &str) -> Vec<String> {
        let path = |p: &Path| p.to_string_lossy().into_owned();
        row.split(' ')
            .map(|w| match w {
                "{toolchain}" => path(&self.toolchain),
                "{lean}" => path(&self.toolchain.join("bin").join("lean")),
                "{stock}" => path(&self.stock),
                "{lean4}" => path(&self.lean4),
                "{repl}" => path(&self.repl),
                "{seed}" => self.seed.to_string(),
                w => w.to_string(),
            })
            .collect()
    }
}

/// Runs each check due in the cycle numbered `cycle` with the toolchain built of `head`, records it in
/// `ran`, and gives its line, then one naming the last run of every other.
pub(crate) fn run_due(
    root: &Path,
    head: &str,
    cycle: u64,
    ran: &mut BTreeMap<String, Ran>,
) -> Vec<Result<String, String>> {
    let work = crate::oracle::work_dir(None);
    let places = Places {
        toolchain: root.join("target").join("slean-toolchain"),
        stock: match crate::abi_gen::resolve_sysroot() {
            Ok(dir) => dir,
            Err(e) => return vec![Err(format!("post-merge: {head}: checks FAIL: {e}"))],
        },
        lean4: work.join("src").join("lean4"),
        repl: work.join("src").join("repl"),
        seed: u64::from_str_radix(head, 16).unwrap_or(0) + cycle,
    };
    let mut lines = vec![];
    for (name, minutes) in due(TABLE, ran, cycle) {
        let args = places.args(name);
        let t = std::time::Instant::now();
        let there = if name.contains("{repl}") {
            community_repl(&places.repl, &places.stock, &work.join("logs"))
        } else {
            Ok(())
        };
        let r = there.and_then(|()| run_one(root, &args, minutes));
        let secs = t.elapsed().as_secs();
        let task = args.join(" ");
        let line = match &r {
            Ok(said) => format!("post-merge: {head}: {task} PASS in {secs} s ({said})"),
            Err(why) => format!("post-merge: {head}: {task} FAIL in {secs} s: {why}"),
        };
        println!("{line}");
        let head = head.to_string();
        let passed = r.is_ok();
        ran.insert(
            name.into(),
            Ran {
                cycle,
                head,
                secs,
                passed,
            },
        );
        lines.push(if passed { Ok(line) } else { Err(line) });
    }
    if let Some(line) = not_run(TABLE, ran, cycle, head) {
        println!("{line}");
    }
    lines
}

/// The line of the checks the cycle numbered `cycle` left out, each with its last run.
fn not_run(table: Table, ran: &BTreeMap<String, Ran>, cycle: u64, head: &str) -> Option<String> {
    let left: Vec<String> = table
        .iter()
        .filter(|(_, runs)| matches!(runs, Every(..)))
        .filter_map(|(name, _)| ran.get(*name).map(|r| (name, r)))
        .filter(|(_, r)| r.cycle != cycle)
        .map(|(name, r)| {
            format!(
                "{name} (right {} cycles ago, at {})",
                cycle - r.cycle,
                r.head
            )
        })
        .collect();
    (!left.is_empty())
        .then(|| format!("post-merge: {head}: not run this time: {}", left.join("; ")))
}

/// Runs xtask with `args`, ended after four times its `minutes` and at least ten: its last line, or
/// why it failed.
fn run_one(root: &Path, args: &[String], minutes: u64) -> Result<String, String> {
    let limit = std::time::Duration::from_secs(60 * (4 * minutes).max(10));
    let (out, in_time) = crate::lander::run_with_budget(
        Command::new("cargo")
            .arg("xtask")
            .args(args)
            .current_dir(root),
        limit,
    )
    .map_err(|e| format!("cargo xtask: {e}"))?;
    let text = [&out.stdout, &out.stderr].map(|o| String::from_utf8_lossy(o).into_owned());
    print!("{}", text[0]);
    let last = |t: &str| {
        let line = t.lines().rev().find(|l| !l.trim().is_empty());
        slean_oracle::slean::truncate(line.unwrap_or("").trim(), 200)
    };
    if !in_time {
        return Err(format!("ended after {} min", limit.as_secs() / 60));
    }
    if out.status.success() {
        return Ok(last(&text[0]));
    }
    let why = text[1].split_once("error: ").map(|(_, w)| w.trim());
    Err(why.map_or_else(
        || last(&text[1]),
        |w| slean_oracle::slean::truncate(w, 1200),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    /// spec 004 FR82: every task xtask dispatches and every corpus of the oracle's is in the table, and
    /// nothing else; a row naming the file that runs a check is right; a check nobody runs has its
    /// reason.
    #[test]
    fn every_check_is_in_the_table() {
        // Each task with the function that runs it, as main.rs dispatches it.
        let dispatch: BTreeMap<&str, &str> = include_str!("main.rs")
            .lines()
            .filter_map(|l| l.trim().strip_prefix("Some(\"")?.split_once("\") => "))
            .collect();
        let mut there: BTreeSet<String> = dispatch
            .keys()
            .map(|t| t.to_string())
            .filter(|t| t != "oracle")
            .collect();
        assert!(
            there.contains("lake-slean-check"),
            "main.rs's tasks are read"
        );
        let corpora = slean_oracle::corpora::all();
        let own = crate::oracle::OWN_CORPORA.iter().map(|(name, _)| *name);
        there.extend(
            corpora
                .iter()
                .map(|c| c.name())
                .filter(|n| !n.contains("-4."))
                .chain(own)
                .map(|n| format!("oracle {n}")),
        );
        let first = |row: &str| {
            let words = if row.starts_with("oracle ") { 2 } else { 1 };
            row.split(' ').take(words).collect::<Vec<_>>().join(" ")
        };
        let listed: BTreeSet<String> = TABLE.iter().map(|(row, _)| first(row)).collect();
        let without: Vec<&String> = there.difference(&listed).collect();
        assert!(without.is_empty(), "in no row of checks.rs: {without:?}");
        let gone: Vec<&String> = listed.difference(&there).collect();
        assert!(gone.is_empty(), "no task or corpus: {gone:?}");
        let names: BTreeSet<&str> = TABLE.iter().map(|(row, _)| *row).collect();
        assert_eq!(names.len(), TABLE.len(), "a row twice");
        let src = crate::util::repo_root().join("xtask/src");
        for (row, runs) in TABLE {
            match runs {
                In(file) => {
                    let text = std::fs::read_to_string(src.join(file)).unwrap();
                    let code = |l: &&str| !l.trim_start().starts_with("//");
                    let text: String = text.lines().filter(code).collect::<Vec<_>>().join("\n");
                    let task = first(row);
                    let task = task.split(' ').next_back().unwrap();
                    let module = dispatch.get(task).and_then(|f| f.split_once("::"));
                    assert!(
                        text.contains(&format!("\"{task}\""))
                            || module.is_some_and(|(m, _)| text.contains(&format!("{m}::"))),
                        "{file} does not run {row}"
                    );
                }
                No(why) => assert!(why.len() > 5, "{row}: no reason"),
                Every(cycles, minutes) => assert!(*cycles > 0 && *minutes > 0, "{row}"),
                Tool => {}
            }
        }
    }

    /// spec 004 FR82: a check is due when it never ran, when it failed, and when its cycles are over; the
    /// line of the others names the last run of each.
    #[test]
    fn a_check_is_due_when_its_cycles_are_over_or_it_failed() {
        const T: Table = &[
            ("a", Every(1, 3)),
            ("slow", Every(2, 9)),
            ("b", CYCLE),
            ("c", Tool),
        ];
        let all = due(T, &BTreeMap::new(), 7);
        assert_eq!(all, [("a", 3), ("slow", 9)]);
        let ran = |passed: bool| Ran {
            cycle: 7,
            head: "abc".into(),
            secs: 1,
            passed,
        };
        let mut found = BTreeMap::from(["a", "slow"].map(|n| (n.to_string(), ran(true))));
        assert_eq!(due(T, &found, 7), []);
        assert_eq!(due(T, &found, 8), [("a", 3)]);
        assert_eq!(due(T, &found, 9), all);
        assert_eq!(not_run(T, &found, 7, "h"), None);
        found.get_mut("a").unwrap().cycle = 8;
        assert_eq!(
            not_run(T, &found, 8, "h").unwrap(),
            "post-merge: h: not run this time: slow (right 1 cycles ago, at abc)"
        );
        found.insert("slow".into(), ran(false));
        assert_eq!(due(T, &found, 7), [("slow", 9)]);
    }

    /// spec 004 FR82: a check's arguments, with the cycle's paths and a seed of its own.
    #[test]
    fn a_rows_places_are_filled_in() {
        let places = Places {
            toolchain: "/t".into(),
            stock: "/s".into(),
            lean4: "/l".into(),
            repl: "/r".into(),
            seed: 9,
        };
        assert_eq!(
            places.args("oracle x --slean {lean} --seed {seed}"),
            ["oracle", "x", "--slean", "/t/bin/lean", "--seed", "9"]
        );
        for (row, _) in TABLE {
            assert!(!places.args(row).iter().any(|a| a.contains('{')), "{row}");
        }
    }
}
