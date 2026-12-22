//! `cargo xtask post-merge`: one cycle of the exhaustive suites on `main` after landing (spec
//! 004 FR6 / DEC-6: the merge gate stays within 5 minutes, so every lean-tests item, Mathlib and
//! the rest run continuously on main instead; a failure is bisected to its commit, whose owner
//! fixes forward or reverts).

use slean_oracle::report::Report;
use std::path::Path;
use std::process::Command;

pub const USAGE: &str =
    "  post-merge [--mathlib-hours H] [--versions-hours H] [--no-versions] [--version-tests V]
      [--no-version-tests] [--no-bisect] [--bisect-async] [--bisect-worker] [--no-perf] [--no-canary] [--no-memcheck] [--no-windows] [--no-determinism] [--no-heartbeats] [--no-session-stress] [--no-tsan] [--no-executables] [--no-soundness] [--no-crates] [--no-lake] [--no-mathlib-edits] [--no-lake-tests] [--no-checks] [-j N] [--mathlib-jobs N] [--mathlib-lake-workers]
      One post-merge cycle on origin/main (spec 004 FR6, DEC-6), in this tree: fetches, checks out
      main, builds the toolchain (incremental), runs every lean-tests item (`oracle lean-tests
      --landing-gate --full-corpus`: the standing declines only, the selftests, startup). Failures
      the last green commit passed are bisected over the commits between them (each candidate
      rebuilt, only the failing tests rerun) and the first failing commit is printed. Every H
      hours (default 4) it also runs mathlib-modules --strict. Each cycle measures lean-bench's
      PERF_ITEMS (instructions:u and peak RSS) against the previous cycle and bisects an item over
      +5% instructions or +10% peak RSS (`--no-perf` skips it). Then the default-path canary (spec 004
      FR49, `cargo xtask canary`: the session server on, each run watched whole), in the build's layout
      and in the release's (lib/lean/core.slean, made from the build), against its last cycles, bisecting an item over +15% wall time or +20% whole-tree Pss_Anon (`--no-canary`
      skips it). Then the multi-session memory check (spec 004 FR52): lean-bench's 40-module
      lake-parallel built cold by the `--memcheck` toolchain, lake's in-process sessions on, failing on
      any memory report and bisecting from its last pass (`--no-memcheck` skips it), and type-checks
      the workspace for Windows (x86_64-pc-windows-gnullvm, with mingw's C compiler; spec 004 FR57;
      `--no-windows` skips it), and compiles stdlib's Init/NotationExtra, Std/Sat/AIG/Basic and six
      more files in rotation twice each, comparing their outputs byte for byte (spec 004 FR59;
      `--no-determinism` skips it), and runs the oracle's heartbeats corpus, failing on any command
      charging more than twice Lean's heartbeats (spec 004 FR61, spec 040 FR90; `--no-heartbeats`
      skips it), and runs the multi-session stress with the cycle's toolchain (`cargo xtask
      session-stress`, spec 004 FR62, spec 044 FR31), then its ThreadSanitizer form (`--tsan`,
      with the nightly the box holds; `--no-tsan` skips it, `--no-session-stress` both), and builds
      Lean's compile_bench programs as executables with the cycle's toolchain and runs them
      against Lean's (`aot-bench --runs 1`, spec 004 FR63), failing on a program that ran at the
      last check and does not now (`--no-executables` skips it), and runs the adversarial
      soundness corpus and the soundness fuzzers against stock Lean (`oracle soundness-corpus`,
      `oracle soundness-fuzz`), random declarations and exports for the kernel, others every
      cycle (`oracle kernel-fuzz`, `oracle export-fuzz`, spec 040 FR100, FR102), the ownership checker on the IR slean lowers (`oracle ir-ownership`,
      spec 048 FR3), the kernel on stock Lean's exports of `Init`, `Std` and Mathlib, and
      the scenarios of commands reused after an edit (`incr-check`, `lsp-replay`), failing on any red
      one (spec 004 FR68; `--no-soundness` skips them), every crate's tests, a
      crate whose tests do not build failing too (FR74; `--no-crates`), and slean's `lake` against
      stock Lake step by step (`lake-slean-check`, FR75; `--no-lake`), and builds Mathlib with
      one `lake build` and again after each of six edits (`mathlib-edit-check`, FR76; `--no-mathlib-edits`),
      and Lean's own tests as one package (`lake-tests-check`, FR78; `--no-lake-tests`), and runs
      each other check that is due (FR82's table, `xtask/src/checks.rs`; `--no-checks`). Exits 1 on new
      failures or regressions. `-j N` caps every oracle run's parallel jobs (a shared box's standing cap); `--mathlib-jobs N` caps the Mathlib pass instead, and
      `--mathlib-lake-workers` runs its slean side in `lean --lake-worker` processes (spec 040 FR86). Every
      H hours (default 2) it also checks that the other supported Lean versions (OTHER_VERSIONS)
      still compile (`--no-versions` skips it), and each cycle runs one of them's lean-tests in
      rotation (`--version-tests V` runs V, `--no-version-tests` none). State in
      ~/.cache/slean/post-merge.json; a cycle on an unchanged main does nothing. `--bisect-async`
      (spec 004 FR55) queues its new failures for the bisect worker instead of bisecting them, and
      bisects no performance, canary, memcheck or Mathlib regression, so a cycle never waits on a
      bisection;
      `--bisect-worker`, run in a worktree of its own (its own XDG_CACHE_HOME), bisects the queued
      failures and appends each culprit to ~/.cache/slean/post-merge-bisect-results.log.
";

#[derive(Default, serde::Serialize, serde::Deserialize)]
struct State {
    last_run: Option<String>,
    last_green: Option<String>,
    failing: Vec<String>,
    last_mathlib_unix: u64,
    /// spec 004 FR6: the performance check's baseline (none before its first cycle).
    #[serde(default)]
    perf_base: Option<PerfBase>,
    /// spec 004 FR49: the default-path canary's baseline (none before its first cycle).
    #[serde(default)]
    canary_base: Option<PerfBase>,
    /// spec 004 FR49: the canary's baseline in the release layout.
    #[serde(default)]
    canary_release_base: Option<PerfBase>,
    /// spec 004 FR52: the last commit the multi-session memcheck build passed at.
    #[serde(default)]
    last_memcheck_green: Option<String>,
    /// spec 004 FR6, spec 036 FR5: when the other supported Lean versions were last compiled.
    #[serde(default)]
    last_versions_unix: u64,
    /// spec 004 FR6: the modules the last Mathlib pass failed, and the last commit it passed at.
    #[serde(default)]
    mathlib_failing: Vec<String>,
    #[serde(default)]
    last_mathlib_green: Option<String>,
    /// spec 004 FR6 (layer 2): the next other version whose lean-tests a cycle runs, and each
    /// version's failing tests at its last run.
    #[serde(default)]
    version_rotation: usize,
    #[serde(default)]
    version_failing: std::collections::BTreeMap<String, Vec<String>>,
    /// spec 004 FR6: the last head whose lean-tests ran (its failures are `failing`): every new
    /// failure passed there.
    #[serde(default)]
    last_tested: Option<String>,
    /// spec 040 FR45: the tests that passed on the kernel's error wording alone at the last tested
    /// head (spec 001 DEC-6).
    #[serde(default)]
    wording_exempt: Vec<String>,
    /// spec 004 FR63: the compile_bench programs the last executables check could not run (none
    /// before its first cycle).
    #[serde(default)]
    exe_failing: Option<Vec<String>>,
    /// spec 004 FR82: how many cycles there were, and the last run of each check of the table's own.
    #[serde(default)]
    cycles: u64,
    #[serde(default)]
    checks: std::collections::BTreeMap<String, crate::checks::Ran>,
}

/// spec 004 FR6: the lean-tests line's verdict: the tests' own (a startup gate failing is reported
/// apart), or that they did not run.
pub fn tests_verdict(ran: bool, none_failing: bool) -> &'static str {
    match (ran, none_failing) {
        (false, _) => "DID NOT RUN",
        (true, true) => "PASS",
        (true, false) => "FAIL",
    }
}

/// spec 004 FR55: a bisection the cycle leaves to the bisect worker (`--bisect-async`): the new
/// failures (lean-tests' and slean-tests' items) between the last tested head and this one.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
struct BisectJob {
    good: String,
    bad: String,
    items: Vec<String>,
}

fn queue_path() -> std::path::PathBuf {
    state_path().with_file_name("post-merge-bisect-queue.json")
}

fn read_queue() -> Vec<BisectJob> {
    read_queue_at(&queue_path())
}

fn read_queue_at(path: &Path) -> Vec<BisectJob> {
    std::fs::read_to_string(path)
        .ok()
        .and_then(|t| serde_json::from_str(&t).ok())
        .unwrap_or_default()
}

fn write_queue(queue: &[BisectJob]) {
    write_queue_at(&queue_path(), queue)
}

fn write_queue_at(path: &Path, queue: &[BisectJob]) {
    if let Some(d) = path.parent() {
        let _ = std::fs::create_dir_all(d);
    }
    let _ = std::fs::write(
        path,
        serde_json::to_string_pretty(queue).unwrap_or_default(),
    );
}

/// spec 004 FR6: the first failing commits of `fresh` between `green` and `head`, each with the
/// items it broke: each candidate built in `root`, only the items still failing rerun.
fn bisect_new_failures(
    root: &Path,
    green: &str,
    head: &str,
    fresh: &[String],
) -> Result<Vec<(String, Vec<String>)>, String> {
    let list = git(
        root,
        &[
            "rev-list",
            "--reverse",
            "--first-parent",
            &format!("{green}..{head}"),
        ],
    )?;
    let commits: Vec<String> = list.lines().map(String::from).collect();
    if commits.len() <= 1 {
        return Ok(if commits.is_empty() {
            vec![]
        } else {
            vec![(culprit_line(root, &commits, (0, 0)), fresh.to_vec())]
        });
    }
    let found = culprits(commits.len(), fresh, |i, rest| {
        let c = &commits[i];
        if !build(root, c)? {
            println!("post-merge: bisect {c}: does not build on its own (skipped)");
            return Ok(None);
        }
        let f = items_failing(root, rest)?;
        let verdict = match f.len() {
            0 => "good".to_string(),
            k if k == rest.len() => "bad".to_string(),
            k => format!("bad for {k} of {}: {}", rest.len(), f.join(", ")),
        };
        println!("post-merge: bisect {c}: {verdict}");
        Ok(Some(f))
    })?;
    Ok(found
        .into_iter()
        .map(|(run, items)| (culprit_line(root, &commits, run), items))
        .collect())
}

/// spec 004 FR55: `--bisect-worker`: bisects the queued jobs, oldest first, in this tree (a worktree
/// of its own, its oracle directory its own through XDG_CACHE_HOME, so the cycle's runs never wait
/// on it), printing each culprit and appending it to post-merge-bisect-results.log; returns when
/// the queue is empty.
fn bisect_worker(root: &Path) -> Result<(), String> {
    git(root, &["fetch", "-q", "origin"])?;
    loop {
        let mut queue = read_queue();
        if queue.is_empty() {
            println!("post-merge: the bisect queue is empty");
            return Ok(());
        }
        let job = queue.remove(0);
        write_queue(&queue);
        println!(
            "post-merge: bisecting {} new failure(s) over ({}, {}]",
            job.items.len(),
            job.good,
            job.bad
        );
        let groups = bisect_new_failures(root, &job.good, &job.bad, &job.items)?;
        let mut text = format!("post-merge: bisect of ({}, {}]:\n", job.good, job.bad);
        for (c, items) in &groups {
            text.push_str(&format!("post-merge: CULPRIT {c}\n"));
            for id in items.iter().take(20) {
                text.push_str(&format!("post-merge: new failure {id}\n"));
            }
        }
        print!("{text}");
        use std::io::Write as _;
        if let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(state_path().with_file_name("post-merge-bisect-results.log"))
        {
            let _ = f.write_all(text.as_bytes());
        }
    }
}

/// spec 004 FR59: the stdlib files every cycle compiles twice (vjeux, Dec 19: these two wrote different
/// `.olean`s from run to run), before its rotating sample.
const DETERMINISM_FILES: [&str; 2] = ["Init/NotationExtra.lean", "Std/Sat/AIG/Basic.lean"];

/// spec 004 FR59: how many more stdlib files each cycle compiles twice, in rotation.
const DETERMINISM_SAMPLE: usize = 6;

/// spec 004 FR59: the files a cycle checks: [`DETERMINISM_FILES`], then [`DETERMINISM_SAMPLE`]
/// consecutive files of `all` (stdlib's sources, sorted) from a place `rotation` picks, so that
/// successive cycles cover the library.
fn determinism_files(all: &[String], rotation: u64) -> Vec<String> {
    let mut files: Vec<String> = DETERMINISM_FILES.iter().map(|s| s.to_string()).collect();
    if !all.is_empty() {
        let start = (rotation % all.len() as u64) as usize;
        for k in 0..DETERMINISM_SAMPLE.min(all.len()) {
            let f = &all[(start + k) % all.len()];
            if !files.contains(f) {
                files.push(f.clone());
            }
        }
    }
    files
}

/// spec 004 FR59: the outputs that differ between two runs' output directories, by name (a file one
/// side lacks differs).
fn outputs_differ(a: &Path, b: &Path) -> Vec<String> {
    let names = |d: &Path| -> std::collections::BTreeSet<String> {
        std::fs::read_dir(d)
            .map(|rd| {
                rd.flatten()
                    .map(|e| e.file_name().to_string_lossy().to_string())
                    .collect()
            })
            .unwrap_or_default()
    };
    let all: std::collections::BTreeSet<String> = names(a).union(&names(b)).cloned().collect();
    all.into_iter()
        .filter(|n| std::fs::read(a.join(n)).ok() != std::fs::read(b.join(n)).ok())
        .collect()
}

/// spec 004 FR59: each of a cycle's files ([`determinism_files`] of stdlib's Init and Std sources)
/// compiled twice by the cycle's toolchain, in-process (a runtime and cache directory of its own
/// each, the session server off), all at once, its outputs (`.olean` and its parts, `.ilean`, `.c`)
/// compared byte for byte. The files checked, and each that differed with the outputs that did.
fn determinism_check(root: &Path, rotation: u64) -> Result<(Vec<String>, Vec<String>), String> {
    let src = root.join("stdlib/src");
    let lean = root.join("target/slean-toolchain/bin/lean");
    let mut all = Vec::new();
    let mut todo = vec![src.join("Init"), src.join("Std")];
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d)
            .map_err(|e| format!("{}: {e}", d.display()))?
            .flatten()
        {
            let p = e.path();
            if p.is_dir() {
                todo.push(p);
            } else if p.extension().is_some_and(|x| x == "lean")
                && let Ok(rel) = p.strip_prefix(&src)
            {
                all.push(rel.to_string_lossy().to_string());
            }
        }
    }
    all.sort();
    let files = determinism_files(&all, rotation);
    let scratch = root.join("target/determinism");
    let _ = std::fs::remove_dir_all(&scratch);
    let runs: Vec<Result<(), String>> = std::thread::scope(|s| {
        let handles: Vec<_> = files
            .iter()
            .enumerate()
            .flat_map(|(i, f)| [(i, f, "a"), (i, f, "b")])
            .map(|(i, f, side)| {
                let (lean, src, dir) = (&lean, &src, scratch.join(format!("{i}/{side}")));
                s.spawn(move || -> Result<(), String> {
                    std::fs::create_dir_all(dir.join("out"))
                        .map_err(|e| format!("{}: {e}", dir.display()))?;
                    let o = Command::new(lean)
                        .arg(format!("--root={}", src.display()))
                        .arg("-o")
                        .arg(dir.join("out/m.olean"))
                        .arg("-i")
                        .arg(dir.join("out/m.ilean"))
                        .arg("-c")
                        .arg(dir.join("out/m.c"))
                        .arg(src.join(f))
                        .env("XDG_RUNTIME_DIR", dir.join("run"))
                        .env("XDG_CACHE_HOME", dir.join("cache"))
                        .env("SLEAN_INTERNAL_NO_SESSION_SERVER", "1")
                        .env_remove("LEAN_PATH")
                        .current_dir(&dir)
                        .output()
                        .map_err(|e| format!("{f}: {e}"))?;
                    if o.status.success() {
                        Ok(())
                    } else {
                        let text = String::from_utf8_lossy(&o.stdout).to_string()
                            + &String::from_utf8_lossy(&o.stderr);
                        let first = text.lines().find(|l| l.contains("error")).unwrap_or("");
                        Err(format!(
                            "{f} does not compile ({}): {}",
                            o.status,
                            first.trim()
                        ))
                    }
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("a run panicked".into())))
            .collect()
    });
    if let Some(e) = runs.into_iter().find_map(Result::err) {
        return Err(e);
    }
    let differ = files
        .iter()
        .enumerate()
        .filter_map(|(i, f)| {
            let d = scratch.join(i.to_string());
            let outs = outputs_differ(&d.join("a/out"), &d.join("b/out"));
            (!outs.is_empty()).then(|| format!("{f} ({})", outs.join(", ")))
        })
        .collect();
    Ok((files, differ))
}

/// spec 004 FR57: the target the Windows cross-check type-checks for.
const WINDOWS_TARGET: &str = "x86_64-pc-windows-gnullvm";

/// spec 004 FR57: the workspace type-checked for Windows from this Linux box, so Unix-only code fails
/// the cycle instead of a release run (Dec 19: sixteen Unix-only errors reached Windows between
/// releases 1.6.0 and 1.7.0, found by two release runs). mingw's C compiler builds the C `-sys`
/// crates; the `cplusplus` and `cxxbridge1` build scripts, which need a C++ compiler, are
/// overridden, since `cargo check` links nothing (runtime's recipe). Its own target directory keeps
/// the Linux build warm. The errors, each with its location; none when it passed.
fn windows_check(root: &Path) -> Result<Vec<String>, String> {
    let o = Command::new("cargo")
        .args([
            "check",
            "--workspace",
            "--all-targets",
            "--target",
            WINDOWS_TARGET,
            "--keep-going",
            "--config",
            "target.x86_64-pc-windows-gnullvm.cplusplus.rustc-link-lib=[]",
            "--config",
            "target.x86_64-pc-windows-gnullvm.cxxbridge1.rustc-link-lib=[]",
        ])
        .env("CARGO_TARGET_DIR", root.join("target/windows-check"))
        .env("CC_x86_64_pc_windows_gnullvm", "x86_64-w64-mingw32-gcc")
        .env("AR_x86_64_pc_windows_gnullvm", "x86_64-w64-mingw32-ar")
        .current_dir(root)
        .output()
        .map_err(|e| format!("cargo check --target {WINDOWS_TARGET}: {e}"))?;
    let text = String::from_utf8_lossy(&o.stderr);
    let errors = cargo_errors(&text);
    if errors.is_empty() && !o.status.success() {
        let tail: Vec<&str> = text.lines().rev().take(8).collect();
        return Err(tail.into_iter().rev().collect::<Vec<_>>().join(" / "));
    }
    Ok(errors)
}

/// A `cargo check` run's errors, each with the location cargo prints under it: its lines starting
/// with `error`, less cargo's own summaries of them.
fn cargo_errors(text: &str) -> Vec<String> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    for (i, l) in lines.iter().enumerate() {
        if !l.starts_with("error")
            || l.starts_with("error: could not compile")
            || l.starts_with("error: aborting")
            || l.starts_with("error: build failed")
        {
            continue;
        }
        let at = lines[i + 1..]
            .iter()
            .take(3)
            .find_map(|n| n.trim_start().strip_prefix("--> "));
        out.push(match at {
            Some(at) => format!("{l} ({at})"),
            None => l.to_string(),
        });
    }
    out
}

/// spec 004 FR6: a cycle's failures and its tested head, for the next cycle's new failures and its
/// bisections. A cycle whose Lean tests did not run tested nothing of theirs: it keeps the last
/// run's failures of theirs and the last tested head, so the next cycle neither calls their old
/// failures new nor bisects them from a head where they never ran (Dec 19: cycle 333's tests stopped
/// at the gate's snapshot test, and cycle 334 took 19 older failures for new and bisected them from
/// cycle 333's head, blaming the first commit of its range for failures it had not caused).
fn record_failures(state: &mut State, head: &str, failing: Vec<String>, tests_ran: bool) {
    if tests_ran {
        state.failing = failing;
        state.last_tested = Some(head.to_string());
    } else {
        let mut kept: Vec<String> = state
            .failing
            .iter()
            .filter(|i| !i.starts_with(SLEAN_TESTS_PREFIX))
            .cloned()
            .collect();
        kept.extend(
            failing
                .into_iter()
                .filter(|i| i.starts_with(SLEAN_TESTS_PREFIX)),
        );
        state.failing = kept;
    }
}

/// spec 004 FR6: where a bisection of new failures starts: the last tested head, at which each of
/// them passed, else the last green one (Dec 16, cycle 213: from the last green head, tests/lake/
/// tests/ltar was blamed on its first break, which a fix had cleared before it broke again).
fn bisect_base(state: &State) -> Option<String> {
    state
        .last_tested
        .clone()
        .or_else(|| state.last_green.clone())
}

/// The directories of slean's cache root that hold nothing slean itself concluded: the cores, and xtask's
/// own (stock Lean's exports, the landing gates' results, Lean's sources, a release's pinned assets).
const XTASKS: [&str; 5] = [
    "dev-core",
    "kernel-exports",
    "landing-gates",
    "lean-src",
    "release-deps",
];

/// spec 004 FR81: a cycle starts without what an earlier slean concluded: removes slean's caches at
/// `root` (the `.olean` files that passed its validation, module summaries, Lake configurations, proofs,
/// plugin shims) but the cores, each its own compiler's. What xtask keeps there stays ([`XTASKS`], the
/// lander's lists, the cycles' state).
fn forget_earlier_slean(root: &Path) -> Result<(), String> {
    for e in std::fs::read_dir(root).into_iter().flatten().flatten() {
        let (path, name) = (e.path(), e.file_name());
        let name = name.to_string_lossy();
        let gone = if path.is_dir() && !XTASKS.contains(&name.as_ref()) {
            std::fs::remove_dir_all(&path)
        } else if name.starts_with("olean-validated") {
            std::fs::remove_file(&path)
        } else {
            continue;
        };
        gone.map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(())
}

fn state_path() -> std::path::PathBuf {
    std::path::PathBuf::from(std::env::var_os("HOME").unwrap_or_default())
        .join(".cache/slean/post-merge.json")
}

fn git(root: &Path, args: &[&str]) -> Result<String, String> {
    let o = Command::new("git")
        .args(args)
        .current_dir(root)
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

/// spec 004 FR6: the cap on the oracle's parallel jobs (`post-merge -j N`; a shared box's standing
/// cap): every `oracle` run of the cycle gets `-j N`, or keeps its own `-j` when that is lower.
static JOBS: std::sync::OnceLock<usize> = std::sync::OnceLock::new();

/// spec 004 FR6: the Mathlib pass's own cap (`post-merge --mathlib-jobs N`; default the `-j` cap): a
/// Mathlib module peaks at 1.7 GiB at the 99th percentile (Dec 17), far under lean-tests' heaviest
/// items, so a shared box can run more of them than its standing cap.
static MATHLIB_JOBS: std::sync::OnceLock<usize> = std::sync::OnceLock::new();

/// The value of `flag N` in `args` (a positive number), if given.
fn count_arg(args: &[String], flag: &str) -> Option<usize> {
    args.iter()
        .position(|a| a == flag)
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|j| *j > 0)
}

/// `args` of an `xtask` run with the jobs cap applied (only to `oracle` runs).
pub fn with_jobs(args: &[&str], cap: Option<usize>) -> Vec<String> {
    let mut a: Vec<String> = args.iter().map(|s| s.to_string()).collect();
    let Some(cap) = cap.filter(|_| a.first().map(String::as_str) == Some("oracle")) else {
        return a;
    };
    match a.iter().position(|x| x == "-j" || x == "--jobs") {
        Some(i) if i + 1 < a.len() => {
            let own: usize = a[i + 1].parse().unwrap_or(cap);
            a[i + 1] = own.min(cap).to_string();
        }
        _ => {
            a.push("-j".into());
            a.push(cap.to_string());
        }
    }
    a
}

fn xtask(root: &Path, args: &[&str]) -> Result<bool, String> {
    xtask_capped(root, args, JOBS.get().copied())
}

/// [`xtask`] with the jobs cap given.
fn xtask_capped(root: &Path, args: &[&str], cap: Option<usize>) -> Result<bool, String> {
    let args = with_jobs(args, cap);
    let st = Command::new("cargo")
        .arg("xtask")
        .args(&args)
        .current_dir(root)
        .status()
        .map_err(|e| format!("cargo xtask {}: {e}", args.join(" ")))?;
    Ok(st.success())
}

/// Checks out `rev` (detached; generated and build outputs stay) and builds its toolchain:
/// `xtask slean`, after `xtask stdlib` in a tree that still has it (spec 004 FR6: main deleted it
/// with the C compile path, Dec 16; a bisection still builds older commits).
fn build(root: &Path, rev: &str) -> Result<bool, String> {
    Ok(checkout(root, rev)? && xtask(root, &["slean"])?)
}

/// Checks `rev` out in `root`, its sources cleaned, and builds what such a revision builds before
/// its toolchain (`xtask stdlib`, where it has one); false when that fails.
fn checkout(root: &Path, rev: &str) -> Result<bool, String> {
    git(root, &["checkout", "-q", "-f", "--detach", rev])?;
    git(
        root,
        &[
            "clean", "-fdq", "--", "crates", "engines", "ports", "xtask", "specs",
        ],
    )?;
    let main_rs = std::fs::read_to_string(root.join("xtask/src/main.rs")).unwrap_or_default();
    Ok(!has_task(&main_rs, "stdlib") || xtask(root, &["stdlib"])?)
}

/// Whether xtask's `main.rs` (its text) dispatches task `name`.
pub fn has_task(main_rs: &str, name: &str) -> bool {
    main_rs.contains(&format!("Some(\"{name}\") =>"))
}

/// spec 040 FR101: `what`'s items in the report `now` cost what they did in the last cycles', of which
/// `before` has the lowest counts; an error names the slower ones. `now` has the lowest then.
fn no_slower(head: &str, what: &str, before: Option<Report>, now: &Path) -> Result<String, String> {
    let line = |l: String| format!("post-merge: {head}: the cost of {what}: {l}");
    let report = Report::read(now).map_err(&line)?;
    let Some(before) = before else {
        return Ok(line("no earlier cycle's to compare".into()));
    };
    let slower = slean_oracle::report::slower(&before, &report);
    let lowest = slean_oracle::report::with_lowest(&before, report);
    lowest.write(now).map_err(&line)?;
    if slower.is_empty() {
        return Ok(line("as in the last cycle".into()));
    }
    let more = slower.len().saturating_sub(20);
    let shown = slower[..slower.len() - more].join("; ");
    Err(line(format!(
        "SLOWER than in the last cycle: {shown}; {more} more"
    )))
}

/// spec 004 FR63: the cycle's executables check: `cargo xtask aot-bench --runs 1` over Lean's
/// tests/compile_bench in the oracle's lean4 checkout (its directory's `src/lean4`: `oracle::work_dir`), each program built as a Lake executable by Lean
/// and by the cycle's toolchain, run at its test size against Lean's expected output and once at
/// its benchmark size against Lean's build. Its line fails on a program that ran at the last
/// check and does not now (a crash at startup, a wrong output, a failed build), naming the ones
/// that still fail; the first check records them.
fn executables_check(root: &Path, head: &str, state: &mut State) -> Result<String, String> {
    let src = Some(crate::oracle::work_dir(None).join("src").join("lean4"))
        .filter(|d| d.join("tests").join("compile_bench").is_dir())
        .ok_or("post-merge: executables: no lean4 checkout in the oracle's directory (run the oracle once)")?;
    let t = std::time::Instant::now();
    let src_s = src.to_string_lossy().to_string();
    let out = Command::new("cargo")
        .args(["xtask", "aot-bench", "--lean-src", &src_s, "--runs", "1"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("cargo xtask aot-bench: {e}"))?;
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    print!("{text}");
    let secs = t.elapsed().as_secs();
    let failing = aot_failures(&text);
    let ran = text.lines().filter(|l| l.contains(".lean ")).count();
    if !out.status.success() && failing.is_empty() {
        return Err(format!(
            "post-merge: {head}: executables FAIL in {secs} s: aot-bench did not run ({})",
            String::from_utf8_lossy(&out.stderr)
                .lines()
                .last()
                .unwrap_or("")
        ));
    }
    let before = state.exe_failing.replace(failing.clone());
    let fresh = before
        .as_ref()
        .map(|b| new_failures(&failing, b))
        .unwrap_or_default();
    let still = if failing.is_empty() {
        String::new()
    } else {
        format!("; not running: {}", failing.join(", "))
    };
    if fresh.is_empty() {
        Ok(format!(
            "post-merge: {head}: executables PASS in {secs} s ({ran} compile_bench program(s) built and run as Lean's{still}{})",
            if before.is_none() {
                "; the first check's set"
            } else {
                ""
            }
        ))
    } else {
        Err(format!(
            "post-merge: {head}: executables FAIL in {secs} s: {} program(s) no longer run: {}{still}",
            fresh.len(),
            fresh.join(", ")
        ))
    }
}

/// spec 004 FR74: every workspace crate's tests, crate by crate, against the cycle's toolchain, stock
/// Lean and Lean's sources: a line per crate, and the check's own, failing on a crate with a failed
/// test or whose tests do not build.
fn crates_check(root: &Path, head: &str) -> Result<String, String> {
    let t = std::time::Instant::now();
    crate::tcb::toolchain(root, false)?;
    let mut crates: Vec<String> = crate::prepush::crate_graph()?
        .into_keys()
        .filter_map(|dir| dir.rsplit('/').next().map(str::to_string))
        .collect();
    crates.sort();
    let limit = std::time::Duration::from_secs(3600);
    let again = crate::tcb::SECOND_FEATURES
        .iter()
        .map(|(c, f)| (c.to_string(), Some(format!("{c}/{f}"))));
    let results: Vec<(String, Result<u64, String>)> = crates
        .into_iter()
        .map(|c| (c, None))
        .chain(again)
        .map(|(c, feature)| {
            let r = crate::tcb::tests_with(root, &[&c], feature.as_deref(), limit);
            let c = feature.unwrap_or(c);
            match &r {
                Ok(n) => println!("  {c}: {n} test(s) passed"),
                Err(e) => println!("  {c}: {e}"),
            }
            (c, r)
        })
        .collect();
    crates_line(head, t.elapsed().as_secs(), &results)
}

/// spec 004 FR68: the runs that check what the commands an edit let slean reuse say (spec 043 FR5: a
/// proof that no longer holds, or that now uses an axiom, reported as it was): the scenarios of a run
/// loading a snapshot, with what their recordings hold, and the language server's edits, each
/// version's answers a fresh server's and its diagnostics those of `stock`'s server; the edits
/// below `#print axioms` with the proof cache and with the packs off too.
fn reuse_runs(root: &Path, stock: &Path) -> Vec<(&'static str, Vec<String>)> {
    let edits = |args: &[&str], files: &[&str]| -> Vec<String> {
        let dir = root.join("tests/lsp-edits");
        let paths = files
            .iter()
            .map(|f| dir.join(f).to_string_lossy().into_owned());
        ["lsp-replay", "--versions", "--root", "tests/lsp-edits"]
            .iter()
            .chain(args)
            .map(|a| a.to_string())
            .chain(paths)
            .collect()
    };
    let axioms = [
        "axioms_of_a_proof.lean",
        "axioms_variants.lean",
        "axioms_import_lean.lean",
    ];
    let stock = stock.to_string_lossy();
    vec![
        ("incr-check", vec!["incr-check".to_string()]),
        ("lsp-replay", edits(&["--compare", "--hovers"], &["."])),
        (
            "lsp-replay against stock Lean",
            edits(&["--reference", &stock], &["."]),
        ),
        (
            "lsp-replay without the proof cache",
            edits(&["--compare", "--env", "SLEAN_PROOF_CACHE=0"], &axioms),
        ),
        (
            "lsp-replay without packs",
            edits(&["--compare", "--env", "SLEAN_PACK=0"], &axioms),
        ),
    ]
}

/// [`reuse_runs`] with the cycle's toolchain: OK, or the red ones.
fn reuse_check(root: &Path) -> Result<String, String> {
    let stock = crate::abi_gen::resolve_sysroot()?.join("bin/lean");
    let mut red = vec![];
    for (name, args) in reuse_runs(root, &stock) {
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        if !xtask(root, &args)? {
            red.push(name);
        }
    }
    if red.is_empty() {
        Ok("OK".into())
    } else {
        Err(format!("{} red, see above", red.join(", ")))
    }
}

/// The crates check's line: PASS with the counts, or FAIL naming each red crate and what it said
/// first.
fn crates_line(
    head: &str,
    secs: u64,
    results: &[(String, Result<u64, String>)],
) -> Result<String, String> {
    let passed: u64 = results.iter().filter_map(|(_, r)| r.as_ref().ok()).sum();
    let red: Vec<String> = results
        .iter()
        .filter_map(|(c, r)| {
            let e = r.as_ref().err()?;
            let said: Vec<&str> = e.lines().take(4).map(str::trim).collect();
            Some(format!("{c} ({})", said.join(" ")))
        })
        .collect();
    if results.is_empty() {
        Err(format!(
            "post-merge: {head}: crates FAIL: no crate was found"
        ))
    } else if red.is_empty() {
        Ok(format!(
            "post-merge: {head}: crates PASS in {secs} s ({passed} tests of {} crates, spec 004 FR74)",
            results.len()
        ))
    } else {
        Err(format!(
            "post-merge: {head}: crates FAIL in {secs} s: {} of {} crates ({passed} tests passed in the others, spec 004 FR74): {}",
            red.len(),
            results.len(),
            red.join("; ")
        ))
    }
}

/// spec 004 FR75: slean's `lake` against stock Lake, step by step (`cargo xtask lake-slean-check`,
/// with the cycle's toolchain); its line, failing on any wrong step.
fn lake_check(root: &Path, head: &str) -> Result<String, String> {
    let t = std::time::Instant::now();
    crate::tcb::toolchain(root, false)?;
    let (out, in_time) = crate::lander::run_with_budget(
        Command::new("cargo")
            .args(["xtask", "lake-slean-check"])
            .current_dir(root),
        std::time::Duration::from_secs(3600),
    )
    .map_err(|e| format!("cargo xtask lake-slean-check: {e}"))?;
    let text = String::from_utf8_lossy(&out.stdout);
    print!("{text}");
    let last = String::from_utf8_lossy(&out.stderr);
    let last = last.lines().last().unwrap_or("");
    lake_line(
        head,
        t.elapsed().as_secs(),
        &text,
        out.status.success(),
        in_time,
        last,
    )
}

/// spec 004 FR76: Mathlib built whole by one `lake build`, and part of it again after each of six edits,
/// with the cycle's toolchain (`cargo xtask mathlib-edit-check`).
fn mathlib_edits_check(root: &Path, head: &str) -> Result<String, String> {
    task_check(root, head, "mathlib-edits", "mathlib-edit-check", "FR76")
}

/// spec 004 FR78: Lean's own tests as the modules of one package, built by one `lake build` with the
/// cycle's toolchain (`cargo xtask lake-tests-check`).
fn lake_tests_check(root: &Path, head: &str) -> Result<String, String> {
    task_check(root, head, "lake-tests", "lake-tests-check", "FR78")
}

/// The line `name` of an xtask `task` run with the cycle's toolchain, required by spec 004's `fr`: PASS
/// with what its last line says after `ok: `, or FAIL with its error.
fn task_check(root: &Path, head: &str, name: &str, task: &str, fr: &str) -> Result<String, String> {
    let t = std::time::Instant::now();
    crate::tcb::toolchain(root, false)?;
    let (out, in_time) = crate::lander::run_with_budget(
        Command::new("cargo")
            .args(["xtask", task])
            .current_dir(root),
        std::time::Duration::from_secs(7200),
    )
    .map_err(|e| format!("cargo xtask {task}: {e}"))?;
    let text = String::from_utf8_lossy(&out.stdout);
    print!("{text}");
    let secs = t.elapsed().as_secs();
    if in_time && out.status.success() {
        let last = text.lines().last().unwrap_or("");
        let what = last.rsplit("ok: ").next().unwrap_or(last);
        return Ok(format!(
            "post-merge: {head}: {name} PASS in {secs} s ({what}, spec 004 {fr})"
        ));
    }
    let why = String::from_utf8_lossy(&out.stderr);
    let why = why
        .split_once("error: ")
        .map_or(why.trim(), |(_, w)| w.trim());
    let late = if in_time { "" } else { "killed; " };
    Err(format!(
        "post-merge: {head}: {name} FAIL in {secs} s: {late}{} (spec 004 {fr})",
        slean_oracle::slean::truncate(why, 1200)
    ))
}

/// The Lake check's line from its output (` 7. <what> ok` or `WRONG` a step): PASS only when every
/// step printed is right and the check ran to its end.
fn lake_line(
    head: &str,
    secs: u64,
    text: &str,
    succeeded: bool,
    in_time: bool,
    last: &str,
) -> Result<String, String> {
    let steps: Vec<(&str, bool)> = text
        .lines()
        .filter_map(|l| {
            let l = l.trim();
            let (k, _) = l.split_once(". ")?;
            k.parse::<u32>().ok()?;
            match l.rsplit(' ').next()? {
                "ok" => Some((k, true)),
                "WRONG" => Some((k, false)),
                _ => None,
            }
        })
        .collect();
    let wrong: Vec<&str> = steps
        .iter()
        .filter(|(_, ok)| !ok)
        .map(|(k, _)| *k)
        .collect();
    let fail = |why: String| {
        Err(format!(
            "post-merge: {head}: lake FAIL in {secs} s: {why} (lake-slean-check, spec 004 FR75)"
        ))
    };
    if !in_time {
        fail(format!(
            "killed after step {}",
            steps.last().map_or("none", |s| s.0)
        ))
    } else if !wrong.is_empty() {
        fail(format!(
            "{} of {} steps wrong: {}",
            wrong.len(),
            steps.len(),
            wrong.join(", ")
        ))
    } else if !succeeded || steps.is_empty() {
        fail(format!(
            "it stopped after step {}: {last}",
            steps.last().map_or("none", |s| s.0)
        ))
    } else {
        Ok(format!(
            "post-merge: {head}: lake PASS in {secs} s ({} steps as stock Lake's, spec 004 FR75)",
            steps.len()
        ))
    }
}

/// spec 004 FR68 (correctness first, spec 006 FR16): the cycle's soundness checks, with its toolchain
/// (beside every crate's tests, [`crates_check`]): the adversarial soundness corpus, the
/// differential soundness fuzzers against stock Lean, the kernel's (`oracle kernel-fuzz`, `oracle
/// export-fuzz`) on cases of this commit's own, the ownership checker on the IR slean lowers
/// (spec 048 FR3), the kernel on stock Lean's exports of `Init`,
/// `Std` and Mathlib, and the commands reused after an edit ([`reuse_runs`]); its line, failing on
/// any red part.
fn soundness_check(root: &Path, head: &str) -> Result<String, String> {
    let t = std::time::Instant::now();
    // The corpora take `target/slean-toolchain`, which a failed build leaves as it was.
    crate::tcb::toolchain(root, false)?;
    let ran = |r: Result<bool, String>| match r {
        Ok(true) => Ok("OK".into()),
        Ok(false) => Err("red, see above".into()),
        Err(e) => Err(e),
    };
    let oracle = |corpus: &str| ran(xtask(root, &["oracle", corpus]));
    // Other cases every cycle (spec 040 FR100, FR102): the first one's number is the commit's.
    let first = u64::from_str_radix(head.get(..10).unwrap_or(head), 16).unwrap_or(1);
    let fuzz = |corpus: &str, cases: &str| {
        let first = first.to_string();
        ran(xtask(
            root,
            &["oracle", corpus, "--seed", &first, "--cases", cases],
        ))
    };
    let parts = [
        ("soundness-corpus", oracle("soundness-corpus")),
        ("soundness-fuzz", oracle("soundness-fuzz")),
        ("kernel-fuzz", fuzz("kernel-fuzz", "4000")),
        ("export-fuzz", fuzz("export-fuzz", "1500")),
        ("ir-ownership", oracle("ir-ownership")),
        ("stock Lean's exports", crate::tcb::exports(root, true)),
        ("the commands an edit reuses", reuse_check(root)),
    ];
    soundness_line(head, t.elapsed().as_secs(), &parts)
}

/// The soundness check's line: PASS with what each part checked, or FAIL with what each red one
/// reported.
fn soundness_line(
    head: &str,
    secs: u64,
    parts: &[(&str, Result<String, String>)],
) -> Result<String, String> {
    let said = |red: bool| {
        parts
            .iter()
            .filter(|(_, r)| r.is_err() == red)
            .map(|(name, r)| match r {
                Ok(what) | Err(what) => format!("{name}: {what}"),
            })
            .collect::<Vec<_>>()
            .join("; ")
    };
    let red = said(true);
    if red.is_empty() {
        Ok(format!(
            "post-merge: {head}: soundness PASS in {secs} s ({}; spec 004 FR68)",
            said(false)
        ))
    } else {
        Err(format!(
            "post-merge: {head}: soundness FAIL in {secs} s: {red} (spec 004 FR68)"
        ))
    }
}

/// spec 004 FR63: the programs aot-bench's report could not run (its `<file>: error: …` lines).
pub fn aot_failures(report: &str) -> Vec<String> {
    let mut v: Vec<String> = report
        .lines()
        .filter_map(|l| l.split_once(": error: "))
        .map(|(f, _)| f.trim().to_string())
        .filter(|f| f.ends_with(".lean") && !f.contains(' '))
        .collect();
    v.sort();
    v.dedup();
    v
}

/// spec 004 FR62: the cycle's multi-session stress: `cargo xtask session-stress` (spec 044 FR31:
/// a generated package of 144 modules built module by module, then three times in one
/// `lake build` at 48 threads, every module's outputs identical across all four builds) with the
/// cycle's toolchain, or with `tsan` its ThreadSanitizer form (`--tsan`: an instrumented `slean`
/// built with the nightly the box holds, two rounds at 48 threads, no report outside its
/// suppressions); its line, failing when the stress fails (its builds' logs and the sanitizer's
/// reports are kept in target/session-stress).
fn session_stress_check(root: &Path, head: &str, tsan: bool) -> Result<String, String> {
    let t = std::time::Instant::now();
    let (args, what, held): (&[&str], &str, &str) = if tsan {
        (
            &["session-stress", "--tsan"],
            "session-stress --tsan",
            "every module's outputs identical and no ThreadSanitizer report",
        )
    } else {
        (
            &["session-stress"],
            "session-stress",
            "every module's outputs identical across the solo and the parallel builds",
        )
    };
    let ok = xtask(root, args)?;
    let secs = t.elapsed().as_secs();
    if ok {
        Ok(format!(
            "post-merge: {head}: {what} PASS in {secs} s (spec 044 FR31: {held})"
        ))
    } else {
        Err(format!(
            "post-merge: {head}: {what} FAIL in {secs} s (spec 044 FR31; the builds' logs and reports are kept in target/session-stress)"
        ))
    }
}

/// spec 004 FR61: the cycle's heartbeat-ratio check: the oracle's heartbeats corpus (its sample of
/// Lean's tests/elab, lean-bench and the ports' tests, five runs a side), whose files fail when a
/// command charges more than twice Lean's heartbeats (spec 040 FR90); its line, failing on those
/// files (its other non-passing items, a timeout among them, are named, not failed on).
fn heartbeat_check(root: &Path, head: &str) -> Result<String, String> {
    let t = std::time::Instant::now();
    let report = state_path().with_file_name("post-merge-heartbeats.json");
    let report_s = report.to_string_lossy().to_string();
    let _ = std::fs::remove_file(&report);
    xtask(
        root,
        &[
            "oracle",
            "heartbeats",
            "--no-latest",
            "--busy-ok",
            "--json",
            &report_s,
        ],
    )?;
    let secs = t.elapsed().as_secs();
    let text = std::fs::read_to_string(&report).unwrap_or_default();
    let v: serde_json::Value = serde_json::from_str(&text).unwrap_or_default();
    let over = over_twice_in(&v);
    let others = failing_in(&v).len() - over.len();
    let also = if others > 0 {
        format!("; {others} other item(s) not passing")
    } else {
        String::new()
    };
    if over.is_empty() {
        Ok(format!(
            "post-merge: {head}: heartbeat ratio PASS in {secs} s (no command over twice Lean's heartbeats, spec 040 FR90{also})"
        ))
    } else {
        Err(format!(
            "post-merge: {head}: heartbeat ratio FAIL in {secs} s: {} file(s) with a command over twice Lean's heartbeats (spec 040 FR90{also}): {}",
            over.len(),
            over.iter().take(6).cloned().collect::<Vec<_>>().join("; ")
        ))
    }
}

/// spec 004 FR61: the files of a heartbeats report failing spec 040 FR90, each `<id>: <its first
/// command over twice Lean's>` (from the first line of its detail).
pub fn over_twice_in(v: &serde_json::Value) -> Vec<String> {
    v["results"]
        .as_array()
        .map(|xs| {
            xs.iter()
                .filter(|x| x["status"].as_str() == Some("fail"))
                .filter_map(|x| {
                    let id = x["id"].as_str()?;
                    let first = x["detail"].as_str()?.lines().next()?;
                    let cmd = first.split_once("(spec 040 FR90): ")?.1;
                    Some(format!("{id}: {}", cmd.split("; ").next()?))
                })
                .collect()
        })
        .unwrap_or_default()
}

/// The failing items of a plain landing-gate report (fail, timeout or error).
fn failing_items(report: &Path) -> Vec<String> {
    let text = std::fs::read_to_string(report).unwrap_or_default();
    let v: serde_json::Value = serde_json::from_str(&text).unwrap_or_default();
    failing_in(&v)
}

/// The failing items of a report's JSON.
pub fn failing_in(v: &serde_json::Value) -> Vec<String> {
    v["results"]
        .as_array()
        .map(|xs| {
            xs.iter()
                .filter(|x| matches!(x["status"].as_str(), Some("fail" | "timeout" | "error")))
                .filter_map(|x| x["id"].as_str().map(String::from))
                .collect()
        })
        .unwrap_or_default()
}

/// spec 040 FR45: the items of a report's JSON that passed on the kernel's error wording alone
/// (their detail starts with [`slean_oracle::normalize::KERNEL_WORDING`]), each with `prefix`.
pub fn wording_exempt_in(v: &serde_json::Value, prefix: &str) -> Vec<String> {
    v["results"]
        .as_array()
        .map(|xs| {
            xs.iter()
                .filter(|x| x["status"].as_str() == Some("pass"))
                .filter(|x| {
                    x["detail"]
                        .as_str()
                        .is_some_and(|d| d.starts_with(slean_oracle::normalize::KERNEL_WORDING))
                })
                .filter_map(|x| x["id"].as_str().map(|id| format!("{prefix}{id}")))
                .collect()
        })
        .unwrap_or_default()
}

/// spec 040 FR45: the cycle's line on the tests passing on the kernel's wording alone: how many,
/// and those new since the last tested head (a wording regression), else those that left.
pub fn wording_line(head: &str, now: &[String], before: &[String]) -> String {
    let new: Vec<&str> = now
        .iter()
        .filter(|i| !before.contains(i))
        .map(String::as_str)
        .collect();
    let left: Vec<&str> = before
        .iter()
        .filter(|i| !now.contains(i))
        .map(String::as_str)
        .collect();
    let mut line = format!(
        "post-merge: {head}: {} test(s) pass on the kernel's error wording alone (spec 040 FR45, spec 001 DEC-6)",
        now.len()
    );
    if !new.is_empty() {
        line.push_str(&format!("; NEW since the last cycle: {}", new.join(", ")));
    }
    if !left.is_empty() {
        line.push_str(&format!("; now matching stock: {}", left.join(", ")));
    }
    line
}

/// The failures not failing at the last run (new since then).
pub fn new_failures(now: &[String], before: &[String]) -> Vec<String> {
    now.iter()
        .filter(|x| !before.contains(x))
        .cloned()
        .collect()
}

/// spec 004 FR6: the new failures to bisect and the flaky ones: all flaky when they passed a rerun
/// alone at the same commit, none otherwise.
pub fn split_flaky(fresh: Vec<String>, rerun_passed: bool) -> (Vec<String>, Vec<String>) {
    if rerun_passed {
        (vec![], fresh)
    } else {
        (fresh, vec![])
    }
}

/// spec 004 FR6, FR29: the pseudo-item a failing `xtask ide-smoke` adds to a cycle's failures, so
/// that a new one is bisected like a test's.
pub const IDE_SMOKE_ITEM: &str = "xtask/ide-smoke";

/// spec 004 FR29: whether `xtask ide-smoke` passes with the tree's toolchain.
fn ide_smoke_passes(root: &Path) -> Result<bool, String> {
    let slean = root.join("target/slean-toolchain/bin/lean");
    xtask(root, &["ide-smoke", "--slean", &slean.to_string_lossy()])
}

/// spec 004 FR6: the prefix of a slean-tests failure among a cycle's failures (our own regression
/// suite runs every cycle too: kernel perf, Dec 15: a heartbeat bound in slean-tests broke on main
/// and no cycle saw it).
pub const SLEAN_TESTS_PREFIX: &str = "slean-tests:";

/// A list of failures as lean-tests items, slean-tests items (without [`SLEAN_TESTS_PREFIX`]) and
/// whether it holds [`IDE_SMOKE_ITEM`].
pub fn split_items(items: &[String]) -> (Vec<String>, Vec<String>, bool) {
    let smoke = items.iter().any(|i| i == IDE_SMOKE_ITEM);
    let slean = items
        .iter()
        .filter_map(|i| i.strip_prefix(SLEAN_TESTS_PREFIX))
        .map(String::from)
        .collect();
    let lean = items
        .iter()
        .filter(|i| *i != IDE_SMOKE_ITEM && !i.starts_with(SLEAN_TESTS_PREFIX))
        .cloned()
        .collect();
    (lean, slean, smoke)
}

/// The oracle run judging slean-tests items (`--strict`: any failing one fails the run).
pub fn slean_tests_command(ids: &[String]) -> Vec<String> {
    let mut c: Vec<String> = ["oracle", "slean-tests", "--strict", "--no-latest"]
        .into_iter()
        .map(String::from)
        .collect();
    for id in ids {
        c.push("--filter".into());
        c.push(id.clone());
    }
    c
}

/// spec 004 FR6: whether every one of `items` passes at the checked-out commit (its tests run
/// alone, [`bisect_command`], and `xtask ide-smoke` when it is among them).
fn items_pass(root: &Path, items: &[String]) -> Result<bool, String> {
    Ok(items_failing(root, items)?.is_empty())
}

/// spec 004 FR6: which of `items` fail at the checked-out commit: each kind runs alone
/// ([`bisect_command`], [`slean_tests_command`], `xtask ide-smoke`) and its report names the
/// failing ones; a run that fails without naming any (it did not run) fails all of its kind.
fn items_failing(root: &Path, items: &[String]) -> Result<Vec<String>, String> {
    let (tests, slean, smoke) = split_items(items);
    let report = std::env::temp_dir().join(format!("slean-bisect-{}.json", std::process::id()));
    let run = |mut c: Vec<String>, ids: &[String]| -> Result<Vec<String>, String> {
        let _ = std::fs::remove_file(&report);
        c.push("--json".into());
        c.push(report.to_string_lossy().into_owned());
        let args: Vec<&str> = c.iter().map(String::as_str).collect();
        if xtask(root, &args)? {
            return Ok(vec![]);
        }
        let named: Vec<String> = failing_items(&report)
            .into_iter()
            .filter(|x| ids.contains(x))
            .collect();
        Ok(if named.is_empty() {
            ids.to_vec()
        } else {
            named
        })
    };
    let mut out = vec![];
    if !tests.is_empty() {
        out.extend(run(bisect_command(&tests), &tests)?);
    }
    if !slean.is_empty() {
        out.extend(
            run(slean_tests_command(&slean), &slean)?
                .into_iter()
                .map(|x| format!("{SLEAN_TESTS_PREFIX}{x}")),
        );
    }
    if smoke && !ide_smoke_passes(root)? {
        out.push(IDE_SMOKE_ITEM.to_string());
    }
    Ok(out)
}

/// spec 004 FR6: the culprits of `items`, which fail at the last of `n` commits (oldest first)
/// and pass before the first. `failing(i, rest)` runs the items not yet explained at the i-th
/// commit (`None` when it does not build on its own). When a commit breaks only some of them,
/// it is their culprit, and the others are bisected again among the commits after it (Dec 16,
/// cycle 205: one culprit was named for three failures that two commits had caused). Each
/// culprit is its candidate run `(first, last)` ([`first_bad`]) with the items it breaks.
pub fn culprits(
    n: usize,
    items: &[String],
    mut failing: impl FnMut(usize, &[String]) -> Result<Option<Vec<String>>, String>,
) -> Result<Vec<((usize, usize), Vec<String>)>, String> {
    let mut out = vec![];
    let mut rest: Vec<String> = items.to_vec();
    let mut start = 0usize;
    while !rest.is_empty() && start < n {
        let mut seen: std::collections::HashMap<usize, Vec<String>> = Default::default();
        let (first, last) = first_bad(n - start, |i| {
            let r = failing(start + i, &rest)?;
            Ok(r.map(|f| {
                let bad = !f.is_empty();
                seen.insert(start + i, f);
                bad
            }))
        })?;
        let (first, last) = (start + first, start + last);
        // The last commit is bad for every remaining item without being run.
        let broken: Vec<String> = match seen.get(&last) {
            Some(f) if !f.is_empty() => f.clone(),
            _ => rest.clone(),
        };
        rest.retain(|x| !broken.contains(x));
        out.push(((first, last), broken));
        start = last + 1;
    }
    Ok(out)
}

/// spec 004 FR6: whether `fresh` (new failures) all pass when run again alone at the checked-out
/// commit, with the toolchain already built (the bisection's own judgement, [`bisect_command`]).
fn rerun_passes(root: &Path, fresh: &[String]) -> Result<bool, String> {
    items_pass(root, fresh)
}

/// spec 004 FR6: the oracle run that judges one bisection step: the new failures only, and
/// `--strict`, so that a step where any of them still fails exits non-zero (Dec 13: without it
/// every step exited 0, read as good, and the bisection named the newest commit, perf-jit's
/// ec80863e, for grind failures its parent had too).
pub fn bisect_command(fresh: &[String]) -> Vec<String> {
    let mut c: Vec<String> = ["oracle", "lean-tests", "--strict", "--no-latest"]
        .into_iter()
        .map(String::from)
        .collect();
    for id in fresh {
        c.push("--filter".into());
        c.push(id.clone());
    }
    c
}

/// The first bad commit of `commits` (oldest first, all after a good commit, the last bad):
/// `bad(i)` tests the i-th, `None` when it cannot be told (the commit does not build on its own,
/// as a union's middle commit may not). At most log2(n) tests when every commit can be told.
/// Returns the candidates `(first, last)`: one commit, or a run whose commits before `last` could
/// not be told (spec 004 FR6: a commit that does not build is skipped, never blamed; Dec 15, one
/// was blamed for five test failures it could not have caused).
pub fn first_bad(
    n: usize,
    mut bad: impl FnMut(usize) -> Result<Option<bool>, String>,
) -> Result<(usize, usize), String> {
    let (mut lo, mut hi) = (0usize, n - 1);
    let mut untold = std::collections::BTreeSet::new();
    while lo < hi {
        // The commits of lo..hi not yet found untellable, nearest the middle first.
        let mid = (lo + hi) / 2;
        let mut order: Vec<usize> = (lo..hi).filter(|k| !untold.contains(k)).collect();
        order.sort_by_key(|k| (k.abs_diff(mid), *k < mid));
        let mut told = false;
        for k in order {
            match bad(k)? {
                Some(true) => hi = k,
                Some(false) => lo = k + 1,
                None => {
                    untold.insert(k);
                    continue;
                }
            }
            told = true;
            break;
        }
        if !told {
            break;
        }
    }
    Ok((lo, hi))
}

/// The culprit line of a bisection's candidates (`git log` subjects).
fn culprit_line(root: &Path, commits: &[String], (first, last): (usize, usize)) -> String {
    let subject = |c: &str| git(root, &["log", "-1", "--format=%h %an: %s", c]).unwrap_or_default();
    if first == last {
        return subject(&commits[last]);
    }
    let all: Vec<String> = commits[first..=last].iter().map(|c| subject(c)).collect();
    format!(
        "one of {} commits (those before the last do not build on their own): {}",
        all.len(),
        all.join(" | ")
    )
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let root = crate::util::repo_root();
    if let Some(j) = count_arg(&args, "-j").or_else(|| count_arg(&args, "--jobs")) {
        let _ = JOBS.set(j);
    }
    if let Some(j) = count_arg(&args, "--mathlib-jobs") {
        let _ = MATHLIB_JOBS.set(j);
    }
    if args.iter().any(|a| a == "--bisect-worker") {
        return bisect_worker(&root);
    }
    let bisect_async = args.iter().any(|a| a == "--bisect-async");
    let hours: u64 = args
        .iter()
        .position(|a| a == "--mathlib-hours")
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(4);
    let mut state: State = std::fs::read_to_string(state_path())
        .ok()
        .and_then(|t| serde_json::from_str(&t).ok())
        .unwrap_or_default();
    git(&root, &["fetch", "-q", "origin"])?;
    let head = git(&root, &["rev-parse", "--short=9", "origin/main"])?;
    if state.last_run.as_deref() == Some(head.as_str()) {
        println!("post-merge: main is still {head}; nothing to run");
        return Ok(());
    }
    if let Some(caches) = slean_base::cache_root() {
        forget_earlier_slean(&caches)?;
    }
    let t0 = std::time::Instant::now();
    let save = |s: &State| {
        if let Some(d) = state_path().parent() {
            let _ = std::fs::create_dir_all(d);
        }
        let _ = std::fs::write(
            state_path(),
            serde_json::to_string_pretty(s).unwrap_or_default(),
        );
    };
    if !build(&root, &head)? {
        state.last_run = Some(head.clone());
        save(&state);
        return Err(format!("post-merge: main {head} does not build"));
    }
    // This run's own report: the shared reports directory also holds every other gate's on the box.
    let report = state_path().with_file_name("post-merge-lean-tests.json");
    let report_s = report.to_string_lossy().to_string();
    let last_report = Report::read(&report).ok();
    // A gate that stops before writing its report (a startup check) leaves no stale one behind
    // (Dec 14: cycle 90 read the previous cycle's report after its startup check failed).
    let _ = std::fs::remove_file(&report);
    let ok = xtask(
        &root,
        &[
            "oracle",
            "lean-tests",
            "--landing-gate",
            "--full-corpus",
            "--startup-report-only",
            "--json",
            &report_s,
        ],
    )?;
    // spec 004 FR6: whether Lean's tests ran (their report exists): a startup gate failing is
    // reported and fails the cycle, but never stops the tests (Dec 16: cycles 233 and 234 read
    // "0 failing" from a gate that stopped at the import gate before any test).
    let tests_ran = report.exists();
    let mut failing = failing_items(&report);
    // spec 004 FR6: our own regression suite, its failures prefixed.
    let st_report = state_path().with_file_name("post-merge-slean-tests.json");
    let st_report_s = st_report.to_string_lossy().to_string();
    let _ = std::fs::remove_file(&st_report);
    let st_ok = xtask(
        &root,
        &[
            "oracle",
            "slean-tests",
            "--strict",
            "--no-latest",
            "--json",
            &st_report_s,
        ],
    )?;
    let st_failing = failing_items(&st_report);
    println!(
        "post-merge: {head}: slean-tests {} ({} failing)",
        if st_ok { "PASS" } else { "FAIL" },
        st_failing.len()
    );
    failing.extend(
        st_failing
            .iter()
            .map(|i| format!("{SLEAN_TESTS_PREFIX}{i}")),
    );
    let ok = ok && st_ok;
    // spec 004 FR29: a new user's first hour, a pseudo-item of the failures.
    if !ide_smoke_passes(&root)? {
        println!("post-merge: {head}: ide-smoke FAIL");
        failing.push(IDE_SMOKE_ITEM.to_string());
    }
    let mut fresh = new_failures(&failing, &state.failing);
    // spec 004 FR6: a new failure that passes when run again alone at the same commit is a
    // flaky one (a timeout under load), named as such and never bisected: a bisection would
    // blame the newest commit for it (Dec 13: tests/pkg/lean-beam timed out at 30 s on a loaded
    // box, and the bisection named a README change).
    let rerun = !fresh.is_empty() && rerun_passes(&root, &fresh)?;
    let (kept, flaky) = split_flaky(std::mem::take(&mut fresh), rerun);
    fresh = kept;
    if !flaky.is_empty() {
        println!(
            "post-merge: {head}: new failure(s) passing when run again alone (flaky, not bisected): {}",
            flaky.join(", ")
        );
    }
    let failing: Vec<String> = failing.into_iter().filter(|f| !flaky.contains(f)).collect();
    // A cycle whose only failures were flaky passed.
    let ok = ok || (!flaky.is_empty() && failing.is_empty());
    println!(
        "post-merge: {head}: lean-tests {} ({} failing, {} new) in {} s",
        tests_verdict(tests_ran, failing.is_empty()),
        failing.len(),
        fresh.len(),
        t0.elapsed().as_secs()
    );
    if tests_ran && failing.is_empty() && !ok {
        println!(
            "post-merge: {head}: the landing gate failed beyond its tests (its errors above: a startup gate or the selftests)"
        );
    }
    // spec 040 FR45 (spec 001 DEC-6): the tests passing on the kernel's error wording alone, counted
    // each cycle so that a wording regression shows without failing anything.
    if tests_ran {
        let json = |p: &Path| -> serde_json::Value {
            serde_json::from_str(&std::fs::read_to_string(p).unwrap_or_default())
                .unwrap_or_default()
        };
        let mut wording = wording_exempt_in(&json(&report), "");
        wording.extend(wording_exempt_in(&json(&st_report), SLEAN_TESTS_PREFIX));
        println!("{}", wording_line(&head, &wording, &state.wording_exempt));
        state.wording_exempt = wording;
    }
    // Each culprit with the new failures it caused (spec 004 FR6), or (FR55, `--bisect-async`) the
    // failures queued for the bisect worker, so the cycle never waits on a bisection.
    let mut groups: Vec<(String, Vec<String>)> = vec![];
    if !fresh.is_empty()
        && !args.iter().any(|a| a == "--no-bisect")
        && let Some(green) = bisect_base(&state)
    {
        if bisect_async {
            let mut queue = read_queue();
            queue.push(BisectJob {
                good: green.clone(),
                bad: head.clone(),
                items: fresh.clone(),
            });
            write_queue(&queue);
            println!(
                "post-merge: {head}: {} new failure(s) queued for the bisect worker over ({green}, {head}] (`cargo xtask post-merge --bisect-worker`)",
                fresh.len()
            );
        } else {
            groups = bisect_new_failures(&root, &green, &head, &fresh)?;
            // Back to main's head for the next cycle and anyone using the toolchain.
            let _ = build(&root, &head);
        }
    }
    for (c, items) in &groups {
        println!("post-merge: CULPRIT {c}");
        for id in items.iter().take(20) {
            println!("post-merge: new failure {id}");
        }
    }
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let mut proof_cache: Option<Result<String, String>> = None;
    let perf = if args.iter().any(|a| a == "--no-perf") {
        Ok(String::new())
    } else {
        perf_check(
            &root,
            &mut state,
            &head,
            !bisect_async && !args.iter().any(|a| a == "--no-bisect"),
        )
    };
    match &perf {
        Ok(line) if !line.is_empty() => println!("{line}"),
        Ok(_) => {}
        Err(e) => println!("{e}"),
    }
    let mut canary: Result<String, String> = Ok(String::new());
    if !args.iter().any(|a| a == "--no-canary") {
        let mut build: Option<CanaryMeasures> = None;
        for layout in [Layout::Build, Layout::Release] {
            let (r, measured) = canary_check(
                &root,
                &mut state,
                &head,
                !bisect_async && !args.iter().any(|a| a == "--no-bisect"),
                layout,
                build.as_ref(),
            );
            if layout == Layout::Build {
                build = measured;
            }
            match &r {
                Ok(line) => println!("{line}"),
                Err(e) => println!("{e}"),
            }
            if canary.is_ok() {
                canary = r;
            }
        }
    }
    // spec 004 FR59: byte determinism of stdlib files compiled twice by the cycle's toolchain.
    let determinism = if args.iter().any(|a| a == "--no-determinism") {
        Ok(String::new())
    } else {
        let rotation = u64::from_str_radix(head.get(..8).unwrap_or("0"), 16).unwrap_or(0);
        match determinism_check(&root, rotation) {
            Ok((files, differ)) if differ.is_empty() => Ok(format!(
                "post-merge: {head}: determinism PASS ({} file(s) compiled twice, byte for byte: {})",
                files.len(),
                files.join(", ")
            )),
            Ok((files, differ)) => Err(format!(
                "post-merge: {head}: determinism FAIL: {} of {} file(s) compiled twice differ: {}",
                differ.len(),
                files.len(),
                differ.join("; ")
            )),
            Err(e) => Err(format!("post-merge: {head}: determinism FAIL: {e}")),
        }
    };
    match &determinism {
        Ok(line) if !line.is_empty() => println!("{line}"),
        Ok(_) => {}
        Err(e) => println!("{e}"),
    }
    // spec 004 FR57: the workspace type-checked for Windows from this box.
    let windows = if args.iter().any(|a| a == "--no-windows") {
        Ok(String::new())
    } else {
        let t = std::time::Instant::now();
        let r = windows_check(&root);
        let secs = t.elapsed().as_secs();
        match r {
            Ok(errors) if errors.is_empty() => Ok(format!(
                "post-merge: {head}: windows check PASS in {secs} s"
            )),
            Ok(errors) => Err(format!(
                "post-merge: {head}: windows check FAIL in {secs} s ({} error(s)): {}",
                errors.len(),
                errors
                    .iter()
                    .take(12)
                    .cloned()
                    .collect::<Vec<_>>()
                    .join("; ")
            )),
            Err(e) => Err(format!(
                "post-merge: {head}: windows check did not run: {e}"
            )),
        }
    };
    match &windows {
        Ok(line) if !line.is_empty() => println!("{line}"),
        Ok(_) => {}
        Err(e) => println!("{e}"),
    }
    let memcheck = if args.iter().any(|a| a == "--no-memcheck") {
        Ok(String::new())
    } else {
        memcheck_check(
            &root,
            &mut state,
            &head,
            !bisect_async && !args.iter().any(|a| a == "--no-bisect"),
        )
    };
    match &memcheck {
        Ok(line) if !line.is_empty() => println!("{line}"),
        Ok(_) => {}
        Err(e) => println!("{e}"),
    }
    // spec 004 FR61: the oracle's heartbeats corpus each cycle; a file with a command charging
    // more than twice Lean's heartbeats fails it (spec 040 FR90).
    let heartbeats = if args.iter().any(|a| a == "--no-heartbeats") {
        Ok(String::new())
    } else {
        heartbeat_check(&root, &head)
    };
    match &heartbeats {
        Ok(line) if !line.is_empty() => println!("{line}"),
        Ok(_) => {}
        Err(e) => println!("{e}"),
    }
    // spec 004 FR62: the multi-session stress (spec 044 FR31) with the cycle's toolchain, then its
    // ThreadSanitizer form.
    let stress = if args.iter().any(|a| a == "--no-session-stress") {
        Ok(String::new())
    } else {
        session_stress_check(&root, &head, false)
    };
    match &stress {
        Ok(line) if !line.is_empty() => println!("{line}"),
        Ok(_) => {}
        Err(e) => println!("{e}"),
    }
    let tsan = if args
        .iter()
        .any(|a| a == "--no-session-stress" || a == "--no-tsan")
    {
        Ok(String::new())
    } else {
        session_stress_check(&root, &head, true)
    };
    match &tsan {
        Ok(line) if !line.is_empty() => println!("{line}"),
        Ok(_) => {}
        Err(e) => println!("{e}"),
    }
    // spec 004 FR63: Lean's compile_bench programs built as executables with the cycle's toolchain.
    let executables = if args.iter().any(|a| a == "--no-executables") {
        Ok(String::new())
    } else {
        executables_check(&root, &head, &mut state)
    };
    match &executables {
        Ok(line) if !line.is_empty() => println!("{line}"),
        Ok(_) => {}
        Err(e) => println!("{e}"),
    }
    // spec 004 FR68, FR74, FR75: the soundness corpus, fuzzers and exports; every crate's tests;
    // slean's Lake against stock Lake.
    type Check = fn(&Path, &str) -> Result<String, String>;
    let own: [(&str, Check); 5] = [
        ("--no-soundness", soundness_check),
        ("--no-crates", crates_check),
        ("--no-lake", lake_check),
        ("--no-lake-tests", lake_tests_check),
        ("--no-mathlib-edits", mathlib_edits_check),
    ];
    let own: Vec<Result<String, String>> = own
        .into_iter()
        .filter(|(off, _)| !args.iter().any(|a| a == off))
        .map(|(_, check)| {
            let r = check(&root, &head);
            match &r {
                Ok(line) | Err(line) => println!("{line}"),
            }
            r
        })
        .collect();
    // spec 004 FR82: every other check of xtask's and the oracle's, by its table.
    state.cycles += 1;
    let mut table = vec![no_slower(&head, "Lean's tests", last_report, &report)];
    if !args.iter().any(|a| a == "--no-checks") {
        let due = crate::checks::run_due(&root, &head, state.cycles, &mut state.checks);
        table.extend(due);
    }
    if now.saturating_sub(state.last_mathlib_unix) >= hours * 3600 {
        let t = std::time::Instant::now();
        let mm_report = state_path().with_file_name("post-merge-mathlib.json");
        let mm_report_s = mm_report.to_string_lossy().to_string();
        let last_mm_report = Report::read(&mm_report).ok();
        let _ = std::fs::remove_file(&mm_report);
        let mut mm_args = vec![
            "oracle",
            "mathlib-modules",
            "-j",
            "128",
            "--strict",
            "--json",
            &mm_report_s,
        ];
        // spec 040 FR86: `--mathlib-lake-workers` runs the slean side in `lean --lake-worker` processes.
        if args.iter().any(|a| a == "--mathlib-lake-workers") {
            mm_args.push("--lake-workers");
        }
        let mm = xtask_capped(&root, &mm_args, MATHLIB_JOBS.get().or(JOBS.get()).copied())?;
        let mm_failing = failing_items(&mm_report);
        println!(
            "post-merge: {head}: mathlib-modules {} in {} s ({} failing)",
            if mm { "PASS" } else { "FAIL" },
            t.elapsed().as_secs(),
            mm_failing.len()
        );
        table.push(no_slower(&head, "Mathlib", last_mm_report, &mm_report));
        // spec 004 FR6: Mathlib modules failing since its last pass are bisected too, on a few of
        // them (Dec 15: 136 modules' .ilean broke and were bisected by hand).
        let mm_fresh = new_failures(&mm_failing, &state.mathlib_failing);
        if !mm_fresh.is_empty()
            && !bisect_async
            && !args.iter().any(|a| a == "--no-bisect")
            && let Some(green) = state.last_mathlib_green.clone()
        {
            let sample: Vec<String> = mm_fresh
                .iter()
                .take(MATHLIB_BISECT_SAMPLE)
                .cloned()
                .collect();
            match mathlib_bisect(&root, &green, &head, &sample) {
                Ok(line) => println!("{line}"),
                Err(e) => println!("post-merge: Mathlib bisection: {e}"),
            }
        }
        if mm {
            state.last_mathlib_green = Some(head.clone());
        }
        state.mathlib_failing = mm_failing;
        state.last_mathlib_unix = now;
        proof_cache = Some(proof_cache_check(&root));
        if let Some(Ok(line)) | Some(Err(line)) = &proof_cache {
            println!("{line}");
        }
    }
    // spec 036 DEC-2 & DEC-4: each release branch IS one Lean version (no `lean_4_3*` Cargo
    // features or `slean-version` crate on main); `--no-versions`, `--versions-hours`,
    // `--no-version-tests`, and `--version-tests` remain accepted as no-ops for existing callers.
    let versions: Result<String, String> = Ok(String::new());
    let version_tests: Result<String, String> = Ok(String::new());
    state.last_run = Some(head.clone());
    if ok {
        state.last_green = Some(head.clone());
    }
    record_failures(&mut state, &head, failing, tests_ran);
    save(&state);
    if !fresh.is_empty() {
        return Err(format!(
            "post-merge: {} new failure(s) at {head}",
            fresh.len()
        ));
    }
    for r in own.into_iter().chain(table) {
        r?;
    }
    perf?;
    canary?;
    memcheck?;
    heartbeats?;
    stress?;
    tsan?;
    executables?;
    windows?;
    determinism?;
    versions?;
    version_tests?;
    proof_cache.unwrap_or(Ok(String::new())).map(|_| ())
}

/// The layer-2 report line: a version's lean-tests, its failures and the new ones (none on its
/// first run, which records the baseline).
#[cfg(test)]
pub fn version_tests_line(
    head: &str,
    version: &str,
    failing: &[String],
    fresh: &[String],
    baseline: bool,
    secs: u64,
) -> String {
    let verdict = if failing.is_empty() {
        "PASS".to_string()
    } else if baseline {
        format!("{} failing (its first run: the baseline)", failing.len())
    } else if fresh.is_empty() {
        format!("{} failing, none new", failing.len())
    } else {
        format!(
            "FAIL: {} failing, {} new: {}",
            failing.len(),
            fresh.len(),
            fresh.iter().take(8).cloned().collect::<Vec<_>>().join(", ")
        )
    };
    format!("post-merge: {head}: lean-tests on v{version} in {secs} s: {verdict}")
}

/// spec 004 FR6: how many of the new Mathlib failures a bisection step reruns.
pub const MATHLIB_BISECT_SAMPLE: usize = 6;

/// The oracle run judging a Mathlib bisection step: the sampled modules, strict.
pub fn mathlib_step_command(modules: &[String]) -> Vec<String> {
    let mut c: Vec<String> = ["oracle", "mathlib-modules", "--strict", "--no-latest"]
        .into_iter()
        .map(String::from)
        .collect();
    for m in modules {
        c.push("--filter".into());
        c.push(m.clone());
    }
    c
}

/// Bisects `modules` (new Mathlib failures) over the commits after `green` up to `head`, each
/// candidate rebuilt; the tree goes back to `head` after. The culprit line.
fn mathlib_bisect(
    root: &Path,
    green: &str,
    head: &str,
    modules: &[String],
) -> Result<String, String> {
    let list = git(
        root,
        &[
            "rev-list",
            "--reverse",
            "--first-parent",
            &format!("{green}..{head}"),
        ],
    )?;
    let commits: Vec<String> = list.lines().map(String::from).collect();
    if commits.is_empty() {
        return Err(format!("no commits between {green} and {head}"));
    }
    let c = mathlib_step_command(modules);
    let args: Vec<&str> = c.iter().map(String::as_str).collect();
    let found = if commits.len() > 1 {
        let found = first_bad(commits.len(), |i| {
            let commit = &commits[i];
            if !build(root, commit)? {
                println!(
                    "post-merge: Mathlib bisect {commit}: does not build on its own (skipped)"
                );
                return Ok(None);
            }
            let pass = xtask(root, &args)?;
            println!(
                "post-merge: Mathlib bisect {commit}: {}",
                if pass { "good" } else { "bad" }
            );
            Ok(Some(!pass))
        });
        let _ = build(root, head);
        found?
    } else {
        (0, 0)
    };
    Ok(format!(
        "post-merge: MATHLIB CULPRIT {} (bisected on {})",
        culprit_line(root, &commits, found),
        modules.join(", ")
    ))
}

/// spec 004 FR6, spec 036 FR5 (layer 1): historical list of supported Lean versions (kept for unit
/// tests; each release branch builds only its own version under spec 036 DEC-4).
#[cfg(test)]
pub const OTHER_VERSIONS: &[(&str, &str)] = &[
    ("4.33.1", "lean_4_33"),
    ("4.34.1", "lean_4_34"),
    ("4.35.0", "lean_4_35"),
    ("4.37.0", "lean_4_37"),
];

/// spec 036 DEC-4: pure branches — `crates/slean-version/` and `lean_4_3*` features are gone;
/// `version_check_args` checks the toolchain libraries directly.
#[cfg(test)]
pub fn version_check_args(_feature: &str) -> Vec<String> {
    let libs = crate::stdlib::TOOLCHAIN_LIBRARIES;
    let mut a: Vec<String> = ["check", "--lib", "-p", "slean-init"]
        .into_iter()
        .map(String::from)
        .collect();
    for p in libs {
        a.push("-p".into());
        a.push(p.to_string());
    }
    a
}

/// The first `n` errors of a cargo output, each with its location line.
#[cfg(test)]
pub fn first_errors(text: &str, n: usize) -> String {
    let mut out: Vec<String> = vec![];
    let mut lines = text.lines().peekable();
    while let Some(l) = lines.next() {
        if out.len() >= n {
            break;
        }
        if l.starts_with("error") && !l.starts_with("error: could not compile") {
            let mut e = l.trim().to_string();
            if let Some(next) = lines.peek()
                && next.trim_start().starts_with("-->")
            {
                e.push_str(&format!(
                    " ({})",
                    next.trim_start().trim_start_matches("--> ")
                ));
            }
            out.push(e);
        }
    }
    if out.is_empty() {
        text.lines().rev().take(3).collect::<Vec<_>>().join(" / ")
    } else {
        out.join("; ")
    }
}

/// The versions check's report line, and whether every version compiles.
#[cfg(test)]
pub fn versions_line(head: &str, results: &[(&str, Option<String>)], secs: u64) -> (String, bool) {
    let all = results.iter().all(|(_, e)| e.is_none());
    let parts: Vec<String> = results
        .iter()
        .map(|(v, e)| match e {
            None => format!("v{v} compiles"),
            Some(e) => format!("v{v} does not compile: {e}"),
        })
        .collect();
    (
        format!(
            "post-merge: {head}: other Lean versions ({secs} s): {}",
            parts.join("; ")
        ),
        all,
    )
}

/// spec 004 FR6: the proof-term cache's parity at scale (spec 017 DEC-8 turns it on by default,
/// and every other oracle run keeps it off, spec 040 FR54): Lean's Lake and pkg tests run twice
/// with one fresh cache, cold then warm, each logging every theorem's outcome
/// (`SLEAN_LOG=proof-cache`). Either pass failing (a build output that differs included) fails
/// the check, and so does [`proof_cache_verdict`] on the two logs (perf-meta, Dec 14: a cached
/// body once recorded no info trees, and `.ilean` lost its references). A failing check keeps its
/// directory and names it.
fn proof_cache_check(root: &Path) -> Result<String, String> {
    let dir = std::env::temp_dir().join(format!("slean-proof-cache-check-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let slean = root.join("target/slean-toolchain/bin/lean");
    let slean = slean.to_string_lossy().to_string();
    let cache = format!("SLEAN_PROOF_CACHE={}", dir.join("cache").display());
    for pass in ["cold", "warm"] {
        let log = format!(
            "SLEAN_LOG=proof-cache={}",
            dir.join(format!("{pass}.log")).display()
        );
        let mut args = vec![
            "oracle",
            "lean-tests",
            "--slean",
            &slean,
            "--slean-env",
            &cache,
            "--slean-env",
            &log,
            "--slean-env",
            PROOF_CACHE_STORE_ALL,
            "--filter",
            "tests/lake",
            "--filter",
            "tests/pkg",
            "--strict",
            "--no-latest",
        ];
        if pass == "warm" {
            args.push("--rerun");
        }
        if !xtask(root, &args)? {
            return Err(format!(
                "proof-cache check: the {pass} pass of Lake's and pkg's tests failed (its directory is kept: {})",
                dir.display()
            ));
        }
    }
    let read = |p: &str| std::fs::read_to_string(dir.join(p)).unwrap_or_default();
    let verdict = proof_cache_verdict(&read("cold.log"), &read("warm.log"))
        .map_err(|e| format!("{e} (its directory is kept: {})", dir.display()))?;
    let _ = std::fs::remove_dir_all(&dir);
    Ok(verdict)
}

/// The proof-cache check stores every theorem, however cheap its body (perf-meta, Dec 14: a store
/// threshold, `SLEAN_TUNE=proof-cache-min-ms`, 5 ms by default, would leave Lean's tiny test theorems
/// unstored and the warm pass with nothing to hit).
pub const PROOF_CACHE_STORE_ALL: &str = "SLEAN_TUNE=proof-cache-min-ms=0";

/// The verdict on a cold and a warm pass's proof-cache logs (`proof-cache <event> <decl> <µs>us`
/// lines; `pend` is a body stored once the linters pass): the warm pass must hit at least once.
/// Per theorem name (names repeat across the tests' projects), a warm miss beyond the cold pass's
/// unstored ones (its misses less its stores) is a stored proof that wasn't reused: reported by
/// name, as a cache-effectiveness finding, not a parity failure (Dec 14: `ex1`, `ex2`, stored with
/// `ext-changed`/`mod-uses` events, missed and were stored again when warm).
pub fn proof_cache_verdict(cold: &str, warm: &str) -> Result<String, String> {
    use std::collections::BTreeMap;
    let counts = |log: &str, event: &str| -> BTreeMap<String, usize> {
        let mut m = BTreeMap::new();
        for l in log.lines() {
            let mut w = l.split_whitespace();
            if w.next() == Some("proof-cache")
                && w.next() == Some(event)
                && let Some(d) = w.next()
            {
                *m.entry(d.to_string()).or_insert(0) += 1;
            }
        }
        m
    };
    // With the store's decisions logged (`stored`), the check is exact: each theorem the cold pass
    // stored hits when warm, per name and as often (perf-meta, Dec 14: "stored cold, missed warm"
    // shouldn't happen; the reverse can).
    let cold_stored = counts(cold, "stored");
    if !cold_stored.is_empty() {
        let warm_hits = counts(warm, "hit");
        let missed: Vec<&str> = cold_stored
            .iter()
            .filter(|(d, n)| warm_hits.get(*d).copied().unwrap_or(0) < **n)
            .map(|(d, _)| d.as_str())
            .collect();
        let (stored, hits): (usize, usize) = (cold_stored.values().sum(), warm_hits.values().sum());
        if !missed.is_empty() {
            return Err(format!(
                "proof-cache check: {} theorem(s) the cold pass stored missed when warm: {}",
                missed.len(),
                missed
                    .iter()
                    .take(10)
                    .copied()
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        return Ok(format!(
            "post-merge: proof-cache check: Lake's and pkg's tests pass cold and warm, {stored} stored, {hits} hit, every stored theorem hit"
        ));
    }
    let (cold_miss, cold_pend) = (counts(cold, "miss"), counts(cold, "pend"));
    let warm_miss = counts(warm, "miss");
    let hits: usize = counts(warm, "hit").values().sum();
    let stored: usize = cold_pend.values().sum();
    if hits == 0 {
        return Err(format!(
            "proof-cache check: the warm pass hit no stored proof ({stored} stored cold)"
        ));
    }
    let unreused: Vec<&str> = warm_miss
        .iter()
        .filter(|(d, n)| {
            let unstored = cold_miss
                .get(*d)
                .copied()
                .unwrap_or(0)
                .saturating_sub(cold_pend.get(*d).copied().unwrap_or(0));
            **n > unstored
        })
        .map(|(d, _)| d.as_str())
        .collect();
    let mut line = format!(
        "post-merge: proof-cache check: Lake's and pkg's tests pass cold and warm, {stored} stored, {hits} hit"
    );
    if !unreused.is_empty() {
        line.push_str(&format!(
            "; {} stored theorem(s) missed when warm: {}",
            unreused.len(),
            unreused
                .iter()
                .take(10)
                .copied()
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    Ok(line)
}

/// spec 004 FR6: the lean-bench items of post-merge's performance check, measured in elab mode
/// (about two minutes in all): one per kind of work (tactics, the SAT path, the compiler and a
/// compiled program, deriving and structural recursion, a parallel Lake build, Mathlib's import and
/// tactics), so a regression in instructions or memory shows the cycle it lands.
pub const PERF_ITEMS: &[&str] = &[
    "core/simp",
    "core/grind",
    "core/omega",
    "core/bv-decide",
    "core/interpreter",
    "core/compiled",
    "core/deriving",
    "core/structural",
    "core/lake-parallel",
    "mathlib/startup",
    "mathlib/tactics",
];

/// spec 004 FR6: the measured runs' environment: the JIT off, so each item does the same work in
/// every run (Dec 14, one build, four runs each: core/grind counted 31.07 or 33.67 G as the JIT's
/// background compiles fell; without it, 31.06-31.07 G). Changing it starts a new baseline.
pub const PERF_ENV: &[&str] = &["SLEAN_JIT=0"];

/// spec 004 FR6: rounds per item, the best kept: a run that read its files from disk (more than
/// 100 major faults) gives no measure, and on a busy box the first run of mathlib/startup often
/// does (Dec 14: the cycle at 413057b3 measured 10 of the 11 items).
pub const PERF_RUNS: &str = "2";

/// The allowed growth of an item's instructions (`instructions:u`, all threads) over the
/// baseline, in percent: instruction counts don't depend on the box's load.
pub const PERF_INSTRUCTIONS_PERCENT: f64 = 5.0;

/// The allowed growth of an item's peak memory (max RSS) over the baseline, in percent.
pub const PERF_RSS_PERCENT: f64 = 10.0;

/// An item's measure: instructions and peak RSS (KiB).
pub type PerfMeasure = std::collections::BTreeMap<String, (u64, u64)>;

/// The baseline the performance check compares with: the last measured cycle's commit and
/// measures (each cycle's measures become the next one's baseline, so a regression is reported
/// the cycle it lands, once).
#[derive(Default, Clone, serde::Serialize, serde::Deserialize)]
struct PerfBase {
    commit: String,
    items: PerfMeasure,
    /// The measures of the last [`PERF_WINDOW`] cycles, newest last (`items` among them).
    #[serde(default)]
    window: Vec<PerfMeasure>,
    /// The measured runs' environment ([`PERF_ENV`], joined): a baseline measured otherwise is
    /// not compared with.
    #[serde(default)]
    env: String,
}

/// How many cycles' measures the performance check compares with: an item regresses only past
/// the highest of them, so a measure that alternates between two levels from cycle to cycle
/// (Dec 14: core/compiled's peak RSS, 423 MiB or 502 MiB on unchanged code) is no regression.
pub const PERF_WINDOW: usize = 5;

/// Each item's highest instructions and highest peak RSS over `window`.
pub fn perf_band(window: &[PerfMeasure]) -> PerfMeasure {
    let mut out = PerfMeasure::new();
    for m in window {
        for (id, &(i, r)) in m {
            let e = out.entry(id.clone()).or_insert((0, 0));
            e.0 = e.0.max(i);
            e.1 = e.1.max(r);
        }
    }
    out
}

impl PerfBase {
    /// The band the check compares with: the window's highs (the last measures alone before a
    /// window was kept).
    fn band(&self) -> PerfMeasure {
        if self.window.is_empty() {
            self.items.clone()
        } else {
            perf_band(&self.window)
        }
    }

    /// The next baseline: `now` at `commit`, the window slid by one.
    fn next(&self, commit: &str, now: &PerfMeasure) -> PerfBase {
        let mut window = self.window.clone();
        if window.is_empty() {
            window.push(self.items.clone());
        }
        window.push(now.clone());
        let drop = window.len().saturating_sub(PERF_WINDOW);
        window.drain(..drop);
        PerfBase {
            commit: commit.to_string(),
            items: now.clone(),
            window,
            env: self.env.clone(),
        }
    }
}

/// The items of `now` over their allowance against `base`, one line each.
pub fn perf_regressions(base: &PerfMeasure, now: &PerfMeasure) -> Vec<String> {
    let mut out = vec![];
    for (id, &(i1, r1)) in now {
        let Some(&(i0, r0)) = base.get(id) else {
            continue;
        };
        let pct = |a: u64, b: u64| (b as f64 / a.max(1) as f64 - 1.0) * 100.0;
        if i0 > 0 && i1 > 0 && pct(i0, i1) > PERF_INSTRUCTIONS_PERCENT {
            out.push(format!(
                "{id}: instructions {:.2} G -> {:.2} G (+{:.1}%, over +{PERF_INSTRUCTIONS_PERCENT}%)",
                i0 as f64 / 1e9,
                i1 as f64 / 1e9,
                pct(i0, i1)
            ));
        }
        if r0 > 0 && r1 > 0 && pct(r0, r1) > PERF_RSS_PERCENT {
            out.push(format!(
                "{id}: peak RSS {} MiB -> {} MiB (+{:.1}%, over +{PERF_RSS_PERCENT}%)",
                r0 / 1024,
                r1 / 1024,
                pct(r0, r1)
            ));
        }
    }
    out
}

/// The ids named in [`perf_regressions`]' lines.
fn regressed_ids(lines: &[String]) -> Vec<String> {
    let mut ids: Vec<String> = lines
        .iter()
        .filter_map(|l| l.split(':').next().map(String::from))
        .collect();
    ids.dedup();
    ids
}

/// The best (smallest) of two measures of each item, as `xtask perf` keeps a side's best round.
pub fn perf_best(a: &PerfMeasure, b: &PerfMeasure) -> PerfMeasure {
    let mut out = a.clone();
    for (id, &(i, r)) in b {
        out.entry(id.clone())
            .and_modify(|m| {
                if i > 0 {
                    m.0 = if m.0 == 0 { i } else { m.0.min(i) };
                }
                if r > 0 {
                    m.1 = if m.1 == 0 { r } else { m.1.min(r) };
                }
            })
            .or_insert((i, r));
    }
    out
}

/// Measures `items` (lean-bench ids) with the tree's toolchain: `xtask perf`, slean only, one
/// round, elab mode.
fn perf_measure(root: &Path, items: &[String]) -> Result<PerfMeasure, String> {
    let out = state_path().with_file_name("post-merge-perf.json");
    let _ = std::fs::remove_file(&out);
    let slean = root.join("target/slean-toolchain/bin/lean");
    let (slean, out_s) = (
        slean.to_string_lossy().to_string(),
        out.to_string_lossy().to_string(),
    );
    let mut args = vec![
        "perf",
        "--corpus",
        "lean-bench",
        "--slean",
        &slean,
        "--slean-only",
        "--runs",
        PERF_RUNS,
        "--busy-ok",
        "--no-write",
        "--mode",
        "elab",
        "--out",
        &out_s,
    ];
    for e in PERF_ENV {
        args.push("--slean-env");
        args.push(e);
    }
    for id in items {
        args.push("--filter");
        args.push(id);
    }
    if !xtask(root, &args)? {
        return Err("post-merge: perf check: `xtask perf` failed".into());
    }
    let text = std::fs::read_to_string(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    Ok(perf_measure_of(&text))
}

/// spec 004 FR6, FR49: a check of measures against the band of the last [`PERF_WINDOW`] cycles'
/// highs: the performance check (instructions, peak RSS) and the default-path canary (wall time,
/// the tree's peak `Pss_Anon`). An item over its allowance is measured again and the best of the
/// two counts; what is still over is reported and bisected (each step builds the commit and
/// measures the regressed items), then the measures become the next baseline. The first cycle
/// only records the baseline.
struct BandCheck<'a> {
    /// `perf` or `canary`: the word of its lines (`perf check`, `PERF CULPRIT`).
    name: &'static str,
    /// What the band allows, for its line (`+5% instructions and +10% peak RSS`).
    allows: String,
    /// The measured runs' environment: a baseline measured otherwise is not compared with.
    env: String,
    items: Vec<String>,
    measure: &'a dyn Fn(&[String]) -> Result<PerfMeasure, String>,
    regressions: fn(&PerfMeasure, &PerfMeasure) -> Vec<String>,
    /// How many cycles' measures the band holds before it judges: until then a cycle's measures
    /// only join it (the canary's wall times and peaks swing more than instruction counts).
    judged_from: usize,
}

fn band_check(
    root: &Path,
    slot: &mut Option<PerfBase>,
    check: &BandCheck,
    head: &str,
    bisect: bool,
) -> Result<String, String> {
    let name = check.name;
    let mut now = (check.measure)(&check.items)?;
    let Some(base) = slot.clone().filter(|b| b.env == check.env) else {
        *slot = Some(PerfBase {
            commit: head.to_string(),
            items: now.clone(),
            window: vec![now.clone()],
            env: check.env.clone(),
        });
        return Ok(format!(
            "post-merge: {head}: {name} baseline recorded ({} items)",
            now.len()
        ));
    };
    if base.window.len() < check.judged_from {
        let held = base.window.len();
        *slot = Some(base.next(head, &now));
        return Ok(format!(
            "post-merge: {head}: {name} check: {} items measured; the band judges from {} cycles' measures ({} held)",
            now.len(),
            check.judged_from,
            held + 1
        ));
    }
    let band = base.band();
    let mut regs = (check.regressions)(&band, &now);
    if !regs.is_empty() {
        let again = (check.measure)(&regressed_ids(&regs))?;
        now = perf_best(&now, &again);
        regs = (check.regressions)(&band, &now);
    }
    *slot = Some(base.next(head, &now));
    if regs.is_empty() {
        return Ok(format!(
            "post-merge: {head}: {name} check: {} items within {} of the last {} cycles' highs (since {})",
            now.len(),
            check.allows,
            base.window.len().max(1),
            base.commit
        ));
    }
    let mut msg = format!(
        "post-merge: {head}: {name} regression against the last {} cycles' highs (since {}):\n  {}",
        base.window.len().max(1),
        base.commit,
        regs.join("\n  ")
    );
    if bisect {
        let list = git(
            root,
            &[
                "rev-list",
                "--reverse",
                "--first-parent",
                &format!("{}..{head}", base.commit),
            ],
        )?;
        let commits: Vec<String> = list.lines().map(String::from).collect();
        let ids = regressed_ids(&regs);
        let culprit = if commits.len() > 1 {
            let found = first_bad(commits.len(), |i| {
                let c = &commits[i];
                if !build(root, c)? {
                    println!("post-merge: {name} bisect {c}: does not build on its own (skipped)");
                    return Ok(None);
                }
                let mut m = (check.measure)(&ids)?;
                if !(check.regressions)(&band, &m).is_empty() {
                    m = perf_best(&m, &(check.measure)(&ids)?);
                }
                let bad = !(check.regressions)(&band, &m).is_empty();
                println!(
                    "post-merge: {name} bisect {c}: {}",
                    if bad { "bad" } else { "good" }
                );
                Ok(Some(bad))
            })?;
            let _ = build(root, head);
            Some(culprit_line(root, &commits, found))
        } else if !commits.is_empty() {
            Some(culprit_line(root, &commits, (0, 0)))
        } else {
            None
        };
        if let Some(c) = culprit {
            msg.push_str(&format!(
                "\npost-merge: {} CULPRIT {c}",
                name.to_uppercase()
            ));
        }
    }
    Err(msg)
}

/// spec 004 FR52 (spec 003 FR23): the multi-session memory check ([`crate::canary::memcheck_lake`])
/// with the `--memcheck` toolchain built from this tree. A failure is bisected from the last commit
/// that passed (each step checks the commit out and builds its `--memcheck` toolchain); the first
/// cycle only records whether it passes.
fn memcheck_check(
    root: &Path,
    state: &mut State,
    head: &str,
    bisect: bool,
) -> Result<String, String> {
    let run = |root: &Path| -> Result<Result<f64, String>, String> {
        if !xtask(root, &["slean", "--memcheck"])? {
            return Ok(Err("`cargo xtask slean --memcheck` failed".into()));
        }
        crate::canary::memcheck_lake(&root.join("target/slean-memcheck-toolchain/bin/lean"))
    };
    let why = match run(root)? {
        Ok(wall) => {
            state.last_memcheck_green = Some(head.to_string());
            return Ok(format!(
                "post-merge: {head}: memcheck multi-session lake build PASS ({wall:.1} s)"
            ));
        }
        Err(why) => why,
    };
    let mut msg = format!("post-merge: {head}: memcheck multi-session lake build FAIL: {why}");
    if let (true, Some(green)) = (bisect, state.last_memcheck_green.clone()) {
        let list = git(
            root,
            &[
                "rev-list",
                "--reverse",
                "--first-parent",
                &format!("{green}..{head}"),
            ],
        )?;
        let commits: Vec<String> = list.lines().map(String::from).collect();
        let found = if commits.len() > 1 {
            let found = first_bad(commits.len(), |i| {
                let c = &commits[i];
                if !checkout(root, c)? {
                    println!(
                        "post-merge: memcheck bisect {c}: does not build on its own (skipped)"
                    );
                    return Ok(None);
                }
                let bad = run(root)?.is_err();
                println!(
                    "post-merge: memcheck bisect {c}: {}",
                    if bad { "bad" } else { "good" }
                );
                Ok(Some(bad))
            })?;
            let _ = build(root, head);
            Some(found)
        } else {
            (!commits.is_empty()).then_some((0, 0))
        };
        if let Some(found) = found {
            msg.push_str(&format!(
                "\npost-merge: MEMCHECK CULPRIT {}",
                culprit_line(root, &commits, found)
            ));
        }
    }
    Err(msg)
}

/// spec 004 FR6: the performance check: [`PERF_ITEMS`] measured with the cycle's toolchain
/// (`xtask perf`, [`PERF_ENV`]) against the band of the last cycles' highs ([`band_check`]).
fn perf_check(root: &Path, state: &mut State, head: &str, bisect: bool) -> Result<String, String> {
    let measure = |ids: &[String]| perf_measure(root, ids);
    let check = BandCheck {
        name: "perf",
        allows: format!(
            "+{PERF_INSTRUCTIONS_PERCENT}% instructions and +{PERF_RSS_PERCENT}% peak RSS"
        ),
        env: PERF_ENV.join(" "),
        items: PERF_ITEMS.iter().map(|s| s.to_string()).collect(),
        measure: &measure,
        regressions: perf_regressions,
        judged_from: 1,
    };
    band_check(root, &mut state.perf_base, &check, head, bisect)
}

/// The allowed growth of a canary item's wall time over its band, in percent (spec 004 FR49: the
/// canary runs alone on the post-merge box, best of [`crate::canary::ROUNDS`]).
pub const CANARY_WALL_PERCENT: f64 = 15.0;

/// The allowed growth of a canary item's whole-tree peak `Pss_Anon` over its band, in percent.
pub const CANARY_PSS_PERCENT: f64 = 20.0;

/// spec 004 FR49: the canary's band judges once it holds this many cycles' measures.
pub const CANARY_JUDGED_FROM: usize = 3;

/// The canary's measures as the band check keeps them: wall time in milliseconds and the tree's
/// peak `Pss_Anon` in KiB.
pub fn canary_measure_of(
    m: &std::collections::BTreeMap<String, crate::canary::Measure>,
) -> PerfMeasure {
    m.iter()
        .map(|(id, x)| {
            (
                id.clone(),
                ((x.wall_s * 1000.0).round() as u64, x.pss_anon_kb),
            )
        })
        .collect()
}

/// The canary items of `now` over their allowance against `base`, one line each.
pub fn canary_regressions(base: &PerfMeasure, now: &PerfMeasure) -> Vec<String> {
    let mut out = vec![];
    for (id, &(w1, p1)) in now {
        let Some(&(w0, p0)) = base.get(id) else {
            continue;
        };
        let pct = |a: u64, b: u64| (b as f64 / a.max(1) as f64 - 1.0) * 100.0;
        if w0 > 0 && w1 > 0 && pct(w0, w1) > CANARY_WALL_PERCENT {
            out.push(format!(
                "{id}: wall {:.2} s -> {:.2} s (+{:.1}%, over +{CANARY_WALL_PERCENT}%)",
                w0 as f64 / 1000.0,
                w1 as f64 / 1000.0,
                pct(w0, w1)
            ));
        }
        if p0 > 0 && p1 > 0 && pct(p0, p1) > CANARY_PSS_PERCENT {
            out.push(format!(
                "{id}: whole-tree Pss_Anon {} MiB -> {} MiB (+{:.1}%, over +{CANARY_PSS_PERCENT}%)",
                p0 / 1024,
                p1 / 1024,
                pct(p0, p1)
            ));
        }
    }
    out
}
/// spec 004 FR49: the canary's two layouts of the cycle's toolchain: the build's own
/// (`target/slean-toolchain`, a module file per module) and the release's (spec 035 FR8: the Lean
/// core one package pack, `lib/lean/core.slean`, Dec 18: `leanchecker --fresh` went
/// single-threaded on it alone, 2.74 s -> 40.86 s).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Layout {
    Build,
    Release,
}

impl Layout {
    /// The word of the layout's lines and baseline (`canary`, `canary-release`).
    pub fn name(self) -> &'static str {
        match self {
            Layout::Build => "canary",
            Layout::Release => "canary-release",
        }
    }
}

/// The release layout of the tree's toolchain (`target/slean-pack-toolchain`, made by
/// `slean-pack-toolchain`'s code in this process, so that a bisection's older commits get it too),
/// made again whenever the toolchain's build stamp changed since it was last made.
fn release_layout(root: &Path) -> Result<std::path::PathBuf, String> {
    let from = root.join("target/slean-toolchain");
    let out = root.join("target/slean-pack-toolchain");
    let stamp = std::fs::read_to_string(from.join(crate::util::BUILD_STAMP)).unwrap_or_default();
    let marker = out.join(".canary-build-stamp");
    if !stamp.is_empty()
        && out.join("bin/lean").is_file()
        && std::fs::read_to_string(&marker).is_ok_and(|s| s == stamp)
    {
        return Ok(out.join("bin/lean"));
    }
    let summary = crate::pack_toolchain::pack_toolchain_into(&from, &out)?;
    println!("post-merge: canary-release: {summary}");
    std::fs::write(&marker, &stamp).map_err(|e| format!("{}: {e}", marker.display()))?;
    Ok(out.join("bin/lean"))
}

/// spec 004 FR49: the default-path canary ([`crate::canary`]) with the cycle's toolchain in
/// `layout`, against the band of the last cycles' highs ([`band_check`]); each measurement's
/// numbers are printed. The cycle's first measurement (returned) also holds the checks that need
/// no history: a served program against its run by itself ([`crate::canary::parity`]) and, in the
/// release layout, each program against its run in the build's layout (`build`,
/// [`crate::canary::layout_parity`]).
fn canary_check(
    root: &Path,
    state: &mut State,
    head: &str,
    bisect: bool,
    layout: Layout,
    build: Option<&CanaryMeasures>,
) -> (Result<String, String>, Option<CanaryMeasures>) {
    let name = layout.name();
    let first: std::cell::RefCell<Option<CanaryMeasures>> = std::cell::RefCell::new(None);
    let measure = |ids: &[String]| -> Result<PerfMeasure, String> {
        let lean = match layout {
            Layout::Build => root.join("target/slean-toolchain/bin/lean"),
            Layout::Release => release_layout(root)?,
        };
        let m = crate::canary::measure(&lean, ids, None)?;
        println!("post-merge: {name} measured: {}", crate::canary::line(&m));
        first.borrow_mut().get_or_insert_with(|| m.clone());
        Ok(canary_measure_of(&m))
    };
    let check = BandCheck {
        name,
        allows: format!(
            "+{CANARY_WALL_PERCENT}% wall time and +{CANARY_PSS_PERCENT}% whole-tree Pss_Anon"
        ),
        env: format!("default path, lean-bench {}", crate::canary::REV),
        items: crate::canary::ITEMS.iter().map(|s| s.to_string()).collect(),
        measure: &measure,
        regressions: canary_regressions,
        judged_from: CANARY_JUDGED_FROM,
    };
    let slot = match layout {
        Layout::Build => &mut state.canary_base,
        Layout::Release => &mut state.canary_release_base,
    };
    let band = band_check(root, slot, &check, head, bisect);
    let first = first.take();
    let mut lines = vec![];
    if let Some(m) = &first {
        let served = crate::canary::parity(m);
        if !served.is_empty() {
            lines.push(format!(
                "post-merge: {head}: {name} parity: the default path costs more than a `lean` by itself: {}",
                served.join("; ")
            ));
        }
        if let Some(b) = build {
            let packed = crate::canary::layout_parity(b, m);
            if !packed.is_empty() {
                lines.push(format!(
                    "post-merge: {head}: {name} parity: the release layout costs more than the build's: {}",
                    packed.join("; ")
                ));
            }
        }
    }
    if lines.is_empty() {
        return (band, first);
    }
    let r = match band {
        Ok(line) | Err(line) => Err(format!("{line}\n{}", lines.join("\n"))),
    };
    (r, first)
}

/// A canary measurement, by item.
type CanaryMeasures = std::collections::BTreeMap<String, crate::canary::Measure>;

/// The measures in an `xtask perf` report (`items[].slean.instructions`, `.max_rss_kb`).
pub fn perf_measure_of(report: &str) -> PerfMeasure {
    let v: serde_json::Value = serde_json::from_str(report).unwrap_or_default();
    let mut out = PerfMeasure::new();
    for it in v["items"].as_array().into_iter().flatten() {
        let (Some(id), Some(s)) = (it["id"].as_str(), it.get("slean")) else {
            continue;
        };
        let i = s["instructions"].as_u64().unwrap_or(0);
        let r = s["max_rss_kb"].as_u64().unwrap_or(0);
        if i > 0 || r > 0 {
            out.insert(id.to_string(), (i, r));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR49: the canary's band judges only once it holds CANARY_JUDGED_FROM cycles'
    /// measures (a noisy first baseline must not bisect); then an item over its allowance fails
    /// the cycle (positive control), and every cycle's measures join the window.
    #[test]
    fn the_canary_band_judges_once_it_holds_three_cycles() {
        let measures = std::cell::RefCell::new(vec![]);
        let measure = |_: &[String]| -> Result<super::PerfMeasure, String> {
            Ok(measures.borrow_mut().remove(0))
        };
        let check = super::BandCheck {
            name: "canary",
            allows: "+15% wall time".into(),
            env: "test".into(),
            items: vec!["big-proof".into()],
            measure: &measure,
            regressions: super::canary_regressions,
            judged_from: super::CANARY_JUDGED_FROM,
        };
        let m = |w: u64| -> super::PerfMeasure { [("big-proof".to_string(), (w, 1000))].into() };
        let mut slot = None;
        let root = std::path::Path::new("/nonexistent");
        // A first cycle, and two more ten times slower: not judged yet.
        *measures.borrow_mut() = vec![m(1000), m(10_000), m(10_000)];
        for (i, head) in ["c1", "c2", "c3"].iter().enumerate() {
            let line = super::band_check(root, &mut slot, &check, head, false).unwrap();
            if i == 0 {
                assert!(line.contains("canary baseline recorded"), "{line}");
            } else {
                assert!(line.contains("the band judges from 3"), "{line}");
            }
        }
        assert_eq!(slot.as_ref().unwrap().window.len(), 3);
        // Within the band's highs: passes; past them (re-measured, still over): fails.
        *measures.borrow_mut() = vec![m(10_500)];
        let ok = super::band_check(root, &mut slot, &check, "c4", false).unwrap();
        assert!(ok.contains("canary check: 1 items within"), "{ok}");
        *measures.borrow_mut() = vec![m(20_000), m(19_000)];
        let err = super::band_check(root, &mut slot, &check, "c5", false).unwrap_err();
        assert!(
            err.contains("canary regression") && err.contains("big-proof: wall"),
            "{err}"
        );
    }

    /// spec 004 FR49: a canary item over +15% wall time or +20% whole-tree Pss_Anon is a
    /// regression, named with both measures; within the allowance, a missing measure, or an
    /// item the baseline lacks is not (positive controls). The measures are kept as milliseconds
    /// and KiB.
    #[test]
    fn canary_regressions_need_fifteen_percent_wall_or_twenty_percent_pss() {
        let m = |v: &[(&str, u64, u64)]| -> super::PerfMeasure {
            v.iter()
                .map(|&(id, w, p)| (id.to_string(), (w, p)))
                .collect()
        };
        let base = m(&[("big-proof", 3300, 1000), ("kernel-check", 2740, 1000)]);
        let now = m(&[
            ("big-proof", 11400, 1000),
            ("kernel-check", 3000, 1300),
            ("lake-parallel", 9, 9),
        ]);
        let r = super::canary_regressions(&base, &now);
        assert_eq!(r.len(), 2, "{r:?}");
        assert!(
            r[0].starts_with("big-proof: wall 3.30 s -> 11.40 s") && r[0].contains("+245.5%"),
            "{r:?}"
        );
        assert!(
            r[1].starts_with("kernel-check: whole-tree Pss_Anon") && r[1].contains("+30.0%"),
            "{r:?}"
        );
        assert!(
            super::canary_regressions(
                &base,
                &m(&[("big-proof", 3790, 1199), ("kernel-check", 0, 0)])
            )
            .is_empty()
        );
        let measured = std::collections::BTreeMap::from([(
            "big-proof".to_string(),
            crate::canary::Measure {
                wall_s: 3.3004,
                cpu_s: 12.0,
                pss_anon_kb: 1000,
                alone_wall_s: None,
            },
        )]);
        assert_eq!(
            super::canary_measure_of(&measured),
            m(&[("big-proof", 3300, 1000)])
        );
    }

    /// spec 004 FR6: an item over +5% instructions or +10% peak RSS against the baseline is a
    /// regression, named with both counts; within the allowance, a missing measure, or an item
    /// the baseline lacks is not (positive controls).
    #[test]
    fn perf_regressions_need_five_percent_instructions_or_ten_percent_rss() {
        let m = |v: &[(&str, u64, u64)]| -> super::PerfMeasure {
            v.iter()
                .map(|&(id, i, r)| (id.to_string(), (i, r)))
                .collect()
        };
        let base = m(&[("a", 1000, 1000), ("b", 1000, 1000), ("c", 1000, 0)]);
        let now = m(&[
            ("a", 1060, 1000),
            ("b", 1040, 1110),
            ("c", 1000, 5000),
            ("new", 9, 9),
        ]);
        let r = super::perf_regressions(&base, &now);
        assert_eq!(r.len(), 2, "{r:?}");
        assert!(
            r[0].starts_with("a: instructions") && r[0].contains("+6.0%"),
            "{r:?}"
        );
        assert!(
            r[1].starts_with("b: peak RSS") && r[1].contains("+11.0%"),
            "{r:?}"
        );
        assert_eq!(super::regressed_ids(&r), ["a", "b"]);
        assert!(super::perf_regressions(&base, &m(&[("a", 1049, 1099)])).is_empty());
        // The best of two measures is kept per count.
        let best = super::perf_best(&m(&[("a", 1060, 900)]), &m(&[("a", 1001, 950)]));
        assert_eq!(best["a"], (1001, 900));
    }

    /// spec 004 FR6: the measured runs keep the JIT off, a baseline carries the environment it was
    /// measured in, and one measured otherwise is not compared with (positive control: the same
    /// environment is).
    #[test]
    fn perf_baselines_are_kept_per_environment() {
        assert_eq!(super::PERF_ENV, ["SLEAN_JIT=0"]);
        assert_eq!(super::PERF_RUNS, "2");
        let env = super::PERF_ENV.join(" ");
        let base = super::PerfBase {
            commit: "c0".into(),
            items: Default::default(),
            window: vec![],
            env: env.clone(),
        };
        let next = base.next("c1", &Default::default());
        assert_eq!(next.env, env);
        assert!(Some(next.clone()).filter(|b| b.env == env).is_some());
        assert!(Some(next).filter(|b| b.env == "other").is_none());
    }

    /// spec 004 FR6: the check compares with the highs of the last cycles, so a measure that
    /// alternates between two levels is no regression, while one past every recent level is; the
    /// window keeps the last PERF_WINDOW cycles (positive control: past the band, it regresses).
    #[test]
    fn perf_regresses_only_past_the_recent_highs() {
        let m = |i: u64, r: u64| -> super::PerfMeasure { [("x".to_string(), (i, r))].into() };
        let mut base = super::PerfBase {
            commit: "c0".into(),
            items: m(1000, 502),
            window: vec![m(1000, 502)],
            env: String::new(),
        };
        base = base.next("c1", &m(1000, 423));
        assert_eq!(base.band()["x"], (1000, 502));
        assert!(super::perf_regressions(&base.band(), &m(1010, 502)).is_empty());
        assert_eq!(
            super::perf_regressions(&base.band(), &m(1000, 560)).len(),
            1
        );
        for k in 2..10 {
            base = base.next(&format!("c{k}"), &m(1000, 423));
        }
        assert_eq!(base.window.len(), super::PERF_WINDOW);
        // The 502 MiB level slid out: 470 MiB is now past 423 + 10%.
        assert_eq!(
            super::perf_regressions(&base.band(), &m(1000, 470)).len(),
            1
        );
    }

    /// spec 004 FR6: the measures are read from `xtask perf`'s report (`items[].slean`); an item
    /// slean wasn't measured on is left out.
    #[test]
    fn perf_measures_are_read_from_the_report() {
        let report = r#"{"items":[
            {"id":"core/simp","mode":"elab","slean":{"instructions":70830000000,"wall_s":9.7,"user_s":9.0,"sys_s":0.5,"max_rss_kb":659456,"major_faults":0}},
            {"id":"mathlib/kernel-grh","mode":"elab","slean":null}]}"#;
        let m = super::perf_measure_of(report);
        assert_eq!(m.len(), 1);
        assert_eq!(m["core/simp"], (70_830_000_000, 659_456));
    }

    /// spec 004 FR6, FR29: a failing `xtask ide-smoke` is a pseudo-item of the failures, split from
    /// the lean-tests items its bisection steps rerun (positive control: a list without it).
    #[test]
    fn ide_smoke_failures_are_bisected_like_tests() {
        let items = vec![
            "tests/elab/a.lean".to_string(),
            super::IDE_SMOKE_ITEM.to_string(),
        ];
        assert_eq!(
            super::split_items(&items),
            (vec!["tests/elab/a.lean".to_string()], vec![], true)
        );
        assert_eq!(
            super::split_items(&items[..1]),
            (vec!["tests/elab/a.lean".to_string()], vec![], false)
        );
        // A new ide-smoke failure is new like a test's.
        assert_eq!(
            super::new_failures(&items, &items[..1]),
            [super::IDE_SMOKE_ITEM]
        );
    }

    /// spec 004 FR6: with `stored` events, every theorem the cold pass stored must hit when warm,
    /// per name and as often (positive control: all stored theorems hitting, plus a theorem stored
    /// only when warm, passes).
    #[test]
    fn every_stored_theorem_must_hit_when_warm() {
        let cold = "proof-cache stored A 0us\nproof-cache stored A 0us\nproof-cache stored B 0us\nproof-cache miss C 1us\n";
        let ok = super::proof_cache_verdict(
            cold,
            "proof-cache hit A 3us\nproof-cache hit-cost(lookup=1) A 1us\nproof-cache hit A 3us\nproof-cache hit B 2us\nproof-cache stored C 0us\n",
        )
        .unwrap();
        assert!(
            ok.contains("3 stored, 3 hit, every stored theorem hit"),
            "{ok}"
        );
        let e = super::proof_cache_verdict(cold, "proof-cache hit A 3us\nproof-cache hit B 2us\n")
            .unwrap_err();
        assert!(
            e.contains("1 theorem(s) the cold pass stored missed when warm: A"),
            "{e}"
        );
    }

    /// spec 004 FR6: the warm pass must hit; a theorem name missing when warm more often than the
    /// cold pass left it unstored is named (positive control: a name whose warm misses are the
    /// cold pass's unstored ones, as with repeated names, is not; other lines are ignored).
    #[test]
    fn a_warm_pass_must_hit_what_the_cold_pass_stored() {
        assert_eq!(
            super::PROOF_CACHE_STORE_ALL,
            "SLEAN_TUNE=proof-cache-min-ms=0"
        );
        let cold = "proof-cache miss A 1us\nproof-cache pend A 10us\nproof-cache miss B 1us\nproof-cache pend B 12us\nproof-cache miss C 1us\nproof-cache skip-mvar-sorry C 1us\n";
        let ok = super::proof_cache_verdict(
            cold,
            "noise\nproof-cache hit A 3us\nproof-cache hit B 2us\nproof-cache miss C 1us\n",
        )
        .unwrap();
        assert!(
            ok.contains("2 stored, 2 hit") && !ok.contains("missed"),
            "{ok}"
        );
        let r = super::proof_cache_verdict(cold, "proof-cache hit A 3us\nproof-cache miss B 5us\n")
            .unwrap();
        assert!(r.contains("1 stored theorem(s) missed when warm: B"), "{r}");
        assert!(super::proof_cache_verdict(cold, "proof-cache miss C 1us\n").is_err());
    }

    /// spec 004 FR6: new failures that pass a rerun alone at the same commit are flaky, not
    /// bisected; ones that fail it again are bisected (positive control).
    #[test]
    fn failures_passing_a_rerun_are_flaky_not_bisected() {
        let fresh = vec!["tests/pkg/lean-beam".to_string()];
        assert_eq!(
            super::split_flaky(fresh.clone(), true),
            (vec![], fresh.clone())
        );
        assert_eq!(super::split_flaky(fresh.clone(), false), (fresh, vec![]));
    }

    /// spec 004 FR6: a bisection step's oracle run fails when any new failure still fails: it is
    /// `--strict` and selects exactly the new failures.
    #[test]
    fn bisection_steps_fail_on_any_remaining_failure() {
        let c = super::bisect_command(&["tests/elab/grind_inj.lean".to_string()]);
        assert_eq!(&c[..2], ["oracle", "lean-tests"]);
        assert!(c.iter().any(|a| a == "--strict"));
        assert!(
            c.windows(2)
                .any(|w| w[0] == "--filter" && w[1] == "tests/elab/grind_inj.lean")
        );
    }

    /// spec 004 FR6: a commit that does not build on its own is skipped, never blamed: the
    /// bisection tells the commits around it, and when it cannot, it names the run of candidates
    /// (positive control: a culprit whose predecessor builds is found exactly, untellable commits
    /// elsewhere notwithstanding).
    #[test]
    fn a_commit_that_does_not_build_is_skipped() {
        let run = |n: usize, culprit: usize, untold: &[usize]| {
            first_bad(n, |i| {
                Ok(if untold.contains(&i) {
                    None
                } else {
                    Some(i >= culprit)
                })
            })
            .unwrap()
        };
        // Dec 15: the bisection's first middle did not build and was taken as bad.
        assert_eq!(run(19, 12, &[9]), (12, 12));
        assert_eq!(run(6, 4, &[2]), (4, 4));
        assert_eq!(run(6, 4, &[2, 3]), (2, 4));
        assert_eq!(run(6, 1, &[2, 3]), (1, 1));
        // The culprit itself does not build: the run from it to the next commit that does.
        assert_eq!(run(5, 2, &[1, 2]), (1, 3));
        assert_eq!(run(4, 1, &[0, 1, 2]), (0, 3));
    }

    /// spec 004 FR6: `post-merge -j N` caps every oracle run of the cycle: a run without `-j`
    /// gets it, a run with a higher `-j` is lowered, a lower one is kept (positive control: other
    /// xtask runs and an uncapped cycle are untouched).
    #[test]
    fn the_jobs_cap_reaches_every_oracle_run() {
        let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
        assert_eq!(
            with_jobs(&["oracle", "lean-tests", "--strict"], Some(24)),
            s(&["oracle", "lean-tests", "--strict", "-j", "24"])
        );
        assert_eq!(
            with_jobs(
                &["oracle", "mathlib-modules", "-j", "128", "--strict"],
                Some(24)
            ),
            s(&["oracle", "mathlib-modules", "-j", "24", "--strict"])
        );
        assert_eq!(
            with_jobs(&["oracle", "lean-tests", "-j", "8"], Some(24)),
            s(&["oracle", "lean-tests", "-j", "8"])
        );
        assert_eq!(with_jobs(&["slean"], Some(24)), s(&["slean"]));
        assert_eq!(
            with_jobs(&["oracle", "mathlib-modules", "-j", "128"], None),
            s(&["oracle", "mathlib-modules", "-j", "128"])
        );
    }

    /// spec 040 FR45 (spec 001 DEC-6): the tests passing on the kernel's wording alone are read
    /// from a report by their detail, and the cycle's line names those new since the last cycle and
    /// those now matching stock. Positive controls: a failing item, and a pass on the kernel's
    /// counters alone, are not counted.
    #[test]
    fn the_tests_passing_on_kernel_wording_alone_are_counted() {
        let w = slean_oracle::normalize::KERNEL_WORDING;
        let report = serde_json::json!({"results": [
            {"id": "tests/elab/a.lean", "status": "pass", "detail": format!("{w} (spec 040 FR45): x")},
            {"id": "tests/elab/b.lean", "status": "pass", "detail": "the kernel's diagnostics counters differ"},
            {"id": "tests/elab/c.lean", "status": "fail", "detail": format!("{w}: y")},
            {"id": "tests/elab/d.lean", "status": "pass", "detail": ""},
        ]});
        assert_eq!(wording_exempt_in(&report, ""), ["tests/elab/a.lean"]);
        assert_eq!(
            wording_exempt_in(&report, SLEAN_TESTS_PREFIX),
            ["slean-tests:tests/elab/a.lean"]
        );
        let now = ["x".to_string(), "y".to_string()];
        let line = wording_line("abc", &now, &["y".to_string(), "z".to_string()]);
        assert!(
            line.contains("2 test(s) pass on the kernel's error wording alone"),
            "{line}"
        );
        assert!(line.contains("NEW since the last cycle: x"), "{line}");
        assert!(line.contains("now matching stock: z"), "{line}");
        let same = wording_line("abc", &now, &now);
        assert!(
            !same.contains("NEW") && !same.contains("matching"),
            "{same}"
        );
    }

    /// spec 004 FR6: `--mathlib-jobs N` is read apart from `-j N` (the Mathlib pass's own cap); a
    /// missing, zero or unparsable count is none (positive controls).
    #[test]
    fn the_mathlib_pass_has_its_own_cap() {
        let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
        let a = s(&["-j", "24", "--mathlib-jobs", "48"]);
        assert_eq!(count_arg(&a, "-j"), Some(24));
        assert_eq!(count_arg(&a, "--mathlib-jobs"), Some(48));
        assert_eq!(count_arg(&s(&["-j", "0"]), "-j"), None);
        assert_eq!(count_arg(&s(&["--mathlib-jobs"]), "--mathlib-jobs"), None);
        assert_eq!(count_arg(&s(&["-j", "x"]), "-j"), None);
        assert_eq!(
            with_jobs(&["oracle", "mathlib-modules", "-j", "128"], Some(48)),
            s(&["oracle", "mathlib-modules", "-j", "48"])
        );
    }

    /// spec 004 FR6, spec 036 FR5: the versions check reports each other version and fails the
    /// cycle when one does not compile, naming its first errors with their locations (positive
    /// control: every version compiling is a pass).
    #[test]
    fn the_other_versions_are_reported() {
        let cargo = "   Compiling slean-init v0.0.0\nerror[E0432]: unresolved import `lean_types::init::grind::ring::field_solver`\n  --> ports/slean-init/src/tactics/init/grind/ring/field_solver.rs:10:36\n   |\nerror[E0433]: cannot find `field_solver` in `ring`\n  --> ports/slean-init/src/gen/derived/x.rs:12:84\nerror: could not compile `slean-init` (lib) due to 2 previous errors\n";
        let e = first_errors(cargo, 4);
        assert_eq!(
            e,
            "error[E0432]: unresolved import `lean_types::init::grind::ring::field_solver` (ports/slean-init/src/tactics/init/grind/ring/field_solver.rs:10:36); error[E0433]: cannot find `field_solver` in `ring` (ports/slean-init/src/gen/derived/x.rs:12:84)"
        );
        let (line, all) = versions_line("abc", &[("4.35.0", Some(e)), ("4.37.0", None)], 600);
        assert!(!all);
        assert!(line.starts_with("post-merge: abc: other Lean versions (600 s): v4.35.0 does not compile: error[E0432]"), "{line}");
        assert!(line.ends_with("v4.37.0 compiles"), "{line}");
        let (line, all) = versions_line("abc", &[("4.35.0", None), ("4.37.0", None)], 1);
        assert!(all, "{line}");
        assert_eq!(OTHER_VERSIONS.len(), 4);
        assert!(
            OTHER_VERSIONS
                .iter()
                .all(|(v, f)| f.ends_with(&v.split('.').nth(1).unwrap_or_default().to_string()))
        );
    }

    /// spec 004 FR6: slean-tests failures join a cycle's failures under their prefix and are
    /// judged by a slean-tests run (positive control: lean-tests items and ide-smoke keep theirs).
    #[test]
    fn slean_tests_failures_are_bisected_like_tests() {
        let items = vec![
            "tests/elab/a.lean".to_string(),
            format!("{SLEAN_TESTS_PREFIX}crates/slean-tests/lean/heartbeat_simp.lean"),
            IDE_SMOKE_ITEM.to_string(),
        ];
        let (lean, slean, smoke) = split_items(&items);
        assert_eq!(lean, ["tests/elab/a.lean"]);
        assert_eq!(slean, ["crates/slean-tests/lean/heartbeat_simp.lean"]);
        assert!(smoke);
        assert_eq!(
            slean_tests_command(&slean),
            [
                "oracle",
                "slean-tests",
                "--strict",
                "--no-latest",
                "--filter",
                "crates/slean-tests/lean/heartbeat_simp.lean"
            ]
        );
    }

    /// spec 004 FR6: new Mathlib failures are bisected on a sample of them, each step a strict
    /// run of those modules alone; a state written before the Mathlib record reads as none
    /// (positive control: modules failing at the last pass are not new).
    #[test]
    fn new_mathlib_failures_are_bisected_on_a_sample() {
        let modules: Vec<String> = (0..9).map(|i| format!("Mathlib.M{i}")).collect();
        let sample: Vec<String> = modules
            .iter()
            .take(MATHLIB_BISECT_SAMPLE)
            .cloned()
            .collect();
        let c = mathlib_step_command(&sample);
        assert_eq!(
            &c[..4],
            ["oracle", "mathlib-modules", "--strict", "--no-latest"]
        );
        assert_eq!(
            c.iter().filter(|a| *a == "--filter").count(),
            MATHLIB_BISECT_SAMPLE
        );
        let old: State = serde_json::from_str(
            r#"{"last_run":null,"last_green":null,"failing":[],"last_mathlib_unix":0}"#,
        )
        .unwrap();
        assert!(old.mathlib_failing.is_empty() && old.last_mathlib_green.is_none());
        assert_eq!(
            new_failures(&modules[..3], &modules[..2]),
            ["Mathlib.M2".to_string()]
        );
    }

    /// spec 004 FR6 (layer 2): another version's lean-tests report its failures; the first run
    /// records the baseline, later runs fail the cycle only on new failures (positive control: a
    /// clean run passes); the versions rotate.
    #[test]
    fn other_versions_lean_tests_rotate_and_report() {
        let f = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert_eq!(
            version_tests_line("abc", "4.35.0", &[], &[], false, 300),
            "post-merge: abc: lean-tests on v4.35.0 in 300 s: PASS"
        );
        assert!(
            version_tests_line("abc", "4.35.0", &f(&["tests/a.lean"]), &[], true, 1)
                .ends_with("1 failing (its first run: the baseline)")
        );
        assert!(
            version_tests_line("abc", "4.35.0", &f(&["tests/a.lean"]), &[], false, 1)
                .ends_with("1 failing, none new")
        );
        let l = version_tests_line(
            "abc",
            "4.37.0",
            &f(&["tests/a.lean", "tests/b.lean"]),
            &f(&["tests/b.lean"]),
            false,
            1,
        );
        assert!(l.ends_with("FAIL: 2 failing, 1 new: tests/b.lean"), "{l}");
        let order: Vec<&str> = (0..5)
            .map(|r| OTHER_VERSIONS[r % OTHER_VERSIONS.len()].0)
            .collect();
        assert_eq!(order, ["4.33.1", "4.34.1", "4.35.0", "4.37.0", "4.33.1"]);
    }

    /// spec 004 FR6, spec 036 FR5: a version's check covers every library a toolchain links, each
    /// with the version's feature, as `xtask slean --lean-version` builds them (positive control:
    /// slean-version's own feature and slean-init stay in).
    #[test]
    fn the_versions_check_compiles_what_the_toolchain_builds() {
        let a = version_check_args("4.36.0");
        let packages: Vec<&str> = a
            .windows(2)
            .filter(|w| w[0] == "-p")
            .map(|w| w[1].as_str())
            .collect();
        for p in crate::stdlib::TOOLCHAIN_LIBRARIES {
            assert!(packages.contains(&p), "{a:?}");
        }
        assert!(packages.contains(&"slean-init"));
        assert!(!packages.contains(&"slean-version"));
        assert!(a.contains(&"--lib".to_string()));
    }

    /// spec 004 FR6: a commit's toolchain builds with the tasks its own xtask has: `stdlib` only
    /// where it still exists (positive control: `slean` is found).
    #[test]
    fn older_commits_build_with_their_own_tasks() {
        let old = "        Some(\"stdlib\") => stdlib::run(args),\n        Some(\"slean\") => stdlib::build_slean(args),\n";
        let new = "        Some(\"slean\") => stdlib::build_slean(args),\n";
        assert!(super::has_task(old, "stdlib") && super::has_task(old, "slean"));
        assert!(!super::has_task(new, "stdlib") && super::has_task(new, "slean"));
    }

    /// spec 004 FR6: the lean-tests line gives the tests' own verdict, apart from a startup
    /// gate's, or says they did not run (positive control: run with none failing passes).
    #[test]
    fn the_tests_verdict_is_the_tests_own() {
        assert_eq!(super::tests_verdict(true, true), "PASS");
        assert_eq!(super::tests_verdict(true, false), "FAIL");
        assert_eq!(super::tests_verdict(false, true), "DID NOT RUN");
    }

    /// spec 004 FR6: a bisection of new failures starts at the last tested head, where they all
    /// passed, not at the older last green head; with no tested head yet, at the green one.
    #[test]
    fn new_failures_are_bisected_from_the_last_tested_head() {
        let mut s = super::State {
            last_green: Some("green".into()),
            ..Default::default()
        };
        assert_eq!(super::bisect_base(&s).as_deref(), Some("green"));
        s.last_tested = Some("tested".into());
        assert_eq!(super::bisect_base(&s).as_deref(), Some("tested"));
        assert_eq!(super::bisect_base(&super::State::default()), None);
    }

    /// spec 004 FR63: the executables check reads the programs aot-bench could not run from its
    /// report's `<file>: error:` lines, once each; measured programs, the header, an error's
    /// continuation lines and the summary are none of them (positive controls).
    #[test]
    fn the_executables_check_reads_the_programs_that_did_not_run() {
        let report = "benchmark                       lean (s)   slean (s)    ratio\nbinarytrees.lean                   1.250       1.310    1.048\nselect.lean: error: slean: exit status: 139\n  Segmentation fault\nsigmaIterator.lean: error: slean: unexpected output at the test size:\nerror: something else\ngeomean slean/lean over 1 programs: 1.048 (2 not measured)\n";
        assert_eq!(
            super::aot_failures(report),
            vec!["select.lean".to_string(), "sigmaIterator.lean".to_string()]
        );
        assert!(super::aot_failures("binarytrees.lean   1.2   1.3   1.04\n").is_empty());
    }

    /// spec 004 FR61: the heartbeat-ratio check fails on the files a heartbeats report fails for
    /// spec 040 FR90, each named with its first command over twice Lean's; a file failing for
    /// another reason, a timeout and a pass are not among them (positive controls).
    #[test]
    fn the_heartbeat_ratio_check_names_files_over_twice_leans() {
        let v = serde_json::json!({"results": [
            {"id": "tests/elab/a.lean", "status": "fail", "detail": "2 command(s) charge more than twice Lean's heartbeats (spec 040 FR90): line 3 `instance`: slean 9000, Lean 100 (×90.0); line 9 `decl`: slean 5000, Lean 2000 (×2.5)\nheartbeats against Lean: …"},
            {"id": "tests/elab/b.lean", "status": "fail", "detail": "slean ends with [Code(1)], the reference with exit code 0"},
            {"id": "tests/elab/c.lean", "status": "timeout", "detail": ""},
            {"id": "tests/elab/d.lean", "status": "pass", "detail": "heartbeats against Lean: …"}
        ]});
        assert_eq!(
            super::over_twice_in(&v),
            vec!["tests/elab/a.lean: line 3 `instance`: slean 9000, Lean 100 (×90.0)".to_string()]
        );
        assert_eq!(super::failing_in(&v).len(), 3);
    }

    /// spec 004 FR68, spec 043 FR5: every cycle runs the scenarios of commands reused after an edit:
    /// a loaded snapshot's, the language server's against a fresh server and against stock Lean,
    /// and those below `#print axioms` with the proof cache and with the packs off; every file they
    /// name is in the repository.
    #[test]
    fn every_cycle_checks_the_commands_an_edit_reuses() {
        let root = crate::util::repo_root();
        let runs = super::reuse_runs(&root, std::path::Path::new("/stock/bin/lean"));
        assert_eq!(runs[0].1, ["incr-check"]);
        let has = |i: usize, a: &str| runs[i].1.iter().any(|x| x == a);
        assert!(has(1, "--compare") && has(1, "--hovers"));
        assert!(has(2, "--reference") && has(2, "/stock/bin/lean"));
        assert!(has(3, "SLEAN_PROOF_CACHE=0") && has(4, "SLEAN_PACK=0"));
        for (name, args) in &runs[1..] {
            let files: Vec<_> = args.iter().filter(|a| a.starts_with('/')).collect();
            let files: Vec<_> = files.iter().filter(|a| !a.starts_with("/stock")).collect();
            assert!(!files.is_empty(), "{name}");
            assert!(
                files.iter().all(|f| Path::new(f).exists()),
                "{name}: {files:?}"
            );
        }
    }

    /// spec 004 FR68: a cycle's soundness check passes when its parts pass, saying what each
    /// checked, and fails with what each red part reported otherwise, naming no green one.
    #[test]
    fn a_red_soundness_part_fails_the_cycle() {
        let mut parts = [
            ("soundness-corpus", Ok("OK".to_string())),
            ("soundness-fuzz", Ok("OK".to_string())),
            (
                "stock Lean's exports",
                Ok("Init (58547 declarations)".to_string()),
            ),
        ];
        let pass = super::soundness_line("abc", 9, &parts).unwrap();
        assert!(
            pass.contains("soundness PASS in 9 s") && pass.contains("58547 declarations"),
            "{pass}"
        );
        parts[1].1 = Err("red, see above".into());
        parts[2].1 = Err("Std on 1 thread(s): did not finish".into());
        let fail = super::soundness_line("abc", 9, &parts).unwrap_err();
        assert!(
            fail.contains(
                "soundness FAIL in 9 s: soundness-fuzz: red, see above; stock Lean's exports: Std"
            ),
            "{fail}"
        );
        assert!(!fail.contains("soundness-corpus"), "{fail}");
    }

    /// spec 004 FR81: a cycle starts without an earlier slean's caches, directories and records of
    /// validated files; the cores and files that are no cache's stay.
    #[test]
    fn a_cycle_forgets_what_an_earlier_slean_cached() {
        let root = std::env::temp_dir().join(format!("slean-forget-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for d in [
            "dev-core/k",
            "lake-config/k",
            "module-summaries",
            "lean-src",
        ] {
            std::fs::create_dir_all(root.join(d)).unwrap();
        }
        for f in [
            "olean-validated-v4.00",
            "olean-validated-v4.00.idx",
            "lander-hold.txt",
        ] {
            std::fs::write(root.join(f), "x").unwrap();
        }
        super::forget_earlier_slean(&root).unwrap();
        let left = std::fs::read_dir(&root).unwrap().flatten();
        let mut left: Vec<_> = left.map(|e| e.file_name().into_string().unwrap()).collect();
        left.sort();
        assert_eq!(left, ["dev-core", "lander-hold.txt", "lean-src"]);
        assert!(root.join("dev-core/k").is_dir());
        let _ = std::fs::remove_dir_all(&root);
        super::forget_earlier_slean(&root).unwrap();
    }

    /// spec 004 FR74: the crates check passes when every crate's tests do, counting them, and names
    /// each red crate with what it said, a crate whose tests do not build among them; no crate at all
    /// is no pass.
    #[test]
    fn a_crate_whose_tests_do_not_build_fails_the_cycle() {
        let ok = |c: &str, n: u64| (c.to_string(), Ok(n));
        let red = |c: &str, e: &str| (c.to_string(), Err(e.to_string()));
        let pass = super::crates_line("abc", 9, &[ok("a", 3), ok("b", 0)]).unwrap();
        assert!(
            pass.contains("crates PASS in 9 s (3 tests of 2 crates"),
            "{pass}"
        );
        let all = [
            ok("a", 3),
            red(
                "b",
                "the tests did not build or run\n  (the whole output: x)",
            ),
            red("c", "tests failed:\n  test t ... FAILED"),
        ];
        let fail = super::crates_line("abc", 9, &all).unwrap_err();
        for part in [
            "2 of 3 crates",
            "b (the tests did not build",
            "c (tests failed: test t ... FAILED)",
        ] {
            assert!(fail.contains(part), "{part}: {fail}");
        }
        assert!(super::crates_line("abc", 9, &[]).is_err());
    }

    /// spec 004 FR75: the Lake check passes when every step is as stock Lake's, and fails naming the
    /// wrong steps, or the last one reached when it stopped or was killed.
    #[test]
    fn a_wrong_lake_step_fails_the_cycle() {
        let good = " 1. first builds   ok\n 2. a no-op build  ok\nupdated 3. files\n";
        let line = |text: &str, ok: bool, in_time: bool| {
            super::lake_line("abc", 9, text, ok, in_time, "error: x")
        };
        let pass = line(good, true, true).unwrap();
        assert!(pass.contains("lake PASS in 9 s (2 steps"), "{pass}");
        let wrong = format!("{good} 3. replays        WRONG\n 4. archives ok\n");
        let fail = line(&wrong, false, true).unwrap_err();
        assert!(fail.contains("1 of 4 steps wrong: 3 "), "{fail}");
        let stopped = line(good, false, true).unwrap_err();
        assert!(
            stopped.contains("stopped after step 2: error: x"),
            "{stopped}"
        );
        let killed = line(good, false, false).unwrap_err();
        assert!(killed.contains("killed after step 2"), "{killed}");
        assert!(line("", true, true).is_err());
    }

    /// spec 004 FR59: a cycle checks the two fixed files first, then six consecutive files from where
    /// its rotation lands, wrapping around the end, never one twice; with no sources, the two alone.
    #[test]
    fn determinism_checks_the_fixed_files_then_a_rotating_sample() {
        let all: Vec<String> = (0..10).map(|i| format!("Init/F{i}.lean")).collect();
        let files = super::determinism_files(&all, 7);
        assert_eq!(&files[..2], &super::DETERMINISM_FILES.map(String::from)[..]);
        assert_eq!(
            &files[2..],
            &[
                "Init/F7.lean",
                "Init/F8.lean",
                "Init/F9.lean",
                "Init/F0.lean",
                "Init/F1.lean",
                "Init/F2.lean"
            ]
        );
        assert_eq!(super::determinism_files(&all, 17), files);
        assert_eq!(super::determinism_files(&[], 3).len(), 2);
        let with_fixed = vec![
            "Init/NotationExtra.lean".to_string(),
            "Init/X.lean".to_string(),
        ];
        assert_eq!(super::determinism_files(&with_fixed, 0).len(), 3);
    }

    /// spec 004 FR59: two runs' outputs differ where a byte differs or one side lacks a file;
    /// identical outputs differ nowhere (positive control).
    #[test]
    fn determinism_compares_outputs_byte_for_byte() {
        let d = std::env::temp_dir().join(format!("pm-det-{}", std::process::id()));
        let (a, b) = (d.join("a"), d.join("b"));
        std::fs::create_dir_all(&a).unwrap();
        std::fs::create_dir_all(&b).unwrap();
        for dir in [&a, &b] {
            std::fs::write(dir.join("m.olean"), [1u8, 2, 3]).unwrap();
            std::fs::write(dir.join("m.ilean"), "{}").unwrap();
        }
        assert!(super::outputs_differ(&a, &b).is_empty());
        std::fs::write(b.join("m.olean"), [1u8, 2, 4]).unwrap();
        std::fs::write(a.join("m.c"), "x").unwrap();
        assert_eq!(
            super::outputs_differ(&a, &b),
            vec!["m.c".to_string(), "m.olean".to_string()]
        );
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 004 FR57: the Windows check's errors are cargo's `error` lines with their locations;
    /// warnings and cargo's summaries are not errors, and a clean run has none (positive control).
    #[test]
    fn the_windows_check_counts_cargos_errors() {
        let run = "warning: unused variable: `x`\n  --> a/src/lib.rs:3:9\nerror[E0425]: cannot find function `mmap` in crate `libc`\n    --> engines/slean-olean-abi/src/reader.rs:1517:27\n     |\nerror: could not compile `slean-olean-abi` (lib test) due to 1 previous error\nerror: build failed\n";
        assert_eq!(
            super::cargo_errors(run),
            vec!["error[E0425]: cannot find function `mmap` in crate `libc` (engines/slean-olean-abi/src/reader.rs:1517:27)".to_string()]
        );
        assert!(super::cargo_errors("warning: unused\n    Finished `dev` profile\n").is_empty());
    }

    /// spec 004 FR6: a cycle whose Lean tests did not run keeps the last run's failures of theirs and
    /// the last tested head (its slean-tests failures are its own); a cycle whose tests ran records
    /// all its failures and its head (positive control).
    #[test]
    fn a_cycle_whose_tests_did_not_run_keeps_their_last_failures() {
        let p = |i: &str| format!("{}{i}", super::SLEAN_TESTS_PREFIX);
        let mut s = super::State {
            last_tested: Some("tested".into()),
            failing: vec!["tests/elab/old.lean".into(), p("tests/lean/a.lean")],
            ..Default::default()
        };
        super::record_failures(&mut s, "head", vec![p("tests/lean/b.lean")], false);
        assert_eq!(s.last_tested.as_deref(), Some("tested"));
        assert_eq!(
            s.failing,
            vec!["tests/elab/old.lean".to_string(), p("tests/lean/b.lean")]
        );
        super::record_failures(&mut s, "next", vec!["tests/elab/new.lean".into()], true);
        assert_eq!(s.last_tested.as_deref(), Some("next"));
        assert_eq!(s.failing, vec!["tests/elab/new.lean".to_string()]);
    }

    /// spec 004 FR6: failures from different commits get each their own culprit: a step where
    /// only some fail names those, and the rest are bisected again after it; one culprit for all
    /// is a single group (positive control), and the last commit, never run, takes what remains.
    #[test]
    fn failures_from_two_commits_name_two_culprits() {
        let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
        // a broke at commit 1, b and c at commit 4, d only at the last (5).
        let broke = |x: &str| match x {
            "a" => 1,
            "b" | "c" => 4,
            _ => 5,
        };
        let mut runs = 0;
        let found = super::culprits(6, &s(&["a", "b", "c", "d"]), |i, rest| {
            runs += 1;
            Ok(Some(
                rest.iter().filter(|x| broke(x) <= i).cloned().collect(),
            ))
        })
        .unwrap();
        assert_eq!(
            found,
            vec![
                ((1, 1), s(&["a"])),
                ((4, 4), s(&["b", "c"])),
                ((5, 5), s(&["d"]))
            ]
        );
        assert!(runs <= 6, "{runs} runs");
        let one = super::culprits(6, &s(&["a", "b"]), |i, rest| {
            Ok(Some(if i >= 2 { rest.to_vec() } else { vec![] }))
        })
        .unwrap();
        assert_eq!(one, vec![((2, 2), s(&["a", "b"]))]);
        // A commit that does not build is skipped, never blamed alone.
        let skip = super::culprits(4, &s(&["a"]), |i, rest| {
            Ok(match i {
                1 => None,
                i if i >= 2 => Some(rest.to_vec()),
                _ => Some(vec![]),
            })
        })
        .unwrap();
        assert_eq!(skip, vec![((1, 2), s(&["a"]))]);
    }

    /// spec 004 FR55: the bisect queue keeps its jobs in the order the cycles queued them, each
    /// with its range and items, and a missing or unreadable queue is an empty one.
    #[test]
    fn bisect_jobs_queue_in_order() {
        let dir = std::env::temp_dir().join(format!("pm-queue-{}", std::process::id()));
        let path = dir.join("queue.json");
        assert!(read_queue_at(&path).is_empty());
        let job = |g: &str, b: &str, i: &str| BisectJob {
            good: g.into(),
            bad: b.into(),
            items: vec![i.into()],
        };
        let q = vec![
            job("a1", "b1", "tests/elab/x.lean"),
            job("b1", "c1", "slean-tests:y"),
        ];
        write_queue_at(&path, &q);
        assert_eq!(read_queue_at(&path), q);
        std::fs::write(&path, "not json").unwrap();
        assert!(read_queue_at(&path).is_empty());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR6: the bisection finds the first failing commit in log2 steps, for any
    /// position (positive control: the last commit, which is known bad).
    #[test]
    fn bisection_finds_the_first_failing_commit() {
        for n in 1..20 {
            for culprit in 0..n {
                let mut tests = 0;
                let found = first_bad(n, |i| {
                    tests += 1;
                    Ok(Some(i >= culprit))
                })
                .unwrap();
                assert_eq!(found, (culprit, culprit));
                assert!(tests <= 5, "{tests} tests for {n} commits");
            }
        }
    }

    /// spec 004 FR6: only failures the last run did not have are new; a report's failing items
    /// are its fail, timeout and error items.
    #[test]
    fn only_new_failures_are_bisected() {
        let v: serde_json::Value = serde_json::from_str(
            r#"{"results":[{"id":"a","status":"pass"},{"id":"b","status":"fail"},{"id":"c","status":"timeout"},{"id":"d","status":"declined"}]}"#,
        )
        .unwrap();
        let now = failing_in(&v);
        assert_eq!(now, vec!["b".to_string(), "c".to_string()]);
        assert_eq!(
            new_failures(&now, &["b".to_string()]),
            vec!["c".to_string()]
        );
    }
}
