//! `cargo xtask post-merge`: one cycle of the exhaustive suites on `main` after landing (spec
//! 004 FR6 / DEC-6: the merge gate stays within 5 minutes, so every lean-tests item, Mathlib and
//! the rest run continuously on main instead; a failure is bisected to its commit, whose owner
//! fixes forward or reverts).

use std::path::Path;
use std::process::Command;

pub const USAGE: &str =
    "  post-merge [--mathlib-hours H] [--versions-hours H] [--no-versions] [--version-tests V]
      [--no-version-tests] [--no-bisect] [--no-perf] [-j N]
      One post-merge cycle on origin/main (spec 004 FR6, DEC-6), in this tree: fetches, checks out
      main, builds the toolchain (incremental), runs every lean-tests item (`oracle lean-tests
      --landing-gate --full-corpus`: the standing declines only, the selftests, startup). Failures
      the last green commit passed are bisected over the commits between them (each candidate
      rebuilt, only the failing tests rerun) and the first failing commit is printed. Every H
      hours (default 4) it also runs mathlib-modules --strict. Each cycle measures lean-bench's
      PERF_ITEMS (instructions:u and peak RSS) against the previous cycle and bisects an item over
      +5% instructions or +10% peak RSS (`--no-perf` skips it). Exits 1 on new failures or
      regressions. `-j N` caps every oracle run's parallel jobs (a shared box's standing cap). Every
      H hours (default 2) it also checks that the other supported Lean versions (OTHER_VERSIONS)
      still compile (`--no-versions` skips it), and each cycle runs one of them's lean-tests in
      rotation (`--version-tests V` runs V, `--no-version-tests` none). State in
      ~/.cache/slean/post-merge.json; a cycle on an unchanged main does nothing.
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

/// spec 004 FR6: where a bisection of new failures starts: the last tested head, at which each of
/// them passed, else the last green one (Dec 16, cycle 213: from the last green head, tests/lake/
/// tests/ltar was blamed on its first break, which a fix had cleared before it broke again).
fn bisect_base(state: &State) -> Option<String> {
    state
        .last_tested
        .clone()
        .or_else(|| state.last_green.clone())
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
    let args = with_jobs(args, JOBS.get().copied());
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
    git(root, &["checkout", "-q", "-f", "--detach", rev])?;
    git(
        root,
        &[
            "clean", "-fdq", "--", "crates", "engines", "ports", "xtask", "specs",
        ],
    )?;
    let main_rs = std::fs::read_to_string(root.join("xtask/src/main.rs")).unwrap_or_default();
    if has_task(&main_rs, "stdlib") && !xtask(root, &["stdlib"])? {
        return Ok(false);
    }
    xtask(root, &["slean"])
}

/// Whether xtask's `main.rs` (its text) dispatches task `name`.
pub fn has_task(main_rs: &str, name: &str) -> bool {
    main_rs.contains(&format!("Some(\"{name}\") =>"))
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
    let work = crate::oracle::work_dir(None);
    if let Some(j) = args
        .iter()
        .position(|a| a == "-j" || a == "--jobs")
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|j| *j > 0)
    {
        let _ = JOBS.set(j);
    }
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
    // Each culprit with the new failures it caused (spec 004 FR6).
    let mut groups: Vec<(String, Vec<String>)> = vec![];
    if !fresh.is_empty()
        && !args.iter().any(|a| a == "--no-bisect")
        && let Some(green) = bisect_base(&state)
    {
        let list = git(
            &root,
            &[
                "rev-list",
                "--reverse",
                "--first-parent",
                &format!("{green}..{head}"),
            ],
        )?;
        let commits: Vec<String> = list.lines().map(String::from).collect();
        if commits.len() > 1 {
            let found = culprits(commits.len(), &fresh, |i, rest| {
                let c = &commits[i];
                if !build(&root, c)? {
                    println!("post-merge: bisect {c}: does not build on its own (skipped)");
                    return Ok(None);
                }
                let f = items_failing(&root, rest)?;
                let verdict = match f.len() {
                    0 => "good".to_string(),
                    k if k == rest.len() => "bad".to_string(),
                    k => format!("bad for {k} of {}: {}", rest.len(), f.join(", ")),
                };
                println!("post-merge: bisect {c}: {verdict}");
                Ok(Some(f))
            })?;
            groups = found
                .into_iter()
                .map(|(run, items)| (culprit_line(&root, &commits, run), items))
                .collect();
            // Back to main's head for the next cycle and anyone using the toolchain.
            let _ = build(&root, &head);
        } else if !commits.is_empty() {
            groups = vec![(culprit_line(&root, &commits, (0, 0)), fresh.clone())];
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
    let image = image_check(&root, &work);
    match &image {
        Ok(line) => println!("{line}"),
        Err(e) => println!("post-merge: {head}: {e}"),
    }
    let perf = if args.iter().any(|a| a == "--no-perf") {
        Ok(String::new())
    } else {
        perf_check(
            &root,
            &mut state,
            &head,
            !args.iter().any(|a| a == "--no-bisect"),
        )
    };
    match &perf {
        Ok(line) if !line.is_empty() => println!("{line}"),
        Ok(_) => {}
        Err(e) => println!("{e}"),
    }
    if now.saturating_sub(state.last_mathlib_unix) >= hours * 3600 {
        let t = std::time::Instant::now();
        let mm_report = state_path().with_file_name("post-merge-mathlib.json");
        let mm_report_s = mm_report.to_string_lossy().to_string();
        let _ = std::fs::remove_file(&mm_report);
        let mm = xtask(
            &root,
            &[
                "oracle",
                "mathlib-modules",
                "-j",
                "128",
                "--strict",
                "--json",
                &mm_report_s,
            ],
        )?;
        let mm_failing = failing_items(&mm_report);
        println!(
            "post-merge: {head}: mathlib-modules {} in {} s ({} failing)",
            if mm { "PASS" } else { "FAIL" },
            t.elapsed().as_secs(),
            mm_failing.len()
        );
        // spec 004 FR6: Mathlib modules failing since its last pass are bisected too, on a few of
        // them (Dec 15: 136 modules' .ilean broke and were bisected by hand).
        let mm_fresh = new_failures(&mm_failing, &state.mathlib_failing);
        if !mm_fresh.is_empty()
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
    let versions_hours: u64 = args
        .iter()
        .position(|a| a == "--versions-hours")
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(2);
    let mut versions = Ok(String::new());
    if !args.iter().any(|a| a == "--no-versions")
        && now.saturating_sub(state.last_versions_unix) >= versions_hours * 3600
    {
        let t = std::time::Instant::now();
        // The versions generate side by side (each in its own target/lean-abi/<minor>; a generator
        // is one process), then compile one at a time (each check takes the build's jobs).
        let generated: Vec<Option<String>> = std::thread::scope(|s| {
            let root = &root;
            let hs: Vec<_> = OTHER_VERSIONS
                .iter()
                .map(|(v, _)| s.spawn(move || version_generate(root, v)))
                .collect();
            hs.into_iter()
                .map(|h| {
                    h.join()
                        .unwrap_or_else(|_| Some("its generation panicked".into()))
                })
                .collect()
        });
        let results: Vec<(&str, Option<String>)> = OTHER_VERSIONS
            .iter()
            .zip(generated)
            .map(|((v, feature), g)| (*v, g.or_else(|| version_compile(&root, feature))))
            .collect();
        let (line, all) = versions_line(&head, &results, t.elapsed().as_secs());
        println!("{line}");
        state.last_versions_unix = now;
        if !all {
            versions = Err(line);
        }
    }
    // spec 004 FR6 (layer 2): one other version's lean-tests a cycle, in rotation (vjeux, Dec 15);
    // `--version-tests V` runs V (a release's verdict) without moving the rotation.
    let mut version_tests = Ok(String::new());
    if !args.iter().any(|a| a == "--no-version-tests") {
        let forced = args
            .iter()
            .position(|a| a == "--version-tests")
            .and_then(|i| args.get(i + 1))
            .cloned();
        let v = forced.clone().unwrap_or_else(|| {
            OTHER_VERSIONS[state.version_rotation % OTHER_VERSIONS.len()]
                .0
                .to_string()
        });
        let t = std::time::Instant::now();
        let line = match version_lean_tests(&root, &v) {
            Ok(failing) => {
                let before = state.version_failing.get(&v).cloned();
                let fresh_v = before
                    .as_ref()
                    .map(|b| new_failures(&failing, b))
                    .unwrap_or_default();
                let l = version_tests_line(
                    &head,
                    &v,
                    &failing,
                    &fresh_v,
                    before.is_none(),
                    t.elapsed().as_secs(),
                );
                state.version_failing.insert(v.clone(), failing);
                if !fresh_v.is_empty() {
                    version_tests = Err(l.clone());
                }
                l
            }
            Err(e) => {
                let l = format!("post-merge: {head}: lean-tests on v{v}: {e}");
                version_tests = Err(l.clone());
                l
            }
        };
        println!("{line}");
        if forced.is_none() {
            state.version_rotation += 1;
        }
    }
    state.last_run = Some(head.clone());
    if ok {
        state.last_green = Some(head.clone());
    }
    state.failing = failing;
    state.last_tested = Some(head.clone());
    save(&state);
    if !fresh.is_empty() {
        return Err(format!(
            "post-merge: {} new failure(s) at {head}",
            fresh.len()
        ));
    }
    image?;
    perf?;
    versions?;
    version_tests?;
    proof_cache.unwrap_or(Ok(String::new())).map(|_| ())
}

/// spec 004 FR6 (layer 2): `version`'s lean-tests: its toolchain built from its stock Lean
/// (`cargo xtask slean --lean-version V`, target/slean-toolchain-<minor>), then
/// `oracle lean-tests --lean-version V --strict` against that version's reference. The failing
/// tests, or why the run could not tell.
fn version_lean_tests(root: &Path, version: &str) -> Result<Vec<String>, String> {
    let run = |args: &[&str]| -> Result<bool, String> {
        let args = with_jobs(args, JOBS.get().copied());
        Command::new("cargo")
            .arg("xtask")
            .args(&args)
            .current_dir(root)
            .env_remove("LEAN_SYSROOT")
            .status()
            .map(|s| s.success())
            .map_err(|e| format!("cargo xtask {}: {e}", args.join(" ")))
    };
    if !run(&["slean", "--lean-version", version])? {
        return Err(format!(
            "its toolchain does not build (`cargo xtask slean --lean-version {version}`)"
        ));
    }
    let report = state_path().with_file_name(format!("post-merge-lean-tests-{version}.json"));
    let report_s = report.to_string_lossy().to_string();
    let _ = std::fs::remove_file(&report);
    run(&[
        "oracle",
        "lean-tests",
        "--lean-version",
        version,
        "--strict",
        "--no-latest",
        "--json",
        &report_s,
    ])?;
    if !report.is_file() {
        return Err("its run wrote no report".into());
    }
    Ok(failing_items(&report))
}

/// The layer-2 report line: a version's lean-tests, its failures and the new ones (none on its
/// first run, which records the baseline).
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

/// spec 004 FR6, spec 036 FR5 (layer 1): the other supported Lean versions, each with the Cargo
/// feature that selects it: every supported version but the default (vjeux, Dec 15: all four;
/// 4.37 is the final release since multi-version's c975c384). Every
/// `--versions-hours` (default 2) a cycle generates their glue
/// (gen-check's abi-gen generators, into target/lean-abi/<minor>) and checks that
/// slean-init and slean-cli compile for them (the coordinator, Dec 14: v4.36 ports twice broke
/// the other versions unnoticed for hours).
pub const OTHER_VERSIONS: &[(&str, &str)] = &[
    ("4.33.1", "lean_4_33"),
    ("4.34.1", "lean_4_34"),
    ("4.35.0", "lean_4_35"),
    ("4.37.0", "lean_4_37"),
];

/// The xtask runs that generate `version`'s glue: every `abi-gen` generator of gen-check, in its
/// order, with `--lean-version`.
pub fn version_steps(gens: &[crate::gen_check::Generator], version: &str) -> Vec<Vec<String>> {
    gens.iter()
        .filter(|g| g.args.first().map(String::as_str) == Some("abi-gen"))
        .map(|g| {
            let mut s = vec!["xtask".to_string()];
            s.extend(g.args.iter().cloned());
            s.push("--lean-version".into());
            s.push(version.into());
            s
        })
        .collect()
}

/// spec 004 FR6, spec 036 FR5: what the other version's link would refuse and `cargo check`
/// cannot see: a Lean module or a symbol that two crates' generated exports
/// (`target/lean-abi/<minor>/exports/<crate>.rs`) both define (tactics, Dec 15: 381 duplicate
/// symbols of Init.Meta.Defs, exported by slean-init and slean-data on 4.37, passed the check).
/// One line per duplicate, sorted.
pub fn duplicate_exports(files: &[(String, String)]) -> Vec<String> {
    use std::collections::BTreeMap;
    let mut modules: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    let mut symbols: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    for (krate, text) in files {
        for l in text.lines() {
            let t = l.trim_start();
            if let Some(rest) = t.strip_prefix("module ")
                && let Some((_, m)) = rest.split_once('=')
            {
                let m = m.trim().trim_end_matches(';').trim().trim_matches('"');
                modules.entry(m.to_string()).or_default().push(krate);
                continue;
            }
            let Some((name, _)) = t.split_once('(') else {
                continue;
            };
            if !name.is_empty()
                && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                && (name.starts_with("l_") || name.starts_with("lp_"))
            {
                symbols.entry(name.to_string()).or_default().push(krate);
            }
        }
    }
    let mut out = vec![];
    for (what, map) in [("module", &modules), ("symbol", &symbols)] {
        for (name, crates) in map {
            let mut cs: Vec<&str> = crates.clone();
            cs.sort();
            cs.dedup();
            if cs.len() > 1 {
                out.push(format!("{what} {name} in {}", cs.join(" and ")));
            }
        }
    }
    out
}

/// The generated exports of one version (`target/lean-abi/<minor>/exports/*.rs`), by crate.
fn version_exports(root: &Path, version: &str) -> Vec<(String, String)> {
    let minor: String = version.split('.').take(2).collect::<Vec<_>>().join(".");
    let dir = root.join("target/lean-abi").join(minor).join("exports");
    let mut files: Vec<(String, String)> = std::fs::read_dir(&dir)
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|e| {
            let p = e.path();
            let krate = p.file_stem()?.to_str()?.to_string();
            (p.extension()? == "rs")
                .then(|| (krate, std::fs::read_to_string(&p).unwrap_or_default()))
        })
        .collect();
    files.sort();
    files
}

/// Runs `c` in `root` with LEAN_SYSROOT unset (the generators then read the version's own elan
/// toolchain): Ok, or its first errors.
fn run_for_version(root: &Path, c: &mut Command) -> Result<(), String> {
    let o = c
        .current_dir(root)
        .env_remove("LEAN_SYSROOT")
        .output()
        .map_err(|e| e.to_string())?;
    if o.status.success() {
        return Ok(());
    }
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    Err(first_errors(&text, 4))
}

/// spec 004 FR6, spec 036 FR5: `version`'s glue, generated: `None`, or why not.
fn version_generate(root: &Path, version: &str) -> Option<String> {
    let run = |c: &mut Command| run_for_version(root, c);
    // Every abi-gen generator gen-check knows (calls, safe views, closed constants, Lake's
    // encoders and decoders, exports), in its order, for this version (Dec 15: exports alone left
    // the version's closed constants missing).
    for s in version_steps(&crate::gen_check::generators(root), version) {
        if let Err(e) = run(Command::new("cargo").args(&s)) {
            return Some(format!("`cargo {}` fails: {e}", s.join(" ")));
        }
    }
    // What the link would refuse: a module or symbol two crates export (in a second, no link).
    let dups = duplicate_exports(&version_exports(root, version));
    if !dups.is_empty() {
        return Some(format!(
            "{} duplicate export(s) across crates (the link would fail): {}",
            dups.len(),
            dups.iter().take(4).cloned().collect::<Vec<_>>().join("; ")
        ));
    }
    None
}

/// spec 004 FR6, spec 036 FR5: whether slean-init and slean-cli compile for the version `feature`
/// selects, in its own target directory: `None`, or the first errors.
fn version_compile(root: &Path, feature: &str) -> Option<String> {
    let run = |c: &mut Command| run_for_version(root, c);
    let target = root.join(format!("target/version-check-{feature}"));
    run(Command::new("cargo")
        .args(version_check_args(feature))
        .env("CARGO_TARGET_DIR", &target))
    .err()
}

/// The `cargo check` of one version: slean-init and every library a toolchain links
/// (`TOOLCHAIN_LIBRARIES`), with the version's feature on each, as `xtask slean --lean-version`
/// builds them (Dec 15: a check of slean-init and slean-cli with only slean-version's feature
/// passed 4.34 while its toolchain failed in slean-elab's linters).
pub fn version_check_args(feature: &str) -> Vec<String> {
    let libs = crate::stdlib::TOOLCHAIN_LIBRARIES;
    let mut a: Vec<String> = ["check", "--lib", "-p", "slean-version", "-p", "slean-init"]
        .into_iter()
        .map(String::from)
        .collect();
    for p in libs {
        a.push("-p".into());
        a.push(p.to_string());
    }
    a.push("--no-default-features".into());
    let features: Vec<String> = std::iter::once(format!("slean-version/{feature}"))
        .chain(libs.iter().map(|p| format!("{p}/{feature}")))
        .collect();
    a.push("--features".into());
    a.push(features.join(","));
    a
}

/// The first `n` errors of a cargo or generator output, each with its location line.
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

/// spec 004 FR6: the proof-term cache's parity at scale (spec 038 DEC-3 turns it on by default,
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

/// spec 004 FR6: the measured runs' environment: the JIT and the parallel kernel off, so each
/// item does the same work in every run (Dec 14, one build, four runs each: with them, core/grind
/// counted 31.07 or 33.67 G and core/structural 69.0 or 80.6-83.2 G, as the JIT's background
/// compiles and the kernel threads' interleaving fell; without them, 31.06-31.07 G and 68.97-68.98
/// G). Import images off too: a new binary's first runs build its image, so a run's count depended on
/// whether the image had been saved yet (kernel perf, Dec 15: core/structural read 84, then 77, then
/// 68.5 G on one build; the cycle at 8a044f27 flagged +6.5%). Changing it starts a new baseline.
pub const PERF_ENV: &[&str] = &[
    "SLEAN_JIT=0",
    "SLEAN_TUNE=par-kernel-workers=0",
    "SLEAN_IMAGES=0",
];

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

/// spec 004 FR6: the performance check. [`PERF_ITEMS`] measured with the cycle's toolchain against
/// the baseline (the previous cycle's measures); an item over its allowance is measured again and
/// the best of the two counts, and what is still over is reported and bisected (each step builds
/// the commit and measures the regressed items), then the measures become the next baseline. The
/// first cycle only records the baseline.
fn perf_check(root: &Path, state: &mut State, head: &str, bisect: bool) -> Result<String, String> {
    let all: Vec<String> = PERF_ITEMS.iter().map(|s| s.to_string()).collect();
    let mut now = perf_measure(root, &all)?;
    let env = PERF_ENV.join(" ");
    let Some(base) = state.perf_base.clone().filter(|b| b.env == env) else {
        state.perf_base = Some(PerfBase {
            commit: head.to_string(),
            items: now.clone(),
            window: vec![now.clone()],
            env,
        });
        return Ok(format!(
            "post-merge: {head}: perf baseline recorded ({} items)",
            now.len()
        ));
    };
    let band = base.band();
    let mut regs = perf_regressions(&band, &now);
    if !regs.is_empty() {
        let again = perf_measure(root, &regressed_ids(&regs))?;
        now = perf_best(&now, &again);
        regs = perf_regressions(&band, &now);
    }
    state.perf_base = Some(base.next(head, &now));
    if regs.is_empty() {
        return Ok(format!(
            "post-merge: {head}: perf check: {} items within +{PERF_INSTRUCTIONS_PERCENT}% instructions and +{PERF_RSS_PERCENT}% peak RSS of the last {} cycles' highs (since {})",
            now.len(),
            base.window.len().max(1),
            base.commit
        ));
    }
    let mut msg = format!(
        "post-merge: {head}: perf regression against the last {} cycles' highs (since {}):\n  {}",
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
                    println!("post-merge: perf bisect {c}: does not build on its own (skipped)");
                    return Ok(None);
                }
                let mut m = perf_measure(root, &ids)?;
                if !perf_regressions(&band, &m).is_empty() {
                    m = perf_best(&m, &perf_measure(root, &ids)?);
                }
                let bad = !perf_regressions(&band, &m).is_empty();
                println!(
                    "post-merge: perf bisect {c}: {}",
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
            msg.push_str(&format!("\npost-merge: PERF CULPRIT {c}"));
        }
    }
    Err(msg)
}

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

/// Whether an image log (`SLEAN_LOG=image`: `<event> <key> <pid>` lines) records a hit (`hit`, or
/// `fast-hit` from the mapped fast path, slean_oracle::slean::HIT_EVENTS).
pub fn image_hit(log: &str) -> bool {
    log.lines().any(|l| {
        l.split(' ')
            .next()
            .is_some_and(|e| slean_oracle::slean::HIT_EVENTS.contains(&e))
    })
}

/// spec 011 / spec 004 FR6 (runtime, Dec 12): `import Mathlib` twice with a fresh image
/// directory (`SLEAN_IMAGES=always`: the first run saves) must hit the image on the second run;
/// a regression that silently falls back to an unsaveable import (or rejects the image) fails.
/// It runs twice: with the save in the process (`SLEAN_DEBUG=image-sync`), and as users get it, the
/// save in a background child (runtime's image-bg), the second run waiting until the image has landed
/// (an `.img` and no `.saving` lock, at most 30 s; runtime, Dec 13).
fn image_check(root: &Path, work: &Path) -> Result<String, String> {
    let mathlib = work.join("src/mathlib4");
    let lean = root.join("target/slean-toolchain/bin/lean");
    if !mathlib.join(".lake/build/lib/lean/Mathlib.olean").is_file() {
        return Ok(format!(
            "post-merge: image check skipped: no Mathlib build in {}",
            mathlib.display()
        ));
    }
    let mut paths = vec![mathlib.join(".lake/build/lib/lean")];
    if let Ok(rd) = std::fs::read_dir(mathlib.join(".lake/packages")) {
        let mut pkgs: Vec<_> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
        pkgs.sort();
        paths.extend(pkgs.into_iter().map(|p| p.join(".lake/build/lib/lean")));
    }
    let lean_path = std::env::join_paths(&paths).map_err(|e| e.to_string())?;
    let mut lines = vec![];
    for sync in [true, false] {
        let dir = std::env::temp_dir().join(format!(
            "slean-image-check-{}-{}",
            std::process::id(),
            if sync { "sync" } else { "background" }
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let r = image_check_in(&lean, &lean_path, &dir, sync);
        lines.push(settle_check_dir(&dir, r)?);
    }
    Ok(format!("post-merge: image check: {}", lines.join("; ")))
}

/// spec 004 FR6: a passing image check's directory goes; a failing one's stays and the error names
/// it, so what the saving process left there (`.unsaveable`, `.seen`, the image logs) can be read
/// (runtime, Dec 14: a background save logged only `save-failed`, and its directory was gone).
fn settle_check_dir(dir: &Path, r: Result<String, String>) -> Result<String, String> {
    match r {
        Ok(s) => {
            let _ = std::fs::remove_dir_all(dir);
            Ok(s)
        }
        Err(e) => Err(format!("{e} (its directory is kept: {})", dir.display())),
    }
}

/// One image check in the fresh directory `dir` (see [`image_check`]).
fn image_check_in(
    lean: &Path,
    lean_path: &std::ffi::OsStr,
    dir: &Path,
    sync: bool,
) -> Result<String, String> {
    // The check's own image cache (its cache home, the user's other caches linked).
    let home = crate::util::cache_home_owning(&dir.join("cache-home"), &["images"])?;
    let images = slean_config::cache_dir_in(&home, "images");
    // The image directory exists first: with SLEAN_IMAGES=always nothing else creates it, and a
    // save lock in a missing directory reads as `busy`.
    std::fs::create_dir_all(&images).map_err(|e| e.to_string())?;
    std::fs::write(dir.join("check.lean"), "import Mathlib\n").map_err(|e| e.to_string())?;
    let mode = if sync {
        "in-process save"
    } else {
        "background save"
    };
    let mut logs = vec![];
    let mut times = vec![];
    for run in 0..2 {
        if run == 1 && !sync {
            let since = std::time::Instant::now();
            while !image_settled(&images) {
                if since.elapsed() > std::time::Duration::from_secs(30) {
                    return Err(format!(
                        "image check ({mode}): no image landed within 30 s of the first `import Mathlib` exiting (first run's log: {:?})",
                        logs[0]
                    ));
                }
                std::thread::sleep(std::time::Duration::from_millis(100));
            }
        }
        let log = dir.join(format!("image-{run}.log"));
        let t = std::time::Instant::now();
        let mut cmd = Command::new(lean);
        cmd.arg("check.lean")
            .current_dir(dir)
            .env("LEAN_PATH", lean_path)
            .env("XDG_CACHE_HOME", &home)
            .env("SLEAN_IMAGES", "always")
            .env("SLEAN_LOG", format!("image={}", log.display()));
        if sync {
            cmd.env("SLEAN_DEBUG", "image-sync");
        }
        let out = cmd
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))?;
        times.push(t.elapsed().as_secs_f64());
        if !out.status.success() {
            return Err(format!(
                "image check ({mode}): `import Mathlib` failed: {}",
                String::from_utf8_lossy(&out.stderr)
                    .lines()
                    .take(5)
                    .collect::<Vec<_>>()
                    .join(" | ")
            ));
        }
        logs.push(
            std::fs::read_to_string(&log)
                .unwrap_or_default()
                .trim()
                .to_string(),
        );
    }
    if image_hit(&logs[1]) {
        Ok(format!(
            "{mode}: `import Mathlib` saved its image ({:.1} s) and hit it on the second run ({:.1} s)",
            times[0], times[1]
        ))
    } else {
        Err(format!(
            "image check ({mode}): the second `import Mathlib` didn't hit its image (first run's log: {:?}; second's: {:?})",
            logs[0], logs[1]
        ))
    }
}

/// Whether a background save has landed in `images`: an image file there, and no save lock.
fn image_settled(images: &Path) -> bool {
    let names: Vec<String> = std::fs::read_dir(images)
        .map(|rd| {
            rd.flatten()
                .map(|e| e.file_name().to_string_lossy().into_owned())
                .collect()
        })
        .unwrap_or_default();
    names.iter().any(|n| n.ends_with(".img")) && !names.iter().any(|n| n.ends_with(".saving"))
}

#[cfg(test)]
mod tests {
    use super::*;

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

    /// spec 004 FR6: the measured runs keep the JIT and the parallel kernel off, a baseline
    /// carries the environment it was measured in, and one measured otherwise is not compared
    /// with (positive control: the same environment is).
    #[test]
    fn perf_baselines_are_kept_per_environment() {
        assert_eq!(
            super::PERF_ENV,
            [
                "SLEAN_JIT=0",
                "SLEAN_TUNE=par-kernel-workers=0",
                "SLEAN_IMAGES=0"
            ]
        );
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

    /// spec 004 FR6: a passing image check's directory is removed, a failing one's is kept and
    /// named in the error.
    #[test]
    fn a_failing_image_check_keeps_its_directory() {
        let dir = std::env::temp_dir().join(format!("slean-pm-keep-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let e = super::settle_check_dir(&dir, Err("no image landed".into())).unwrap_err();
        assert!(
            dir.is_dir() && e.contains(&dir.display().to_string()),
            "{e}"
        );
        assert_eq!(
            super::settle_check_dir(&dir, Ok("hit".into())).unwrap(),
            "hit"
        );
        assert!(!dir.exists());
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

    /// spec 004 FR6: the background-save image check waits until an image has landed: an `.img`
    /// and no `.saving` lock (a saver's temporary file doesn't count).
    #[test]
    fn a_background_save_has_landed_once_its_lock_is_gone() {
        let d = std::env::temp_dir().join(format!("slean-pm-settled-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        assert!(!super::image_settled(&d));
        std::fs::write(d.join("k.tmp.42"), "").unwrap();
        std::fs::write(d.join("k.saving"), "").unwrap();
        assert!(!super::image_settled(&d));
        std::fs::write(d.join("k.img"), "").unwrap();
        assert!(!super::image_settled(&d));
        std::fs::remove_file(d.join("k.saving")).unwrap();
        assert!(super::image_settled(&d));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 004 FR6: the image check passes only on a hit in the second run's log (positive
    /// control: a save without a later hit, the unsaveable fallback, fails).
    #[test]
    fn the_image_check_needs_a_hit() {
        assert!(image_hit("hit 1a2b 77\n"));
        assert!(image_hit("fast-hit 1a2b 77\n"));
        assert!(!image_hit("miss 1a2b 76\nsave 1a2b 76\n"));
        assert!(!image_hit("miss 1a2b 76\nsave-failed 1a2b 76\n"));
        assert!(!image_hit(""));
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

    /// spec 004 FR6, spec 036 FR5: the versions check reports each other version and fails the
    /// cycle when one does not compile, naming its first errors with their locations (positive
    /// control: every version compiling is a pass).
    #[test]
    fn the_other_versions_are_reported() {
        let cargo = "   Compiling slean-init v0.0.0\nerror[E0432]: unresolved import `lean_types::init::grind::ring::field_solver`\n  --> crates/slean-init/src/tactics/init/grind/ring/field_solver.rs:10:36\n   |\nerror[E0433]: cannot find `field_solver` in `ring`\n  --> crates/slean-init/src/gen/derived/x.rs:12:84\nerror: could not compile `slean-init` (lib) due to 2 previous errors\n";
        let e = first_errors(cargo, 4);
        assert_eq!(
            e,
            "error[E0432]: unresolved import `lean_types::init::grind::ring::field_solver` (crates/slean-init/src/tactics/init/grind/ring/field_solver.rs:10:36); error[E0433]: cannot find `field_solver` in `ring` (crates/slean-init/src/gen/derived/x.rs:12:84)"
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

    /// spec 004 FR6, spec 036 FR5: the versions check runs every abi-gen generator gen-check
    /// knows for the version, the port exports included (positive control: grammar-gen, which is
    /// no abi-gen generator, is left out).
    #[test]
    fn every_abi_generator_runs_for_another_version() {
        let gens = crate::gen_check::generators(&crate::util::repo_root());
        let steps = version_steps(&gens, "4.35.0");
        let has = |args: &[&str]| {
            steps.iter().any(|s| {
                s.len() == args.len() + 3
                    && s[1..s.len() - 2] == *args
                    && s[s.len() - 2..] == ["--lean-version", "4.35.0"]
            })
        };
        assert!(has(&["abi-gen", "--exports", "--force"]), "{steps:?}");
        assert!(has(&["abi-gen", "--safe"]), "{steps:?}");
        assert!(has(&["abi-gen", "--calls"]), "{steps:?}");
        assert!(steps.iter().all(|s| s[1] == "abi-gen"), "{steps:?}");
        assert!(!steps.iter().any(|s| s.iter().any(|a| a == "grammar-gen")));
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

    /// spec 004 FR6, spec 036 FR5: a Lean module or symbol exported by two crates is a duplicate
    /// the other version's link would refuse (positive control: distinct modules and symbols,
    /// and a crate repeating its own symbol, are none).
    #[test]
    fn duplicate_exports_across_crates_are_found() {
        let a = "lean_obj::export! {\n    module init_meta_defs = \"Init.Meta.Defs\";\n    forward [\n        l_Array_getSepElems(O, O) -> O; // def\n        l_Foo(O) -> O;\n    ];\n}\n";
        let b = "lean_obj::export! {\n    module init_meta_defs = \"Init.Meta.Defs\";\n    forward [\n        l_Array_getSepElems(O, O) -> O; // def\n    ];\n}\n";
        let c = "lean_obj::export! {\n    module other = \"Init.Other\";\n    forward [\n        l_Bar(O) -> O;\n        l_Bar(O) -> O;\n    ];\n}\n";
        let files = |v: &[(&str, &str)]| -> Vec<(String, String)> {
            v.iter()
                .map(|(k, t)| (k.to_string(), t.to_string()))
                .collect()
        };
        assert_eq!(
            duplicate_exports(&files(&[
                ("slean-lean", b),
                ("slean-init", a),
                ("slean-x", c)
            ])),
            [
                "module Init.Meta.Defs in slean-init and slean-lean",
                "symbol l_Array_getSepElems in slean-init and slean-lean"
            ]
        );
        assert!(duplicate_exports(&files(&[("slean-init", a), ("slean-x", c)])).is_empty());
    }

    /// The real generated exports of a version, when present (`cargo test -- --ignored`).
    #[test]
    #[ignore]
    fn duplicate_exports_of_the_built_versions() {
        let root = crate::util::repo_root();
        for (v, _) in OTHER_VERSIONS {
            let files = version_exports(&root, v);
            let d = duplicate_exports(&files);
            println!(
                "{v}: {} export file(s), {} duplicate(s): {:?}",
                files.len(),
                d.len(),
                d.iter().take(5).collect::<Vec<_>>()
            );
        }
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
        let a = version_check_args("lean_4_34");
        let packages: Vec<&str> = a
            .windows(2)
            .filter(|w| w[0] == "-p")
            .map(|w| w[1].as_str())
            .collect();
        for p in crate::stdlib::TOOLCHAIN_LIBRARIES {
            assert!(packages.contains(&p), "{a:?}");
        }
        assert!(packages.contains(&"slean-init") && packages.contains(&"slean-version"));
        let f = a
            .iter()
            .position(|x| x == "--features")
            .map(|i| a[i + 1].clone())
            .unwrap();
        assert!(
            f.contains("slean-version/lean_4_34") && f.contains("slean-cli/lean_4_34"),
            "{f}"
        );
        assert!(
            a.contains(&"--no-default-features".to_string()) && a.contains(&"--lib".to_string())
        );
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
