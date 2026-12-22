//! `cargo xtask pre-push`: the checks every push must pass, run on exactly what would be
//! pushed. The rule (Dec 8): before every push, rebase on the latest `main` and build the whole
//! workspace on the rebased tree; a push that breaks the build is fixed by its author within
//! minutes. CI runs the same build after the push; this catches it before.

use crate::util::{Args, repo_root};
use std::process::Command;

pub const USAGE: &str =
    "  pre-push [--tests] [--no-fetch] [--check-only] [--retry-incoming OLD..NEW] [--batch-sides R,...] [--base REF]
      The checks before every push to main, on the committed tree: fetches origin, requires
      HEAD to contain origin/main (rebased), no uncommitted changes to tracked files and no
      untracked Rust files, then `cargo fmt --all --check`, `cargo check --workspace
      --all-targets` (CI and post-merge build and link every target), `cargo xtask spec-check`,
      `cargo xtask unsafe-report --check` (what CI runs), byname-check, env-check, lossy-check and abi-verify.
      --tests also runs the tests of every crate the unpushed commits touch. --retry-incoming
      (`cargo xtask push`'s retry after a clean rebase, holding the lock): nothing but
      unsafe-report (and spec-check) when the two sides change unrelated crates; otherwise the
      same type-check, and no tests. --check-only (the lander's union) adds the Lake smoke check
      beside the type-check (spec 004 FR53). --batch-sides R1,R2,... (the merge queue:
      ranges of commits that each passed the full pre-push): as --retry-incoming over every pair.
";

fn git(args: &[&str]) -> Result<String, String> {
    let o = Command::new("git")
        .args(crate::push::both_names(args))
        .current_dir(repo_root())
        .output()
        .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
    if !o.status.success() {
        return Err(format!(
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
}

fn cargo(args: &[&str]) -> Result<(), String> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    eprintln!("pre-push: cargo {}", args.join(" "));
    let t = std::time::Instant::now();
    // spec 004 FR19: the current phase's budget bounds the command (its process group killed).
    let budget =
        std::time::Duration::from_secs(PHASE_BUDGET.load(std::sync::atomic::Ordering::Relaxed));
    let status = crate::lander::wait_with_budget(
        Command::new(&cargo)
            .args(args)
            .current_dir(repo_root())
            // spec 004 FR71: a test that lacks what it needs fails.
            .env_remove(slean_test_env::MAY_SKIP),
        budget,
    )
    .map_err(|e| format!("cargo {}: {e}", args.join(" ")))?;
    if !status.success() {
        return Err(format!(
            "`cargo {}` failed: fix it before pushing",
            args.join(" ")
        ));
    }
    eprintln!("pre-push: ok in {:.0} s", t.elapsed().as_secs_f64());
    Ok(())
}

/// spec 004 FR1: the toolchain's runtime archive type-checked with its own features: `xtask slean`
/// builds `slean-rt-static --features abi` on its own, where the workspace's feature unification
/// turns its crates' other features on (Dec 18: ccc072c4 type-checked in the workspace and broke every
/// toolchain build, calling a module only slean-rt-core's `lean-lib` has). In a target directory of
/// its own, so that it runs beside the workspace's build without waiting on its lock.
fn rt_static_check() -> Result<(), String> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let root = repo_root();
    let (build, _) = crate::stdlib::rt_static_command(&cargo, &root);
    let args = check_args(build.get_args().map(|a| a.to_string_lossy().into_owned()));
    eprintln!("pre-push: cargo {}", args.join(" "));
    let budget =
        std::time::Duration::from_secs(PHASE_BUDGET.load(std::sync::atomic::Ordering::Relaxed));
    let status = crate::lander::wait_with_budget(
        Command::new(&cargo)
            .args(&args)
            .current_dir(&root)
            .env(
                "CARGO_TARGET_DIR",
                root.join("target").join("prepush-rt-static"),
            )
            .env_remove("RUSTFLAGS")
            .env_remove("CARGO_ENCODED_RUSTFLAGS"),
        budget,
    )
    .map_err(|e| format!("cargo {}: {e}", args.join(" ")))?;
    if !status.success() {
        return Err(format!(
            "`cargo {}` failed (the toolchain's runtime archive, built with these features alone): fix it before pushing",
            args.join(" ")
        ));
    }
    Ok(())
}

/// spec 010 FR51: slean-rt-core's heap alone (`--no-default-features`, slean-kcheck's allocator)
/// type-checked when the commits change slean-rt-core: the workspace's build turns its `runtime`
/// feature on, and a heap-only build broke unseen (Dec 19: c6ff2806c). In a target directory of
/// its own, beside the workspace's build; seconds.
fn rt_heap_only_check(changed: &[String]) -> Result<(), String> {
    if !touches_rt_core(changed) {
        return Ok(());
    }
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let root = repo_root();
    let args = ["check", "-p", "slean-rt-core", "--no-default-features"];
    eprintln!("pre-push: cargo {}", args.join(" "));
    let budget =
        std::time::Duration::from_secs(PHASE_BUDGET.load(std::sync::atomic::Ordering::Relaxed));
    let status = crate::lander::wait_with_budget(
        Command::new(&cargo)
            .args(args)
            .current_dir(&root)
            .env(
                "CARGO_TARGET_DIR",
                root.join("target").join("prepush-rt-heap"),
            )
            .env_remove("RUSTFLAGS")
            .env_remove("CARGO_ENCODED_RUSTFLAGS"),
        budget,
    )
    .map_err(|e| format!("cargo {}: {e}", args.join(" ")))?;
    if !status.success() {
        return Err(format!(
            "`cargo {}` failed (slean-rt-core's heap alone, spec 010 FR51): fix it before pushing",
            args.join(" ")
        ));
    }
    Ok(())
}

/// Whether any of the changed files is slean-rt-core's.
fn touches_rt_core(changed: &[String]) -> bool {
    changed
        .iter()
        .any(|f| f.starts_with("engines/slean-rt-core/"))
}

/// A `cargo build` command line as the `cargo check` of the same packages and features.
fn check_args(build: impl Iterator<Item = String>) -> Vec<String> {
    build
        .filter(|a| a != "--release")
        .map(|a| if a == "build" { "check".to_string() } else { a })
        .collect()
}

/// The workspace packages whose directory holds one of `files` (paths relative to the root).
/// The workspace's crates, each with the workspace crates it depends on directly (`cargo
/// metadata --no-deps`), keyed by the directory under the root (`ports/slean-lake`, `xtask`).
pub fn crate_graph() -> Result<std::collections::BTreeMap<String, Vec<String>>, String> {
    let root = repo_root();
    let o = std::process::Command::new("cargo")
        .args([
            "metadata",
            "--format-version",
            "1",
            "--no-deps",
            "--offline",
        ])
        .current_dir(&root)
        .output()
        .map_err(|e| format!("cargo metadata: {e}"))?;
    if !o.status.success() {
        return Err(format!(
            "cargo metadata: {}",
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    let v: serde_json::Value = serde_json::from_slice(&o.stdout).map_err(|e| e.to_string())?;
    let rel = |p: &str| -> String {
        let dir = std::path::Path::new(p)
            .parent()
            .unwrap_or(std::path::Path::new(""));
        dir.strip_prefix(&root)
            .unwrap_or(dir)
            .to_string_lossy()
            .to_string()
    };
    let pkgs = v["packages"].as_array().cloned().unwrap_or_default();
    let mut by_name = std::collections::BTreeMap::new();
    for p in &pkgs {
        by_name.insert(
            p["name"].as_str().unwrap_or_default().to_string(),
            rel(p["manifest_path"].as_str().unwrap_or_default()),
        );
    }
    let mut graph = std::collections::BTreeMap::new();
    for p in &pkgs {
        let deps: Vec<String> = p["dependencies"]
            .as_array()
            .cloned()
            .unwrap_or_default()
            .iter()
            .filter_map(|d| by_name.get(d["name"].as_str().unwrap_or_default()).cloned())
            .collect();
        graph.insert(rel(p["manifest_path"].as_str().unwrap_or_default()), deps);
    }
    Ok(graph)
}

/// The Lean modules two crates swap (an entry for the same module in two crates'
/// module-initializer tables, spec 016): each defines the module's exports, so a binary
/// holding both fails to link. An error names each such module and its crates (spec 004).
pub fn check_unique_swaps(root: &std::path::Path) -> Result<(), String> {
    let swaps = module_swaps(root);
    let twice: Vec<String> = swaps
        .iter()
        .filter(|(_, crates)| crates.len() > 1)
        .map(|(m, crates)| format!("{m} ({})", crates.join(", ")))
        .collect();
    if twice.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "Lean modules swapped by two crates (their exports would be defined twice): {}; keep each module's entry in one crate's src/module_init.rs",
            twice.join("; ")
        ))
    }
}

/// Each Lean module a crate's module-initializer table swaps, with the crates whose table holds
/// it.
pub fn module_swaps(root: &std::path::Path) -> std::collections::BTreeMap<String, Vec<String>> {
    let mut out: std::collections::BTreeMap<String, Vec<String>> = Default::default();
    let Ok(dirs) = crate::util::read_crate_dirs(&root) else {
        return out;
    };
    for d in dirs.flatten() {
        let name = d.file_name().to_string_lossy().to_string();
        for e in crate::module_init::tables_of(&d.path()) {
            let v = out.entry(e.module).or_default();
            if !v.contains(&name) {
                v.push(name.clone());
            }
        }
    }
    // Crate names in order: read_dir's order is the filesystem's (CI's differed, Dec 10).
    for v in out.values_mut() {
        v.sort();
    }
    out
}

/// Why a retry after a clean rebase must build (spec 004 FR13), or `None`: when a global file
/// changed (a manifest, the lock file, the toolchain, lean-patches), a generator's input or output
/// changed on either side, or a crate the incoming commits change and a crate the pushed commits
/// change are the same or one depends (transitively) on the other.
/// The external dependencies a Cargo.lock pins: (name, version) of each package with a `source`.
pub fn lock_deps(lock: &str) -> std::collections::BTreeSet<(String, String)> {
    let mut out = std::collections::BTreeSet::new();
    for pkg in lock.split("[[package]]").skip(1) {
        let field = |k: &str| {
            pkg.lines()
                .find_map(|l| l.strip_prefix(k))
                .map(|v| v.trim().trim_matches('"').to_string())
        };
        if field("source = ").is_some()
            && let (Some(n), Some(v)) = (field("name = "), field("version = "))
        {
            out.insert((n, v));
        }
    }
    out
}

/// `files` without Cargo.lock when the lock's external dependencies are the same at `old` and
/// at HEAD: a change of workspace members' entries only (a crate added or depending on another),
/// which needs no rebuild of the world (the coordinator, Dec 10: Cargo.lock was the main slow-retry
/// trigger, 5 of 8 landings in an hour).
pub fn without_workspace_lock<'a>(
    dir: &std::path::Path,
    old: &str,
    files: Vec<&'a str>,
) -> Vec<&'a str> {
    if !files.contains(&"Cargo.lock") {
        return files;
    }
    let show = |rev: &str| {
        std::process::Command::new("git")
            .args(["show", &format!("{rev}:Cargo.lock")])
            .current_dir(dir)
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).to_string())
    };
    match (show(old), show("HEAD")) {
        (Some(a), Some(b)) if lock_deps(&a) == lock_deps(&b) => {
            files.into_iter().filter(|f| *f != "Cargo.lock").collect()
        }
        _ => files,
    }
}

pub fn retry_build_reason(
    incoming: &[&str],
    pushed: &[&str],
    graph: &std::collections::BTreeMap<String, Vec<String>>,
) -> Option<String> {
    let global = |f: &&&str| {
        f.ends_with("Cargo.toml")
            || *f == &"Cargo.lock"
            || f.starts_with("rust-toolchain")
            || f.starts_with(".cargo/")
    };
    if let Some(f) = incoming.iter().chain(pushed).find(global) {
        return Some(format!("{f} changed"));
    }
    let crate_of = |f: &str| {
        graph
            .keys()
            .filter(|dir| f.starts_with(&format!("{dir}/")))
            .max_by_key(|dir| dir.len())
            .cloned()
    };
    let crates = |files: &[&str]| -> Vec<String> {
        let mut v: Vec<String> = files.iter().filter_map(|f| crate_of(f)).collect();
        v.sort();
        v.dedup();
        v
    };
    let deps_of = |c: &str| -> std::collections::BTreeSet<String> {
        let mut seen = std::collections::BTreeSet::new();
        let mut todo = vec![c.to_string()];
        while let Some(x) = todo.pop() {
            for d in graph.get(&x).into_iter().flatten() {
                if seen.insert(d.clone()) {
                    todo.push(d.clone());
                }
            }
        }
        seen
    };
    let (inc, pus) = (crates(incoming), crates(pushed));
    for i in &inc {
        for p in &pus {
            if i == p || deps_of(p).contains(i) || deps_of(i).contains(p) {
                return Some(format!("{i} (incoming) and {p} (pushed) are related"));
            }
        }
    }
    None
}

fn touched_packages(files: &[&str]) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    for f in files {
        let mut parts = f.split('/');
        // A package's directory: `xtask`, or `crates/<name>`, `engines/<name>` or `ports/<name>`
        // (its manifest is where the path says, not always under crates/).
        let dir = match (parts.next(), parts.next()) {
            (Some(top @ ("crates" | "engines" | "ports")), Some(name)) => format!("{top}/{name}"),
            (Some("xtask"), _) => "xtask".to_string(),
            _ => continue,
        };
        let pkg = dir.rsplit('/').next().unwrap_or(&dir).to_string();
        if repo_root().join(&dir).join("Cargo.toml").is_file() && !out.contains(&pkg) {
            out.push(pkg);
        }
    }
    out
}

/// spec 004 FR66 (DEC-7's one exception): the trusted kernel's directories. A push that touches
/// one runs the kernel's tests before it lands.
const TCB_DIRS: &[&str] = &["engines/slean-kernel/", "ports/slean-kernel-lean/"];

/// Whether the pushed files touch the trusted kernel.
fn touches_tcb(files: &[&str]) -> bool {
    files
        .iter()
        .any(|f| TCB_DIRS.iter().any(|d| f.starts_with(d)))
}

/// spec 004 FR66: the kernel's checks (`crate::tcb`): clippy on slean-kernel, whose denied lints (spec
/// 014 FR82: an index read from the input is checked) fail the push; then, against a toolchain of
/// the pushed sources, its tests, its adversarial soundness suites among them (`builtins`,
/// `soundness`, `bad_prelude`, … and slean-kernel-lean's `spec` and `nbe_bridge`: a superset of
/// fast-gate's `SOUNDNESS_SUITES`), the adversarial corpus, random declarations (spec 040 FR100), and stock
/// Lean's `Init` and `Std`.
fn tcb_checks() -> Result<(), String> {
    let root = repo_root();
    eprintln!("pre-push: the push touches the trusted kernel (spec 004 FR66)");
    cargo(&["clippy", "-q", "-p", "slean-kernel", "--lib", "--tests"])?;
    let stopped = |e: String| format!("pre-push: the kernel's checks: {e}");
    // The kernel's checks read verdicts, not what a module's build makes: another compiler's library
    // will do (spec 004 FR81), four minutes saved each time a source of the compiler moved.
    crate::tcb::toolchain(&root, true).map_err(stopped)?;
    let budget =
        std::time::Duration::from_secs(PHASE_BUDGET.load(std::sync::atomic::Ordering::Relaxed));
    let tests = crate::tcb::tests(&root, crate::tcb::KERNEL_CRATES, budget).map_err(stopped)?;
    if tests == 0 {
        return Err(stopped("no test ran".into()));
    }
    cargo(&["xtask", "oracle", "soundness-corpus"])?;
    // The same cases every time: a landing meets none that the one before it did not (spec 040 FR100).
    cargo(&["xtask", "oracle", "kernel-fuzz"])?;
    let exports = crate::tcb::exports(&root, false).map_err(stopped)?;
    eprintln!(
        "pre-push: the kernel's checks: {tests} tests passed; the soundness corpus; kernel-fuzz; {exports}"
    );
    Ok(())
}

/// What the last whole `pre-push` left out, when it left out something.
pub(crate) const NOT_RUN: &str = "target/prepush-not-run.txt";

/// The seconds each pre-push phase took, written to `target/prepush-timings.txt` when the run
/// ends (a failed run too: `failed=<phase>`), for push's summary line in the push-log (spec 004
/// FR13; the coordinator, Dec 10: the share of gen-check, build and tests in a landing).
struct Phases {
    cur: Option<(&'static str, std::time::Instant)>,
    done: Vec<(&'static str, f64)>,
    ok: bool,
    /// Where the phase and timings files go (`target/`).
    dir: std::path::PathBuf,
}

/// spec 004 FR19: the running phase's time budget in seconds, bounding each command it runs.
static PHASE_BUDGET: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(3600);

/// A phase's budget in seconds: `SLEAN_PHASE_BUDGETS=build=3600,tests=1800` overrides the
/// defaults (fmt and spec 5 min, build 45, tests 30).
pub fn phase_budget(name: &str) -> u64 {
    let default = match name {
        "fmt" | "spec" | "setup" => 300,
        "build" => 2700,
        "tests" => 1800,
        _ => 3600,
    };
    std::env::var("SLEAN_PHASE_BUDGETS")
        .ok()
        .and_then(|v| {
            v.split(',').find_map(|kv| {
                kv.split_once('=')
                    .filter(|(k, _)| k.trim() == name)
                    .and_then(|(_, s)| s.trim().parse().ok())
            })
        })
        .unwrap_or(default)
}

impl Phases {
    /// A run's phases, from its setup on, its files in `dir`.
    fn new(dir: std::path::PathBuf) -> Self {
        Phases {
            cur: Some(("setup", std::time::Instant::now())),
            done: vec![],
            ok: false,
            dir,
        }
    }

    /// The run ended well: its timings name no failed phase (spec 004 FR13; Dec 18, a retry
    /// that needed no build landed with `setup=2 failed=setup` in push's summary).
    fn finish(&mut self) {
        self.ok = true;
    }

    fn start(&mut self, name: &'static str) {
        if let Some((n, t)) = self.cur.take() {
            self.done.push((n, t.elapsed().as_secs_f64()));
        }
        self.cur = Some((name, std::time::Instant::now()));
        let budget = phase_budget(name);
        PHASE_BUDGET.store(budget, std::sync::atomic::Ordering::Relaxed);
        // For the lander's status file: the phase, its start and its budget.
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_secs());
        let _ = std::fs::write(
            self.dir.join("prepush-phase.txt"),
            format!("{name} {now} {budget}\n"),
        );
    }
}

impl Drop for Phases {
    fn drop(&mut self) {
        let failed = self.cur.map(|(n, _)| n).filter(|_| !self.ok);
        self.start("end");
        let mut line: Vec<String> = self
            .done
            .iter()
            .map(|(n, s)| format!("{n}={s:.0}"))
            .collect();
        if let Some(f) = failed {
            line.push(format!("failed={f}"));
        }
        let _ = std::fs::write(self.dir.join("prepush-timings.txt"), line.join(" "));
    }
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["retry-incoming", "batch-sides", "base"])?;
    let mut phases = Phases::new(repo_root().join("target"));
    // The main the checks compare with (`--base REF`, default origin/main: the merge queue's
    // merger names its remote's).
    let base_ref = args.value("base").unwrap_or("origin/main").to_string();
    // `cargo xtask push`'s retry after a clean rebase: the full checks passed on the previous
    // base; rerun only what the incoming commits (RANGE) can affect.
    let incoming = args.value("retry-incoming").map(String::from);
    if incoming.is_none() && !args.has("batch-sides") {
        let _ = std::fs::remove_file(repo_root().join(NOT_RUN));
    }
    // The merge queue's check of a batch (spec 004 FR13): its sides (the commits landed since the
    // oldest pusher's check, then each queued push, as ranges) each passed the full pre-push;
    // rerun only what two sides can affect together.
    let sides: Option<Vec<String>> = args
        .value("batch-sides")
        .map(|s| s.split(',').map(String::from).collect());
    if !args.has("no-fetch") {
        git(&["fetch", "-q", "origin", "main"])?;
    }
    let head = git(&["rev-parse", "--short=12", "HEAD"])?;
    let main = git(&["rev-parse", "--short=12", &base_ref])?;
    if git(&["merge-base", "--is-ancestor", &base_ref, "HEAD"]).is_err() {
        return Err(format!(
            "HEAD ({head}) does not contain origin/main ({main}): rebase first (`git pull --rebase origin main`), then rerun"
        ));
    }
    clean_index(&git(&["status", "--porcelain", "--untracked-files=no"])?)?;
    // spec 004: a Lean module swapped by two crates defines its exports twice (a link error
    // in any binary holding both); checked in milliseconds, in retries too (Dec 10: 6343478a's
    // slean-data block for Lean.Meta.Tactic.Grind.Extension, which slean-grind swaps, broke every
    // push's workspace build).
    check_unique_swaps(&repo_root())?;
    // spec 006 FR15: refuse pushing when target/slean/gate-unresolved.txt holds any unresolved
    // symbol so missing Rust exports never silently ship as gate traps.
    crate::stdlib::check_gate_unresolved(&repo_root().join("target/slean"))?;
    // spec 004 FR24: a file the pushed commits add back after main deleted it (a modify/delete
    // conflict resolved as "keep") is refused unless a pushed commit says it restores it (the
    // coordinator, Dec 12: runtime's b46 resurrected slean-elab-do's orig.rs, which 65e80d3ca had
    // deleted, and its five delegations to compiled originals came back silently).
    let added = git(&[
        "diff",
        "--name-only",
        "--diff-filter=A",
        &format!("{base_ref}..HEAD"),
    ])?;
    let messages = git(&["log", "--format=%B", &format!("{base_ref}..HEAD")])?;
    let resurrected = resurrected_files(added.lines(), &messages, |f| {
        git(&[
            "log",
            "-1",
            "--since=3.days",
            "--diff-filter=D",
            "--format=%h %s",
            &base_ref,
            "--",
            f,
        ])
        .ok()
        .and_then(|d| d.lines().next().map(str::to_string))
        .filter(|d| !d.trim().is_empty())
    });
    if !resurrected.is_empty() {
        return Err(format!(
            "the pushed commits add back files main deleted (a modify/delete conflict kept?): {}; drop them, or say `restores <path>` in a commit message if bringing one back is intended",
            resurrected.join("; ")
        ));
    }
    let untracked = git(&["status", "--porcelain", "--untracked-files=all"])?;
    // spec 004 FR12: an untracked Rust file is built when a module names it, but not pushed: a
    // clean checkout of the push would not build.
    let stray = untracked_sources(&untracked);
    if !stray.is_empty() {
        return Err(format!(
            "untracked Rust files are built when a module names them but would not be pushed: {} (commit, delete or ignore them)",
            stray.join(", ")
        ));
    }
    let ahead = git(&["rev-list", "--count", &format!("{base_ref}..HEAD")])?;
    eprintln!("pre-push: HEAD {head}, {ahead} commit(s) on origin/main {main}");
    // spec 004 FR13: a retry whose incoming and pushed commits change unrelated crates (neither
    // side's crates a dependency of the other's) and nothing global needs no build: the clean
    // rebase changed no file the pushed commits' checks saw.
    if let Some(range) = &incoming {
        let incoming_files = git(&["diff", "--name-only", range])?;
        let pushed_files = git(&["diff", "--name-only", &format!("{main}..HEAD")])?;

        let graph = crate_graph()?;
        let old = range.split("..").next().unwrap_or(range);
        let inc: Vec<&str> =
            without_workspace_lock(&repo_root(), old, incoming_files.lines().collect());
        let pushed: Vec<&str> =
            without_workspace_lock(&repo_root(), old, pushed_files.lines().collect());
        match retry_build_reason(&inc, &pushed, &graph) {
            None => {
                eprintln!(
                    "pre-push: the incoming and the pushed commits change unrelated crates: no build"
                );
                if inc.iter().chain(&pushed).any(|f| f.starts_with("specs/")) {
                    eprintln!("pre-push: spec-check");
                    crate::specs::run(std::iter::empty())?;
                }
                crate::unsafe_report::run(&["--check".to_string()])?;
                println!(
                    "pre-push: OK, {ahead} commit(s) ({head}) ready to push onto origin/main {main}"
                );
                phases.finish();
                return Ok(());
            }
            Some(why) => eprintln!("pre-push: the retry builds: {why}"),
        }
    }
    if let Some(ranges) = &sides {
        let files: Vec<String> = ranges
            .iter()
            .map(|r| git(&["diff", "--name-only", r]))
            .collect::<Result<_, _>>()?;
        let lists: Vec<Vec<&str>> = files.iter().map(|f| f.lines().collect()).collect();
        let graph = crate_graph()?;
        let why = (0..lists.len()).find_map(|i| {
            (i + 1..lists.len()).find_map(|j| retry_build_reason(&lists[i], &lists[j], &graph))
        });
        match why {
            None => {
                eprintln!(
                    "pre-push: the batch's {} sides change unrelated crates: no build",
                    lists.len()
                );
                if lists.iter().flatten().any(|f| f.starts_with("specs/")) {
                    eprintln!("pre-push: spec-check");
                    crate::specs::run(std::iter::empty())?;
                }
                crate::unsafe_report::run(&["--check".to_string()])?;
                println!(
                    "pre-push: OK, the batch ({head}) is ready to land onto origin/main {main}"
                );
                phases.finish();
                return Ok(());
            }
            Some(why) => eprintln!("pre-push: the batch builds: {why}"),
        }
    }
    // spec 004 FR19: a change to documentation only (specs, Markdown, porting/ and perf/ notes;
    // no Rust, Cargo, ports, calls, handles, lean-patches or .cargo file) skips fmt and the
    // build: spec-check alone when a spec changed (vjeux, Dec 11: a Markdown commit
    // took a 17-minute build).
    let changed = git(&["diff", "--name-only", &format!("{base_ref}..HEAD")]).unwrap_or_default();
    if incoming.is_none()
        && sides.is_none()
        && !changed.trim().is_empty()
        && changed.lines().all(crate::lander::is_doc_path)
    {
        phases.start("spec");
        if changed.lines().any(|f| f.starts_with("specs/")) {
            eprintln!("pre-push: documentation only: spec-check");
            crate::specs::run(std::iter::empty())?;
            if changed.lines().any(|f| f == GLOBAL_STATE_TSV) {
                eprintln!("pre-push: global-state --thread-locals");
                thread_locals_gate()?;
            }
        } else {
            eprintln!("pre-push: documentation only (no spec changed): nothing to check");
        }
        // spec 004 FR65: the ratchet's table is under perf/, which the documentation lane takes;
        // a change to it still may not raise or drop a ceiling.
        if changed.lines().any(|f| f == crate::stage5_ratchet::TSV) {
            crate::stage5_ratchet::pre_push(&base_ref)?;
        }
        phases.finish();
        return Ok(());
    }
    phases.start("fmt");
    // spec 004 DEC-7 (vjeux, Dec 16: every land in under two minutes): the Rust files the pushed
    // commits change, each with its crate's edition, not all of the workspace's (15 s a land).
    fmt_changed(&base_ref)?;
    // The two checks that refuse most pushes take a second together, so they come first: a refused
    // push costs no build (Dec 21: a union learnt of the ratchet's refusal after its build). specs/
    // README.md "The check" (a citation that doesn't resolve, an Active spec with an open
    // requirement), which CI runs too, and Stage 4-5's line ratchet (spec 004 FR65).
    phases.start("spec");
    eprintln!("pre-push: spec-check");
    crate::specs::run(std::iter::empty())?;
    crate::stage5_ratchet::pre_push(&base_ref)?;
    // The other checks that take seconds run beside the build (spec 004 DEC-7: their 15 s off every
    // land's wall time), and the push fails on either.
    let touched: Vec<String> = changed.lines().map(str::to_string).collect();
    let thread_locals = touches_thread_locals(&base_ref, &touched);
    let receipts_base = base_ref.clone();
    let checks = std::thread::spawn(move || -> Result<(), String> {
        // spec 004 FR67, spec 006 FR17: every code change pushed carries its `Test-Receipt:` and
        // its `Adversarial-Review:` (named, not yet refused, while the lanes adopt `cargo xtask
        // verify`).
        match crate::verify::check(&crate::util::repo_root(), &receipts_base) {
            Ok(c) if c.changes == 0 => eprintln!("pre-push: receipts: no change of code"),
            Ok(c) if c.problems.is_empty() => eprintln!(
                "pre-push: receipts: {} change(s) of code, each with its receipt and review",
                c.changes
            ),
            Ok(c) => {
                for p in c.problems {
                    eprintln!("pre-push: receipts (spec 004 FR67, not yet enforced): {p}");
                }
            }
            Err(e) => eprintln!("pre-push: receipts: {e}"),
        }
        // spec 003 FR1 (tier-3 forbid, unsafe budgets, the glue lint): CI runs it too.
        eprintln!("pre-push: unsafe-report --check");
        crate::unsafe_report::run(&["--check".to_string()])?;
        // spec 040 FR40: no by-name lookup whose names cannot be enumerated (seconds).
        eprintln!("pre-push: byname-check --check");
        crate::byname::check(&crate::util::repo_root())?;
        // spec 007 FR8: every SLEAN_* variable, log area, feature, key and flag is listed.
        eprintln!("pre-push: env-check");
        crate::env_check::check(&crate::util::repo_root())?;
        // spec 010 FR58: every thread count from slean-base's budget.
        eprintln!("pre-push: concurrency-check");
        crate::concurrency_check::check(&crate::util::repo_root())?;
        // spec 014 FR78: the trusted core reads no Lean number with a default.
        eprintln!("pre-push: lossy-check");
        crate::lossy_check::check(&crate::util::repo_root())?;
        // spec 003 FR22: no thread_local! the global-state table leaves unlisted, when the
        // commits change a file that declares one (the whole workspace's scan, about 40 s).
        if thread_locals {
            eprintln!("pre-push: global-state --thread-locals");
            thread_locals_gate()?;
        }
        // spec 004 FR1: the toolchain's runtime archive with its own features.
        rt_static_check()?;
        // spec 010 FR51: slean-rt-core's heap alone, when the commits change slean-rt-core.
        rt_heap_only_check(&touched)?;
        // spec 016: every #[lean_export] and every import!'s ownership against the IR, and
        // every lean_ports! table's marks against the attributes (spec 004 FR20).
        eprintln!("pre-push: abi-verify");
        crate::lean_export::verify_cmd(std::iter::empty())?;
        Ok(())
    });
    // spec 004 FR19: every pre-push type-checks (`cargo check`, no code generation or linking);
    // CI and post-merge build main and link every target.
    phases.start("build");
    // The lander's union (SLEAN_CHECK_ONLY, spec 004 FR19) also builds its toolchain for the Lake
    // smoke check (spec 004 FR53); an agent's submission runs the elaborator's smoke check after.
    let check_only = args.has("check-only") || std::env::var_os("SLEAN_CHECK_ONLY").is_some();
    // spec 004 FR53: the lander's union builds its toolchain and runs a new package through Lake
    // before it lands (a break no type-check sees stops there), beside the type-check: the gate
    // profile builds in its own target directory, so neither waits on the other and the check
    // takes no longer (Dec 19: the type-check 245 s, the toolchain after a slean-lean change 126 s).
    // spec 004 FR56: then, when the union touches the elaborator, the elaborator's smoke check
    // (DEC-12, fifteen seconds at most) with that toolchain, still beside the type-check (Dec 19: four
    // stdlib and elab breaks reached main through the lander, which never ran it).
    let smoke = (check_only && incoming.is_none() && sides.is_none()).then(|| {
        let root = repo_root();
        let changed = git(&["diff", "--name-only", &format!("{base_ref}..HEAD")]);
        std::thread::spawn(move || {
            crate::lake_smoke::run(&root)?;
            let changed = changed?;
            let files: Vec<&str> = changed.lines().collect();
            // (With that toolchain both always run.)
            crate::elab_smoke::pre_push(&root, &files)?.map_or(Ok(()), Err)?;
            crate::proof_check::pre_push(&root, &files)?.map_or(Ok(()), Err)
        })
    });
    // Agents' submissions type-check too (vjeux, Dec 20 15:10 PT: "I thought I said to have less
    // than 5min prepush"; linking every test binary took most of it): `--tests` builds what the
    // touched crates' tests need, and CI and post-merge build and link every target (FR54, FR6).
    let built = cargo(&["check", "--workspace", "--all-targets"]);
    let checked = checks
        .join()
        .map_err(|_| "pre-push: the checks beside the build panicked".to_string())
        .and_then(|r| r);
    built?;
    // The phase a failed push names: these checks, not the build they ran beside.
    if checked.is_err() {
        phases.start("checks");
    }
    checked?;
    // spec 004 DEC-12: the elaborator's fifteen-second smoke check when the commits touch its
    // sources (the lander's ran beside its type-check, FR56), not on a retry.
    phases.start("lake-smoke");
    if let Some(s) = smoke {
        s.join()
            .map_err(|_| "pre-push: the Lake smoke check panicked".to_string())??;
    }
    phases.start("elab-smoke");
    let mut not_run: Vec<String> = Vec::new();
    if !check_only && incoming.is_none() && sides.is_none() {
        let changed = git(&["diff", "--name-only", &format!("{base_ref}..HEAD")])?;
        let files: Vec<&str> = changed.lines().collect();
        not_run.extend(crate::elab_smoke::pre_push(&repo_root(), &files)?);
        not_run.extend(crate::proof_check::pre_push(&repo_root(), &files)?);
    }
    // spec 004 FR66 (DEC-7's one exception): a push touching the trusted kernel runs the kernel's
    // tests before it lands, the lander's union included; every other push runs none.
    phases.start("tcb");
    if incoming.is_none() && sides.is_none() {
        let changed = git(&["diff", "--name-only", &format!("{base_ref}..HEAD")])?;
        let files: Vec<&str> = changed.lines().collect();
        if touches_tcb(&files) {
            tcb_checks()?;
        }
    }
    phases.start("tests");
    if args.has("tests") && incoming.is_none() && sides.is_none() {
        let changed = git(&["diff", "--name-only", "origin/main..HEAD"])?;
        let files: Vec<&str> = changed.lines().collect();
        let pkgs = touched_packages(&files);
        if pkgs.is_empty() {
            eprintln!("pre-push: no crate touched, no tests to run");
        } else {
            let mut a = vec!["test".to_string()];
            for p in &pkgs {
                a.push("-p".into());
                a.push(p.clone());
            }
            cargo(&a.iter().map(|s| s.as_str()).collect::<Vec<_>>())?;
        }
    }
    phases.finish();
    println!("pre-push: OK, {ahead} commit(s) ({head}) ready to push onto origin/main {main}");
    // Last, where it is read: twice on Dec 22 "all checks passed" was said of a run that had left one out.
    // (A push's later runs, after a rebase, check less: `push` says it again at its end.)
    if !not_run.is_empty() {
        let left = not_run.join("; ");
        std::fs::write(repo_root().join(NOT_RUN), &left).map_err(|e| format!("{NOT_RUN}: {e}"))?;
        println!("pre-push: NOT RUN: {left}");
    }
    Ok(())
}

/// The global-state table, which the thread-locals' gate reads.
const GLOBAL_STATE_TSV: &str = "specs/044-session-isolated-refs/global-state.tsv";

/// spec 003 FR22: whether the commits since `base` (changing `files`) change what the
/// thread-locals' gate reads: global-state.tsv, or a Rust file that declares a thread-local
/// before or after them.
fn touches_thread_locals(base: &str, files: &[String]) -> bool {
    files.iter().any(|f| {
        f == GLOBAL_STATE_TSV
            || f.ends_with(".rs") && {
                let now = std::fs::read_to_string(repo_root().join(f)).unwrap_or_default();
                let before = git(&["show", &format!("{base}:{f}")]).unwrap_or_default();
                declares_thread_locals(&now) || declares_thread_locals(&before)
            }
    })
}

/// Whether Rust source `text` declares a thread-local (or a macro that writes one).
fn declares_thread_locals(text: &str) -> bool {
    text.contains("thread_local!") || text.contains("session_cache!")
}

/// spec 003 FR22's gate (`global-state --thread-locals`).
fn thread_locals_gate() -> Result<(), String> {
    let failures = crate::global_state::thread_local_check(&crate::util::repo_root())?;
    if failures.is_empty() {
        return Ok(());
    }
    Err(format!(
        "global-state --thread-locals (spec 003 FR22): {} failure(s):\n  {}",
        failures.len(),
        failures.join("\n  ")
    ))
}

/// spec 004 DEC-7: `cargo fmt --check` on the packages whose Rust files the commits since `base`
/// add, modify, rename or copy (those still present): cargo fmt's own reading of them, not the
/// workspace's 11,500 files (15 s a land); a file in no package checks the whole workspace.
/// (Dec 16: rustfmt run on the changed files themselves formats some modules differently from
/// cargo fmt, and bounced perf-kernel's crate merge for code `cargo fmt --check` accepts.)
fn fmt_changed(base: &str) -> Result<(), String> {
    let names = git(&[
        "diff",
        "--name-only",
        "--diff-filter=AMRC",
        &format!("{base}..HEAD"),
    ])?;
    // `vendor/` holds third-party crates as published plus a change of slean's (spec 015 FR62),
    // outside the workspace: their formatting is upstream's.
    let files: Vec<&str> = names
        .lines()
        .map(str::trim)
        .filter(|f| {
            f.ends_with(".rs") && !f.starts_with("vendor/") && std::path::Path::new(f).is_file()
        })
        .collect();
    if files.is_empty() {
        eprintln!("pre-push: no Rust file changed: nothing to format");
        return Ok(());
    }
    // A package that is a workspace of its own (`fuzz/`, which cargo-fuzz builds apart from
    // slean's) is checked through its manifest: `cargo fmt -p` names the root workspace's members
    // only, and failed on it.
    let read = |p: &std::path::Path| std::fs::read_to_string(p).ok();
    let own: std::collections::BTreeSet<String> = files
        .iter()
        .filter_map(|f| own_workspace(f, read))
        .collect();
    for manifest in &own {
        cargo(&["fmt", "--check", "--manifest-path", manifest])?;
    }
    let files: Vec<&str> = files
        .into_iter()
        .filter(|f| own_workspace(f, read).is_none())
        .collect();
    if files.is_empty() {
        return Ok(());
    }
    let args: Vec<String> = match packages_of(&files, package_name) {
        Some(pkgs) => {
            let mut a = vec!["fmt".to_string(), "--check".into()];
            for p in pkgs {
                a.push("-p".into());
                a.push(p);
            }
            a
        }
        None => vec!["fmt".into(), "--all".into(), "--check".into()],
    };
    cargo(&args.iter().map(String::as_str).collect::<Vec<_>>())
}

/// spec 004 DEC-7: the packages holding `files` (by `package_of`), sorted, each once; `None` when
/// one of them is in no package.
pub fn packages_of(
    files: &[&str],
    package_of: impl Fn(&str) -> Option<String>,
) -> Option<Vec<String>> {
    let mut out = std::collections::BTreeSet::new();
    for f in files {
        out.insert(package_of(f)?);
    }
    Some(out.into_iter().collect())
}

/// The manifest of the workspace of its own whose package holds `file`: its nearest Cargo.toml
/// (read by `read`), when that declares both a `[package]` and a `[workspace]`; `None` for a file
/// of the root workspace.
pub fn own_workspace(
    file: &str,
    read: impl Fn(&std::path::Path) -> Option<String>,
) -> Option<String> {
    let mut dir = std::path::Path::new(file).parent();
    while let Some(d) = dir {
        let manifest = d.join("Cargo.toml");
        if let Some(t) = read(&manifest) {
            let own = t.lines().any(|l| l.trim() == "[package]")
                && t.lines().any(|l| l.trim() == "[workspace]");
            return own.then(|| manifest.to_string_lossy().into_owned());
        }
        dir = d.parent();
    }
    None
}

/// The package holding `file`: its nearest Cargo.toml's `[package]` name (`None` under a
/// workspace manifest, which has none).
fn package_name(file: &str) -> Option<String> {
    let mut dir = std::path::Path::new(file).parent();
    while let Some(d) = dir {
        if let Ok(t) = std::fs::read_to_string(d.join("Cargo.toml")) {
            let package = t.split("[package]").nth(1)?;
            return package.lines().find_map(|l| {
                l.trim()
                    .strip_prefix("name = \"")
                    .and_then(|r| r.strip_suffix('"'))
                    .map(String::from)
            });
        }
        dir = d.parent();
    }
    None
}

/// The untracked Rust sources and manifests in `git status --porcelain --untracked-files=all`
/// output: built when a module or the workspace names them, but not part of the push.
fn untracked_sources(porcelain: &str) -> Vec<&str> {
    porcelain
        .lines()
        .filter_map(|l| l.strip_prefix("?? "))
        .filter(|p| p.ends_with(".rs") || p.ends_with("Cargo.toml"))
        .collect()
}

/// Refuses uncommitted changes to tracked files, staged or not (`git status --porcelain` output):
/// the build must be of what is pushed (spec 004 FR12: on Dec 8 a bare `git commit` took a
/// pre-staged `git mv` along with an unrelated fix and broke main).
fn clean_index(porcelain: &str) -> Result<(), String> {
    if porcelain.trim().is_empty() {
        return Ok(());
    }
    Err(format!(
        "uncommitted changes to tracked files (the build must be of what you push; commit or stash them):\n{porcelain}"
    ))
}

/// spec 004 FR24: the files among `added` (by the pushed commits) that main deleted before
/// (`deleted_by` names the deleting commit), unless a pushed commit message says `restores
/// <path>`: each with the commit that deleted it.
fn resurrected_files<'a>(
    added: impl Iterator<Item = &'a str>,
    messages: &str,
    deleted_by: impl Fn(&str) -> Option<String>,
) -> Vec<String> {
    added
        .filter(|f| !f.is_empty())
        // Generated files come and go with their generators.
        .filter(|f| !f.contains("/src/gen/"))
        .filter(|f| {
            !messages
                .lines()
                .any(|l| l.contains(&format!("restores {f}")))
        })
        .filter_map(|f| {
            deleted_by(f).map(|d| {
                let d: String = d.chars().take(80).collect();
                format!("{f} (deleted on main by {d})")
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{
        Phases, check_args, check_unique_swaps, clean_index, declares_thread_locals,
        resurrected_files, retry_build_reason, touched_packages, touches_tcb, untracked_sources,
    };

    /// spec 004 FR66: a push touching the trusted kernel (slean-kernel, slean-kernel-lean) runs its
    /// tests; a push elsewhere (even next to it) does not. And `--tests` finds the packages under
    /// engines/ and ports/, not only under crates/ (it ran nothing for them before).
    #[test]
    fn a_push_touching_the_kernel_runs_its_tests() {
        assert!(touches_tcb(&["engines/slean-kernel/src/lib.rs"]));
        assert!(touches_tcb(&[
            "README.md",
            "ports/slean-kernel-lean/src/nbe.rs"
        ]));
        assert!(!touches_tcb(&["engines/slean-kernel-extra/src/lib.rs"]));
        assert!(!touches_tcb(&[
            "ports/slean-lean/src/meta/whnf.rs",
            "specs/014-kernel/spec.md"
        ]));
        assert_eq!(
            touched_packages(&[
                "engines/slean-kernel/src/lib.rs",
                "ports/slean-lean/src/lib.rs",
                "xtask/src/main.rs",
                "README.md"
            ]),
            vec!["slean-kernel", "slean-lean", "xtask"]
        );
    }

    /// spec 003 FR22: pre-push runs the thread-locals' gate when a changed Rust file declares a
    /// thread-local, as an entry of `thread_local!` or `session_cache!` (or a macro writing one),
    /// and not for a file that declares none.
    #[test]
    fn pre_push_checks_thread_locals_only_where_they_are_declared() {
        assert!(declares_thread_locals(
            "thread_local! {\n    static X: Cell<u32> = const { Cell::new(0) };\n}"
        ));
        assert!(declares_thread_locals(
            "slean_base::session_cache! { static Y: RefCell<Vec<u8>> = RefCell::new(Vec::new()); }"
        ));
        assert!(!declares_thread_locals(
            "static Z: AtomicBool = AtomicBool::new(false);"
        ));
    }

    /// spec 004 FR13: a run's timings name the phase it failed in, and a run that ended well (a
    /// retry or batch that needed no build included) names none (Dec 18: a landed retry read
    /// `setup=2 failed=setup`). Positive control: a run dropped in its fmt phase names it.
    #[test]
    fn a_run_that_ends_well_names_no_failed_phase() {
        let dir = std::env::temp_dir().join(format!("slean-phases-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let timings = || std::fs::read_to_string(dir.join("prepush-timings.txt")).unwrap();
        {
            let mut p = Phases::new(dir.clone());
            p.start("fmt");
        }
        assert!(timings().contains("failed=fmt"), "{}", timings());
        {
            let mut p = Phases::new(dir.clone());
            p.finish();
        }
        assert!(timings().starts_with("setup="), "{}", timings());
        assert!(!timings().contains("failed"), "{}", timings());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR1: the toolchain's runtime archive is type-checked as `xtask slean` builds it:
    /// the same package and features, without code generation (positive control: a command line
    /// without `--release` keeps its other arguments).
    #[test]
    fn the_runtime_archive_is_checked_with_its_own_features() {
        let (build, _) = crate::stdlib::rt_static_command("cargo", std::path::Path::new("/r"));
        let a = check_args(build.get_args().map(|a| a.to_string_lossy().into_owned()));
        assert_eq!(
            a[..5],
            ["check", "-p", "slean-rt-static", "--features", "abi"]
        );
        assert_eq!(
            check_args(["build", "-p", "x"].map(String::from).into_iter()),
            ["check", "-p", "x"]
        );
    }

    /// spec 004 FR24: a file the push adds back after main deleted it is named with the deleting
    /// commit; one a commit message says it restores, and a new file main never had, are not
    /// (positive controls).
    #[test]
    fn files_main_deleted_are_not_brought_back_silently() {
        let deleted = |f: &str| {
            (f == "crates/slean-elab-do/src/orig.rs"
                || f == "crates/x/src/kept.rs"
                || f.contains("/gen/"))
            .then(|| "65e80d3ca slean-elab-do: orig.rs goes".to_string())
        };
        let added = [
            "crates/slean-elab-do/src/orig.rs",
            "crates/x/src/kept.rs",
            "crates/x/src/new.rs",
            "crates/slean-elab-do/src/gen/constants.rs",
        ];
        let r = resurrected_files(
            added.iter().copied(),
            "runtime b46\n\nrestores crates/x/src/kept.rs on purpose\n",
            deleted,
        );
        assert_eq!(
            r,
            vec![
                "crates/slean-elab-do/src/orig.rs (deleted on main by 65e80d3ca slean-elab-do: orig.rs goes)"
                    .to_string()
            ]
        );
    }

    /// spec 004: a Lean module swapped by two crates (an entry for it in both crates'
    /// module-initializer tables) is refused, naming the module and the crates.
    #[test]
    fn a_module_swapped_by_two_crates_is_refused() {
        let dir = std::env::temp_dir().join(format!("slean-swaps-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let table = |modules: &[&str]| {
            let entries: String = modules
                .iter()
                .map(|m| format!("    \"{m}\" {{}}\n"))
                .collect();
            format!("lean_obj::lean_module_init! {{\n{entries}}}\n")
        };
        for (c, m) in [("a", "Lean.M"), ("b", "Lean.N")] {
            std::fs::create_dir_all(dir.join(format!("crates/{c}/src"))).unwrap();
            std::fs::write(
                dir.join(format!("crates/{c}/src/module_init.rs")),
                table(&[m]),
            )
            .unwrap();
        }
        assert!(check_unique_swaps(&dir).is_ok());
        std::fs::write(
            dir.join("crates/b/src/module_init.rs"),
            table(&["Lean.N", "Lean.M"]),
        )
        .unwrap();
        let e = check_unique_swaps(&dir).unwrap_err();
        assert!(e.contains("Lean.M (a, b)"), "{e}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR13: a retry inside the push lock skips the build when the incoming and the
    /// pushed commits change unrelated crates and nothing global; it builds when a crate is
    /// shared or one side's crate depends (transitively) on the other's, or when a manifest or the
    /// lock file changed.
    #[test]
    fn a_retry_builds_only_when_the_two_sides_are_related() {
        let graph: std::collections::BTreeMap<String, Vec<String>> = [
            ("crates/a", vec!["crates/b"]),
            ("crates/b", vec!["crates/c"]),
            ("crates/c", vec![]),
            ("crates/d", vec![]),
            ("ports/slean-lean", vec![]),
            ("ports/slean-lake", vec![]),
            ("engines/lean-obj", vec![]),
            ("xtask", vec!["engines/lean-obj"]),
        ]
        .into_iter()
        .map(|(k, v)| (k.to_string(), v.into_iter().map(String::from).collect()))
        .collect();
        let why = |inc: &[&str], pushed: &[&str]| retry_build_reason(inc, pushed, &graph);
        assert_eq!(why(&["crates/d/src/x.rs"], &["crates/a/src/y.rs"]), None);
        assert_eq!(
            why(
                &["specs/004-gates-and-benchmarks/spec.md", "README.md"],
                &["crates/a/src/y.rs"]
            ),
            None
        );
        assert!(
            why(&["crates/c/src/x.rs"], &["crates/a/src/y.rs"]).is_some(),
            "a uses c"
        );
        assert!(
            why(&["crates/a/src/x.rs"], &["crates/c/src/y.rs"]).is_some(),
            "the other way"
        );
        assert!(
            why(&["crates/b/src/x.rs"], &["crates/b/src/y.rs"]).is_some(),
            "same crate"
        );
        assert!(why(&["Cargo.lock"], &["crates/a/src/y.rs"]).is_some());
        assert!(why(&["crates/d/Cargo.toml"], &["crates/a/src/y.rs"]).is_some());
        // Two porters' batches: their own sources and tables, unrelated crates.
        assert_eq!(
            why(
                &[
                    "ports/slean-lean/src/meta/x.rs",
                    "ports/slean-lean/src/module_init.rs"
                ],
                &[
                    "ports/slean-lake/src/build/y.rs",
                    "ports/slean-lake/src/module_init.rs"
                ]
            ),
            None
        );
        assert!(why(&["engines/lean-obj/src/lib.rs"], &["xtask/src/push.rs"]).is_some());
    }

    /// spec 004 DEC-7: a land format-checks the packages holding the Rust files it changes, each
    /// once; a file in no package falls back to the whole workspace (positive control: two
    /// files of one package name it once).
    #[test]
    fn only_the_changed_packages_are_format_checked() {
        let package = |f: &str| -> Option<String> {
            if f.starts_with("crates/a/") {
                Some("a".into())
            } else if f.starts_with("crates/b/") {
                Some("b".into())
            } else {
                None
            }
        };
        assert_eq!(
            super::packages_of(
                &[
                    "crates/b/src/x.rs",
                    "crates/a/src/lib.rs",
                    "crates/a/src/y.rs"
                ],
                package
            ),
            Some(vec!["a".to_string(), "b".to_string()])
        );
        assert_eq!(super::packages_of(&["build.rs"], package), None);
        assert_eq!(super::packages_of(&[], package), Some(vec![]));
    }

    /// spec 004 DEC-7: a file of a package that is a workspace of its own (`fuzz/`) is checked
    /// through that manifest, not by `-p` (which names the root workspace's members only, and
    /// bounced a land that added a cargo-fuzz target); a member's file is not.
    #[test]
    fn a_package_that_is_its_own_workspace_is_checked_by_its_manifest() {
        let read = |p: &std::path::Path| -> Option<String> {
            match p.to_str()? {
                "fuzz/Cargo.toml" => {
                    Some("[package]\nname = \"t\"\n[workspace]\nmembers = [\".\"]\n".into())
                }
                "engines/a/Cargo.toml" => Some("[package]\nname = \"a\"\n".into()),
                "Cargo.toml" => Some("[workspace]\nmembers = [\"engines/*\"]\n".into()),
                _ => None,
            }
        };
        assert_eq!(
            super::own_workspace("fuzz/fuzz_targets/x.rs", read),
            Some("fuzz/Cargo.toml".to_string())
        );
        assert_eq!(super::own_workspace("engines/a/src/lib.rs", read), None);
        assert_eq!(super::own_workspace("build.rs", read), None);
    }

    /// spec 004 FR12: untracked Rust sources (built when a module names them, never pushed) are
    /// refused; other untracked files are not.
    #[test]
    fn pre_push_refuses_untracked_rust_sources() {
        assert_eq!(
            untracked_sources("?? ports/slean-lean/src/data/name_map.rs\n?? notes.txt\n M x.rs\n"),
            vec!["ports/slean-lean/src/data/name_map.rs"]
        );
        assert!(untracked_sources("?? perf/out.json\n").is_empty());
    }

    /// spec 004 FR12: staged-only and unstaged changes to tracked files are both refused.
    #[test]
    fn pre_push_refuses_a_staged_index() {
        assert!(clean_index("").is_ok());
        assert!(clean_index("R  crates/a/src/x.rs -> crates/b/src/x.rs\n").is_err());
        assert!(clean_index(" M Cargo.lock\n").is_err());
    }

    /// spec 004 FR34: slean-lean's library has no unit-test, benchmark or doctest target, so the
    /// build's `cargo check --all-targets` type-checks it once; its tests are integration tests.
    #[test]
    fn the_lean_crate_has_no_unit_test_target() {
        let root = crate::util::repo_root().join("ports/slean-lean");
        let manifest = std::fs::read_to_string(root.join("Cargo.toml")).unwrap();
        let lib = manifest
            .split("\n[")
            .find(|s| s.starts_with("lib]"))
            .expect("a [lib] section");
        for key in ["test = false", "bench = false", "doctest = false"] {
            assert!(lib.lines().any(|l| l.trim() == key), "[lib] lacks {key}");
        }
        assert!(root.join("tests/unit/main.rs").is_file());
    }

    /// spec 004 FR37: slean-lean's library does not depend on slean-cadical (CaDiCaL's C++ build
    /// would run before its compile; its integration tests may, as a dev-dependency); slean-driver,
    /// which registers the in-process search, does (positive control).
    #[test]
    fn the_lean_crate_does_not_wait_for_cadical() {
        let deps = |c: &str| {
            let root = crate::util::repo_root();
            let m = std::fs::read_to_string(crate::util::crate_dir(&root, c).join("Cargo.toml"))
                .unwrap();
            let normal = m
                .split("\n[")
                .find(|s| s.starts_with("dependencies]"))
                .unwrap_or("")
                .to_string();
            normal
                .lines()
                .any(|l| l.trim_start().starts_with("slean-cadical ="))
        };
        assert!(!deps("slean-lean"));
        assert!(deps("slean-driver"));
    }

    /// spec 004 FR36: slean-ir depends on neither slean-lean nor lean-obj (no feature of its turns
    /// them on), so its dependents never wait for the Lean crate; slean-ir-capi, its C entry
    /// points, does (positive control).
    #[test]
    fn slean_ir_does_not_wait_for_the_lean_crate() {
        let manifest = |c: &str| {
            let root = crate::util::repo_root();
            std::fs::read_to_string(crate::util::crate_dir(&root, c).join("Cargo.toml")).unwrap()
        };
        let names = |m: &str, dep: &str| m.lines().any(|l| l.trim_start().starts_with(dep));
        let ir = manifest("slean-ir");
        assert!(!names(&ir, "slean-lean =") && !names(&ir, "lean-obj ="));
        assert!(names(&manifest("slean-ir-capi"), "slean-lean ="));
    }
    /// spec 010 FR51: a push that changes slean-rt-core gets the heap-only check; others pay nothing.
    #[test]
    fn rt_core_changes_get_the_heap_only_check() {
        let v = |fs: &[&str]| fs.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert!(super::touches_rt_core(&v(&[
            "engines/slean-rt-core/src/alloc.rs"
        ])));
        assert!(super::touches_rt_core(&v(&[
            "specs/010-runtime/spec.md",
            "engines/slean-rt-core/Cargo.toml"
        ])));
        assert!(!super::touches_rt_core(&v(&[
            "engines/slean-rt/src/lib.rs"
        ])));
        assert!(!super::touches_rt_core(&v(&[
            "ports/slean-lean/src/meta/whnf.rs"
        ])));
    }
}
