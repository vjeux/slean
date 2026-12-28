//! `cargo xtask pre-push`: the checks every push must pass, run on exactly what would be
//! pushed. The rule (Dec 8): before every push, rebase on the latest `main` and build the whole
//! workspace on the rebased tree; a push that breaks the build is fixed by its author within
//! minutes. CI runs the same build after the push; this catches it before.

use crate::util::{Args, repo_root};
use slean_base::sync::Mutex;
use std::process::Command;
use std::time::Instant;

pub const USAGE: &str = "  pre-push [--base REF] [--tests] [--no-fetch]
      What the commits since REF (origin/main, fetched first) must pass before anybody else sees them: they lie on
      REF, nothing is uncommitted, and no untracked Rust file is built with them; then their messages, names and files
      (a `Sweep:` line in a bug's fix, spec 006 FR14; `Soundness-Fix:` in the kernel's, spec 035 FR35; who approved a
      difference; no internal name), `cargo fmt`, spec-check, stage5-ratchet, what is built again, `cargo check
      --workspace --all-targets`, unsafe-report, byname-check, env-check, concurrency-check, lossy-check, one-answer,
      global-state, abi-verify, lints, xtask's own tests, the examples in the documentation of every crate that the
      commits touch, and where they touch them the elaborator's smoke check, the other systems, the proofs' and the
      kernel's. It goes on after a check that's red, and lists all of them at the end; last it names what it left out.
      --tests: the tests of every crate that the commits touch, too.
      Then push `ready/<name>`: `full-check --landing --on main` runs what its files can have broken, and `land` puts it on main
      (spec 004 FR79).
";

fn git(args: &[&str]) -> Result<String, String> {
    let o = Command::new("git")
        .args(crate::git::both_names(args))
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

/// `cargo` with `args`, in a target directory of its own under `target/` where one is named. What it writes is passed on where it fails.
fn cargo_in(args: &[&str], target: Option<&str>) -> Result<(), String> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    eprintln!("pre-push: cargo {}", args.join(" "));
    let mut c = Command::new(&cargo);
    c.args(args)
        .current_dir(repo_root())
        // spec 004 FR71: a test that lacks what it needs fails.
        .env_remove(slean_test_env::MAY_SKIP);
    if let Some(dir) = target {
        c.env("CARGO_TARGET_DIR", repo_root().join("target").join(dir))
            .env_remove("RUSTFLAGS")
            .env_remove("CARGO_ENCODED_RUSTFLAGS");
    }
    let out = c
        .output()
        .map_err(|e| format!("cargo {}: {e}", args.join(" ")))?;
    if out.status.success() {
        return Ok(());
    }
    let [out, err] = [out.stdout, out.stderr].map(|b| String::from_utf8_lossy(&b).into_owned());
    eprint!("{out}{err}");
    let wrong = match (errors(&err), misformatted(&out)) {
        (errors, _) if !errors.is_empty() => errors.join("\n  "),
        (_, places) if !places.is_empty() => format!("not formatted: {}", places.join(", ")),
        _ => crate::tcb::why_red(&out),
    };
    Err(format!("`cargo {}` failed:\n  {wrong}", args.join(" ")))
}

/// The files that `cargo fmt --check` would write otherwise, each once, by what it wrote (`Diff in FILE:LINE:` before each place).
fn misformatted(said: &str) -> Vec<String> {
    let root = format!("{}/", repo_root().display());
    let mut files: Vec<String> = Vec::new();
    for line in said.lines().filter_map(|l| l.strip_prefix("Diff in ")) {
        let file = line.trim_end_matches(':');
        let file = file.rsplit_once(':').map_or(file, |(file, _)| file);
        let file = file.strip_prefix(&root).unwrap_or(file).to_string();
        if !files.contains(&file) {
            files.push(file);
        }
    }
    files
}

/// The errors of rustc's and cargo's in what cargo wrote, each once with its place, though a crate is compiled for itself and for its tests.
fn errors(said: &str) -> Vec<String> {
    const MOST: usize = 40;
    let lines: Vec<&str> = said.lines().collect();
    let mut all: Vec<String> = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        // (a count of the others)
        let counts = ["error: could not compile", "error: aborting due to"];
        if !line.starts_with("error") || counts.iter().any(|c| line.starts_with(c)) {
            continue;
        }
        let behind = lines[i + 1..].iter().take_while(|l| !l.trim().is_empty());
        let mut behind = behind.take_while(|l| !l.starts_with("error"));
        let place = behind.find_map(|l| l.trim_start().strip_prefix("--> "));
        let error = place.map_or(line.to_string(), |at| format!("{at}: {line}"));
        if !all.contains(&error) {
            all.push(error);
        }
    }
    if all.len() > MOST {
        let more = format!("and {} more", all.len() - MOST);
        all.truncate(MOST);
        all.push(more);
    }
    all
}

fn cargo(args: &[&str]) -> Result<(), String> {
    cargo_in(args, None)
}

/// spec 004 FR1: what was asked of a push, each check to its end whatever another one said (Dec 27: it ended at the first red, and an author came back six
/// times for what two runs could have told).
#[derive(Default)]
struct Asked {
    /// What each check that's red says, by its name, in the order in which they were asked.
    red: Mutex<Vec<(&'static str, String)>>,
}

impl Asked {
    /// Asks `check`, and what it gives if it's right.
    fn ask<T>(&self, name: &'static str, check: impl FnOnce() -> Result<T, String>) -> Option<T> {
        eprintln!("pre-push: {name}");
        let began = Instant::now();
        let place = {
            let mut red = self.red.lock().unwrap_or_else(|e| e.into_inner());
            red.push((name, String::new()));
            red.len() - 1
        };
        // (a check that panics is red, too, and the others go on)
        let said = std::panic::catch_unwind(std::panic::AssertUnwindSafe(check))
            .unwrap_or_else(|_| Err("it panicked".to_string()));
        let took = began.elapsed().as_secs_f64();
        match said {
            Ok(t) => {
                eprintln!("pre-push: {name}: right, {took:.1} s");
                Some(t)
            }
            Err(why) => {
                eprintln!("pre-push: {name}: RED, {took:.1} s: {why}");
                self.red.lock().unwrap_or_else(|e| e.into_inner())[place].1 = why;
                None
            }
        }
    }

    /// All that's red, each with its reason; `not_asked`: what needs something that's red.
    fn verdict(&self, not_asked: &[&str]) -> Result<(), String> {
        let mut red = self.red.lock().unwrap_or_else(|e| e.into_inner()).clone();
        red.retain(|(_, why)| !why.is_empty());
        if red.is_empty() {
            return Ok(());
        }
        let all = red.iter().enumerate();
        let all = all.map(|(i, (name, why))| format!("{}. {name}: {}", i + 1, why.trim_end()));
        let not_asked = match not_asked {
            [] => String::new(),
            names => format!(
                "\nNot asked, because the code doesn't compile: {}",
                names.join(", ")
            ),
        };
        let n = red.len();
        Err(format!(
            "{n} {} red:\n{}{not_asked}",
            if n == 1 { "check is" } else { "checks are" },
            all.collect::<Vec<_>>().join("\n")
        ))
    }
}

/// spec 004 FR1: the toolchain's runtime archive type-checked with its own features: `xtask slean`
/// builds `slean-rt-static --features abi` on its own, where the workspace's feature unification
/// turns its crates' other features on (Dec 18: ccc072c4 type-checked in the workspace and broke every
/// toolchain build, calling a module only slean-rt-core's `lean-lib` has).
fn rt_static_check() -> Result<(), String> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let (build, _) = crate::stdlib::rt_static_command(&cargo, &repo_root(), false);
    let args = check_args(build.get_args().map(|a| a.to_string_lossy().into_owned()));
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    cargo_in(&args, Some("prepush-rt-static"))
}

/// spec 010 FR51: slean-rt-core's heap alone (`--no-default-features`, slean-kcheck's allocator)
/// type-checked when the commits change slean-rt-core: the workspace's build turns its `runtime`
/// feature on, and a heap-only build broke unseen (Dec 19: c6ff2806c).
fn rt_heap_only_check() -> Result<(), String> {
    let args = ["check", "-p", "slean-rt-core", "--no-default-features"];
    cargo_in(&args, Some("prepush-rt-heap"))
}

/// Whether any of the changed files is slean-rt-core's.
fn touches_rt_core(changed: &[&str]) -> bool {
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

/// spec 004 FR66: the trusted kernel's directories. A push that touches
/// one runs the kernel's tests before it lands.
const TCB_DIRS: &[&str] = &["engines/slean-kernel/", "ports/slean-kernel-lean/"];

/// Whether the pushed files touch the trusted kernel.
fn touches_tcb(files: &[&str]) -> bool {
    files
        .iter()
        .any(|f| TCB_DIRS.iter().any(|d| f.starts_with(d)))
}

/// spec 004 FR66: what a change of the kernel runs before anybody builds on it: clippy on slean-kernel, whose denied lints
/// (spec 014 FR82: an index read from the input is checked) fail it; then, against a toolchain of these sources, its
/// tests, its adversarial soundness suites among them, the soundness corpus, random declarations and exports (spec 040
/// FR100, FR103: the same ones every time), and stock Lean's `Init` and `Std`.
fn tcb_checks() -> Result<(), String> {
    let root = repo_root();
    eprintln!("pre-push: the commits touch the trusted kernel (spec 004 FR66)");
    cargo(&["clippy", "-q", "-p", "slean-kernel", "--lib", "--tests"])?;
    // The kernel's checks read verdicts, not what a module's build makes: another compiler's library
    // will do (spec 004 FR81), four minutes saved each time a source of the compiler moved.
    crate::tcb::toolchain(&root, true)?;
    let limit = std::time::Duration::from_secs(3600);
    let tests = crate::tcb::tests(&root, crate::tcb::KERNEL_CRATES, limit)?;
    if tests == 0 {
        return Err("the kernel's checks: no test ran".into());
    }
    for corpus in ["soundness-corpus", "kernel-fuzz", "export-fuzz"] {
        cargo(&["xtask", "oracle", corpus])?;
    }
    let exports = crate::tcb::exports(&root, false)?;
    eprintln!(
        "pre-push: the kernel's checks: {tests} tests passed; the soundness corpus; kernel-fuzz; export-fuzz; {exports}"
    );
    Ok(())
}

/// The checks of the sources, which take seconds each: every push, and once more in the full check (each has a row of
/// its own in `checks.rs`).
fn sources(asked: &Asked, since: &str, changed: &[&str]) {
    let root = &repo_root();
    // spec 003 FR1: the crates that forbid unsafe code, the budgets of those that may not, the glue's lint.
    asked.ask("unsafe-report", || {
        crate::unsafe_report::run(&["--check".to_string()])
    });
    // spec 040 FR40: no lookup by name whose names cannot be enumerated.
    asked.ask("byname-check", || crate::byname::check(root));
    // spec 007 FR8: every SLEAN_* variable, log area, feature, key and flag is listed.
    asked.ask("env-check", || crate::env_check::check(root));
    // spec 010 FR58: every thread count from slean-base's budget.
    asked.ask("concurrency-check", || {
        crate::concurrency_check::check(root)
    });
    // spec 036 FR10: the panic positions ports write are the branch's stdlib's.
    asked.ask("panic-positions", || {
        crate::panic_positions::check(root, false)
    });
    // spec 002 FR19: what the ports' builtin attributes register is the release's.
    asked.ask("builtin-attrs", || {
        crate::builtin_attr_check::run(std::iter::empty())
    });
    // spec 014 FR78: the trusted core reads no Lean number with a default.
    asked.ask("lossy-check", || crate::lossy_check::check(root));
    // spec 043 FR34: who reaches the imports is in the proof's table.
    asked.ask("import-doors", || crate::import_doors::check(root));
    // spec 006 FR18: nothing answers a question that has an answer, or does what another function does.
    asked.ask("one-answer", || crate::one_answer::pre_push(root, since));
    // spec 044 FR13, FR14, spec 003 FR22: every global and every use of the system has a line that says why no
    // session sees another's.
    asked.ask("global-state", || {
        crate::global_state::check(root)?.verdict()
    });
    asked.ask(
        "the runtime's archive with its own features",
        rt_static_check,
    );
    if touches_rt_core(changed) {
        asked.ask("the runtime's heap alone", rt_heap_only_check);
    }
    // spec 016: every #[lean_export] and every import!'s ownership against the IR, and
    // every lean_ports! table's marks against the attributes (spec 016 FR15).
    asked.ask("abi-verify", || {
        crate::lean_export::verify_cmd(std::iter::empty())
    });
    // spec 036 FR5: every lean_const! that stands for a Lean constant builds what the branch's IR builds (a
    // transcription from an older release keeps its old layout).
    asked.ask("const-check", || {
        crate::const_check::run(["--strict".to_string(), "--quiet".to_string()].into_iter())
    });
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["base"])?;
    let root = &repo_root();
    crate::merge_lines::register(root)?;
    let base = args.value("base").unwrap_or("origin/main");
    if !args.has("no-fetch") {
        git(&["fetch", "-q", "origin", "main"])?;
    }
    let short = |rev: &str| git(&["rev-parse", "--short=12", rev]);
    let (head, at) = (short("HEAD")?, short(base)?);
    // What makes every other answer one about something else than what would be pushed.
    if git(&["merge-base", "--is-ancestor", base, "HEAD"]).is_err() {
        return Err(format!(
            "HEAD ({head}) does not contain {base} ({at}): rebase on it, then run this again"
        ));
    }
    let asked = Asked::default();
    asked.ask("nothing uncommitted", || {
        clean_index(&git(&["status", "--porcelain", "--untracked-files=no"])?)
    });
    // spec 004 FR12: an untracked Rust file is built when a module names it, but not pushed: a
    // clean checkout of the push would not build.
    asked.ask("no untracked Rust file", || {
        let untracked = git(&["status", "--porcelain", "--untracked-files=all"])?;
        match &untracked_sources(&untracked)[..] {
            [] => Ok(()),
            stray => Err(format!(
                "untracked Rust files are built when a module names them but would not be pushed: {} (commit, delete or ignore them)",
                stray.join(", ")
            )),
        }
    });
    asked.verdict(&[])?;
    let range = &format!("{base}..HEAD");
    let ahead = git(&["rev-list", "--count", range])?;
    eprintln!("pre-push: HEAD {head}, {ahead} commit(s) on {base} {at}");
    let changed = git(&["diff", "--name-only", range])?;
    let changed: &Vec<&str> = &changed.lines().collect();
    let ok = || println!("pre-push: OK, {ahead} commit(s) ({head}) on {base} {at}");
    let asked = &Asked::default();
    // spec 004: a Lean module swapped by two crates defines its exports twice (a link error
    // in any binary holding both; Dec 10: 6343478a's slean-data block for Lean.Meta.Tactic.Grind.Extension,
    // which slean-grind swaps, broke every push's workspace build).
    asked.ask("no module in two crates", || check_unique_swaps(root));
    // spec 006 FR15: refuse pushing when target/slean/gate-unresolved.txt holds any unresolved
    // symbol so missing Rust exports never silently ship as gate traps.
    asked.ask("no unresolved symbol", || {
        crate::stdlib::check_gate_unresolved(&root.join("target/slean"))
    });
    asked.ask("no file back that main deleted", || {
        nothing_back(base, range)
    });
    asked.ask("the commits' messages and names", || {
        crate::commits::check(root, &git(&["rev-parse", base])?, "HEAD")
    });
    asked.ask("spec-check", || crate::specs::run(std::iter::empty()));
    // Documentation alone needs no build (vjeux, Dec 11: a Markdown commit took a 17-minute build).
    if changed.iter().all(|f| crate::commits::is_doc_path(f)) {
        eprintln!("pre-push: documentation only");
        asked.verdict(&[])?;
        ok();
        return Ok(());
    }
    asked.ask("cargo fmt --check", || fmt_changed(base));
    asked.ask("stage5-ratchet", || crate::stage5_ratchet::pre_push(base));
    asked.ask("what is built again", || crate::rebuilds::pre_push(base));
    let mut not_run: Vec<String> = Vec::new();
    let compiles = slean_base::sync::scope(|s| {
        s.spawn(|| sources(asked, base, changed));
        // (each crate that can be: one that has a mistake doesn't hide another's)
        let args = ["check", "--workspace", "--all-targets", "--keep-going"];
        asked.ask("cargo check", || cargo(&args)).is_some()
    });
    let left =
        |not_run: &mut Vec<String>, name, check: &dyn Fn() -> Result<Option<String>, String>| {
            not_run.extend(asked.ask(name, check).flatten());
        };
    left(
        &mut not_run,
        "the proofs and what they are tied to",
        &|| crate::proof_check::pre_push(root, changed),
    );
    let packages = touched_packages(changed);
    let packages: Vec<&str> = packages.iter().map(String::as_str).collect();
    let code = changed
        .iter()
        .any(|f| f.ends_with(".rs") || f.ends_with("Cargo.toml"));
    // spec 004 FR57: what a line behind a `cfg` or of the system's own makes of the other systems' builds.
    let lines = git(&["diff", "-U0", range, "--", "*.rs", "*Cargo.toml"])?;
    let mut systems = lines
        .lines()
        .filter(|l| l.starts_with(['+', '-']))
        .filter(|l| crate::other_systems::depends_on_the_system(l));
    let systems = systems.next().is_some() || changed.iter().any(|f| f.ends_with("Cargo.toml"));
    if !compiles {
        // (each of these would say the compiler's errors once more)
        let mut not_asked = vec!["xtask's own tests", "the examples in the documentation"];
        not_asked.extend(code.then_some("lints"));
        not_asked.extend(systems.then_some("other-systems"));
        not_asked.extend(touches_tcb(changed).then_some("the kernel's checks"));
        return asked.verdict(&not_asked);
    }
    // spec 004 DEC-12: the elaborator's fifteen-second smoke check when the commits touch its sources.
    left(&mut not_run, "elab-smoke", &|| {
        crate::elab_smoke::pre_push(root, changed)
    });
    if systems {
        asked.ask("other-systems", || crate::other_systems::check(root));
    }
    // The lints, where the push changes Rust code or a manifest (spec 004 FR87), and xtask's own tests, which hold every file of the tree
    // against what xtask knows of it: each crate's place, where random numbers come from, how a check starts a toolchain's tools. (Dec 25:
    // three of the five faults that sent a group of commits back to its build were one author's, and would have been said here.)
    if code {
        asked.ask("lints", || crate::lints::run(std::iter::empty()));
    }
    asked.ask("xtask's own tests", || {
        cargo(&["test", "--no-fail-fast", "-p", "xtask"])
    });
    if touches_tcb(changed) {
        asked.ask("the kernel's checks", tcb_checks);
    }
    asked.ask("the examples in the documentation", || {
        crate::tcb::examples(root, &packages)
    });
    if packages.is_empty() {
    } else if args.has("tests") {
        let mut test = vec!["test", "--no-fail-fast"];
        test.extend(packages.iter().flat_map(|p| ["-p", p]));
        asked.ask("the tests of the crates", || cargo(&test));
    } else {
        not_run.push(format!("the tests of {} (--tests)", packages.join(", ")));
    }
    asked.verdict(&[])?;
    ok();
    // Last, where it is read: twice on Dec 22 "all checks passed" was said of a run that had left one out.
    if !not_run.is_empty() {
        println!("pre-push: NOT RUN: {}", not_run.join("; "));
    }
    Ok(())
}

/// spec 004 FR24: a file the pushed commits add back after main deleted it (a modify/delete
/// conflict resolved as "keep") is refused unless a pushed commit says it restores it (the
/// coordinator, Dec 12: runtime's b46 resurrected slean-elab-do's orig.rs, which 65e80d3ca had
/// deleted, and its five delegations to compiled originals came back silently).
fn nothing_back(base: &str, range: &str) -> Result<(), String> {
    let added = git(&["diff", "--name-only", "--diff-filter=A", range])?;
    let messages = git(&["log", "--format=%B", range])?;
    let resurrected = resurrected_files(added.lines(), &messages, |f| {
        let deleted = [
            "log",
            "-1",
            "--since=3.days",
            "--diff-filter=D",
            "--format=%h %s",
            base,
            "--",
            f,
        ];
        let by = git(&deleted).ok()?;
        by.lines()
            .next()
            .map(str::to_string)
            .filter(|d| !d.trim().is_empty())
    });
    if resurrected.is_empty() {
        return Ok(());
    }
    Err(format!(
        "the commits add back files that {base} deleted (a modify/delete conflict kept?): {}; drop them, or say `restores <path>` in a commit message if bringing one back is meant (spec 004 FR24)",
        resurrected.join("; ")
    ))
}

/// spec 004 FR1: `cargo fmt --check` on the packages whose Rust files the commits since `base`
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

/// spec 004 FR1: the packages holding `files` (by `package_of`), sorted, each once; `None` when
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
pub(crate) fn untracked_sources(porcelain: &str) -> Vec<&str> {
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
        check_args, check_unique_swaps, clean_index, resurrected_files, touched_packages,
        touches_tcb, untracked_sources,
    };

    /// spec 004 FR1: every check is asked, whatever another one said, a panic included; all that's red is named once, in the order asked, with its whole
    /// reason, and what couldn't be asked; and what's right gives its answer, and nothing in the list.
    #[test]
    fn a_red_check_stops_no_other() {
        let asked = super::Asked::default();
        let run = std::cell::RefCell::new(vec![]);
        let check = |name: &'static str, said: Result<u8, &str>| {
            asked.ask(name, || {
                run.borrow_mut().push(name);
                said.map_err(str::to_string)
            })
        };
        assert_eq!(check("one", Ok(1)), Some(1));
        assert_eq!(asked.verdict(&["lints"]), Ok(()));
        assert_eq!(check("two", Err("a line\nand another\n")), None);
        assert_eq!(
            asked.ask("three", || -> Result<(), String> { panic!("no") }),
            None
        );
        assert_eq!(check("four", Err("wrong")), None);
        assert_eq!(check("five", Ok(5)), Some(5));
        assert_eq!(*run.borrow(), ["one", "two", "four", "five"]);
        assert_eq!(
            asked.verdict(&[]).unwrap_err(),
            "3 checks are red:\n1. two: a line\nand another\n2. three: it panicked\n3. four: wrong"
        );
        let not_asked = asked.verdict(&["lints", "xtask's own tests"]).unwrap_err();
        let last = not_asked.lines().last().unwrap();
        assert!(last.ends_with(": lints, xtask's own tests"), "{last}");
    }

    /// spec 004 FR1: the list at the end names each error of the compiler's with its place, once though two builds of a crate say it, one whose words
    /// need several lines, too, and cargo's own; what only counts them, and a warning, are none.
    #[test]
    fn each_error_of_the_compiler_is_named_once() {
        let said = "    Checking a v0.0.0\nwarning: unused import\n --> a/src/lib.rs:1:5\n\n\
                    error[E0425]: cannot find value `x` in this scope\n --> a/src/lib.rs:3:5\n  |\n3 |     x\n\n\
                    error[E0308]: `match` arms\n   have other types\n    --> a/src/m.rs:9:1\n\n\
                    error: aborting due to 2 previous errors\n\n\
                    error[E0425]: cannot find value `x` in this scope\n --> a/src/lib.rs:3:5\n\n\
                    error: could not compile `a` (lib) due to 2 previous errors\n\
                    error: no such crate `b`\n";
        assert_eq!(
            super::errors(said),
            [
                "a/src/lib.rs:3:5: error[E0425]: cannot find value `x` in this scope",
                "a/src/m.rs:9:1: error[E0308]: `match` arms",
                "error: no such crate `b`"
            ]
        );
        let format = "Diff in /r/a/src/lib.rs:3:\n-  use a;\n+use a;\nDiff in /r/a/src/lib.rs:90:\nDiff in /r/b/src/m.rs:1:\n";
        assert_eq!(
            super::misformatted(format),
            ["/r/a/src/lib.rs", "/r/b/src/m.rs"]
        );
        assert!(super::errors(format).is_empty() && super::misformatted(said).is_empty());
        let many: String = (0..50).map(|i| format!("error: no {i}\n")).collect();
        let named = super::errors(&many);
        assert_eq!(named.len(), 41);
        assert_eq!(named[40], "and 10 more");
    }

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

    /// spec 004 FR1: the toolchain's runtime archive is type-checked as `xtask slean` builds it:
    /// the same package and features, without code generation (positive control: a command line
    /// without `--release` keeps its other arguments).
    #[test]
    fn the_runtime_archive_is_checked_with_its_own_features() {
        let (build, _) =
            crate::stdlib::rt_static_command("cargo", std::path::Path::new("/r"), false);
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

    /// spec 004 FR1: `pre-push` format-checks the packages holding the Rust files it changes, each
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

    /// spec 004 FR1: a file of a package that is a workspace of its own (`fuzz/`) is checked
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
        use super::touches_rt_core;
        assert!(touches_rt_core(&["engines/slean-rt-core/src/alloc.rs"]));
        assert!(touches_rt_core(&[
            "specs/010-runtime/spec.md",
            "engines/slean-rt-core/Cargo.toml"
        ]));
        assert!(!touches_rt_core(&["engines/slean-rt/src/lib.rs"]));
        assert!(!touches_rt_core(&["ports/slean-lean/src/meta/whnf.rs"]));
    }
}
