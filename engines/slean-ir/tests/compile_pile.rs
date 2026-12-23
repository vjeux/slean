//! Lean's interpreter tests (a copy of part of `tests/compile`, see `tests/compile/README.md`)
//! and slean-ir's own (`tests/jit`), run by slean-ir: calling native code where Lean's
//! interpreter would (`interpreter.prefer_native`, the default), interpreting everything it can
//! (`--no-native`), with each test's functions compiled by Cranelift (`--jit`), with each
//! test's module compiled ahead of time to a shared library (`--aot`), and with every function
//! compiled just in time at its first interpreted call (`--hot`).

use std::path::PathBuf;
use std::time::Duration;

use slean_ir::harness::{Outcome, Tools, run_pile};

fn pile(dir: &str, run_args: &[&str], min_tests: usize) {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join(dir);
    // `--hot` compiles every function at its first interpreted run; `--rc-helpers` and
    // `--rc-inline` then count references in JIT code one way in every batch
    // (`SLEAN_TUNE=jit-rc-inline-max`).
    let mut run_env = Vec::new();
    let mut tune = Vec::new();
    if run_args.contains(&"--hot") {
        run_env.push(("SLEAN_JIT".to_string(), "1".to_string()));
        tune.push("jit-threshold=1");
    }
    for (arg, max) in [
        ("--rc-helpers", "jit-rc-inline-max=0"),
        ("--rc-inline", "jit-rc-inline-max=1000000000"),
    ] {
        if run_args.contains(&arg) {
            tune.push(max);
        }
    }
    if !tune.is_empty() {
        run_env.push(("SLEAN_TUNE".to_string(), tune.join(",")));
    }
    let tools = Tools {
        lean: sysroot.join("bin").join("lean"),
        slean_ir: PathBuf::from(env!("CARGO_BIN_EXE_slean-ir")),
        sysroot,
        run_args: run_args
            .iter()
            .filter(|s| !["--aot", "--hot", "--rc-helpers", "--rc-inline"].contains(*s))
            .map(|s| s.to_string())
            .collect(),
        aot: run_args.contains(&"--aot"),
        run_env,
        tmp: std::env::temp_dir().join(format!(
            "slean-ir-pile-{}-{dir}{}",
            std::process::id(),
            run_args.concat()
        )),
        timeout: Duration::from_secs(300),
    };
    let jobs = std::thread::available_parallelism().map_or(4, |n| n.get());
    let results = run_pile(&path, &tools, None, jobs);
    let _ = std::fs::remove_dir_all(&tools.tmp);
    assert!(
        results.len() >= min_tests,
        "found only {} tests",
        results.len()
    );
    let failures: Vec<String> = results
        .iter()
        .filter_map(|(name, o)| match o {
            Outcome::Fail(msg) => Some(format!("{name}: {msg}")),
            _ => None,
        })
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn compile_pile() {
    pile("compile", &[], 30);
}

#[test]
fn compile_pile_no_native() {
    pile("compile", &["--no-native"], 30);
}

#[test]
fn compile_pile_jit() {
    pile("compile", &["--jit"], 30);
}

#[test]
fn jit_pile() {
    pile("jit", &[], 1);
}

#[test]
fn jit_pile_jit() {
    pile("jit", &["--jit"], 1);
}

#[test]
fn compile_pile_aot() {
    pile("compile", &["--aot"], 30);
}

#[test]
fn jit_pile_aot() {
    pile("jit", &["--aot"], 1);
}

#[test]
fn compile_pile_hot() {
    pile("compile", &["--hot"], 30);
}

#[test]
fn jit_pile_hot() {
    pile("jit", &["--hot"], 1);
}

/// spec 015 FR11: JIT code counting references through the shared helpers, in every batch, and
/// inline, in every batch, runs every test as the interpreter does.
#[test]
fn compile_pile_hot_rc_helpers() {
    pile("compile", &["--hot", "--rc-helpers"], 30);
}

#[test]
fn compile_pile_hot_rc_inline() {
    pile("compile", &["--hot", "--rc-inline"], 30);
}

/// Runs `tests/jit/<file>` with `SLEAN_JIT=1` and the threshold `threshold`: its outcome, and the
/// lines of its JIT log.
fn run_jit_logged(file: &str, threshold: u32) -> (Outcome, String) {
    run_jit_logged_with(file, threshold, &[])
}

/// [`run_jit_logged`] with more of `SLEAN_TUNE` (`key=value` items).
fn run_jit_logged_with(file: &str, threshold: u32, tune: &[&str]) -> (Outcome, String) {
    run_jit_logged_env(file, threshold, tune, &[])
}

/// [`run_jit_logged_with`] with more variables in the program's environment.
fn run_jit_logged_env(
    file: &str,
    threshold: u32,
    tune: &[&str],
    env: &[(&str, &str)],
) -> (Outcome, String) {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("jit");
    // One directory per run: tests may run the same file at different thresholds concurrently.
    let tmp = std::env::temp_dir().join(format!(
        "slean-ir-jit-log-{}-{file}-{threshold}-{}",
        std::process::id(),
        tune.len()
    ));
    std::fs::create_dir_all(&tmp).unwrap();
    let log = tmp.join("jit.log");
    let tools = Tools {
        lean: sysroot.join("bin").join("lean"),
        slean_ir: PathBuf::from(env!("CARGO_BIN_EXE_slean-ir")),
        sysroot,
        run_args: Vec::new(),
        aot: false,
        run_env: vec![
            ("SLEAN_JIT".to_string(), "1".to_string()),
            (
                "SLEAN_TUNE".to_string(),
                std::iter::once(format!("jit-threshold={threshold}"))
                    .chain(tune.iter().map(|t| t.to_string()))
                    .collect::<Vec<_>>()
                    .join(","),
            ),
            (
                "SLEAN_LOG".to_string(),
                format!("jit={}", log.to_string_lossy()),
            ),
        ]
        .into_iter()
        .chain(env.iter().map(|(k, v)| (k.to_string(), v.to_string())))
        .collect(),
        tmp: tmp.clone(),
        timeout: Duration::from_secs(300),
    };
    let outcome = slean_ir::harness::run_test(&dir, file, &tools);
    let text = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&tmp);
    (outcome, text)
}

/// The index of the line of `log` for the batch compiled because `f` got hot.
fn batch_of(log: &str, f: &str) -> usize {
    log.lines()
        .position(|l| l.starts_with(&format!("slean-ir jit: {f} (")))
        .unwrap_or_else(|| panic!("no batch for {f}:\n{log}"))
}

/// spec 015 FR10: a batch compiles the hot function and only the callees the interpreter ran:
/// `tests/jit/cold_callee.lean`'s `f` is compiled alone (it never called `g` before it got hot),
/// and `g` later in a batch of its own, with the program's output unchanged.
#[test]
fn jit_compiles_hot_code_only() {
    let (outcome, text) = run_jit_logged("cold_callee.lean", 64);
    assert_eq!(outcome, Outcome::Pass, "{text}");
    let lines: Vec<&str> = text.lines().collect();
    let (f, g) = (batch_of(&text, "f"), batch_of(&text, "g"));
    assert!(f < g, "f must be compiled before g:\n{text}");
    for i in [f, g] {
        assert!(
            lines[i].ends_with(" 1 functions)"),
            "a batch of one function expected: {}",
            lines[i]
        );
    }
}

/// spec 015 FR12: loop iterations count as runs: `tests/jit/hot_loop.lean`'s `loop`, called once,
/// is compiled while it runs 10,000 iterations at the default threshold, and the loop finishes in
/// its native code with the output unchanged.
#[test]
fn jit_compiles_hot_loops() {
    let (outcome, text) = run_jit_logged("hot_loop.lean", 1024);
    assert_eq!(outcome, Outcome::Pass, "{text}");
    batch_of(&text, "loop");
}

/// spec 015 FR35: under `SLEAN_DEBUG=perf-map`, the program's process lists the code compiled for
/// `loop` in its perf map (`/tmp/perf-<pid>.map`), with the program's output unchanged.
#[test]
fn jit_lists_compiled_code_in_the_perf_map() {
    let start = std::time::SystemTime::now() - Duration::from_secs(1);
    let (outcome, text) =
        run_jit_logged_env("hot_loop.lean", 64, &[], &[("SLEAN_DEBUG", "perf-map")]);
    assert_eq!(outcome, Outcome::Pass, "{text}");
    batch_of(&text, "loop");
    // The program ran in a process of its own: its map is one written since the test started.
    let mut found = false;
    for e in std::fs::read_dir("/tmp").unwrap().flatten() {
        let name = e.file_name().to_string_lossy().into_owned();
        if !(name.starts_with("perf-") && name.ends_with(".map")) {
            continue;
        }
        let fresh = e
            .metadata()
            .and_then(|m| m.modified())
            .is_ok_and(|t| t >= start);
        let Ok(map) = std::fs::read_to_string(e.path()) else {
            continue;
        };
        let lists_loop = map.lines().any(|l| {
            let mut parts = l.splitn(3, ' ');
            let (Some(a), Some(n), Some(sym)) = (parts.next(), parts.next(), parts.next()) else {
                return false;
            };
            usize::from_str_radix(a, 16).is_ok()
                && usize::from_str_radix(n, 16).is_ok_and(|n| n > 0)
                && (sym == "[jit1] loop" || sym == "[jit2] loop")
        });
        if fresh && lists_loop {
            found = true;
            let _ = std::fs::remove_file(e.path());
        }
    }
    assert!(found, "no perf map lists loop:\n{text}");
}

/// spec 015 FR12: a constant runs once per interpreter and is never compiled, even when every
/// function is compiled at its first run (no batch without a function).
#[test]
fn jit_never_compiles_constants() {
    let (outcome, text) = run_jit_logged("hot_loop.lean", 1);
    assert_eq!(outcome, Outcome::Pass, "{text}");
    batch_of(&text, "loop");
    assert!(
        !text.lines().any(|l| l.ends_with(" 0 functions)")),
        "{text}"
    );
}

/// spec 015 FR12: code compiled quickly (the first tier) counts its runs and has its batch
/// compiled again with the thorough register allocator once it ran `jit-tier2` more times:
/// `loop`'s iterations in its quick code reach 1000 of its 10,000, and the program's output is
/// unchanged.
#[test]
fn jit_compiles_a_hot_quick_batch_again() {
    let (outcome, text) = run_jit_logged_with("hot_loop.lean", 64, &["jit-tier2=1000"]);
    assert_eq!(outcome, Outcome::Pass, "{text}");
    let first = batch_of(&text, "loop");
    let again = text
        .lines()
        .position(|l| l.starts_with("slean-ir jit: tier 2: loop ("))
        .unwrap_or_else(|| panic!("no second tier for loop:\n{text}"));
    assert!(again > first, "{text}");
    // One tier (`SLEAN_TUNE=jit-tier2=0`): compiled thoroughly at once, never again.
    let (outcome, text) = run_jit_logged_with("hot_loop.lean", 64, &["jit-tier2=0"]);
    assert_eq!(outcome, Outcome::Pass, "{text}");
    batch_of(&text, "loop");
    assert!(!text.contains("tier 2"), "{text}");
}

/// spec 015 FR12: two-tier code under threads: 48 tasks run the same mutually recursive functions
/// while their batches are compiled at their first run, published and compiled again after 3
/// more runs (`SLEAN_TUNE=jit-tier2=3`), all calling one another through entry slots; every run prints
/// the program's output (the null entry-slot race of Dec 13 killed Mathlib modules under load).
#[test]
fn jit_tiers_under_threads() {
    for _ in 0..12 {
        let (outcome, text) = run_jit_logged_with("tier_threads.lean", 1, &["jit-tier2=3"]);
        assert_eq!(outcome, Outcome::Pass, "{text}");
    }
}
