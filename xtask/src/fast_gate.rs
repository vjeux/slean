//! spec 004 FR2 / DEC-6: the merge gate's risk tiers and test selection. A change is tested
//! only where it is likely to break something (vjeux, Dec 12: "We should be testing things only
//! for changes that are risky and likely to break it. And only test the ones that are likely to
//! break."), within 5 minutes of build and test; the exhaustive suites run after landing.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const USAGE: &str = "  fast-gate [--write-costs [REPORT]]
      The merge gate's tier for this tree's changes against origin/main (spec 004 FR2: docs,
      tool, local subsystem or core). --write-costs writes engines/slean-oracle/data/
      lean-tests-costs.tsv (each test's slean wall time) from a full lean-tests report (default
      the work directory's lean-tests-latest.json), the costs the gate's selection reads.
";

/// Crates whose changes stay inside one subsystem: with the lean-tests they are likely to break
/// (directory prefixes or name fragments of the test ids).
pub const LOCAL: &[(&str, &[&str])] = &[
    ("slean-lake", &["tests/lake/", "tests/pkg/"]),
    ("slean-sat", &["bv_decide", "bv", "sat", "lrat"]),
    ("slean-sat-lean", &["bv_decide", "bv", "sat", "lrat"]),
    ("slean-cadical", &["bv_decide", "sat"]),
    ("slean-kernel", &["kernel", "defeq", "tests/elab_bench/"]),
    ("slean-olean", &["export", "ndjson"]),
    ("slean-snapshot", &["snapshot"]),
    ("slean-oracle", &[]),
    ("slean-test-env", &[]),
];

/// Crates whose changes reach everything (the object model, the runtime, the environment, the
/// elaborator's core, the generated glue): the whole fast gate.
pub const CORE: &[&str] = &[
    "slean-rt-core",
    "slean-rt",
    "lean-obj-macros",
    "slean-rt",
    "lean-obj",
    "lean-obj-macros",
    "slean-olean-abi",
    "slean-olean",
    "slean-lean",
    "slean-ir",
    "slean-cli",
    "lean-glue",
    "lean-types",
];

/// How much of the gate a change needs.
#[derive(Debug, PartialEq, Eq)]
pub enum Tier {
    /// Documentation only: spec-check and formatting, no build and no test.
    Docs,
    /// The xtask tool only: its unit tests.
    Tool,
    /// Subsystem crates only: those crates' unit tests and the lean-tests matching their
    /// subsystems.
    Local {
        crates: Vec<String>,
        keywords: Vec<String>,
    },
    /// A core or cross-cutting change (or a crate of no known subsystem): the whole fast gate.
    Core { crates: Vec<String> },
}

/// The crate a repository path belongs to (`crates/<name>/…`), or `xtask`.
fn crate_of(p: &str) -> Option<&str> {
    if let Some(rest) = crate::util::strip_crate_root(&p) {
        return rest.split('/').next();
    }
    if p.starts_with("xtask/") {
        return Some("xtask");
    }
    None
}

/// Whether `path` is glue every crate calling through it reaches: generated (`<crate>/src/gen/…`),
/// a crate's module-initializer table (`<crate>/src/module_init.rs`, spec 016, which replaced
/// the generated exports), or one of the generators.
pub fn is_generated_glue(path: &str) -> bool {
    path.contains("/src/gen/")
        || path.ends_with("/src/module_init.rs")
        || GLUE_GENERATORS.contains(&path)
}

/// The xtask sources that write the crates' generated glue.
pub const GLUE_GENERATORS: &[&str] = &["xtask/src/abi_gen.rs"];

/// The tier of a change from the paths it touches.
pub fn tier(changed: &[String]) -> Tier {
    let changed: Vec<&str> = changed
        .iter()
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .collect();
    if changed.iter().all(|p| crate::lander::is_doc_path(p)) {
        return Tier::Docs;
    }
    let code: Vec<&str> = changed
        .iter()
        .copied()
        .filter(|p| !crate::lander::is_doc_path(p))
        .collect();
    let mut crates: BTreeSet<String> = BTreeSet::new();
    let mut outside = false;
    for p in &code {
        match crate_of(p) {
            Some(c) => {
                crates.insert(c.to_string());
            }
            // Workspace files (Cargo.lock, .cargo, lean-patches, tests): everything.
            None => outside = true,
        }
    }
    let crates_v: Vec<String> = crates.iter().cloned().collect();
    if outside {
        return Tier::Core { crates: crates_v };
    }
    // spec 004 FR2: generated glue and its generator reach every crate that calls through it, so
    // they take the whole fast gate, slean-tests included (the coordinator, Dec 14: f4fe7a36
    // changed abi_gen.rs and the crates' gen/exports.rs, ran only the touched crates' tests, and
    // broke three slean-tests in six lanes' gates).
    if code.iter().any(|p| is_generated_glue(p)) {
        return Tier::Core { crates: crates_v };
    }
    if crates.len() == 1 && crates.contains("xtask") {
        return Tier::Tool;
    }
    let mut keywords: BTreeSet<String> = BTreeSet::new();
    if crates.iter().any(|c| CORE.contains(&c.as_str())) {
        return Tier::Core { crates: crates_v };
    }
    for c in crates.iter().filter(|c| *c != "xtask") {
        match LOCAL.iter().find(|(name, _)| name == c) {
            Some((_, kws)) => keywords.extend(kws.iter().map(|k| k.to_string())),
            None => return Tier::Core { crates: crates_v },
        }
    }
    Tier::Local {
        crates: crates_v,
        keywords: keywords.into_iter().collect(),
    }
}

/// The subsystems the stratified smoke covers (name fragments of the test ids), each with its
/// fastest tests.
pub const SUBSYSTEMS: &[&str] = &[
    "elab",
    "meta",
    "simp",
    "grind",
    "tactic",
    "compile",
    "lake",
    "parse",
    "server",
    "plugin",
    "pp",
    "induct",
    "match",
    "structure",
    "deriving",
    "do",
    "omega",
    "decide",
    "bv",
];

/// The tests' costs (`id<TAB>seconds` per line, from the last full run).
pub fn read_costs(text: &str) -> BTreeMap<String, f64> {
    text.lines()
        .filter_map(|l| {
            let (id, s) = l.split_once('\t')?;
            Some((id.to_string(), s.trim().parse().ok()?))
        })
        .collect()
}

/// The `n` cheapest tests matching `pred`, cheapest first (ties by id).
fn cheapest(costs: &BTreeMap<String, f64>, n: usize, pred: impl Fn(&str) -> bool) -> Vec<String> {
    let mut v: Vec<(&String, f64)> = costs
        .iter()
        .filter(|(id, _)| pred(id))
        .map(|(id, s)| (id, *s))
        .collect();
    v.sort_by(|a, b| a.1.total_cmp(&b.1).then(a.0.cmp(b.0)));
    v.into_iter().take(n).map(|(id, _)| id.clone()).collect()
}

/// The directory group of a test id (`tests/elab`, `doc/examples`, …).
fn group(id: &str) -> String {
    let mut it = id.splitn(3, '/');
    match (it.next(), it.next()) {
        (Some(a), Some(b)) => format!("{a}/{b}"),
        _ => id.to_string(),
    }
}

/// The stratified smoke: the `per_group` cheapest tests of every directory group and the
/// `per_subsystem` cheapest of every subsystem.
pub fn stratified(
    costs: &BTreeMap<String, f64>,
    per_group: usize,
    per_subsystem: usize,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let groups: BTreeSet<String> = costs.keys().map(|id| group(id)).collect();
    for g in &groups {
        out.extend(cheapest(costs, per_group, |id| group(id) == *g));
    }
    for s in SUBSYSTEMS {
        out.extend(cheapest(costs, per_subsystem, |id| {
            id.rsplit('/').next().unwrap_or(id).contains(s)
        }));
    }
    out
}

/// The tests matching a local change's subsystems: up to `per_keyword` cheapest for each
/// keyword (a directory prefix ending in `/`, else a fragment of the file name).
pub fn subsystem_tests(
    costs: &BTreeMap<String, f64>,
    keywords: &[String],
    per_keyword: usize,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for k in keywords {
        out.extend(cheapest(costs, per_keyword, |id| {
            if k.ends_with('/') {
                id.starts_with(k.as_str())
            } else {
                id.rsplit('/').next().unwrap_or(id).contains(k.as_str())
            }
        }));
    }
    out
}

/// Crates whose lib tests don't link on main, with why: the fast gate skips their unit tests
/// (a change can't be held for main's breakage) until their owners fix them; remove a line with
/// its fix (compiler-ir, Dec 12: rust-lld leaves lean_nat_big_* and lean_io_eprintln undefined,
/// since slean-rt-core's `abi` dev-dependency feature doesn't carry them).
pub const UNIT_TESTS_UNLINKED: &[(&str, &str)] = &[];

/// Crates whose lib tests link only with features, and those features: slean-rt-core's out-of-line
/// functions are imports without `abi` (its C ABI), which only a binary linking a runtime defines
/// (`lean_alloc_object`, `lean_mk_string_unchecked`, ...).
pub const UNIT_TEST_FEATURES: &[(&str, &str)] = &[
    ("slean-rt-core", "abi"),
    // its lib tests (the AOT library's among them) link Lean's runtime
    ("slean-driver", "slean-runtime"),
    // tests/unit links the runtime as slean's binary does
    ("slean-lean", "test-runtime"),
];

/// spec 004 FR34: crates whose library has no unit-test target, and the integration test that holds
/// their unit tests, which the gate runs instead of `--lib`.
pub const UNIT_TEST_TARGETS: &[(&str, &str)] = &[("slean-lean", "unit")];

/// spec 004 FR2: the unit tests of the touched crates (`cargo test -p … --lib`; xtask with its own
/// profile).
/// spec 004 FR2: the touched crates' unit tests, one `cargo test --lib` per crate, in the default
/// test profile (the one agents' own `cargo test -p` runs keep built: a gate-profile test build
/// shares nothing with the toolchain's, 315 s cold). One invocation per crate, because cargo
/// unifies the features of the crates one invocation names (IR, Dec 15: slean-driver with
/// slean-ir turned on slean-ir's capi feature, whose lib tests then failed to link
/// `lean_decl_get_sorry_dep`); the crates whose lib tests don't link on main are left out.
pub fn lib_test_runs(crates: &[&String]) -> Vec<Vec<String>> {
    crates
        .iter()
        .filter(|c| !UNIT_TESTS_UNLINKED.iter().any(|(n, _)| *n == c.as_str()))
        .map(|c| {
            let mut run = match UNIT_TEST_TARGETS.iter().find(|(n, _)| *n == c.as_str()) {
                Some((_, t)) => vec![
                    "test".into(),
                    "-p".into(),
                    c.to_string(),
                    "--test".into(),
                    t.to_string(),
                ],
                None => vec!["test".into(), "--lib".into(), "-p".into(), c.to_string()],
            };
            if let Some((_, f)) = UNIT_TEST_FEATURES.iter().find(|(n, _)| *n == c.as_str()) {
                run.extend(["--features".into(), f.to_string()]);
            }
            run
        })
        .collect()
}

/// Whether a crate has a library target, from its manifest (`None`: not found under `crates/`,
/// whose lib tests run as before) and whether it has `src/lib.rs`.
fn has_lib_target(manifest: Option<&str>, lib_rs: bool) -> bool {
    match manifest {
        None => true,
        Some(m) => lib_rs || m.lines().any(|l| l.trim() == "[lib]"),
    }
}

pub fn crate_tests(crates: &[String]) -> Result<(), String> {
    let root = crate::util::repo_root();
    let (tool, rest): (Vec<&String>, Vec<&String>) = crates.iter().partition(|c| *c == "xtask");
    let mut runs: Vec<Vec<String>> = vec![];
    if !tool.is_empty() {
        runs.push(vec![
            "test".into(),
            "--profile".into(),
            "xtask".into(),
            "-p".into(),
            "xtask".into(),
        ]);
    }
    for c in &rest {
        if let Some((_, why)) = UNIT_TESTS_UNLINKED.iter().find(|(n, _)| n == c) {
            println!("gate unit tests: {c} skipped: its lib tests don't link on main ({why})");
        }
    }
    // A crate with no library target (slean-cli, the `slean` binary) has no lib tests: `cargo
    // test --lib` refuses it.
    let rest: Vec<&String> = rest
        .into_iter()
        .filter(|c| {
            let dir = crate::util::crate_dir(&root, c.as_str());
            // spec 006 FR11: a crate the commits delete (merged into another) has no tests left.
            if !dir.join("Cargo.toml").is_file() {
                println!("gate unit tests: {c} skipped: the crate is gone");
                return false;
            }
            let manifest = std::fs::read_to_string(dir.join("Cargo.toml")).ok();
            let lib = has_lib_target(manifest.as_deref(), dir.join("src/lib.rs").is_file());
            if !lib {
                println!("gate unit tests: {c} skipped: no library target");
            }
            lib
        })
        .collect();
    runs.extend(lib_test_runs(&rest));
    runs.extend(soundness_runs(crates));
    for a in runs {
        let t = std::time::Instant::now();
        let st = std::process::Command::new("cargo")
            .args(&a)
            .current_dir(&root)
            .status()
            .map_err(|e| format!("cargo {}: {e}", a.join(" ")))?;
        println!(
            "gate unit tests: cargo {} ({} s)",
            a.join(" "),
            t.elapsed().as_secs()
        );
        if !st.success() {
            return Err(format!("unit tests failed: cargo {}", a.join(" ")));
        }
    }
    Ok(())
}

/// spec 004 FR2: the kernel's adversarial soundness suites (`(triggers, package, test target)`):
/// a change to any trigger crate runs the suite, an integration test the `--lib` unit tests skip
/// (the coordinator, Dec 14: gruszka's `bad_*` exports, 11 false accepts on main, in
/// slean-kcheck's `builtins`). A kernel suite in a new test file joins this list.
pub const SOUNDNESS_SUITES: &[(&[&str], &str, &str)] = &[
    (
        &["slean-kernel", "slean-kernel-lean", "slean-kernel"],
        "slean-kernel",
        "builtins",
    ),
    // The kernel soundness audit's reproducers (Dec 14, spec 014 FR20).
    (
        &["slean-kernel", "slean-kernel-lean", "slean-kernel"],
        "slean-kernel",
        "soundness",
    ),
];

/// The `cargo` runs of the soundness suites a change to `crates` triggers.
pub fn soundness_runs(crates: &[String]) -> Vec<Vec<String>> {
    SOUNDNESS_SUITES
        .iter()
        .filter(|(triggers, _, _)| crates.iter().any(|c| triggers.contains(&c.as_str())))
        .map(|(_, pkg, target)| {
            ["test", "-p", pkg, "--test", target]
                .iter()
                .map(|s| s.to_string())
                .collect()
        })
        .collect()
}

/// The committed costs file (from the last full run: `cargo xtask fast-gate --write-costs`).
pub const COSTS_FILE: &str = "engines/slean-oracle/data/lean-tests-costs.tsv";

/// Directory-group and subsystem sizes of the core tier's stratified smoke.
pub const PER_GROUP: usize = 20;
pub const PER_SUBSYSTEM: usize = 12;
/// Tests per keyword of a local change's subsystems.
pub const PER_KEYWORD: usize = 40;

/// The lean-tests a tier runs and a description.
pub fn selection(t: &Tier, costs: &BTreeMap<String, f64>) -> (BTreeSet<String>, String) {
    match t {
        Tier::Docs | Tier::Tool => (BTreeSet::new(), "no lean-tests".to_string()),
        Tier::Local { crates, keywords } => (
            subsystem_tests(costs, keywords, PER_KEYWORD),
            format!(
                "the lean-tests of {} ({})",
                crates.join(", "),
                keywords.join(", ")
            ),
        ),
        Tier::Core { crates } => (
            stratified(costs, PER_GROUP, PER_SUBSYSTEM),
            format!(
                "the stratified smoke for a core change ({})",
                if crates.is_empty() {
                    "workspace files".to_string()
                } else {
                    crates.join(", ")
                }
            ),
        ),
    }
}

/// The paths a gated tree changes against `base`: its commits and its uncommitted edits.
pub fn changed_paths(root: &Path, base: &str) -> Vec<String> {
    let run = |args: &[&str]| {
        std::process::Command::new("git")
            .args(crate::push::both_names(args))
            .current_dir(root)
            .output()
            .map(|o| String::from_utf8_lossy(&o.stdout).to_string())
            .unwrap_or_default()
    };
    let mut out: BTreeSet<String> = BTreeSet::new();
    for t in [
        run(&["diff", "--name-only", &format!("{base}...HEAD")]),
        run(&["diff", "--name-only", "HEAD"]),
    ] {
        out.extend(t.lines().map(str::to_string).filter(|l| !l.is_empty()));
    }
    out.into_iter().collect()
}

/// `cargo xtask fast-gate --write-costs [REPORT]`: the costs file from a full lean-tests report
/// (default the work directory's lean-tests-latest.json): each item's slean wall time.
pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    if !args.iter().any(|a| a == "--write-costs") {
        let root = crate::util::repo_root();
        let changed = changed_paths(&root, "origin/main");
        let t = tier(&changed);
        println!("fast-gate: {} changed path(s): {t:?}", changed.len());
        let costs = read_costs(&std::fs::read_to_string(root.join(COSTS_FILE)).unwrap_or_default());
        let (sel, what) = selection(&t, &costs);
        let secs: f64 = sel.iter().filter_map(|id| costs.get(id)).sum();
        println!(
            "fast-gate: {what}: {} lean-tests, {secs:.0} s of slean time ({:.0} s at 28 jobs)",
            sel.len(),
            secs / 28.0
        );
        return Ok(());
    }
    let report = args
        .iter()
        .find(|a| !a.starts_with("--"))
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| {
            crate::oracle::work_dir(None)
                .join("reports")
                .join("lean-tests-latest.json")
        });
    let text =
        std::fs::read_to_string(&report).map_err(|e| format!("{}: {e}", report.display()))?;
    let v: serde_json::Value =
        serde_json::from_str(&text).map_err(|e| format!("{}: {e}", report.display()))?;
    let items = v["results"]
        .as_array()
        .ok_or_else(|| format!("{}: no results", report.display()))?;
    if items.len() < 4000 {
        return Err(format!(
            "{}: {} items, not a full lean-tests run",
            report.display(),
            items.len()
        ));
    }
    let mut out = String::new();
    for x in items {
        if let (Some(id), Some(w)) = (x["id"].as_str(), x["slean_usage"]["wall_s"].as_f64()) {
            out.push_str(&format!("{id}\t{w:.3}\n"));
        }
    }
    let path = crate::util::repo_root().join(COSTS_FILE);
    std::fs::write(&path, &out).map_err(|e| format!("{}: {e}", path.display()))?;
    println!(
        "fast-gate: {} test costs written to {COSTS_FILE}",
        out.lines().count()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(xs: &[&str]) -> Vec<String> {
        xs.iter().map(|s| s.to_string()).collect()
    }

    /// spec 004 FR2: a kernel change runs the kernel's adversarial soundness suite, an
    /// integration test of slean-kcheck the unit tests skip (positive control: a grind change does
    /// not).
    #[test]
    fn kernel_changes_run_the_soundness_suites() {
        assert_eq!(
            soundness_runs(&v(&["slean-kernel"])),
            [
                v(&["test", "-p", "slean-kernel", "--test", "builtins"]),
                v(&["test", "-p", "slean-kernel", "--test", "soundness"])
            ]
        );
        assert!(soundness_runs(&v(&["slean-lean"])).is_empty());
    }

    /// spec 004 FR2: a touched crate without a library target (a binary's, like slean-cli) runs no
    /// lib tests, which `cargo test --lib` would refuse; a crate with `src/lib.rs` or a `[lib]`
    /// section does, and so does one whose manifest is not found under `crates/`.
    #[test]
    fn a_crate_without_a_library_target_runs_no_lib_tests() {
        let bin_only = "[package]\nname = \"slean-cli\"\n\n[[bin]]\nname = \"slean\"\n";
        assert!(!has_lib_target(Some(bin_only), false));
        assert!(has_lib_target(Some(bin_only), true));
        assert!(has_lib_target(
            Some("[package]\nname = \"x\"\n\n[lib]\npath = \"x.rs\"\n"),
            false
        ));
        assert!(has_lib_target(None, false));
    }

    /// spec 004 FR2: the touched crates' unit tests run one crate per cargo invocation, so no
    /// crate's features change another's build (positive control: one crate is one run); a crate
    /// whose lib tests link only with features (slean-rt-core's `abi`, slean-driver's
    /// `slean-runtime`) runs with them.
    #[test]
    fn each_crates_unit_tests_run_alone() {
        let (a, b) = ("slean-pack".to_string(), "slean-ir".to_string());
        assert_eq!(
            lib_test_runs(&[&a, &b]),
            [
                v(&["test", "--lib", "-p", "slean-pack"]),
                v(&["test", "--lib", "-p", "slean-ir"])
            ]
        );
        assert_eq!(
            lib_test_runs(&[&a]),
            [v(&["test", "--lib", "-p", "slean-pack"])]
        );
        let driver = "slean-driver".to_string();
        assert_eq!(
            lib_test_runs(&[&driver]),
            [v(&[
                "test",
                "--lib",
                "-p",
                "slean-driver",
                "--features",
                "slean-runtime"
            ])]
        );
        let rt = "slean-rt-core".to_string();
        assert_eq!(
            lib_test_runs(&[&rt]),
            [v(&[
                "test",
                "--lib",
                "-p",
                "slean-rt-core",
                "--features",
                "abi"
            ])]
        );
    }

    /// spec 004 FR34: slean-lean's unit tests are its integration test `unit` (its library has
    /// no unit-test target), run with the runtime feature they link with.
    #[test]
    fn the_lean_crate_s_unit_tests_run_as_its_unit_target() {
        let lean = "slean-lean".to_string();
        assert_eq!(
            lib_test_runs(&[&lean]),
            [v(&[
                "test",
                "-p",
                "slean-lean",
                "--test",
                "unit",
                "--features",
                "test-runtime"
            ])]
        );
    }

    /// spec 004 FR2: generated glue (`<crate>/src/gen/…`) and its generator (abi_gen.rs) take the
    /// whole fast gate, slean-tests included, even in a subsystem crate (positive control: the
    /// same crate's own source stays local).
    #[test]
    fn generated_glue_takes_the_whole_gate() {
        assert!(matches!(
            tier(&v(&["xtask/src/abi_gen.rs"])),
            Tier::Core { .. }
        ));
        assert!(matches!(
            tier(&v(&["ports/slean-lean/src/gen/lean_globals.rs"])),
            Tier::Core { .. }
        ));
        assert!(matches!(
            tier(&v(&["ports/slean-lean/src/module_init.rs"])),
            Tier::Core { .. }
        ));
        assert!(matches!(
            tier(&v(&["engines/slean-sat/src/core.rs"])),
            Tier::Local { .. }
        ));
    }

    /// spec 004 FR2: documentation needs no build; xtask alone its own tests; subsystem crates
    /// their subsystems' tests; a core crate, a crate of no known subsystem or a workspace file
    /// the whole fast gate.
    #[test]
    fn changes_are_tested_by_their_risk() {
        assert_eq!(
            tier(&v(&[
                "specs/004-gates-and-benchmarks/spec.md",
                "perf/OPPORTUNITIES.md"
            ])),
            Tier::Docs
        );
        // A gate's ceiling raised is no documentation.
        assert_ne!(tier(&v(&["perf/startup-gate.txt"])), Tier::Docs);
        assert_eq!(tier(&v(&["xtask/src/oracle.rs"])), Tier::Tool);
        match tier(&v(&["engines/slean-sat/src/a.rs", "specs/x.md"])) {
            Tier::Local { crates, keywords } => {
                assert_eq!(crates, v(&["slean-sat"]));
                assert_eq!(keywords, v(&["bv", "bv_decide", "lrat", "sat"]));
            }
            t => panic!("{t:?}"),
        }
        assert!(matches!(
            tier(&v(&[
                "engines/slean-sat/src/a.rs",
                "ports/slean-lean/src/env/b.rs"
            ])),
            Tier::Core { .. }
        ));
        assert!(matches!(
            tier(&v(&["ports/slean-lean/src/tactic/a.rs"])),
            Tier::Core { .. }
        ));
        assert!(matches!(tier(&v(&["Cargo.lock"])), Tier::Core { .. }));
    }

    /// spec 004 FR2: the stratified smoke takes the cheapest tests of each directory group and
    /// subsystem; a subsystem's tests match its directory or name fragment.
    #[test]
    fn the_smoke_takes_the_cheapest_tests_of_each_stratum() {
        let costs = read_costs(
            "tests/elab/a_grind.lean\t1.0\ntests/elab/b.lean\t0.5\ntests/elab/c_grind.lean\t3.0\ntests/lake/x\t2.0\ntests/lake/y\t9.0\n",
        );
        let s = stratified(&costs, 1, 1);
        assert!(s.contains("tests/elab/b.lean"), "{s:?}");
        assert!(s.contains("tests/lake/x"), "{s:?}");
        assert!(s.contains("tests/elab/a_grind.lean"), "{s:?}");
        assert!(!s.contains("tests/lake/y"), "{s:?}");
        let g = subsystem_tests(&costs, &v(&["grind", "tests/lake/"]), 5);
        assert_eq!(
            g,
            [
                "tests/elab/a_grind.lean",
                "tests/elab/c_grind.lean",
                "tests/lake/x",
                "tests/lake/y"
            ]
            .iter()
            .map(|s| s.to_string())
            .collect()
        );
    }
}

#[cfg(test)]
mod unlinked_tests {
    /// spec 004 FR2: the crates whose lib tests don't link on main are named with a reason, and
    /// only crates of the workspace (positive control: a listed crate exists).
    #[test]
    fn unit_tests_skipped_for_main_are_real_crates_with_reasons() {
        let root = crate::util::repo_root();
        for (c, why) in super::UNIT_TESTS_UNLINKED {
            assert!(crate::util::crate_dir(&root, c).is_dir(), "{c}");
            assert!(!why.is_empty());
        }
    }
}
