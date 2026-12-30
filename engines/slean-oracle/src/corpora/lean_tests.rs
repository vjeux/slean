//! Lean v4.36.0's own test suite (`tests/` of the lean4 repository at tag `v4.36.0`), run by
//! its own scripts, the way its `tests/CMakeLists.txt` registers them with CTest:
//!
//! - test piles, one test per file: `doc/examples`, `compile`, `compile_bench`, `docparse`,
//!   `elab`, `elab_bench`, `elab_fail`, `misc`, `server`, `server_interactive`;
//! - test directories: `doc/examples/compiler`, every directory of `misc_dir` and `pkg`;
//! - Lake's tests: every `test.sh` under `tests/lake/examples` and `tests/lake/tests`, except
//!   those CMake leaves out (bootstrap, toolchain, online).
//!
//! Like CMake, the files listed as flaky in `tests/CMakeLists.txt` and those with a
//! `.no_test` file are left out, and tests with a `.serial` file run alone.
//!
//! Each test runs twice, in two copies of the tree: with the reference toolchain first on
//! `PATH`, then with a toolchain whose `lean` is slean (see `corpus::slean_toolchain`). A
//! test passes for slean when Lean's own script accepts slean's output.

use super::{Corpus, Options, Prepared, ScriptTree};
use crate::corpus::{Ctx, Item, ScriptKind, ScriptTask, Task};
use crate::{as_named, fetch};
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const URL: &str = "https://github.com/leanprover/lean4";
/// The release's commit: the stock toolchain's own.
pub use slean_base::lean_release::GITHASH as REV;
/// Tag `v4.33.1` (spec 036 FR5 Layer 3 Milestone 3).
pub const REV_4_33: &str = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
/// Tag `v4.34.1` (spec 036 FR5 Layer 3 Milestone 3).
pub const REV_4_34: &str = "5045d0056413266e57c625dcd7c365b10e377c52";
/// Tag `v4.35.0` (spec 036 FR5 Layer 3 Milestone 1).
pub const REV_4_35: &str = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc";
/// Tag `v4.37.0` (spec 036 FR5 Layer 3 Milestone 2).
pub const REV_4_37: &str = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d";

const TEST_TIMEOUT: Duration = Duration::from_secs(1800);

/// Test piles: directory (relative to the lean4 checkout), file extension, and files left out
/// by `tests/CMakeLists.txt` (flaky).
const PILES: &[(&str, &str, &[&str])] = &[
    ("doc/examples", "lean", &[]),
    ("tests/compile", "lean", &[]),
    ("tests/compile_bench", "lean", &[]),
    ("tests/docparse", "txt", &[]),
    (
        "tests/elab",
        "lean",
        &["async_select_channel.lean", "sync_mutex.lean"],
    ),
    ("tests/elab_bench", "lean", &[]),
    ("tests/elab_fail", "lean", &[]),
    ("tests/misc", "sh", &[]),
    ("tests/server", "lean", &[]),
    ("tests/server_interactive", "lean", &[]),
];

/// Whether Lean's tests that are a file each lie in the directory `dir`.
#[cfg(test)]
pub fn is_a_pile(dir: &str) -> bool {
    PILES.iter().any(|(pile, ..)| *pile == dir)
}

/// Directories of test directories, and those left out by `tests/CMakeLists.txt`.
const DIRS_OF_DIRS: &[(&str, &[&str])] = &[
    ("tests/misc_dir", &[]),
    ("tests/pkg", &["signal", "test_extern", "user_ext"]),
];

/// Single test directories (the benchmarks registered with `add_test_dir` have no
/// `run_test.sh`).
const DIRS: &[&str] = &["doc/examples/compiler"];

/// A test of Lean's that slean refuses on purpose, for what its files leave out (`data/differences.txt` has it), and that runs once more
/// with that said: a copy of its directory beside it, with other lines in some of its files, without those that slean refuses whatever they
/// say, and everything else, what it expects among it, as it is.
struct SaysSo {
    dir: &'static str,
    copy: &'static str,
    /// A file, a line that it has once, and what stands there in the copy.
    lines: &'static [(&'static str, &'static str, &'static str)],
    /// The files that aren't in the copy.
    without: &'static [&'static str],
}

const SAYS_SO: &[SaysSo] = &[SaysSo {
    // Two of its files add a constant without a check, and don't ask for that. A third one puts another constant in the place of one of its
    // imports', and nothing asks for that (spec 014 FR105).
    dir: "tests/pkg/leanchecker",
    copy: "tests/pkg/leanchecker_that_asks_for_no_check",
    lines: &[
        (
            "LeanCheckerTests/AddFalse.lean",
            "open Lean in",
            "set_option debug.skipKernelTC true in\nopen Lean in",
        ),
        (
            "LeanCheckerTests/AddFalseConstructor.lean",
            "set_option Elab.async false",
            "set_option Elab.async false\nset_option debug.skipKernelTC true",
        ),
    ],
    without: &[
        "LeanCheckerTests/ReplaceAxiom.lean",
        "LeanCheckerTests/ReplaceAxiom.lean.out.expected",
    ],
}];

impl SaysSo {
    /// Writes the copy in the tests' tree at `root`.
    fn write(&self, root: &Path) -> Result<(), String> {
        let (from, to) = (root.join(self.dir), root.join(self.copy));
        fetch::remove_tree(&to)?;
        fetch::copy_tree(&from, &to, &[".lake"])?;
        for (file, line, there) in self.lines {
            let path = to.join(file);
            let failed = |e| format!("{}: {e}", path.display());
            let text = std::fs::read_to_string(&path).map_err(failed)?;
            if text.lines().filter(|l| l == line).count() != 1 {
                return Err(format!("{}: `{line}` isn't one line of it", path.display()));
            }
            let is = |l: &str| if l == *line { *there } else { l }.to_string() + "\n";
            let text: String = text.lines().map(is).collect();
            std::fs::write(&path, text).map_err(failed)?;
        }
        for file in self.without {
            let path = to.join(file);
            std::fs::remove_file(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        }
        Ok(())
    }
}

/// A test that gives something a time by the clock, which a full machine or a build with AddressSanitizer can need more of without
/// anybody's fault: what its file has, how often, and what both sides run in its place.
pub struct MoreTime {
    file: &'static str,
    pub has: &'static str,
    times: usize,
    pub given: &'static str,
}

const MORE_TIME: &[MoreTime] = &[
    // Each request to its server has 2 s. With AddressSanitizer the first one takes 2.04 to 2.08 s; it takes 0.12 s with slean's release,
    // and 0.01 with stock Lean (Dec 25 2026, 4.34.1).
    MoreTime {
        file: "tests/elab/async_http_hang_regressions.lean",
        has: "  let ticks := (timeoutMs + 9) / 10\n",
        times: 1,
        given: "  let ticks := (10 * timeoutMs + 9) / 10\n",
    },
    // `bv_decide` gives its solver 10 s. With AddressSanitizer this file's second theorem needs more; the whole file takes 4 s with
    // slean's release, and 4.5 with stock Lean (Dec 25 2026, 4.37.0).
    MoreTime {
        file: "tests/elab_bench/bv_decide_realworld.lean",
        has: "  bv_decide\n",
        times: 2,
        given: "  bv_decide (timeout := 300)\n",
    },
    // The same, for its one theorem: with AddressSanitizer the file took 10.8 s on one machine and was right each time, 12.7 to 15 s on another
    // and was wrong once in three. It takes 3.4 to 5.3 s with slean's release, and 4.8 to 7.3 with stock Lean (Dec 25 2026, 4.36.0 and 4.34.1).
    MoreTime {
        file: "tests/elab_bench/bv_decide_mul.lean",
        has: "  bv_decide\n",
        times: 1,
        given: "  bv_decide (timeout := 300)\n",
    },
    // The same, for the one theorem that it solves: with AddressSanitizer the file takes 10.1 s by itself, and was wrong in 3 of 4 runs with a
    // busy loop or more for each processor beside it, and in two whole runs. It takes 2.2 s with slean's release, and 2.4 with stock Lean
    // (Dec 27 2026, 4.37.0).
    MoreTime {
        file: "tests/elab_bench/bv_stress_replicate.lean",
        has: "  bv_decide\n",
        times: 1,
        given: "  bv_decide (timeout := 300)\n",
    },
];

/// Whether the test at `path` asks Lean's server for the tokens of a whole file. That one answers after three seconds with those of the commands that
/// are done by then (`handleSemanticTokensFull`), which stands in Lean and not in the test. On a full machine, and with AddressSanitizer, that's none:
/// one such test was wrong in a whole run, never by itself, and in 5 of 5 runs with a busy loop for each processor beside it (Dec 27 2026, 4.37.0). So
/// they run by themselves, as those with a `.serial` file.
fn asks_by_the_clock(path: &Path) -> bool {
    std::fs::read_to_string(path).is_ok_and(|t| t.contains("textDocument/semanticTokens/full"))
}

/// What [`MORE_TIME`] has for `file`, a path in the tests' tree.
pub fn more_time(file: &Path) -> impl Iterator<Item = &'static MoreTime> {
    MORE_TIME.iter().filter(move |m| Path::new(m.file) == file)
}

/// spec 040 FR2: writes the tests of [`MORE_TIME`] in `tree`, a side's copy of the tests, with their longer times. (Another version's tree
/// may not have one of them. One that has other lines now is looked at again.)
pub fn give_time(tree: &Path) -> Result<(), String> {
    for m in MORE_TIME {
        let path = tree.join(m.file);
        let text = match std::fs::read_to_string(&path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            text => text.map_err(|e| format!("{}: {e}", path.display()))?,
        };
        let there = text.matches(m.has).count();
        if there != m.times {
            return Err(format!(
                "{}: {:?} is there {there} times, and not {}: look again at what this test waits for (MORE_TIME)",
                path.display(),
                m.has,
                m.times
            ));
        }
        std::fs::write(&path, text.replace(m.has, m.given))
            .map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(())
}

pub struct LeanTests;

/// Lean v4.33.1's upstream test suite (spec 036 FR5 Layer 3 Milestone 3).
pub struct LeanTestsV4_33;

/// Every 15th test of Lean v4.33.1's upstream test suite.
pub struct LeanTestsSmokeV4_33;

/// Lean v4.34.1's upstream test suite (spec 036 FR5 Layer 3 Milestone 3).
pub struct LeanTestsV4_34;

/// Every 15th test of Lean v4.34.1's upstream test suite.
pub struct LeanTestsSmokeV4_34;

/// Lean v4.35.0's upstream test suite (spec 036 FR5 Layer 3 Milestone 1).
pub struct LeanTestsV4_35;

/// Every 15th test of Lean v4.35.0's upstream test suite.
pub struct LeanTestsSmokeV4_35;

/// Lean v4.37.0's upstream test suite (spec 036 FR5 Layer 3 Milestone 2).
pub struct LeanTestsV4_37;

/// Every 15th test of Lean v4.37.0's upstream test suite.
pub struct LeanTestsSmokeV4_37;

/// A quick subset of [`LeanTests`] for porters: every 15th test in id order (about 300, from
/// every directory), so that a check of a batch of ports takes minutes; the full suite stays the
/// landing bar.
pub struct LeanTestsSmoke;

/// Every `SMOKE_STRIDE`-th test is in the smoke subset.
pub const SMOKE_STRIDE: usize = 15;

fn prepare_smoke(base: &dyn Corpus, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
    // The stride applies to the whole suite, before the user's filters.
    let all = Options {
        filter: vec![],
        exclude: vec![],
        ..opts.clone()
    };
    let mut p = base.prepare(ctx, &all)?;
    p.items.sort_by(|a, b| a.id.cmp(&b.id));
    let total = p.items.len();
    p.items = p
        .items
        .into_iter()
        .enumerate()
        .filter(|(i, _)| i % SMOKE_STRIDE == 0)
        .map(|(_, it)| it)
        .filter(|it| opts.selects(&it.id))
        .collect();
    p.notes.push(format!(
        "smoke subset: every {SMOKE_STRIDE}th of the suite's {total} tests ({} here); `{}` is the full suite",
        p.items.len(),
        base.name()
    ));
    Ok(p)
}

impl Corpus for LeanTestsSmoke {
    fn name(&self) -> &'static str {
        "lean-tests-smoke"
    }

    fn description(&self) -> &'static str {
        "every 15th test of Lean's test suite (about 300, every area): minutes, for porters"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        prepare_smoke(&LeanTests, ctx, opts)
    }
}

impl Corpus for LeanTestsSmokeV4_33 {
    fn name(&self) -> &'static str {
        "lean-tests-smoke-4.33"
    }

    fn description(&self) -> &'static str {
        "every 15th test of Lean v4.33.1's test suite (spec 036 FR5 Layer 3)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        prepare_smoke(&LeanTestsV4_33, ctx, opts)
    }
}

impl Corpus for LeanTestsV4_33 {
    fn name(&self) -> &'static str {
        "lean-tests-4.33"
    }

    fn description(&self) -> &'static str {
        "Lean v4.33.1's own test suite, run by its own scripts (spec 036 FR5 Layer 3)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        prepare_rev(ctx, opts, "lean4-4.33", REV_4_33)
    }
}

impl Corpus for LeanTestsSmokeV4_34 {
    fn name(&self) -> &'static str {
        "lean-tests-smoke-4.34"
    }

    fn description(&self) -> &'static str {
        "every 15th test of Lean v4.34.1's test suite (spec 036 FR5 Layer 3)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        prepare_smoke(&LeanTestsV4_34, ctx, opts)
    }
}

impl Corpus for LeanTestsV4_34 {
    fn name(&self) -> &'static str {
        "lean-tests-4.34"
    }

    fn description(&self) -> &'static str {
        "Lean v4.34.1's own test suite, run by its own scripts (spec 036 FR5 Layer 3)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        prepare_rev(ctx, opts, "lean4-4.34", REV_4_34)
    }
}

impl Corpus for LeanTestsSmokeV4_35 {
    fn name(&self) -> &'static str {
        "lean-tests-smoke-4.35"
    }

    fn description(&self) -> &'static str {
        "every 15th test of Lean v4.35.0's test suite (spec 036 FR5 Layer 3)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        prepare_smoke(&LeanTestsV4_35, ctx, opts)
    }
}

impl Corpus for LeanTestsV4_35 {
    fn name(&self) -> &'static str {
        "lean-tests-4.35"
    }

    fn description(&self) -> &'static str {
        "Lean v4.35.0's own test suite, run by its own scripts (spec 036 FR5 Layer 3)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        prepare_rev(ctx, opts, "lean4-4.35", REV_4_35)
    }
}

impl Corpus for LeanTestsSmokeV4_37 {
    fn name(&self) -> &'static str {
        "lean-tests-smoke-4.37"
    }

    fn description(&self) -> &'static str {
        "every 15th test of Lean v4.37.0's test suite (spec 036 FR5 Layer 3)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        prepare_smoke(&LeanTestsV4_37, ctx, opts)
    }
}

impl Corpus for LeanTestsV4_37 {
    fn name(&self) -> &'static str {
        "lean-tests-4.37"
    }

    fn description(&self) -> &'static str {
        "Lean v4.37.0's own test suite, run by its own scripts (spec 036 FR5 Layer 3)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        prepare_rev(ctx, opts, "lean4-4.37", REV_4_37)
    }
}

impl Corpus for LeanTests {
    fn name(&self) -> &'static str {
        "lean-tests"
    }

    fn description(&self) -> &'static str {
        "Lean's own test suite, run by its own scripts (slean as `lean`)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        prepare_rev(ctx, opts, "lean4", REV)
    }
}

/// Lean's own sources, with its tests: this version's.
pub fn checkout(ctx: &Ctx) -> Result<PathBuf, String> {
    checkout_of(ctx, "lean4", REV)
}

fn checkout_of(ctx: &Ctx, subdir: &str, rev: &str) -> Result<PathBuf, String> {
    let root = ctx.work.join("src").join(subdir);
    fetch::git_checkout(URL, rev, &root, &ctx.logs)?;
    Ok(root)
}

fn prepare_rev(ctx: &Ctx, opts: &Options, subdir: &str, rev: &str) -> Result<Prepared, String> {
    let root = checkout_of(ctx, subdir, rev)?;
    let mut items = vec![];
    let mut notes = vec![];
    let common = vec![
        PathBuf::from("tests/util.sh"),
        PathBuf::from("tests/with_env.sh.in"),
    ];
    let mut flaky_left_out = vec![];
    let mut no_test = vec![];
    let mut disabled: Vec<String> = vec![];
    for (pile, ext, flaky) in PILES {
        let dir = root.join(pile);
        let mut names: Vec<String> = std::fs::read_dir(&dir)
            .map_err(|e| format!("{}: {e}", dir.display()))?
            .filter_map(|e| e.ok())
            .filter(|e| e.file_type().is_ok_and(|t| t.is_file()))
            .map(|e| e.file_name().to_string_lossy().to_string())
            .collect();
        names.sort();
        // (asked of the list: a system whose file names have no case looks through the whole directory for one that isn't there)
        let there = |name: String| names.binary_search(&name).is_ok();
        let suffix = format!(".{ext}");
        for name in &names {
            if !name.ends_with(&suffix)
                || name.starts_with("run_test")
                || name.starts_with("run_bench")
            {
                continue;
            }
            let id = format!("{pile}/{name}");
            if flaky.contains(&name.as_str()) {
                flaky_left_out.push(id);
                continue;
            }
            if there(format!("{name}.no_test")) {
                no_test.push(id);
                continue;
            }
            if !opts.selects(&id) {
                continue;
            }
            // Inputs: the test, its companions (`<name>.*`), the pile's scripts and
            // Lean files, and the common scripts.
            let mut inputs = common.clone();
            for other in &names {
                let companion = other.len() > name.len()
                    && other.starts_with(name.as_str())
                    && other.as_bytes()[name.len()] == b'.';
                if other == name || companion || other.starts_with("run_test") {
                    inputs.push(Path::new(pile).join(other));
                }
            }
            let produced = Path::new(pile).join(format!("{name}.out.produced"));
            let serial = there(format!("{name}.serial"))
                || *pile == "tests/server_interactive" && asks_by_the_clock(&dir.join(&name));
            // Names the test resolves through public DNS, which this machine's resolver
            // does not answer for (it returns no PTR record for 8.8.8.8).
            let hosts = if id == "tests/elab/async_dns.lean" {
                vec![("8.8.8.8".to_string(), "dns.google".to_string())]
            } else {
                vec![]
            };
            items.push(Item {
                id,
                task: Task::Script(ScriptTask {
                    kind: ScriptKind::Pile {
                        pile: PathBuf::from(pile),
                        file: name.clone(),
                    },
                    inputs,
                    produced: Some(produced),
                    timeout: TEST_TIMEOUT,
                    hosts,
                }),
                cost: if pile.contains("bench") { 30.0 } else { 3.0 },
                serial,
            });
        }
    }
    SAYS_SO.iter().try_for_each(|test| test.write(&root))?;
    let mut dirs: Vec<(PathBuf, bool)> = DIRS.iter().map(|d| (PathBuf::from(d), false)).collect();
    for (parent, left_out) in DIRS_OF_DIRS {
        let mut subs: Vec<String> = std::fs::read_dir(root.join(parent))
            .map_err(|e| e.to_string())?
            .filter_map(|e| e.ok())
            .filter(|e| e.file_type().is_ok_and(|t| t.is_dir()))
            .map(|e| e.file_name().to_string_lossy().to_string())
            .collect();
        subs.sort();
        for s in subs {
            let id = format!("{parent}/{s}");
            if left_out.contains(&s.as_str()) {
                flaky_left_out.push(id);
                continue;
            }
            dirs.push((Path::new(parent).join(s), false));
        }
    }
    // Lake's tests.
    for group in ["tests/lake/examples", "tests/lake/tests"] {
        let mut subs: Vec<String> = std::fs::read_dir(root.join(group))
            .map_err(|e| e.to_string())?
            .filter_map(|e| e.ok())
            .filter(|e| e.file_type().is_ok_and(|t| t.is_dir()))
            .map(|e| e.file_name().to_string_lossy().to_string())
            .collect();
        subs.sort();
        for s in subs {
            let d = Path::new(group).join(&s);
            if !root.join(&d).join("test.sh").is_file() {
                continue;
            }
            if ["lake-packages", "bootstrap", "toolchain", "online"]
                .iter()
                .any(|x| as_named(&d).contains(x))
            {
                flaky_left_out.push(as_named(&d));
                continue;
            }
            let text = std::fs::read_to_string(root.join(&d).join("test.sh"))
                .map_err(|e| e.to_string())?;
            if exits_first(&text) {
                disabled.push(as_named(&d));
                continue;
            }
            dirs.push((d, true));
        }
    }
    for (d, lake) in dirs {
        let id = as_named(&d);
        if !opts.selects(&id) {
            continue;
        }
        let script = if lake { "test.sh" } else { "run_test.sh" };
        if !root.join(&d).join(script).is_file() {
            return Err(format!("{}: no {script}", root.join(&d).display()));
        }
        let mut inputs = common.clone();
        fetch::files_under(&root, &d, &[".lake", "lake-packages", "build"], &mut inputs)?;
        if lake {
            inputs.push(PathBuf::from("tests/lake/tests/common.sh"));
        }
        items.push(Item {
            id,
            task: Task::Script(ScriptTask {
                kind: if lake {
                    ScriptKind::Lake { dir: d }
                } else {
                    ScriptKind::Dir { dir: d }
                },
                inputs,
                produced: None,
                timeout: TEST_TIMEOUT,
                hosts: vec![],
            }),
            cost: 60.0,
            serial: false,
        });
    }
    if !flaky_left_out.is_empty() {
        notes.push(format!(
            "left out as in Lean's tests/CMakeLists.txt: {}",
            flaky_left_out.join(", ")
        ));
    }
    if !no_test.is_empty() {
        notes.push(format!(
            "left out by their .no_test file: {}",
            no_test.join(", ")
        ));
    }
    if !disabled.is_empty() {
        notes.push(format!(
                "left out because their test.sh exits before running anything (disabled upstream; they run no toolchain binary on either side): {}",
                disabled.join(", ")
            ));
    }
    Ok(Prepared {
        items,
        script_tree: Some(ScriptTree {
            toolchain_src: Some(root.join("src")),
            src: root,
            copy: vec!["tests", "doc", "script"],
            // tests/elab/parsePrelude.lean reads ../../src/Init/Prelude.lean.
            link: vec!["src"],
        }),
        notes,
    })
}

/// Whether a test script exits before running anything: its first command (after the
/// shebang, comments, blank lines, `set` and `echo`) is `exit 0`, as in tests disabled
/// upstream.
fn exits_first(script: &str) -> bool {
    for l in script.lines() {
        let t = l.trim();
        if t.is_empty() || t.starts_with('#') || t.starts_with("set ") || t.starts_with("echo ") {
            continue;
        }
        return t == "exit 0";
    }
    false
}

/// Lean's `TEST_VARS` (tests/CMakeLists.txt) for a copy of the tree, the source checkout, and
/// a toolchain directory (which plays the role of CMake's build directory: `bin`, `lib/lean`,
/// `include`).
pub fn test_vars(tree: &Path, src: &Path, toolchain_dir: &Path) -> Vec<(String, String)> {
    let s = |p: &Path| p.to_string_lossy().to_string();
    vec![
        ("STAGE".into(), "1".into()),
        ("SRC_DIR".into(), s(&src.join("src"))),
        ("TEST_DIR".into(), s(&tree.join("tests"))),
        ("BUILD_DIR".into(), s(toolchain_dir)),
        ("SCRIPT_DIR".into(), s(&tree.join("script"))),
        ("LEANC_OPTS".into(), String::new()),
        ("CXX".into(), "c++".into()),
        // The release's share/lean/lean.mk names the llvm-ar of the machine that built it
        // (`LEAN_AR = /home/runner/work/lean4/lean4/build/llvm-host/bin/llvm-ar`); a variable
        // in MAKEFLAGS overrides it the way a command-line definition does.
        (
            "MAKEFLAGS".into(),
            format!("LEAN_AR={}", s(&toolchain_dir.join("bin").join("llvm-ar"))),
        ),
        // tests/lake/tests/noRelease asks GitHub for a release that isn't there. On a machine that GitHub doesn't answer, each try
        // waited longer than a test may take; at this port nobody answers, at once, on every machine.
        ("https_proxy".into(), "http://127.0.0.1:9".into()),
        ("HTTPS_PROXY".into(), "http://127.0.0.1:9".into()),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR88: a test's copy has its other lines, lacks the files that it leaves out, and is the same otherwise; one whose line or
    /// whose file isn't there any more fails.
    #[test]
    fn a_test_that_says_so_is_the_same_test() {
        let root = std::env::temp_dir().join(format!("slean-says-so-{}", std::process::id()));
        let says_so = SaysSo {
            dir: "pkg/a",
            copy: "pkg/b",
            lines: &[(
                "T/A.lean",
                "open Lean in",
                "set_option x true in\nopen Lean in",
            )],
            without: &["T/B.lean"],
        };
        let file = |f: &str| std::fs::read_to_string(root.join(f)).unwrap();
        std::fs::create_dir_all(root.join("pkg/a/T")).unwrap();
        std::fs::write(
            root.join("pkg/a/T/A.lean"),
            "import Lean\n\nopen Lean in\nrun_elab x\n",
        )
        .unwrap();
        std::fs::write(root.join("pkg/a/T/A.lean.out.expected"), "open Lean in\n").unwrap();
        assert!(says_so.write(&root).unwrap_err().contains("B.lean"));
        std::fs::write(root.join("pkg/a/T/B.lean"), "").unwrap();
        for _ in 0..2 {
            says_so.write(&root).unwrap();
            assert!(!root.join("pkg/b/T/B.lean").exists());
            assert_eq!(
                file("pkg/b/T/A.lean"),
                "import Lean\n\nset_option x true in\nopen Lean in\nrun_elab x\n"
            );
            assert_eq!(file("pkg/b/T/A.lean.out.expected"), "open Lean in\n");
        }
        std::fs::write(root.join("pkg/a/T/A.lean"), "open Lean Meta in\n").unwrap();
        assert!(says_so.write(&root).unwrap_err().contains("isn't one line"));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 040 FR2: a test that goes by the clock gets more of it, one that another version lacks is nobody's fault, and one whose lines are
    /// others now fails. (These are the lines of Lean's own files: each run reads them there.)
    #[test]
    fn a_test_that_goes_by_the_clock_gets_more_of_it() {
        let root = std::env::temp_dir().join(format!("slean-more-time-{}", std::process::id()));
        give_time(&root).unwrap();
        for m in MORE_TIME {
            let file = root.join(m.file);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            let of = |what: &str, times: usize| format!("one\n{}two\n", what.repeat(times));
            std::fs::write(&file, of(m.has, m.times)).unwrap();
            give_time(&root).unwrap();
            assert_eq!(
                std::fs::read_to_string(&file).unwrap(),
                of(m.given, m.times)
            );
            for times in [0, m.times + 1] {
                std::fs::write(&file, of(m.has, times)).unwrap();
                let said = format!("is there {times} times, and not {}", m.times);
                assert!(give_time(&root).unwrap_err().contains(&said), "{}", m.file);
            }
            std::fs::remove_file(&file).unwrap();
            assert_eq!(more_time(Path::new(m.file)).count(), 1);
        }
        assert_eq!(more_time(Path::new("tests/elab/another.lean")).count(), 0);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 040 FR2: a test that asks for a whole file's tokens runs by itself: it has three seconds by the clock, in Lean's own code.
    #[test]
    fn a_test_that_lean_answers_by_the_clock_runs_by_itself() {
        let dir = std::env::temp_dir().join(format!("slean-by-the-clock-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for (name, text, by_itself) in [
            (
                "full.lean",
                "def x := 0\n--^ textDocument/semanticTokens/full\n",
                true,
            ),
            (
                "range.lean",
                "def x := 0\n--^ textDocument/semanticTokens/range\n",
                false,
            ),
            (
                "hover.lean",
                "def x := 0\n   --^ textDocument/hover\n",
                false,
            ),
        ] {
            std::fs::write(dir.join(name), text).unwrap();
            assert_eq!(asks_by_the_clock(&dir.join(name)), by_itself, "{name}");
        }
        assert!(!asks_by_the_clock(&dir.join("none.lean")));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn disabled_scripts() {
        assert!(exits_first(
            "#!/usr/bin/env bash\nset -euxo pipefail\n\n# broken\nexit 0\n\nLAKE=x\n$LAKE build\n"
        ));
        assert!(exits_first(
            "#!/usr/bin/env bash\nset -e\necho \"disabled; skipping test\"\nexit 0\n"
        ));
        assert!(!exits_first(
            "#!/usr/bin/env bash\nset -e\n./clean.sh\nexit 0\n"
        ));
        assert!(!exits_first("set -e\nif [ x ]; then\n  exit 0\nfi\n"));
    }
}
