//! Lean's own test suite at this branch's release (`tests/` of the lean4 repository at the tag
//! `slean_base::lean_release::TAG`, Lean v4.37.0), run by its own scripts, the way its
//! `tests/CMakeLists.txt` registers them with CTest:
//!
//! - test piles, one test per file: `doc/examples`, `async/compile`, `async/compile_bench`,
//!   `async/elab`, `compile`, `deprecated/elab`, `compile_bench`, `docparse`, `elab`,
//!   `elab_bench`, `elab_fail`, `misc`, `server`, `server_interactive` (the piles with a
//!   `run_test.sh`; `misc_bench` holds benchmarks only);
//! - test directories: `markdown_conformance`, `doc/examples/compiler`, `bench/vcgen`, `verif`,
//!   every directory of `misc_dir` and `pkg`;
//! - Lake's tests: every `test.sh` under `tests/lake/examples` and `tests/lake/tests`, except
//!   those CMake leaves out (bootstrap, toolchain, online; `tests/lake/extra` runs only with
//!   CMake's `LAKE_CI`).
//!
//! Like CMake, the files listed as flaky in `tests/CMakeLists.txt`, those with a `.no_test` file
//! and transient `_tmp_` files are left out, and tests with a `.serial` file run alone. `verif`
//! checks its proofs, as Lean's CI runs it (`LEAN_TEST_VERIF=1`): without CI its script exits 77,
//! which CTest counts as skipped. Preparing fails when these lists are not exactly what the
//! checkout's `tests/CMakeLists.txt` registers, so a release that adds or moves a pile is never
//! run short (spec 040 FR2).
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
/// The release's tag (its commit, `Lean.githash`).
pub const REV: &str = slean_base::lean_release::GITHASH;

const TEST_TIMEOUT: Duration = Duration::from_secs(1800);

/// Test piles: directory (relative to the lean4 checkout), file extension, and files left out
/// by `tests/CMakeLists.txt` (flaky).
const PILES: &[(&str, &str, &[&str])] = &[
    ("doc/examples", "lean", &[]),
    ("tests/async/compile", "lean", &[]),
    ("tests/async/compile_bench", "lean", &[]),
    (
        "tests/async/elab",
        "lean",
        &["async_select_channel.lean", "sync_mutex.lean"],
    ),
    ("tests/compile", "lean", &[]),
    ("tests/deprecated/elab", "lean", &[]),
    ("tests/compile_bench", "lean", &[]),
    ("tests/docparse", "txt", &[]),
    ("tests/elab", "lean", &[]),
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

/// Single test directories (CMake's other `add_test_dir`s, `bench/build`, `bench/size` and
/// `lake_bench/inundation`, have no `run_test.sh`: they are benchmarks only).
const DIRS: &[&str] = &[
    "tests/markdown_conformance",
    "doc/examples/compiler",
    "tests/bench/vcgen",
    "tests/verif",
];

/// Lake's test groups (CMake's `LAKE_TEST_GLOBS` without `LAKE_CI`), and the names its `MATCHES`
/// leaves out of them.
const LAKE_GROUPS: &[&str] = &["tests/lake/examples", "tests/lake/tests"];
const LAKE_LEFT_OUT: &[&str] = &["lake-packages", "bootstrap", "toolchain", "online"];

/// The variables a test directory runs with: `verif` checks its proofs, as Lean's CI runs it
/// (without CI or `LEAN_TEST_VERIF` its script exits 77, CTest's `SKIP_RETURN_CODE`).
fn dir_env(dir: &Path) -> Vec<(String, String)> {
    if dir == Path::new("tests/verif") {
        vec![("LEAN_TEST_VERIF".into(), "1".into())]
    } else {
        vec![]
    }
}

/// A test of Lean's that slean refuses on purpose, for what its files leave out (`data/differences.txt` has it), and that runs once more
/// with that said: a copy of its directory beside it, with other lines in some of its files, without those that no such line helps, and
/// everything else, what it expects among it, as it is.
struct SaysSo {
    dir: &'static str,
    copy: &'static str,
    /// The names of the files that the copy is without.
    without: &'static [&'static str],
    /// A file, a line that it has once, and what stands there in the copy.
    lines: &'static [(&'static str, &'static str, &'static str)],
}

const SAYS_SO: &[SaysSo] = &[SaysSo {
    // Two of its files add a constant without a check, and don't ask for that.
    dir: "tests/pkg/leanchecker",
    copy: "tests/pkg/leanchecker_that_asks_for_no_check",
    // (It puts an environment together with `Kernel.Environment.mk`: the kernel never took its constants in, checked or not.)
    without: &[
        "ReplaceAxiom.lean",
        "ReplaceAxiom.lean.out.expected",
        "ReplaceAxiom.lean.export",
        "ReplaceAxiom.lean.export.out.expected",
    ],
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
}];

impl SaysSo {
    /// Writes the copy in the tests' tree at `root`.
    fn write(&self, root: &Path) -> Result<(), String> {
        let (from, to) = (root.join(self.dir), root.join(self.copy));
        fetch::remove_tree(&to)?;
        for file in self.without {
            let inside =
                std::fs::read_dir(&from).map_err(|e| format!("{}: {e}", from.display()))?;
            let mut dirs = inside.flatten().map(|d| d.path().join(file));
            if !dirs.any(|p| p.exists()) {
                return Err(format!("{}: `{file}` isn't there", from.display()));
            }
        }
        fetch::copy_tree(&from, &to, &[&[".lake"], self.without].concat())?;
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
        file: "tests/async/elab/async_http_hang_regressions.lean",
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

/// The tests that no build with AddressSanitizer can pass, and why.
const NOT_WITH_SANITIZER: &[(&str, &str)] = &[
    (
        "tests/elab/ProcessSpawn.lean",
        "the sanitizer's own `posix_spawnp` calls the C library's old one, which starts a script without `#!` by the shell; today's refuses it, as the test expects",
    ),
    (
        "tests/misc/thread_stack_size_env.sh",
        "it allows 768 MB of address space, of which the sanitizer reserves terabytes; it leaves out a stock Lean that's built with one by itself",
    ),
];

pub struct LeanTests;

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

impl Corpus for LeanTests {
    fn name(&self) -> &'static str {
        "lean-tests"
    }

    fn description(&self) -> &'static str {
        "Lean's own test suite, run by its own scripts (slean as `lean`)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let sanitizer = ctx.slean.as_ref().is_some_and(|s| s.sanitizer);
        prepare_tree(checkout(ctx)?, opts, sanitizer)
    }
}

/// Lean's own sources, with its tests: this version's.
pub fn checkout(ctx: &Ctx) -> Result<PathBuf, String> {
    let root = ctx.work.join("src").join("lean4");
    fetch::git_checkout(URL, REV, &root, &ctx.logs)?;
    Ok(root)
}

/// The items of the suite in the lean4 checkout `root`, for a slean with AddressSanitizer in it or one without.
fn prepare_tree(root: PathBuf, opts: &Options, sanitizer: bool) -> Result<Prepared, String> {
    let cmake_path = root.join("tests").join("CMakeLists.txt");
    let cmake = std::fs::read_to_string(&cmake_path)
        .map_err(|e| format!("{}: {e}", cmake_path.display()))?;
    registered(&cmake, &|d: &str| {
        root.join(d).join("run_test.sh").is_file()
    })
    .and_then(|r| check_registered(&r))
    .map_err(|e| format!("{}: {e}", cmake_path.display()))?;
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
            // CMake's `glob_except` skips transient generated files (`_tmp_…`).
            if !name.ends_with(&suffix)
                || name.starts_with("run_test")
                || name.starts_with("run_bench")
                || name.starts_with("_tmp_")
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
            let why_not = NOT_WITH_SANITIZER.iter().find(|(test, _)| *test == id);
            if let Some((_, why)) = why_not.filter(|_| sanitizer) {
                notes.push(format!("left out with AddressSanitizer: {id}: {why}"));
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
            let hosts = if id == "tests/async/elab/async_dns.lean" {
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
                    env: vec![],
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
            if s.starts_with("_tmp_") {
                continue;
            }
            dirs.push((Path::new(parent).join(s), false));
        }
    }
    // Lake's tests.
    for group in LAKE_GROUPS.iter().copied() {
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
            if LAKE_LEFT_OUT.iter().any(|x| as_named(&d).contains(x)) {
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
            task: Task::Script(ScriptTask {
                env: dir_env(&d),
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
            id,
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

/// What a `tests/CMakeLists.txt` registers with CTest, its directories relative to the lean4
/// checkout: the test piles (directory, file extension, EXCEPT files) and test directories that
/// have a `run_test.sh` (the others hold benchmarks only), the directories of test directories
/// (EXCEPT), and Lake's test groups and the names left out of them. Lists are sorted.
#[derive(Debug, PartialEq)]
struct Registered {
    piles: Vec<(String, String, Vec<String>)>,
    dirs: Vec<String>,
    dirs_of_dirs: Vec<(String, Vec<String>)>,
    lake_groups: Vec<String>,
    lake_left_out: Vec<String>,
}

/// CMake code without its line comments (a `#` outside a quoted argument).
fn cmake_code(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let (mut quoted, mut escaped, mut comment) = (false, false, false);
    for c in text.chars() {
        if comment {
            if c == '\n' {
                comment = false;
                out.push(c);
            }
            continue;
        }
        if quoted {
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                quoted = false;
            }
        } else if c == '"' {
            quoted = true;
        } else if c == '#' {
            comment = true;
            continue;
        }
        out.push(c);
    }
    out
}

/// The arguments of each call of `function` in CMake code (a quoted argument is one argument,
/// its quotes removed).
fn cmake_calls(code: &str, function: &str) -> Vec<Vec<String>> {
    let open = format!("{function}(");
    let mut calls = vec![];
    let mut from = 0;
    while let Some(at) = code[from..].find(&open) {
        let start = from + at;
        from = start + open.len();
        if code[..start]
            .chars()
            .next_back()
            .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            continue;
        }
        let (mut depth, mut quoted, mut escaped) = (0usize, false, false);
        let mut end = None;
        for (i, c) in code[from..].char_indices() {
            if quoted {
                if escaped {
                    escaped = false;
                } else if c == '\\' {
                    escaped = true;
                } else if c == '"' {
                    quoted = false;
                }
                continue;
            }
            match c {
                '"' => quoted = true,
                '(' => depth += 1,
                ')' if depth == 0 => {
                    end = Some(i);
                    break;
                }
                ')' => depth -= 1,
                _ => {}
            }
        }
        let Some(end) = end else { break };
        let mut args = vec![];
        let mut cur = String::new();
        let (mut quoted, mut any) = (false, false);
        for c in code[from..from + end].chars() {
            if quoted {
                if c == '"' {
                    quoted = false;
                } else {
                    cur.push(c);
                }
            } else if c.is_whitespace() {
                if any {
                    args.push(std::mem::take(&mut cur));
                    any = false;
                }
            } else {
                any = true;
                if c == '"' {
                    quoted = true;
                } else {
                    cur.push(c);
                }
            }
        }
        if any {
            args.push(cur);
        }
        calls.push(args);
        from += end;
    }
    calls
}

/// What `cmake` (a `tests/CMakeLists.txt`) registers; `has_run_test` says whether a directory of
/// the checkout has a `run_test.sh`.
fn registered(cmake: &str, has_run_test: &dyn Fn(&str) -> bool) -> Result<Registered, String> {
    let code = cmake_code(cmake);
    // A call's directory, relative to the checkout (CMake's are relative to `tests/`); none
    // inside a function, where it is a variable.
    let dir = |a: &str| -> Option<String> {
        if a.contains("${") {
            return None;
        }
        Some(match a.strip_prefix("../") {
            Some(d) => d.to_string(),
            None => format!("tests/{a}"),
        })
    };
    // The EXCEPT files among a call's keyword arguments. `${…}` references are skipped:
    // `${ELAB_FIXTURES}` is a FIXTURES_REQUIRED pair.
    let excepts = |args: &[String]| -> Vec<String> {
        let mut out = vec![];
        let (mut listing, mut value) = (false, false);
        for a in args {
            if a.contains("${") {
                continue;
            }
            if value {
                value = false;
                continue;
            }
            match a.as_str() {
                "EXCEPT" => listing = true,
                "BENCH" | "FIXTURES_REQUIRED" => {
                    listing = false;
                    value = true;
                }
                _ if listing => out.push(a.clone()),
                _ => {}
            }
        }
        out.sort();
        out
    };
    let mut r = Registered {
        piles: vec![],
        dirs: vec![],
        dirs_of_dirs: vec![],
        lake_groups: vec![],
        lake_left_out: vec![],
    };
    for args in cmake_calls(&code, "add_test_pile") {
        let Some(d) = args.first().and_then(|a| dir(a)) else {
            continue;
        };
        let glob = args.get(1).map(String::as_str).unwrap_or("");
        let ext = glob
            .strip_prefix("*.")
            .ok_or_else(|| format!("add_test_pile({d} {glob}): not a `*.ext` glob"))?;
        if has_run_test(&d) {
            r.piles.push((d, ext.to_string(), excepts(&args[2..])));
        }
    }
    for args in cmake_calls(&code, "add_test_dir") {
        if let Some(d) = args.first().and_then(|a| dir(a))
            && has_run_test(&d)
        {
            r.dirs.push(d);
        }
    }
    for args in cmake_calls(&code, "add_dir_of_test_dirs") {
        if let Some(d) = args.first().and_then(|a| dir(a)) {
            r.dirs_of_dirs.push((d, excepts(&args[1..])));
        }
    }
    for args in cmake_calls(&code, "set") {
        if args.first().map(String::as_str) != Some("LAKE_TEST_GLOBS") {
            continue;
        }
        for g in &args[1..] {
            let group = g
                .strip_prefix("${LEAN_SOURCE_DIR}/../")
                .and_then(|g| g.strip_suffix("/test.sh"))
                .ok_or_else(|| format!("LAKE_TEST_GLOBS: unexpected glob `{g}`"))?;
            r.lake_groups.push(group.to_string());
        }
    }
    let left_out = code
        .split("MATCHES \".*(")
        .nth(1)
        .and_then(|s| s.split(").*\"").next())
        .ok_or("no `MATCHES \".*(…).*\"` filter of Lake's tests")?;
    r.lake_left_out = left_out.split('|').map(str::to_string).collect();
    r.piles.sort();
    r.dirs.sort();
    r.dirs_of_dirs.sort();
    r.lake_groups.sort();
    r.lake_left_out.sort();
    Ok(r)
}

/// spec 040 FR2: the corpus runs exactly what its release's `tests/CMakeLists.txt` registers.
/// A release that adds, moves or drops a pile or test directory, or changes what one leaves out,
/// fails the preparation instead of leaving tests out unnoticed.
fn check_registered(found: &Registered) -> Result<(), String> {
    let sorted = |x: &[&str]| {
        let mut v: Vec<String> = x.iter().map(|s| s.to_string()).collect();
        v.sort();
        v
    };
    let mut piles: Vec<(String, String, Vec<String>)> = PILES
        .iter()
        .map(|(d, e, x)| (d.to_string(), e.to_string(), sorted(x)))
        .collect();
    piles.sort();
    let mut dirs_of_dirs: Vec<(String, Vec<String>)> = DIRS_OF_DIRS
        .iter()
        .map(|(d, x)| (d.to_string(), sorted(x)))
        .collect();
    dirs_of_dirs.sort();
    let mut diffs = vec![];
    fn compare<T: PartialEq + std::fmt::Debug>(
        what: &str,
        found: &[T],
        want: &[T],
        diffs: &mut Vec<String>,
    ) {
        for f in found.iter().filter(|f| !want.contains(f)) {
            diffs.push(format!(
                "it registers {what} {f:?}, which the corpus does not run"
            ));
        }
        for w in want.iter().filter(|w| !found.contains(w)) {
            diffs.push(format!(
                "the corpus runs {what} {w:?}, which it does not register"
            ));
        }
    }
    compare("the test pile", &found.piles, &piles, &mut diffs);
    compare("the test directory", &found.dirs, &sorted(DIRS), &mut diffs);
    compare(
        "the directory of test directories",
        &found.dirs_of_dirs,
        &dirs_of_dirs,
        &mut diffs,
    );
    compare(
        "Lake's test group",
        &found.lake_groups,
        &sorted(LAKE_GROUPS),
        &mut diffs,
    );
    compare(
        "the Lake test name left out",
        &found.lake_left_out,
        &sorted(LAKE_LEFT_OUT),
        &mut diffs,
    );
    if diffs.is_empty() {
        return Ok(());
    }
    Err(format!(
        "the lean-tests corpus (corpora/lean_tests.rs: PILES, DIRS, DIRS_OF_DIRS, LAKE_GROUPS, LAKE_LEFT_OUT) does not follow it:\n- {}",
        diffs.join("\n- ")
    ))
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

    /// spec 040 FR88: a test's copy has its other lines and is the same otherwise; one whose line isn't there any more fails.
    #[test]
    fn a_test_that_says_so_is_the_same_test() {
        let root = std::env::temp_dir().join(format!("slean-says-so-{}", std::process::id()));
        let says_so = SaysSo {
            dir: "pkg/a",
            copy: "pkg/b",
            without: &["B.lean"],
            lines: &[(
                "T/A.lean",
                "open Lean in",
                "set_option x true in\nopen Lean in",
            )],
        };
        let file = |f: &str| std::fs::read_to_string(root.join(f)).unwrap();
        std::fs::create_dir_all(root.join("pkg/a/T")).unwrap();
        std::fs::write(
            root.join("pkg/a/T/A.lean"),
            "import Lean\n\nopen Lean in\nrun_elab x\n",
        )
        .unwrap();
        std::fs::write(root.join("pkg/a/T/A.lean.out.expected"), "open Lean in\n").unwrap();
        assert!(says_so.write(&root).unwrap_err().contains("isn't there"));
        std::fs::write(root.join("pkg/a/T/B.lean"), "x\n").unwrap();
        for _ in 0..2 {
            says_so.write(&root).unwrap();
            assert_eq!(
                file("pkg/b/T/A.lean"),
                "import Lean\n\nset_option x true in\nopen Lean in\nrun_elab x\n"
            );
            assert_eq!(file("pkg/b/T/A.lean.out.expected"), "open Lean in\n");
            assert!(!root.join("pkg/b/T/B.lean").exists());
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

    /// spec 040 FR2: the corpus's piles, test directories and Lake filters are the ones its
    /// release's tests/CMakeLists.txt registers: a pile more, a directory fewer, a changed EXCEPT
    /// or a new Lake filter fails.
    #[test]
    fn the_corpus_runs_what_cmake_registers() {
        // CMake's directories are relative to tests/.
        let rel = |d: &str| match d.strip_prefix("tests/") {
            Some(t) => t.to_string(),
            None => format!("../{d}"),
        };
        // A CMakeLists.txt in CMake's own forms (a function body's call, comments, keyword
        // arguments, `${…}` references) that registers what the corpus runs, plus a benchmark
        // directory with no run_test.sh.
        let mut cmake = String::from(
            "function(add_dir_of_test_dirs DIR)\n  add_test_dir(\"${TEST_DIR}\")\nendfunction()\n",
        );
        cmake.push_str("set(\n  LAKE_TEST_GLOBS\n");
        for g in LAKE_GROUPS {
            cmake.push_str(&format!("  \"${{LEAN_SOURCE_DIR}}/../{g}/test.sh\"\n"));
        }
        cmake.push_str(")\n");
        cmake.push_str(&format!(
            "  if(NOT T MATCHES \".*({}).*\")\n",
            LAKE_LEFT_OUT.join("|")
        ));
        for (d, e, x) in PILES {
            cmake.push_str(&format!(
                "add_test_pile(\n  {}\n  *.{e} BENCH PART2",
                rel(d)
            ));
            if !x.is_empty() {
                cmake.push_str("\n  EXCEPT");
                for f in *x {
                    cmake.push_str(&format!("\n    {f} # Flaky"));
                }
            }
            cmake.push_str("\n    ${ELAB_FIXTURES}\n)\n");
        }
        for d in DIRS {
            cmake.push_str(&format!("add_test_dir({})\n", rel(d)));
        }
        cmake.push_str("add_test_dir(bench/size BENCH PART1)\n");
        for (d, x) in DIRS_OF_DIRS {
            cmake.push_str(&format!("add_dir_of_test_dirs(\n  {}", rel(d)));
            if !x.is_empty() {
                cmake.push_str("\n  EXCEPT");
                for s in *x {
                    cmake.push_str(&format!("\n    {s} # Flaky"));
                }
            }
            cmake.push_str("\n)\n");
        }
        let has_run_test = |d: &str| d != "tests/bench/size";
        let check = |text: &str| check_registered(&registered(text, &has_run_test).unwrap());
        assert_eq!(check(&cmake), Ok(()));

        let more = format!("{cmake}add_test_pile(new/elab *.lean)\n");
        let e = check(&more).unwrap_err();
        assert!(
            e.contains("tests/new/elab") && e.contains("does not run"),
            "{e}"
        );

        let last = DIRS[DIRS.len() - 1];
        let fewer = cmake.replace(&format!("add_test_dir({})\n", rel(last)), "");
        let e = check(&fewer).unwrap_err();
        assert!(e.contains(last) && e.contains("does not register"), "{e}");

        let (pile, _, flaky) = PILES
            .iter()
            .find(|p| !p.2.is_empty())
            .expect("a pile with flaky files");
        let unflaky = cmake.replace(&format!("\n    {} # Flaky", flaky[0]), "");
        let e = check(&unflaky).unwrap_err();
        assert!(e.contains(pile), "{e}");

        let last_left_out = LAKE_LEFT_OUT[LAKE_LEFT_OUT.len() - 1];
        let filter = cmake.replace(
            &format!("|{last_left_out}).*"),
            &format!("|{last_left_out}|slow).*"),
        );
        let e = check(&filter).unwrap_err();
        assert!(e.contains("slow"), "{e}");
    }
}
