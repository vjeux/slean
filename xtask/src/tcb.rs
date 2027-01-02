//! The trusted kernel's own checks (spec 004 FR66, FR68): its tests against a `lean` built from the
//! same sources, the adversarial soundness corpus, and stock Lean's exports of its own libraries.
//! `pre-push` runs them on a change of the kernel, the full check on every commit, with every other crate's tests.
//!
//! Each fails when it did not do its work. Dec 21: 31 of the kernel's tests passed without a
//! toolchain, four kernel landings ran them against an older one, and 06036c912's kernel never
//! finished `Nat.Internal.Linear.ExprCnstr.denote_toNormPoly` of Lean's core, which no test checked.

use slean_base::sync::Mutex;
use slean_oracle::toolchain::users_command;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

pub const USAGE: &str = "  crate-tests [--no-run | --alone] [CRATE]...
      `cargo fmt --all --check`, then the tests of every crate of the workspace (or of these), built in one go and run
      several programs at once, against the toolchain in target/, stock Lean and Lean's sources (spec 004 FR74). A
      program that fails beside the others runs once more, alone. Tests that don't build fail, as a failed one does, and
      a crate that ran none. --no-run: only builds them, which needs no toolchain: a machine can do it while that is built.
      --alone: builds them crate by crate, as `cargo test -p CRATE` does, and runs none (spec 004 FR54).
  kernel-exports
      slean's kernel, built as a release is, goes as deep as stock Lean's (spec 014 FR115). And it reads stock Lean's
      exports of `Init`, `Std` and Mathlib, and accepts every declaration (spec 004 FR68).
";

/// The kernel's crates.
pub(crate) const KERNEL_CRATES: &[&str] = &["slean-kernel", "slean-kernel-lean"];

/// The time limits of one check of an export, for a kernel that hangs: several times what `Std` and Mathlib take on one thread
/// (Mathlib over 6 minutes, 10 on a slow machine, Dec 23). How long each took, the check prints.
const CORE_LIMIT: Duration = Duration::from_secs(300);
const MATHLIB_LIMIT: Duration = Duration::from_secs(3000);

/// The features some crates' tests link with (each crate's `Cargo.toml` says why).
const TEST_FEATURES: &[(&str, &str)] = &[
    ("lean-types", "lake"),
    ("slean-driver", "slean-runtime"),
    ("slean-frontend", "slean-runtime"),
    ("slean-lean", "test-runtime"),
    ("slean-record", "keyed"),
    ("slean-reuse", "test-runtime"),
    ("slean-rt", "abi"),
];

/// The features that turn some of a crate's tests on and others off: it is tested a second time with
/// each (slean-rt-core's reports on freed memory, which its other tests' allocator does not make).
pub(crate) const SECOND_FEATURES: &[(&str, &str)] = &[("slean-rt-core", "memcheck")];

/// The crates that have no test (slean-start's is for Windows alone): a run of any other's that finds none fails.
const NO_TESTS: &[&str] = &[
    "lean-glue",
    "slean-lean-capi",
    "slean-leanexport",
    "slean-rt-static",
    "slean-shared",
    "slean-start",
];

/// `cargo xtask crate-tests`.
pub fn crate_tests(args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let (switches, mut crates): (Vec<String>, Vec<String>) =
        args.partition(|a| ["--no-run", "--alone"].contains(&&**a));
    // (some crates' are asked before a landing, on the library that's there: spec 004 FR79)
    let any_library = !crates.is_empty();
    if crates.is_empty() {
        crates = members(&root)?;
    }
    let crates: Vec<&str> = crates.iter().map(String::as_str).collect();
    if switches.iter().any(|s| s == "--alone") {
        return each_alone(&root, &crates);
    }
    if !switches.is_empty() {
        let programs = all_built(&root, &crates)?.len();
        println!(
            "crate-tests: built, {programs} programs of {} crates",
            crates.len()
        );
        return Ok(());
    }
    toolchain(&root, any_library)?;
    // (a quarter of a minute on one processor)
    let (formatted, passed) = slean_base::sync::scope(|s| {
        let formatted = s.spawn(|| cargo(&root, &["fmt", "--all", "--check"]));
        let passed = tests(&root, &crates, Duration::from_secs(3600));
        (formatted.join(), passed)
    });
    let formatted = formatted.map_err(|_| "cargo fmt panicked".to_string())?;
    let passed = match (formatted, passed) {
        (Err(f), Err(p)) => return Err(format!("{f}; {p}")),
        (formatted, passed) => {
            formatted?;
            passed?
        }
    };
    println!("crate-tests: ok, {passed} tests of {} crates", crates.len());
    Ok(())
}

/// spec 004 FR54: builds the tests of each of `crates` by itself, as `cargo test -p CRATE` does for whoever works on that one, with the features that it has then. Where all are asked in one
/// go, each has those of every other, and [`TEST_FEATURES`]. (Jan 1, 2027: two of 42 didn't build, slean-record for a day, slean-lean for some hours.)
fn each_alone(root: &Path, crates: &[&str]) -> Result<(), String> {
    let mut wrong = vec![];
    for c in crates {
        let started = Instant::now();
        let args = ["test", "--no-run", "--quiet", "-p", c];
        let built = cargo_command(root).args(args).status();
        let built = built.map_err(|e| format!("cargo {}: {e}", args.join(" ")))?;
        let says = if built.success() {
            "builds"
        } else {
            "DOESN'T BUILD"
        };
        println!("{c}: {says}, {} s", started.elapsed().as_secs());
        if !built.success() {
            wrong.push(*c);
        }
    }
    if !wrong.is_empty() {
        return Err(format!(
            "the tests of {} don't build by themselves (`cargo test -p CRATE`; what cargo said stands above)",
            wrong.join(", ")
        ));
    }
    println!(
        "crate-tests: ok, those of {} crates build, each by itself",
        crates.len()
    );
    Ok(())
}

/// The workspace's crates, by name.
fn members(root: &Path) -> Result<Vec<String>, String> {
    packages(root, |_| true)
}

/// The names of the workspace's crates of which `is` holds, by what cargo says of each.
fn packages(root: &Path, is: impl Fn(&serde_json::Value) -> bool) -> Result<Vec<String>, String> {
    let out = cargo_command(root)
        .args(["metadata", "--format-version", "1", "--no-deps"])
        .output()
        .map_err(|e| format!("cargo metadata: {e}"))?;
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).map_err(|e| {
        format!(
            "cargo metadata: {e}: {}",
            String::from_utf8_lossy(&out.stderr)
        )
    })?;
    let names = v["packages"].as_array().into_iter().flatten();
    let mut names: Vec<String> = names
        .filter(|p| is(p))
        .filter_map(|p| p["name"].as_str().map(str::to_string))
        .collect();
    names.sort();
    Ok(names)
}

/// `cargo xtask kernel-exports`.
pub fn exports_cmd(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    if let Some(a) = args.next() {
        return Err(format!("unknown argument {a}\n{USAGE}"));
    }
    let root = crate::util::repo_root();
    toolchain(&root, true)?;
    println!("kernel-exports: ok: {}", exports(&root, true)?);
    Ok(())
}

/// The toolchain built from `root`'s sources, with stock Lean and Lean's own sources beside it (the
/// tests compare with the one and read the other's test files): built now when `target/` holds
/// another one, and an error when it still is not theirs.
pub(crate) fn toolchain(root: &Path, any_library: bool) -> Result<PathBuf, String> {
    let toolchain = root.join("target/slean-toolchain");
    let fit = || toolchain_is_of(root, any_library);
    bring_toolchain(root, None, &|dir| made_of(dir, root, any_library))?;
    if let Err(why) = fit() {
        eprintln!("building the toolchain the checks run: {why}");
        // (by this program itself: its profile says how that's compiled, and not `cargo_command`)
        let own = std::env::current_exe().map_err(|e| e.to_string())?;
        let mut slean = Command::new(own);
        slean.current_dir(root).arg("slean");
        slean.args((!any_library).then_some("--library"));
        let built = slean.status().map_err(|e| format!("xtask slean: {e}"))?;
        if !built.success() {
            return Err("`xtask slean` failed".into());
        }
    }
    fit()?;
    crate::util::lean_sysroot()?;
    lean_sources(root)?;
    Ok(toolchain)
}

/// An error unless the toolchain in `target/` is one of `root`'s sources, its library made by its own compiler, or by any
/// where `any_library` will do.
pub(crate) fn toolchain_is_of(root: &Path, any_library: bool) -> Result<(), String> {
    made_of(&root.join("target/slean-toolchain"), root, any_library)
}

/// [`toolchain_is_of`] of the toolchain at `dir`, wherever that is.
pub(crate) fn made_of(dir: &Path, root: &Path, any_library: bool) -> Result<(), String> {
    crate::util::check_build_stamp(dir, &crate::util::source_key(root)?)?;
    match crate::dev_core::stood_in(dir) {
        Some(core) if !any_library => Err(format!(
            "its library is another compiler's, {} (spec 004 FR81)",
            core.display()
        )),
        _ => Ok(()),
    }
}

/// The name of a toolchain's directory, under `target/` and in an archive of it.
const TOOLCHAIN: &str = "slean-toolchain";

/// Puts a toolchain that `fits` in `root`'s `target/`, unless one is there: `given`, a toolchain's directory or an archive of
/// one (`slean-toolchain/…` in a `.tar.zst`), which has to fit, or that of another worktree of the same clone, if one does.
/// Commits that differ in tests of xtask's, texts or specs have the same sources, and one machine's build does for all.
pub(crate) fn bring_toolchain(
    root: &Path,
    given: Option<&Path>,
    fits: &dyn Fn(&Path) -> Result<(), String>,
) -> Result<(), String> {
    let there = root.join("target").join(TOOLCHAIN);
    if fits(&there).is_ok() {
        return Ok(());
    }
    let from = match given {
        Some(given) => given.to_path_buf(),
        None => {
            let trees = crate::git::out(root, &["worktree", "list", "--porcelain"])?;
            let of = |l: &str| Some(Path::new(l.strip_prefix("worktree ")?).join("target"));
            let mut theirs = trees.lines().filter_map(of).map(|t| t.join(TOOLCHAIN));
            match theirs.find(|t| fits(t).is_ok()) {
                Some(from) => from,
                None => return Ok(()),
            }
        }
    };
    let new = there.with_extension("new");
    crate::corpus::prepare::remove(&new)?;
    if from.is_dir() {
        crate::corpus::prepare::cow_copy(&from, &new)?;
    } else {
        slean_install::unpack_archive(&from, &new, TOOLCHAIN)?;
    }
    // (asked of the copy: who builds there now may have begun after it was looked at)
    fits(&new).map_err(|why| format!("{}: {why}", from.display()))?;
    crate::corpus::prepare::remove(&there)?;
    std::fs::rename(&new, &there).map_err(|e| format!("{}: {e}", there.display()))?;
    println!("the toolchain of these sources, from {}", from.display());
    Ok(())
}

/// spec 004 FR82: a toolchain's files as they are, each with its size and when it was written, a link with where it leads. A
/// check that changes one has whatever runs after it run on another slean than the commit's (Dec 23: `lake-smoke` put another
/// `lean` there; Dec 24: `lake-precompile-check` put a module of Lean's library there that says `A` is no letter).
pub(crate) struct Files {
    toolchain: PathBuf,
    are: BTreeMap<PathBuf, FileIs>,
}

type FileIs = (u64, Option<std::time::SystemTime>, Option<PathBuf>);

impl Files {
    pub(crate) fn of(toolchain: &Path) -> Files {
        // (a release's library is unpacked where it's first read: before, then, so that this is no change)
        let library = toolchain.join("lib/lean");
        let _ = slean_pack::install::open(&library.join(slean_pack::install::CORE));
        Files {
            toolchain: toolchain.to_path_buf(),
            are: files_below(toolchain),
        }
    }

    /// An error with the files that are others by now, new ones, or gone, the first of them by name.
    pub(crate) fn are_the_same(&self) -> Result<(), String> {
        let now = files_below(&self.toolchain);
        let all: std::collections::BTreeSet<&PathBuf> = self.are.keys().chain(now.keys()).collect();
        let mut changed = all.into_iter().filter(|f| self.are.get(*f) != now.get(*f));
        let Some(first) = changed.next() else {
            return Ok(());
        };
        let what = match (self.are.contains_key(first), now.contains_key(first)) {
            (false, _) => "is new",
            (_, false) => "is gone",
            _ => "is another",
        };
        let more = match changed.count() {
            0 => String::new(),
            n => format!(", and {n} more"),
        };
        Err(format!(
            "the toolchain {} was changed: {} {what}{more}",
            self.toolchain.display(),
            first.display()
        ))
    }

    /// Puts the toolchain aside when it was changed, as `<its name>.changed`: its stamp still says whose it is, and the next
    /// check would take it. (What was changed stays there to be looked at.)
    pub(crate) fn put_aside_if_changed(&self) -> Result<(), String> {
        if self.are_the_same().is_ok() {
            return Ok(());
        }
        let mut aside = self.toolchain.clone().into_os_string();
        aside.push(".changed");
        let aside = PathBuf::from(aside);
        crate::corpus::prepare::remove(&aside)?;
        match std::fs::rename(&self.toolchain, &aside) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                Err(format!("{}: {e}", self.toolchain.display()))
            }
            _ => {
                eprintln!("the changed toolchain is at {}", aside.display());
                Ok(())
            }
        }
    }
}

/// The files below `dir`, by their paths from there.
fn files_below(dir: &Path) -> BTreeMap<PathBuf, FileIs> {
    let mut files = BTreeMap::new();
    let mut left = vec![dir.to_path_buf()];
    while let Some(at) = left.pop() {
        for e in std::fs::read_dir(at).into_iter().flatten().flatten() {
            let (path, Ok(md)) = (e.path(), e.metadata()) else {
                continue;
            };
            if md.is_dir() {
                left.push(path);
                continue;
            }
            let leads = std::fs::read_link(&path).ok();
            let rel = path.strip_prefix(dir).unwrap_or(&path).to_path_buf();
            files.insert(rel, (md.len(), md.modified().ok(), leads));
        }
    }
    files
}

/// The version of Lean whose sources lie at `dir`, by what they build. `None` where that isn't said.
pub(crate) fn version_of_sources(dir: &Path) -> Option<String> {
    let text = std::fs::read_to_string(dir.join("src/CMakeLists.txt")).ok()?;
    let part = |name: &str| {
        let set = format!("set(LEAN_VERSION_{name} ");
        let value = text.lines().find_map(|l| l.trim().strip_prefix(&set))?;
        let end = value.find(|c: char| !c.is_ascii_digit());
        let digits = &value[..end.unwrap_or(value.len())];
        (!digits.is_empty()).then(|| digits.to_string())
    };
    Some([part("MAJOR")?, part("MINOR")?, part("PATCH")?].join("."))
}

/// An error unless the sources at `at` are those of the Lean that this slean is for (spec 004 FR90): their version.
fn are_of_this_lean(at: &Path) -> Result<String, String> {
    let own = slean_base::lean_release::VERSION;
    match version_of_sources(at) {
        Some(v) if v == own => Ok(v),
        there => Err(format!(
            "{} has the sources of Lean {}, and this slean is for Lean {own}: what reads them would say nothing of it",
            at.display(),
            there.as_deref().unwrap_or("(no version)")
        )),
    }
}

/// Lean's own sources at `target/lean4`, their version: there already, or linked to the oracle's checkout. Another Lean's are an error.
pub(crate) fn lean_sources(root: &Path) -> Result<String, String> {
    let at = root.join("target/lean4");
    if at.join("tests/elab").is_dir() {
        return are_of_this_lean(&at);
    }
    let checkout = crate::oracle::work_dir(None).join("src").join("lean4");
    if !checkout.join("tests/elab").is_dir() {
        return Err(format!(
            "no Lean sources at {} or {}: run the oracle once, or link a checkout of the pinned tag",
            at.display(),
            checkout.display()
        ));
    }
    let version = are_of_this_lean(&checkout)?;
    let _ = std::fs::remove_file(&at);
    slean_oracle::fetch::symlink_any(&checkout, &at)
        .map_err(|e| format!("{} -> {}: {e}", at.display(), checkout.display()))?;
    Ok(version)
}

/// A program of a crate's tests, as cargo built it.
struct Program {
    /// Its crate, with the feature of a second build.
    of: String,
    /// The crate's directory, where cargo runs its tests.
    dir: PathBuf,
    path: PathBuf,
}

/// The tests of `crates`, each to end within `limit` (after [`toolchain`]): how many passed, or why not: one that
/// failed (one that does not find what it needs does, spec 004 FR71), tests that did not build, or a crate that has none.
pub(crate) fn tests(root: &Path, crates: &[&str], limit: Duration) -> Result<u64, String> {
    let mut programs = all_built(root, crates)?;
    programs.sort_by_key(turn);
    let logs = root.join("target/crate-tests");
    std::fs::create_dir_all(&logs).map_err(|e| format!("{}: {e}", logs.display()))?;
    let own = std::env::var_os("LD_LIBRARY_PATH").unwrap_or_default();
    let libraries = std::env::join_paths(
        std::iter::once(rust_libraries(root)?).chain(std::env::split_paths(&own)),
    )
    .map_err(|e| e.to_string())?;
    let sysroot = crate::util::lean_sysroot()?;
    let begun = Instant::now();
    let times = Mutex::new(Vec::new());
    // (Each of them ran a test for every processor, and many tests start a `lean` or a session with as many threads again: a load of 2,300 on 174 processors. With
    // 32 at a time six crates take 132 and 141 s for 220 and 379, and one test is red for the others' work where it was four and seven; Dec 28.)
    let of_one = slean_oracle::machine::cpus().min(32).to_string();
    let of_one = &of_one;
    let run = |p: &Program| -> Result<(String, bool), String> {
        let from = begun.elapsed();
        let name = p.path.file_name().unwrap_or_default();
        let log = logs.join(format!("{}.log", name.to_string_lossy()));
        let open =
            |f: std::io::Result<std::fs::File>| f.map_err(|e| format!("{}: {e}", log.display()));
        let out = open(std::fs::File::create(&log))?;
        let err = open(out.try_clone())?;
        let ended = crate::util::wait_with_budget(
            Command::new(&p.path)
                .arg("--nocapture")
                .current_dir(&p.dir)
                .env("CARGO_MANIFEST_DIR", &p.dir)
                .env("LD_LIBRARY_PATH", &libraries)
                .env("LEAN_SYSROOT", &sysroot)
                .env("RUST_TEST_THREADS", of_one)
                // A test that does not find what it needs fails (spec 004 FR71), whatever the caller
                // exported.
                .env_remove(slean_test_env::MAY_SKIP)
                .stdout(out)
                .stderr(err),
            limit,
        );
        let mut times = times.lock().unwrap_or_else(|e| e.into_inner());
        times.push((begun.elapsed(), from, name.to_string_lossy().into_owned()));
        let text = std::fs::read(&log).map_err(|e| format!("{}: {e}", log.display()))?;
        let text = String::from_utf8_lossy(&text).into_owned();
        match ended {
            Ok(status) => Ok((text, status.success())),
            Err(e) => Ok((format!("{text}\n{e}\n"), false)),
        }
    };
    // (Most of what a program's tests start waits: with ten programs at once on 174 processors three fifths of these had nothing to do. With sixteen the last one ends
    // after 118 s for 140; Dec 25.)
    let most = (slean_oracle::machine::cpus() / 10).clamp(1, 16);
    let at_once = slean_oracle::room::at_once(6 * slean_oracle::room::GIB, most);
    let (ran, documented) = slean_base::sync::scope(|s| {
        let documented = s.spawn(|| documentation(root, crates, true, &logs, limit));
        let ran = crate::util::par_map(&programs, at_once, &run);
        (ran, documented.join())
    });
    let documented = documented.map_err(|_| "the documentation's tests panicked")??;
    let mut last = std::mem::take(&mut *times.lock().unwrap_or_else(|e| e.into_inner()));
    last.sort_unstable_by(|a, b| b.cmp(a));
    let when = |(to, from, name): &(Duration, Duration, String)| {
        let name = name
            .rsplit_once('-')
            .map_or(&name[..], |(target, _)| target);
        format!("{name} ({} to {} s)", from.as_secs(), to.as_secs())
    };
    let last: Vec<String> = last.iter().take(8).map(when).collect();
    println!("  the last programs to end: {}", last.join(", "));
    let mut said: BTreeMap<&str, (String, Vec<String>)> = BTreeMap::new();
    for (p, ran) in programs.iter().zip(ran) {
        let (mut text, mut right) = ran?;
        if verdict(&text, right, true).is_err() {
            let beside = verdict(&text, right, true).unwrap_err();
            (text, right) = run(p)?;
            if verdict(&text, right, true).is_ok() {
                println!("  {}: right alone; beside the others: {beside}", p.of);
            }
        }
        let of = said.entry(&p.of).or_default();
        match verdict(&text, right, true) {
            Ok(_) => of.0.push_str(&text),
            Err(e) => of.1.push(e),
        }
    }
    let (mut passed, mut wrong) = (0, Vec::new());
    match documented {
        Ok(n) => {
            println!("  the documentation's examples: {n} test(s) passed");
            passed += n;
        }
        Err(e) => {
            println!("  the documentation's examples: {e}");
            wrong.push(format!("the documentation's examples ({e})"));
        }
    }
    for (name, (text, failed)) in &said {
        let none = NO_TESTS.contains(name);
        let what = match &failed[..] {
            [] => verdict(text, true, none),
            some => Err(some.join("\n  ")),
        };
        match what {
            Ok(n) => {
                println!("  {name}: {n} test(s) passed");
                passed += n;
            }
            Err(e) => {
                println!("  {name}: {e}");
                let first: Vec<&str> = e.lines().take(4).map(str::trim).collect();
                wrong.push(format!("{name} ({})", first.join(" ")));
            }
        }
    }
    let without = crates
        .iter()
        .filter(|c| !said.contains_key(**c) && !NO_TESTS.contains(c));
    wrong.extend(without.map(|c| format!("{c} (cargo built no tests of it)")));
    if wrong.is_empty() {
        return Ok(passed);
    }
    Err(format!(
        "{} of {} crates are wrong ({passed} tests passed): {}\n  (what each program said: {})",
        wrong.len(),
        crates.len(),
        wrong.join("; "),
        logs.display()
    ))
}

/// spec 004 FR1: the examples in the documentation of `crates`, for a push that changes them: seconds, and what one says that may not compile
/// no other check reads (Dec 25: one named the wrong error, which a group of commits waited six minutes for).
pub(crate) fn examples(root: &Path, crates: &[&str]) -> Result<(), String> {
    let logs = root.join("target/crate-tests");
    std::fs::create_dir_all(&logs).map_err(|e| format!("{}: {e}", logs.display()))?;
    let ran = documentation(root, crates, false, &logs, Duration::from_secs(900))?;
    ran.map(drop).map_err(|e| {
        format!(
            "the examples in the documentation of {}: {e}",
            crates.join(", ")
        )
    })
}

/// The tests in the documentation of `crates`, most of which hold that something does not compile (what may not be sent to
/// another thread, or outlive a call): how many passed, or why not. (`cargo test --no-run` builds none of them.) Cargo asks no crate whose
/// `Cargo.toml` says `doctest = false`: that it has no example. Where the crates' tests are built already (`beside_tests`), all of them are
/// named with their features, so that cargo takes the libraries that the tests link: for the four that have examples alone it built
/// half of the workspace again, with other features (2:39 beside the tests, the last thing that the whole check waited for; Dec 25).
fn documentation(
    root: &Path,
    crates: &[&str],
    beside_tests: bool,
    logs: &Path,
    limit: Duration,
) -> Result<Result<u64, String>, String> {
    let of_these = |mut names: Vec<String>| {
        names.retain(|c| crates.contains(&c.as_str()));
        names
    };
    let never_asked = of_these(packages(root, has_example_never_asked)?);
    if !never_asked.is_empty() {
        return Ok(Err(format!(
            "nothing runs the examples in the documentation of {}: `doctest = false` in its Cargo.toml says that it has none",
            never_asked.join(", ")
        )));
    }
    // (rustdoc is told a library's name, which needn't be its crate's)
    let libraries = std::cell::RefCell::new(Vec::new());
    let have = of_these(packages(root, |p| {
        let of = asked_for_examples(p);
        let any = !of.is_empty();
        libraries.borrow_mut().extend(of);
        any
    })?);
    if have.is_empty() {
        return Ok(Ok(0));
    }
    let named: Vec<&str> = match beside_tests {
        true => crates.to_vec(),
        false => have.iter().map(String::as_str).collect(),
    };
    let mut args = vec!["test", "--doc", "--no-fail-fast"];
    named.iter().for_each(|c| args.extend(["-p", c]));
    let features = test_features(&named);
    if !features.is_empty() {
        args.extend(["--features", &features]);
    }
    eprintln!("cargo {}", args.join(" "));
    let log = logs.join("documentation.log");
    let open = |f: std::io::Result<std::fs::File>| f.map_err(|e| format!("{}: {e}", log.display()));
    let out = open(std::fs::File::create(&log))?;
    let err = open(out.try_clone())?;
    let mut cargo = cargo_command(root);
    if beside_tests {
        cargo.env("RUSTDOC", as_rustdoc(logs, &libraries.into_inner())?);
    }
    let ended = crate::util::wait_with_budget(cargo.args(&args).stdout(out).stderr(err), limit);
    let text = std::fs::read(&log).map_err(|e| format!("{}: {e}", log.display()))?;
    Ok(ended.and_then(|s| verdict(&String::from_utf8_lossy(&text), s.success(), true)))
}

/// What this binary is called where cargo starts it as `rustdoc` ([`as_rustdoc`]).
const AS_RUSTDOC: &str = "rustdoc-of-the-crates-with-examples";

/// A link to this binary in `dir`, for cargo to start as `rustdoc`: Rust's own for the libraries `of`, and nothing for any other. (`cargo test
/// --doc` starts it for each crate that it's told of, `doctest = false` or not, one after the other: a minute, of which slean-lean's reading
/// took 44 s and the four crates with an example one; Dec 25.)
fn as_rustdoc(dir: &Path, of: &[String]) -> Result<PathBuf, String> {
    let link = dir.join(AS_RUSTDOC);
    let made = || {
        std::fs::write(link.with_extension("txt"), of.join("\n"))?;
        let _ = std::fs::remove_file(&link);
        let this = std::env::current_exe()?;
        #[cfg(unix)]
        let made = std::os::unix::fs::symlink(this, &link);
        #[cfg(not(unix))]
        let made = std::fs::copy(this, &link).map(drop);
        made
    };
    made().map_err(|e| format!("{}: {e}", link.display()))?;
    Ok(link)
}

/// If this process was started as [`as_rustdoc`]'s: does what that one is for, and ends.
pub(crate) fn if_started_as_rustdoc() {
    let mut args = std::env::args_os();
    let this = PathBuf::from(args.next().unwrap_or_default());
    if this.file_name().is_none_or(|name| name != AS_RUSTDOC) {
        return;
    }
    let args: Vec<_> = args.collect();
    let of = std::fs::read_to_string(this.with_extension("txt")).expect("the crates with examples");
    let named = args.windows(2).find(|two| two[0] == "--crate-name");
    if named.is_some_and(|two| !of.lines().any(|c| two[1] == *c)) {
        std::process::exit(0);
    }
    let ended = Command::new("rustdoc").args(args).status();
    std::process::exit(ended.expect("Rust's own rustdoc").code().unwrap_or(1));
}

/// The libraries of the crate `p`, as `cargo metadata` tells of it, that cargo asks for the examples in their documentation, each by the name
/// that rustdoc is told.
fn asked_for_examples(p: &serde_json::Value) -> Vec<String> {
    let targets = p["targets"].as_array().into_iter().flatten();
    let asked = targets.filter(|t| t["doctest"] == true);
    asked
        .filter_map(|t| Some(t["name"].as_str()?.replace('-', "_")))
        .collect()
}

/// Whether the crate `p` has an example in its documentation that nothing runs, since its `Cargo.toml` says `doctest = false`. (slean-lean
/// has none, spec 004 FR34: what rustdoc would take for one there is Lean's, from the documentation of what is ported.)
fn has_example_never_asked(p: &serde_json::Value) -> bool {
    if p["name"] == "slean-lean" {
        return false;
    }
    let mut files = vec![];
    if let Some(manifest) = p["manifest_path"].as_str() {
        crate::util::walk(&Path::new(manifest).with_file_name("src"), &mut files);
    }
    let there = |f: &PathBuf| std::fs::read_to_string(f).is_ok_and(|text| has_example(&text));
    asked_for_examples(p).is_empty() && files.iter().any(there)
}

/// Whether a doc comment in `text`, a Rust file, has an example that rustdoc runs: Rust between fences, but for what it says to ignore, or an
/// indented block, which rustdoc takes for Rust.
fn has_example(text: &str) -> bool {
    let is_run = |tags: &str| {
        let of_rust = |t: &str| {
            let named = [
                "rust",
                "should_panic",
                "no_run",
                "compile_fail",
                "standalone_crate",
                "test_harness",
            ];
            let error = t
                .strip_prefix('E')
                .is_some_and(|n| n.parse::<u32>().is_ok());
            named.contains(&t) || t.starts_with("edition") || error
        };
        let mut tags = tags.split([',', ' ']).filter(|t| !t.is_empty());
        tags.all(of_rust)
    };
    let (mut fenced, mut after_none) = (false, true);
    for line in text.lines().map(str::trim_start) {
        let doc = line
            .strip_prefix("///")
            .or_else(|| line.strip_prefix("//!"));
        let Some(doc) = doc else {
            if line.starts_with('#') && line.contains("doc = include_str!") {
                return true;
            }
            (fenced, after_none) = (false, true);
            continue;
        };
        if let Some(tags) = doc.trim().strip_prefix("```") {
            if !fenced && is_run(tags) {
                return true;
            }
            fenced = !fenced;
        } else if !fenced && after_none && doc.starts_with("     ") && !doc.trim().is_empty() {
            return true;
        }
        after_none = doc.trim().is_empty();
    }
    false
}

/// The features that the tests of `crates` link with, as cargo's `--features` takes them.
fn test_features(crates: &[&str]) -> String {
    let of = TEST_FEATURES.iter().filter(|(c, _)| crates.contains(c));
    let of: Vec<String> = of.map(|(c, f)| format!("{c}/{f}")).collect();
    of.join(",")
}

/// The programs that take the longest, 20 seconds and more beside the others, the longest first: they begin in this order, before the others, or the
/// last of them would be all that's left to wait for. (Dec 25: slean-lean's began among the last, and ran 50 s after nine tenths of the others were
/// through. Dec 27: slean-rt's, new and not on this list, 66 s after every other.)
const LONG: &[(&str, &str)] = &[
    ("slean-lean", "unit"),
    ("slean-rt", "slean_rt"),
    ("slean-oracle", "slean_oracle"),
    ("slean-kernel-lean", "fast_kernel"),
    ("slean-kernel", "slean_kernel"),
    ("xtask", "xtask"),
    ("slean-cli", "imports_again"),
    ("slean-cli", "checks_alone"),
    ("slean-rt-core", "session_stop"),
    ("slean-rt", "nat_as_gmp"),
    ("slean-sat", "slean_sat"),
    ("slean-olean", "slean_olean"),
    ("slean-olean-abi", "validation"),
    ("slean-ir", "exe_object"),
    ("slean-ir", "slean_ir"),
    ("slean-rt-core", "runs"),
    ("slean-kernel", "perf_shapes"),
    ("slean-rt", "containers_stock"),
    ("slean-kernel", "recheck"),
    ("slean-ir", "exe_shim"),
    ("slean-cli", "errors_the_shell_takes"),
    ("slean-kernel-lean", "slean_kernel_lean"),
    ("slean-cli", "copies_of_other_modules"),
    ("slean-cli", "crashes"),
    ("slean-cli", "snapshots_refused"),
    ("slean-rt-core", "heap_reuse"),
];

/// Where `p` stands in [`LONG`], with a second feature or not; behind all of them if it isn't there. Cargo names a program for its target, and what
/// follows the last `-` for the build.
fn turn(p: &Program) -> usize {
    let name = p.path.file_name().unwrap_or_default().to_string_lossy();
    let target = name.rsplit_once('-').map_or(&*name, |(target, _)| target);
    let of = p.of.split('/').next().unwrap_or_default();
    let at = LONG.iter().position(|long| *long == (of, target));
    at.unwrap_or(LONG.len())
}

/// All the tests of `crates`, built: those that a second feature has, too.
fn all_built(root: &Path, crates: &[&str]) -> Result<Vec<Program>, String> {
    let mut programs = built_tests(root, crates, None, &[])?;
    for (c, feature) in SECOND_FEATURES.iter().filter(|(c, _)| crates.contains(c)) {
        programs.extend(built_tests(root, &[c], Some(feature), &[])?);
    }
    Ok(programs)
}

/// The program of the kernel's own tests, those in its sources, built as a release is: for a test that has all of Mathlib checked (`oracle decide-runs`).
pub(crate) fn kernels_own_tests(root: &Path) -> Result<PathBuf, String> {
    let its = built_tests(root, &["slean-kernel"], None, &["--release", "--lib"])?;
    match &its[..] {
        [one] => Ok(one.path.clone()),
        all => Err(format!("cargo built {} programs, not one", all.len())),
    }
}

/// Builds the tests of `crates` in one go, each crate with the features that its tests link with, or with `feature` besides, and
/// says which programs they are. (One crate at a time, each built the elaborator anew with other features than the one
/// before: 22 of the full check's minutes, where all of them together take 2 1/2; Dec 23.)
fn built_tests(
    root: &Path,
    crates: &[&str],
    feature: Option<&str>,
    how: &[&str],
) -> Result<Vec<Program>, String> {
    let mut args = vec![
        "test",
        "--no-run",
        "--message-format=json-render-diagnostics",
    ];
    args.extend(how);
    for c in crates {
        args.extend(["-p", c]);
    }
    let mut features = test_features(crates);
    if let Some(f) = feature {
        let comma = if features.is_empty() { "" } else { "," };
        features.push_str(&format!("{comma}{}/{f}", crates[0]));
    }
    if !features.is_empty() {
        args.extend(["--features", &features]);
    }
    eprintln!("cargo {}", args.join(" "));
    let out = cargo_command(root)
        .args(&args)
        .stderr(std::process::Stdio::inherit())
        .output()
        .map_err(|e| format!("cargo test --no-run: {e}"))?;
    if !out.status.success() {
        return Err("the tests did not build (what cargo said stands above)".into());
    }
    let program = |line: &str| -> Option<Program> {
        let v: serde_json::Value = serde_json::from_str(line).ok()?;
        if v["reason"] != "compiler-artifact" || v["profile"]["test"] != true {
            return None;
        }
        let dir = Path::new(v["manifest_path"].as_str()?)
            .parent()?
            .to_path_buf();
        let of = dir.file_name()?.to_str()?.to_string();
        Some(Program {
            of: feature.map_or(of.clone(), |f| format!("{of}/{f}")),
            dir,
            path: v["executable"].as_str()?.into(),
        })
    };
    let text = String::from_utf8_lossy(&out.stdout);
    Ok(text.lines().filter_map(program).collect())
}

/// Where Rust's shared library is, which a procedural macro's tests load and cargo names to them.
fn rust_libraries(root: &Path) -> Result<PathBuf, String> {
    let mut rustc = Command::new("rustc");
    let out = rustc
        .args(["--print", "target-libdir"])
        .current_dir(root)
        .output();
    let out = out.map_err(|e| format!("rustc --print target-libdir: {e}"))?;
    Ok(String::from_utf8_lossy(&out.stdout).trim().into())
}

/// Where the test that `line` of `output` says failed ended, and with which words: its thread, which has its name, says so. (A program that
/// was right alone has no other record of it: the second run writes over the first one's output.)
fn why_failed(output: &str, line: &str) -> Option<String> {
    let name = line.strip_prefix("test ")?.split(' ').next()?;
    let mut lines = output.lines();
    let at = lines.find_map(|l| {
        let (thread, at) = l.split_once(" panicked at ")?;
        let is_its = thread.strip_prefix("thread '")?.split('\'').next() == Some(name);
        is_its.then(|| at.trim_end_matches(':').to_string())
    })?;
    let is_of_it = |l: &&str| !l.is_empty() && !l.starts_with("note: ") && !l.starts_with("stack ");
    // (what rustc's allocator says of this machine's environment, line after line, before rustc says anything: with it the three were full)
    let of_the_allocator = |l: &&str| l.starts_with("<jemalloc>: ");
    let words = lines.filter(|l| !of_the_allocator(l)).take_while(is_of_it);
    let words: Vec<&str> = words.take(3).collect();
    let words = slean_oracle::slean::truncate(&words.join(" "), 300);
    Some(format!("{at}: {words}"))
}

/// Why `cargo test`, which wrote `output`, is red: each test that failed, and what it said.
pub(crate) fn why_red(output: &str) -> String {
    verdict(output, false, true).unwrap_err()
}

/// What a run of [`tests`] says (`output` with `--nocapture`, `succeeded` cargo's status): how many
/// tests passed, which must be some but for the crates that have none (`none`). A test program that
/// ends before its last test says nothing of the rest, whatever its status.
fn verdict(output: &str, succeeded: bool, none: bool) -> Result<u64, String> {
    if !succeeded {
        let mut failed: Vec<&str> = output
            .lines()
            .filter(|l| l.starts_with("test ") && l.ends_with("FAILED"))
            .collect();
        failed.sort_unstable();
        let why = |line: &&str| match why_failed(output, line) {
            Some(why) => format!("{line} ({why})"),
            None => line.to_string(),
        };
        return Err(if failed.is_empty() {
            "the tests did not build or run".into()
        } else {
            let failed: Vec<String> = failed.iter().map(why).collect();
            format!("tests failed:\n  {}", failed.join("\n  "))
        });
    }
    let count = |start: &str| output.lines().filter(|l| l.starts_with(start)).count();
    let started = output
        .lines()
        .filter(|l| l.starts_with("running ") && (l.ends_with(" tests") || l.ends_with(" test")))
        .count();
    let ended = count("test result: ");
    if ended != started {
        return Err(format!(
            "{started} test program(s) started and {ended} said how they ended: one stopped before its last test"
        ));
    }
    let passed: u64 = output
        .lines()
        .filter_map(|l| l.strip_prefix("test result: ok. "))
        .filter_map(|l| l.split_whitespace().next()?.parse::<u64>().ok())
        .sum();
    if passed == 0 && !none {
        return Err("no test ran (NO_TESTS lists the crates that have none)".into());
    }
    Ok(passed)
}

/// spec 014 FR115: the kernel's own test of how deep it goes beside stock Lean's, in a program built as a release is: what a level of a recursion takes is for the compiler to say, and
/// without optimization it's ten times as much.
fn goes_as_deep_as_leans(root: &Path) -> Result<(), String> {
    const TEST: &str = "a_check_goes_as_deep_as_leans";
    let how = ["--release", "--test", "as_deep_as_lean"];
    let its = built_tests(root, &["slean-kernel"], None, &how)?;
    let [program] = &its[..] else {
        return Err(format!("cargo built {} programs, not one", its.len()));
    };
    let mut run = Command::new(&program.path);
    run.args(["--exact", TEST, "--nocapture"])
        .current_dir(&program.dir)
        .env("CARGO_MANIFEST_DIR", &program.dir)
        .env("LEAN_SYSROOT", crate::util::lean_sysroot()?)
        .env_remove(slean_test_env::MAY_SKIP);
    let (out, in_time) =
        crate::util::run_with_budget(&mut run, CORE_LIMIT).map_err(|e| format!("{TEST}: {e}"))?;
    let said = [out.stdout, out.stderr].concat();
    verdict(
        &String::from_utf8_lossy(&said),
        in_time && out.status.success(),
        false,
    )?;
    println!("the kernel goes as deep as stock Lean's");
    Ok(())
}

/// The kernel of `root`'s sources on stock Lean's exports of `Init` and `Std` (of Mathlib too with
/// `mathlib`), on one thread and on every processor: a worker keeps what its earlier checks learnt,
/// so a declaration can pass on one count and never finish on another.
pub(crate) fn exports(root: &Path, mathlib: bool) -> Result<String, String> {
    goes_as_deep_as_leans(root)?;
    cargo(
        root,
        &[
            "build",
            "--release",
            "-p",
            "slean-kernel",
            "--bin",
            "slean-kcheck",
        ],
    )?;
    let target = std::env::var_os("CARGO_TARGET_DIR");
    let kcheck = target
        .map_or_else(|| root.join("target"), |t| root.join(t))
        .join("release/slean-kcheck");
    let many = std::thread::available_parallelism().map_or(16, |n| n.get());
    let mut checked = Vec::new();
    let libraries: &[(&str, Duration)] = &[
        ("Init", CORE_LIMIT),
        ("Std", CORE_LIMIT),
        ("Mathlib", MATHLIB_LIMIT),
    ];
    for &(library, limit) in &libraries[..if mathlib { 3 } else { 2 }] {
        let export = export(library)?;
        let mut counts = Vec::new();
        for threads in [1, many] {
            let start = std::time::Instant::now();
            let n = accepted(
                Command::new(&kcheck)
                    .arg(&export)
                    .args(["-j", &threads.to_string()]),
                limit,
            )
            .map_err(|e| format!("stock Lean's {library} on {threads} thread(s): {e}"))?;
            let took = start.elapsed().as_secs();
            println!("stock Lean's {library} on {threads} thread(s): {n} declarations, {took} s");
            counts.push(n);
        }
        if counts[0] != counts[1] {
            return Err(format!(
                "stock Lean's {library}: {} declarations checked on one thread, {} on {many}",
                counts[0], counts[1]
            ));
        }
        // spec 014 FR81, FR109: each declaration again, alone and with everything kept that Lean's kernel keeps: the same answer, and at most a quarter
        // more steps.
        if library != "Mathlib" {
            let n = accepted(
                Command::new(&kcheck)
                    .arg(&export)
                    .args(["-j", &many.to_string()])
                    .env("SLEAN_DEBUG", "recheck"),
                limit,
            )
            .map_err(|e| format!("stock Lean's {library}, both ways: {e}"))?;
            println!("stock Lean's {library}: {n} declarations come to the same both ways");
        }
        checked.push(format!("{library} ({} declarations)", counts[0]));
    }
    Ok(checked.join(", "))
}

/// The declarations a run of `slean-kcheck` accepted; an error when it fails, when it checked none,
/// or when it still runs at `limit` (killed then).
fn accepted(c: &mut Command, limit: Duration) -> Result<u64, String> {
    let (out, in_time) = crate::util::run_with_budget(c, limit).map_err(|e| e.to_string())?;
    if !in_time {
        return Err(format!(
            "the kernel did not finish in {} s and was killed",
            limit.as_secs()
        ));
    }
    let text = [
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    ]
    .concat();
    if !out.status.success() {
        return Err(format!(
            "the kernel does not accept it ({}): {}",
            out.status,
            text.trim()
        ));
    }
    // spec 014 FR31: its two checks of one declaration disagree, so one of them is wrong.
    if let Some(l) = text
        .lines()
        .find(|l| l.contains("then accepted when it was checked again"))
    {
        return Err(l.to_string());
    }
    text.lines()
        .find_map(|l| {
            let n = l.strip_prefix("accepted ")?;
            n.strip_suffix(" declarations")?.parse::<u64>().ok()
        })
        .filter(|&n| n > 0)
        .ok_or_else(|| format!("the kernel checked no declaration: {}", text.trim()))
}

/// Stock Lean's export of `library` (`Init` or `Std` of its toolchain, or the oracle's Mathlib), made
/// once per machine and version with its own `leanexport`.
fn export(library: &str) -> Result<PathBuf, String> {
    let home = std::env::var_os("HOME").ok_or("HOME is not set")?;
    let dir = PathBuf::from(home)
        .join(".cache/slean/kernel-exports")
        .join(crate::lean_src::DEFAULT_LEAN_VERSION);
    let (version, lean_path) = if library == "Mathlib" {
        let (commit, path) = mathlib()?;
        (format!("-{commit}"), Some(path))
    } else {
        (String::new(), None)
    };
    let at = dir.join(format!("{library}{version}.ndjson"));
    if at.is_file() {
        return Ok(at);
    }
    eprintln!("exporting stock Lean's {library} (once on this machine)");
    let bin = crate::util::lean_sysroot()?.join("bin");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let part = dir.join(format!("{library}.{}.part", std::process::id()));
    let file = std::fs::File::create(&part).map_err(|e| format!("{}: {e}", part.display()))?;
    // `leanexport` runs the `lean` it finds in `PATH`.
    let mut path = std::ffi::OsString::from(&bin);
    path.push(":");
    path.push(std::env::var_os("PATH").unwrap_or_default());
    let mut leanexport = users_command(bin.join("leanexport"));
    leanexport.arg(library).env("PATH", path).stdout(file);
    if let Some(p) = lean_path {
        leanexport.env("LEAN_PATH", p);
    }
    let made = leanexport.status();
    match made {
        Ok(s) if s.success() => std::fs::rename(&part, &at)
            .map(|()| at.clone())
            .map_err(|e| format!("{}: {e}", at.display())),
        other => {
            let _ = std::fs::remove_file(&part);
            Err(match other {
                Ok(s) => format!("stock Lean's leanexport {library}: {s}"),
                Err(e) => format!("stock Lean's leanexport {library}: {e}"),
            })
        }
    }
}

/// The oracle's Mathlib, whose `.olean` files stock Lean compiled: its commit, and the search path of
/// its files and its packages'.
pub(crate) fn mathlib() -> Result<(String, std::ffi::OsString), String> {
    let dir = crate::oracle::work_dir(None).join("src").join("mathlib4");
    let head = Command::new("git")
        .args(["rev-parse", "--short=12", "HEAD"])
        .current_dir(&dir)
        .output()
        .map_err(|e| format!("{}: {e}", dir.display()))?;
    let own = dir.join(".lake/build/lib/lean");
    if !head.status.success() || !own.join("Mathlib.olean").is_file() {
        return Err(format!(
            "no built Mathlib at {}: run `cargo xtask oracle mathlib-modules --cycle` once",
            dir.display()
        ));
    }
    let mut paths = vec![own];
    let packages = dir.join(".lake/packages");
    for p in std::fs::read_dir(&packages).map_err(|e| format!("{}: {e}", packages.display()))? {
        let lib = p
            .map_err(|e| format!("{}: {e}", packages.display()))?
            .path()
            .join(".lake/build/lib/lean");
        if lib.is_dir() {
            paths.push(lib);
        }
    }
    let path = std::env::join_paths(&paths).map_err(|e| e.to_string())?;
    let commit = String::from_utf8_lossy(&head.stdout).trim().to_string();
    Ok((commit, path))
}

/// Cargo, as each check here asks it of the crates' tests: without incremental compilation, whatever this machine's environment says. That puts a crate together of many small
/// objects, of which a linker takes those that somebody needs; without it there are few, and one brings along what clashes, or what nobody defines. So a test
/// can link in one way and not in the other. (Dec 28: slean-rt's own unit tests had the crate twice, `lean_array_mk` and 19 others; a landing's machines
/// compiled incrementally and were right, the cycle's didn't and were red.)
fn cargo_command(root: &Path) -> Command {
    let mut c = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()));
    c.current_dir(root).env("CARGO_INCREMENTAL", "0");
    c
}

fn cargo(root: &Path, args: &[&str]) -> Result<(), String> {
    let status = cargo_command(root)
        .args(args)
        .status()
        .map_err(|e| format!("cargo {}: {e}", args.join(" ")))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("`cargo {}` failed", args.join(" ")))
    }
}

#[cfg(test)]
mod tests {
    use super::{NO_TESTS, TOOLCHAIN, accepted, bring_toolchain, cargo_command, made_of, verdict};

    /// spec 004 FR54: the crates' tests are compiled and linked in one way on every machine.
    #[test]
    fn the_tests_are_built_alike_everywhere() {
        let c = cargo_command(".".as_ref());
        let mut told = c.get_envs();
        assert!(told.any(|(k, v)| k == "CARGO_INCREMENTAL" && v == Some("0".as_ref())));
    }
    use std::process::Command;
    use std::time::{Duration, Instant};

    /// spec 004 FR90: Lean's sources are taken where they're this Lean's, whichever way their version is written, and refused where they're another one's or
    /// don't say; both versions are named.
    #[test]
    fn the_sources_of_another_lean_are_refused() {
        let root = std::env::temp_dir().join(format!("slean-sources-{}", std::process::id()));
        let lean4 = root.join("target/lean4");
        std::fs::create_dir_all(lean4.join("tests/elab")).unwrap();
        std::fs::create_dir_all(lean4.join("src")).unwrap();
        let own = slean_base::lean_release::VERSION;
        let parts: Vec<&str> = own.split('.').collect();
        let with = |minor: &str, behind: &str| {
            let line = |name: &str, n: &str| format!("set(LEAN_VERSION_{name} {n}{behind})\n");
            let text = [("MAJOR", parts[0]), ("MINOR", minor), ("PATCH", parts[2])];
            let text = text.map(|(name, n)| line(name, n)).concat();
            // (one that's made of the three, as in Lean's)
            let text = format!("{text}set(LEAN_VERSION_STRING \"${{LEAN_VERSION_MAJOR}}\")\n");
            std::fs::write(lean4.join("src/CMakeLists.txt"), text).unwrap();
            super::lean_sources(&root)
        };
        for behind in ["", " CACHE STRING \"\""] {
            assert_eq!(with(parts[1], behind), Ok(own.to_string()));
            let why = with("7", behind).unwrap_err();
            let other = format!("Lean {}.7.{}", parts[0], parts[2]);
            assert!(why.contains(&other) && why.contains(own), "{why}");
        }
        std::fs::write(lean4.join("src/CMakeLists.txt"), "project(LEAN)\n").unwrap();
        assert!(super::lean_sources(&root).is_err());
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 004 FR74: a crate is asked for its examples if it has one that rustdoc runs, and what's in no doc comment is none.
    #[test]
    fn a_crate_without_an_example_is_not_built_for_it() {
        let has = |lines: &[&str]| super::has_example(&lines.join("\n"));
        let fenced = |tags: &str| {
            has(&[
                "    /// Says so.",
                "    ///",
                &format!("    /// ```{tags}"),
                "    /// a();",
                "    /// ```",
            ])
        };
        for tags in ["", "rust", "compile_fail,E0308", "no_run", "should_panic"] {
            assert!(fenced(tags), "{tags}");
        }
        for tags in ["text", "lean", "lean example", "ignore", "rust,ignore", "E"] {
            assert!(!fenced(tags), "{tags}");
        }
        assert!(has(&[
            "//! ```text",
            "//! a",
            "//! ```",
            "//!",
            "//! ```",
            "//! b();",
            "//! ```"
        ]));
        assert!(
            !has(&["//! ```text", "//! a", "//! ```", "//! b"]),
            "a fence's end is none's beginning"
        );
        assert!(
            has(&["/// It's so:", "///", "///     a();"]),
            "rustdoc takes it for Rust"
        );
        assert!(!has(&["/// - a", "///     and more of it"]));
        assert!(!has(&["// ```", "// a();", "// ```", "let a = \"```\";"]));
        assert!(has(&["#![doc = include_str!(\"../README.md\")]"]));
    }

    /// spec 004 FR74: a crate that says `doctest = false` and has an example is named, as nothing would run it.
    #[test]
    fn an_example_that_nothing_runs_is_told() {
        let dir = std::env::temp_dir().join(format!("slean-examples-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("src")).unwrap();
        let says = |doctest: bool, text: &str| {
            std::fs::write(dir.join("src/lib.rs"), text).unwrap();
            let manifest = dir.join("Cargo.toml");
            super::has_example_never_asked(&serde_json::json!({
                "name": "a",
                "manifest_path": manifest.to_str().unwrap(),
                "targets": [{"name": "a-library", "doctest": doctest}, {"name": "a", "doctest": false}],
            }))
        };
        let (with, without) = (
            "/// ```\n/// a();\n/// ```\nfn a() {}\n",
            "/// Says so.\nfn a() {}\n",
        );
        assert!(says(false, with));
        assert!(!says(true, with) && !says(false, without) && !says(true, without));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR82: a file of the toolchain's that a check wrote, removed or put there is named; one that was only read is no
    /// change, and neither is another link to it.
    #[test]
    fn a_changed_file_of_the_toolchain_s_is_named() {
        let d = std::env::temp_dir().join(format!("slean-changed-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let std = d.join("lib/lean/Std");
        std::fs::create_dir_all(&std).unwrap();
        for file in ["bin", "lib/lean/Std/A.slean", "lib/lean/Std/B.slean"] {
            std::fs::write(d.join(file), file).unwrap();
        }
        let files = super::Files::of(&d);
        std::fs::read(std.join("A.slean")).unwrap();
        std::fs::hard_link(d.join("bin"), d.with_extension("link")).unwrap();
        std::fs::remove_file(d.with_extension("link")).unwrap();
        files.are_the_same().unwrap();
        let says = |what: &str| {
            let said = files.are_the_same().unwrap_err();
            assert!(said.ends_with(what), "{said}");
        };
        std::fs::write(std.join("A.olean"), "wrong").unwrap();
        says("lib/lean/Std/A.olean is new");
        std::fs::write(d.join("bin"), "another").unwrap();
        says("bin is another, and 1 more");
        std::fs::write(d.join("bin"), "bin").unwrap();
        std::fs::remove_file(std.join("A.olean")).unwrap();
        std::fs::remove_file(std.join("B.slean")).unwrap();
        // (written again, it's another file, whatever is in it)
        says("bin is another, and 1 more");
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 004 FR82: a toolchain of the same sources is taken from another worktree, or from where it's said to be, a
    /// directory or an archive; one of other sources never is.
    #[test]
    fn a_toolchain_of_the_same_sources_is_taken_and_no_other() {
        let d = std::env::temp_dir().join(format!("slean-bring-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (one, two) = (d.join("one"), d.join("two"));
        std::fs::create_dir_all(one.join("engines/a")).unwrap();
        let git = |at: &std::path::Path, args: &[&str]| {
            let who = ["-c", "user.name=t", "-c", "user.email=t@example.com"];
            crate::git::out(at, &[&who[..], args].concat()).unwrap()
        };
        let commit = |at: &std::path::Path, file: &str, text: &str| {
            std::fs::write(at.join(file), text).unwrap();
            git(at, &["add", file]);
            git(at, &["commit", "--quiet", "-m", text]);
        };
        git(&one, &["init", "--quiet"]);
        commit(&one, "engines/a/lib.rs", "1");
        git(&one, &["worktree", "add", "--quiet", two.to_str().unwrap()]);
        // (a build's stamp, as `xtask slean` leaves it)
        let built = |at: &std::path::Path, dir: &std::path::Path| {
            std::fs::create_dir_all(dir).unwrap();
            crate::util::write_build_stamp(dir, at, "all-rust", None).unwrap();
        };
        let own = |at: &std::path::Path| at.join("target").join(TOOLCHAIN);
        let fits = |dir: &std::path::Path| made_of(dir, &two, true);
        let bring = |given: Option<&std::path::Path>| bring_toolchain(&two, given, &fits);
        built(&one, &own(&one));
        // A commit of other files has the same sources, one of these files hasn't.
        commit(&two, "notes.md", "a text");
        bring(None).unwrap();
        assert!(made_of(&own(&two), &two, true).is_ok());
        commit(&two, "engines/a/lib.rs", "2");
        bring(None).unwrap();
        assert!(made_of(&own(&two), &two, true).is_err());
        assert!(bring(Some(&own(&one))).is_err());
        // What's given is taken, unpacked where it's an archive.
        let (made, archive) = (d.join("made").join(TOOLCHAIN), d.join("made.tar.zst"));
        built(&two, &made);
        let mut tar = tar::Builder::new(Vec::new());
        tar.append_dir_all(TOOLCHAIN, &made).unwrap();
        let tar = zstd::encode_all(&tar.into_inner().unwrap()[..], 1).unwrap();
        std::fs::write(&archive, tar).unwrap();
        for given in [&made, &archive] {
            let _ = std::fs::remove_dir_all(own(&two));
            bring(Some(given)).unwrap();
            assert!(made_of(&own(&two), &two, true).is_ok());
        }
        // One that a check changed is put aside: nobody takes it again, though its stamp is that of these sources.
        let files = super::Files::of(&own(&two));
        files.put_aside_if_changed().unwrap();
        assert!(own(&two).is_dir());
        std::fs::write(own(&two).join("A.olean"), "wrong").unwrap();
        files.put_aside_if_changed().unwrap();
        let aside = own(&two).with_extension("changed");
        assert!(!own(&two).exists() && aside.join("A.olean").is_file());
        bring(None).unwrap();
        assert!(made_of(&own(&two), &two, true).is_err());
        bring(Some(&made)).unwrap();
        assert!(made_of(&own(&two), &two, true).is_ok() && !own(&two).join("A.olean").exists());
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 004 FR66, FR74: a failed test stops the push, and so do tests that did not build, a test
    /// program that ended before its last test with a status of 0, and a run of no test where the crate
    /// has some; a run where every test did its work passes, with its count (positive controls).
    #[test]
    fn a_failed_kernel_test_stops_the_push() {
        let first = "running 2 tests\ntest a ... ok\ntest b ... ok\n\ntest result: ok. 2 passed; 0 failed; 0 ignored\n";
        let second = "running 40 tests\n\ntest result: ok. 40 passed; 0 failed; 0 ignored\n";
        assert_eq!(
            verdict(&format!("{first}{second}"), true, false).unwrap(),
            42
        );
        let e = verdict(
            "test a ... FAILED\ntest result: FAILED. 1 passed\n",
            false,
            false,
        )
        .unwrap_err();
        assert!(e.contains("test a ... FAILED"), "{e}");
        // (where it ended, and why, of the test that failed and not of one that ends on purpose)
        let said = "thread 'b' (7) panicked at x.rs:1:1:\non purpose\nnote: run with\n\
                    thread 'a::c' (8) panicked at y.rs:2:3:\n<jemalloc>: Invalid conf pair\nassertion failed\n  left: 1\nnote: run with\n\
                    test b ... ok\ntest a::c ... FAILED\n";
        let e = verdict(said, false, false).unwrap_err();
        assert!(
            e.ends_with("test a::c ... FAILED (y.rs:2:3: assertion failed   left: 1)"),
            "{e}"
        );
        assert!(verdict("error: could not compile", false, false).is_err());
        let ended = format!("{first}running 40 tests\ntest c ... ok\n");
        assert!(
            verdict(&ended, true, false)
                .unwrap_err()
                .contains("2 test program(s) started and 1")
        );
        let nothing = "running 0 tests\n\ntest result: ok. 0 passed; 0 failed; 0 ignored\n";
        assert!(
            verdict(nothing, true, false)
                .unwrap_err()
                .contains("no test ran")
        );
        assert_eq!(verdict(nothing, true, true).unwrap(), 0);
        // The list holds crates of the workspace alone.
        let root = crate::util::repo_root();
        for c in NO_TESTS {
            assert!(
                ["crates", "engines", "ports"]
                    .iter()
                    .any(|d| root.join(d).join(c).is_dir()),
                "{c}"
            );
        }
    }

    /// spec 036 FR1: no code but `lean_release.rs` says which Lean slean implements: a branch for another release
    /// sets that file, and a check that named a version of its own compared slean with another Lean's
    /// results there. (Pinned source archives, tests' own data, comments, and the list of all versions that slean's releases are for, which is the same on every
    /// branch, may name one; positive control.)
    #[test]
    fn one_file_names_the_lean_release() {
        let version = |l: &str| {
            l.match_indices("4.3").any(|(i, _)| {
                let rest = l.as_bytes().get(i + 3..i + 6);
                rest.is_some_and(|r| r[0].is_ascii_digit() && r[1] == b'.' && r[2].is_ascii_digit())
            })
        };
        let named = |text: &str| -> Vec<usize> {
            let code = text.split("\n#[cfg(test)]\nmod ").next().unwrap_or(text);
            let of = |l: &str| {
                l.split(" // ").next().is_some_and(version) && !l.trim_start().starts_with("//")
            };
            let lines = code.lines().enumerate().filter(|(_, l)| of(l));
            lines.map(|(i, _)| i + 1).collect()
        };
        let sample = "// v4.36.0's\nlet a = \"4.36.0\";\nlet b = 4.35;\n    f(); // as v4.35.0\nlet c = \"v4.33.1\\n\";\n\n#[cfg(test)]\nmod tests {\n\"4.36.0\"";
        assert_eq!(named(sample), [2, 5]);
        let root = crate::util::repo_root();
        let mut files = Vec::new();
        for dir in ["engines", "xtask"] {
            crate::util::walk(&root.join(dir), &mut files);
        }
        let mut found = Vec::new();
        let mut read = 0;
        for f in files {
            let rel = f
                .strip_prefix(&root)
                .unwrap()
                .to_string_lossy()
                .into_owned();
            let own = [
                "engines/slean-base/src/lean_release.rs",
                "engines/slean-base/src/releases.rs",
                "xtask/src/lean_src.rs",
            ]
            .contains(&rel.as_str());
            if own || !rel.ends_with(".rs") || !rel.contains("/src/") || rel.contains("tests") {
                continue;
            }
            read += 1;
            let text = std::fs::read_to_string(&f).unwrap();
            found.extend(named(&text).iter().map(|l| format!("{rel}:{l}")));
        }
        assert!(read > 300, "{read} files");
        assert!(
            found.is_empty(),
            "a Lean version beside lean_release.rs: {found:#?}"
        );
    }

    /// spec 004 FR71: no check and no test finds stock Lean by itself: each asks slean-test-env, which refuses
    /// another version's and slean's, with the path that `--reference` or `--stock` gives too. (Positive control;
    /// what slean itself looks for with `LEAN_SYSROOT` is its own toolchain.)
    #[test]
    fn stock_lean_is_asked_for_in_one_place() {
        let ways = [
            "var(\"LEAN_SYSROOT\")",
            "var_os(\"LEAN_SYSROOT\")",
            "args.value(\"reference\")",
            "args.value(\"stock\")",
            "\"--print-prefix\"",
        ];
        // (what asks slean-test-env with it, on the same line)
        let asks = ["stock_program(", "stock_dir(", "stock_option("];
        let finds = |text: &str| -> Vec<usize> {
            let lines = text.lines().enumerate();
            let has = |l: &str, any: &[&str]| any.iter().any(|w| l.contains(w));
            let found = lines.filter(|(_, l)| has(l, &ways) && !has(l, &asks));
            found.map(|(i, _)| i + 1).collect()
        };
        let sample = "let a = std::env::var(\"LEAN_SYSROOT\");\ncmd.env(\"LEAN_SYSROOT\", x);\nPathBuf::from(args.value(\"stock\").ok_or(U)?)\nlet d = args.value(\"stock\").map(PathBuf::from);\nlet r = stock_dir(args.value(\"stock\"))?;\nmatch args.value(\"reference\") {";
        assert_eq!(finds(sample), [1, 3, 4, 6]);
        // slean's own search, and the runs of its Lake's tests that set the variable by hand.
        let own = [
            "engines/slean-test-env/src/lib.rs",
            "engines/slean-driver/src/",
            "engines/slean-ir/src/",
            "ports/slean-lake/src/",
            // `Lean.findSysroot`
            "ports/slean-lean/src/data/util/path.rs",
            "xtask/src/tcb.rs",
            // which refuses it in slean's own code outside one file
            "xtask/src/one_answer.rs",
            // `stock_option`, which asks on its next lines
            "xtask/src/util.rs",
        ];
        let root = crate::util::repo_root();
        let mut files = Vec::new();
        for dir in ["engines", "ports", "xtask"] {
            crate::util::walk(&root.join(dir), &mut files);
        }
        let mut found = Vec::new();
        for f in files {
            let rel = f
                .strip_prefix(&root)
                .unwrap()
                .to_string_lossy()
                .into_owned();
            if !rel.ends_with(".rs") || own.iter().any(|o| rel.starts_with(o)) {
                continue;
            }
            let text = std::fs::read_to_string(&f).unwrap();
            found.extend(finds(&text).iter().map(|l| format!("{rel}:{l}")));
        }
        assert!(found.is_empty(), "not asked of slean-test-env: {found:#?}");
    }

    /// spec 004 FR74: the programs that begin first, each in its turn, are there: a crate's own tests by its name, or a file or directory of its `tests/`.
    #[test]
    fn the_longest_programs_are_there() {
        use super::{LONG, Program, turn};
        let root = crate::util::repo_root();
        for (i, (of, target)) in LONG.iter().enumerate() {
            let dir = crate::util::crate_dir(&root, of).join("tests");
            let there = of.replace('-', "_") == *target
                || dir.join(format!("{target}.rs")).is_file()
                || dir.join(target).join("main.rs").is_file();
            assert!(there, "{of}: {target}");
            let p = |of: &str, target: &str| Program {
                of: of.into(),
                dir: "x".into(),
                path: format!("target/debug/build/{of}/{target}-0123456789abcdef").into(),
            };
            assert_eq!(turn(&p(of, target)), i, "{of}: {target}");
            assert_eq!(turn(&p(&format!("{of}/memcheck"), target)), i);
            assert_eq!(turn(&p(of, "another")), LONG.len());
        }
    }

    /// spec 004 FR71: no test skips itself: in every crate's sources, one that lacks what it needs
    /// asks slean-test-env, which fails it (positive control: the ways tests did it are found).
    #[test]
    fn no_test_skips_itself() {
        let skips = |text: &str| -> Vec<usize> {
            text.lines()
                .enumerate()
                .filter(|(_, l)| {
                    let l = l.trim_start();
                    !l.starts_with("//")
                        && l.contains("println!(")
                        && ["\"skipped", ": skipped\"", "\"skipping test"]
                            .iter()
                            .any(|s| l.contains(s))
                })
                .map(|(i, _)| i + 1)
                .collect()
        };
        let ways = "eprintln!(\"skipped: no Lean\");\n// eprintln!(\"skipped\");\n    eprintln!(\"LEAN_SYSROOT unset: skipped\");\nprintln!(\"ok\");";
        assert_eq!(skips(ways), [1, 3]);
        let root = crate::util::repo_root();
        let mut files = Vec::new();
        crate::util::walk_crates(&root, &mut files);
        crate::util::walk(&root.join("xtask"), &mut files);
        let mut found = Vec::new();
        let mut read = 0;
        for f in files
            .iter()
            .filter(|f| f.extension().is_some_and(|e| e == "rs"))
        {
            let rel = f.strip_prefix(&root).unwrap();
            if rel.starts_with("engines/slean-test-env") || rel.ends_with("xtask/src/tcb.rs") {
                continue;
            }
            read += 1;
            for line in skips(&std::fs::read_to_string(f).unwrap()) {
                found.push(format!("{}:{line}", rel.display()));
            }
        }
        assert!(read > 500, "{read} files read");
        assert!(
            found.is_empty(),
            "these skip themselves (spec 004 FR71): {found:?}"
        );
    }

    /// spec 004 FR66: a kernel that does not finish an export stops the push at the limit instead of
    /// hanging it, and so do one that rejects it and one that checks nothing; an accepted export's
    /// count is read (positive control).
    #[test]
    fn a_kernel_that_does_not_finish_an_export_stops_the_push() {
        let start = Instant::now();
        let hung = accepted(Command::new("sleep").arg("60"), Duration::from_secs(1)).unwrap_err();
        assert!(hung.contains("did not finish in 1 s"), "{hung}");
        assert!(start.elapsed() < Duration::from_secs(20));
        let long = Duration::from_secs(20);
        let echo = |s: &str| accepted(Command::new("echo").arg(s), long);
        assert_eq!(echo("accepted 58547 declarations").unwrap(), 58547);
        assert!(echo("accepted 0 declarations").is_err());
        assert!(echo("nothing").is_err());
        assert!(accepted(&mut Command::new("false"), long).is_err());
    }
}
