//! `cargo xtask pre-push`: the checks every push must pass, run on exactly what would be
//! pushed. The rule (Dec 8): before every push, rebase on the latest `main` and build the whole
//! workspace on the rebased tree; a push that breaks the build is fixed by its author within
//! minutes. CI runs the same build after the push; this catches it before.

use crate::util::{Args, repo_root};
use slean_base::sync::{Arc, Mutex};
use std::io::Write as _;
use std::path::Path;
use std::process::Command;
use std::sync::mpsc;
use std::time::{Duration, Instant};

pub const USAGE: &str = "  pre-push [--base REF] [--tests] [--no-fetch]
      What the commits since REF (origin/main, fetched first) must pass before anybody else sees them: they lie on
      REF, nothing is uncommitted, and no untracked Rust file is built with them; then, beside one another: their messages, names and
      files (a `Sweep:` line in a bug's fix, spec 006 FR14; `Soundness-Fix:` in the kernel's, spec 035 FR35; who approved a
      difference; no internal name), `cargo fmt`, spec-check, stage5-ratchet, what is built again, the checks of the sources
      (unsafe-report, byname-check, env-check, concurrency-check, panic-positions, builtin-attrs, const-check, lossy-check, import-doors, one-answer,
      global-state), xtask's own tests, the
      examples in the documentation of every crate that they touch, what the proofs are tied to; where they change code, every
      target by the compiler and the lints; where they change a crate's sources, abi-verify; where they touch them the elaborator's
      smoke check, the other systems, the proofs and the kernel's checks. A check that's red stops no other, and all of them are
      listed at the end; last it names what it left out.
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
fn cargo_in(args: &[&str], target: Option<&str>) -> Result<(), Red> {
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
    let out = c.output();
    let out = out.map_err(|e| Red::Wrong(format!("cargo {}: {e}", args.join(" "))))?;
    if out.status.success() {
        return Ok(());
    }
    let [out, err] = [out.stdout, out.stderr].map(|b| String::from_utf8_lossy(&b).into_owned());
    eprint!("{out}{err}");
    Err(red(args, &out, &err))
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
        if !line.starts_with("error") || counts_others(line) {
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

/// Whether `line`, an error by its first word, only says that there were some: errors of the compiler's, or tests that failed, which say themselves why
/// ([`crate::tcb::why_red`]).
fn counts_others(line: &str) -> bool {
    let first = [
        "could not compile",
        "aborting due to",
        "test failed, to rerun pass",
        "doctest failed, to rerun pass",
    ];
    let said = line.strip_prefix("error: ").unwrap_or_default();
    // ("1 target failed:", with their names below)
    let targets = said.trim_end_matches(':').split_once(' ');
    let targets = targets.filter(|(n, _)| n.parse::<usize>().is_ok());
    first.iter().any(|f| said.starts_with(f))
        || targets.is_some_and(|(_, what)| matches!(what, "target failed" | "targets failed"))
}

fn cargo(args: &[&str]) -> Result<(), Red> {
    cargo_in(args, None)
}

/// Why cargo's run that wrote `out` and `err`, and failed, is red: what doesn't compile, the files that aren't formatted, or the tests that failed.
fn red(args: &[&str], out: &str, err: &str) -> Red {
    let says = |wrong: String| format!("`cargo {}` failed:\n  {wrong}", args.join(" "));
    match (errors(err), misformatted(out)) {
        (errors, _) if !errors.is_empty() => Red::Unbuilt(says(errors.join("\n  "))),
        (_, places) if !places.is_empty() => {
            Red::Wrong(says(format!("not formatted: {}", places.join(", "))))
        }
        _ => Red::Wrong(says(crate::tcb::why_red(out))),
    }
}

/// Why a check is red.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Red {
    Wrong(String),
    /// The code doesn't compile, by what the compiler says of all of it.
    Broken(String),
    /// What it runs didn't build: [`Red::Broken`] says why where that's known, and then it has nothing to add.
    Unbuilt(String),
}

impl From<String> for Red {
    fn from(why: String) -> Red {
        Red::Wrong(why)
    }
}

/// spec 004 FR1: how long a push is asked at the most, by the clock. (The coordinator for vjeux, Dec 30, 2026. This took two to
/// seven minutes on a machine of its own, and up to 45 on one that others use: the lints, the other systems, the kernel's random declarations. vjeux' rule of Dec 27 is less than five for
/// all that a landing waits for.)
const AT_MOST: Duration = Duration::from_secs(120);

/// spec 004 FR1: what was asked of a push, each check to its end whatever another one said (Dec 27: it ended at the first red, and an author came back six
/// times for what two runs could have told), or until [`AT_MOST`] is over.
#[derive(Default)]
struct Asked {
    /// What each check says, by its name, in the order in which they were asked.
    said: Mutex<Vec<(&'static str, Said)>>,
    /// Whether the time is over, for these and what's asked [within](Asked::within) one of them.
    is_over: Arc<Mutex<bool>>,
}

/// spec 004 FR1: who asks a check of a push's once more, by its line in the checks' table: whoever pushes hears of it from there where [`AT_MOST`] was over before it had an end
/// ([`crate::checks::asked_after`]). A check without a line here is asked by nobody else, and is red when it's late: what a commit's own message and lines say.
const AGAIN: &[(&str, &str)] = &[
    ("spec-check", "spec-check"),
    ("cargo fmt --check", "crate-tests"),
    ("unsafe-report", "unsafe-report"),
    ("byname-check", "byname-check"),
    ("env-check", "env-check"),
    ("concurrency-check", "concurrency-check"),
    ("lossy-check", "lossy-check"),
    ("import-doors", "import-doors"),
    ("one-answer", "one-answer"),
    ("global-state", "global-state"),
    ("abi-verify", "abi-verify"),
    ("lints", "lints"),
    // (each of these runs a toolchain, and none is built without that archive)
    (
        "the runtime's archive with its own features",
        "oracle slean-tests",
    ),
    // (it builds `slean-kcheck`)
    ("the runtime's heap alone", "kernel-exports"),
    ("other-systems", "other-systems"),
    ("xtask's own tests", "crate-tests xtask"),
    ("the examples in the documentation", "crate-tests"),
    ("the tests of the crates", "crate-tests"),
    ("the proofs and what they are tied to", "proof-check --lean"),
    ("the kernel's checks", "crate-tests slean-kernel"),
    ("elab-smoke", "elab-smoke"),
];

/// What a push whose time is over says of `late`, the checks that have no end yet: who asks each of them now ([`AGAIN`]); an error that names those that nobody does.
fn left_to_others(
    late: &[&'static str],
    changed: &[&str],
    is_there: impl Fn(&str) -> bool + Copy,
) -> Result<String, String> {
    let (mut said, mut alone) = (Vec::new(), Vec::new());
    for name in late {
        let row = AGAIN.iter().find(|(check, _)| check == name);
        match row.and_then(|(_, row)| crate::checks::asked_after(row, changed, is_there)) {
            Some(crate::checks::When::Merge) => said.push(format!("{name} (its landing asks it)")),
            Some(_) => said.push(format!("{name} (`main` asks it, once it has landed)")),
            None => alone.push(*name),
        }
    }
    match alone.is_empty() {
        true => Ok(said.join(", ")),
        false => Err(format!(
            "no answer after {} s, and nobody asks it again: {}. Run this once more, with fewer others on the machine",
            AT_MOST.as_secs(),
            alone.join(", ")
        )),
    }
}

/// What's known of a check of a push.
enum Said {
    /// It runs, or hasn't begun.
    Nothing,
    Right,
    Wrong(Red),
}

/// A check of a push: what it left out if it's right, else why it's red.
type Check<'a> = Box<dyn FnOnce() -> Result<Option<String>, Red> + Send + 'a>;

/// `check` as one of a push's that leaves out nothing.
fn whole<'a, T>(check: impl FnOnce() -> Result<T, String> + Send + 'a) -> Check<'a> {
    Box::new(|| check().map(|_| None).map_err(Red::Wrong))
}

impl Asked {
    /// Asks `check`, and what it gives if it's right.
    fn ask<T>(&self, name: &'static str, check: impl FnOnce() -> Result<T, String>) -> Option<T> {
        self.ask_at(self.place(name), name, || check().map_err(Red::Wrong))
    }

    /// The place of a check in the list, which is that in which they were named here.
    fn place(&self, name: &'static str) -> usize {
        let mut said = self.said.lock().unwrap_or_else(|e| e.into_inner());
        said.push((name, Said::Nothing));
        said.len() - 1
    }

    /// The checks of one of these ([`tcb_checks`]): when the time is over, it's over for both.
    fn within(&self) -> Asked {
        Asked {
            is_over: self.is_over.clone(),
            ..Asked::default()
        }
    }

    /// Whether the time is over, until this is dropped.
    fn is_over(&self) -> slean_base::sync::MutexGuard<'_, bool> {
        self.is_over.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// The checks that have said nothing yet, once `most` is over; none if each has before. (Asked beside them, and it's told that they have.) From then on nobody says anything more, and none
    /// begins: what they run is ended, and would be red for that.
    fn late(&self, most: Duration, ended: &mpsc::Receiver<()>) -> Vec<&'static str> {
        if !matches!(
            ended.recv_timeout(most),
            Err(mpsc::RecvTimeoutError::Timeout)
        ) {
            return Vec::new();
        }
        let mut is_over = self.is_over();
        let said = self.said.lock().unwrap_or_else(|e| e.into_inner());
        let late = said
            .iter()
            .filter(|(_, said)| matches!(said, Said::Nothing));
        let late: Vec<_> = late.map(|(name, _)| *name).collect();
        *is_over = !late.is_empty();
        late
    }

    /// Asks each of `lanes` beside the others, as many at once as the memory has room for: its checks one after the other, whatever each says. What
    /// they left out.
    fn ask_beside(&self, mut lanes: Vec<Vec<(&'static str, Check)>>) -> Vec<String> {
        lanes.retain(|lane| !lane.is_empty());
        // (held until the last of them has ended: what a check starts counts what's free without it)
        let room = slean_oracle::room::take(LANE, lanes.len().max(1));
        self.ask_lanes(lanes, room.at_once)
    }

    /// [`Asked::ask_beside`], for `most` and no longer: then `is_late` is told which checks have said nothing yet, what they've started is ended, and this
    /// process with it, by what `is_late` gives.
    fn ask_for(
        &self,
        most: Duration,
        lanes: Vec<Vec<(&'static str, Check)>>,
        is_late: impl FnOnce(&[&'static str]) -> Result<(), String> + Send,
    ) -> Vec<String> {
        slean_base::sync::scope(|s| {
            let (ended, waits) = mpsc::channel();
            s.spawn(move || {
                let late = self.late(most, &waits);
                if late.is_empty() {
                    return;
                }
                let said = is_late(&late);
                if let Err(why) = &said {
                    eprintln!("error: {why}");
                }
                let _ = std::io::stdout().flush();
                slean_oracle::process::end_all_and_exit(i32::from(said.is_err()));
            });
            let left = self.ask_beside(lanes);
            let _ = ended.send(());
            left
        })
    }

    /// [`Asked::ask_beside`], `at_once` of the lanes at once.
    fn ask_lanes(&self, lanes: Vec<Vec<(&'static str, Check)>>, at_once: usize) -> Vec<String> {
        let lanes = lanes.into_iter().map(|lane| {
            let placed = lane
                .into_iter()
                .map(|(name, check)| (self.place(name), name, check));
            Mutex::new(placed.collect::<Vec<_>>())
        });
        let lanes: Vec<_> = lanes.collect();
        let left = crate::util::par_map(&lanes, at_once, |lane| {
            let lane = std::mem::take(&mut *lane.lock().unwrap_or_else(|e| e.into_inner()));
            let ask = |(at, name, check)| self.ask_at(at, name, check).flatten();
            lane.into_iter().filter_map(ask).collect::<Vec<String>>()
        });
        left.concat()
    }

    /// Whether some check found that the code doesn't compile.
    fn is_broken(&self) -> bool {
        let said = self.said.lock().unwrap_or_else(|e| e.into_inner());
        said.iter()
            .any(|(_, said)| matches!(said, Said::Wrong(Red::Broken(_))))
    }

    fn ask_at<T>(
        &self,
        place: usize,
        name: &'static str,
        check: impl FnOnce() -> Result<T, Red>,
    ) -> Option<T> {
        if *self.is_over() {
            return None;
        }
        eprintln!("pre-push: {name}");
        let began = Instant::now();
        // (a check that panics is red, too, and the others go on)
        let said = std::panic::catch_unwind(std::panic::AssertUnwindSafe(check))
            .unwrap_or_else(|_| Err(Red::Wrong("it panicked".to_string())));
        let took = began.elapsed().as_secs_f64();
        // (held until it's said and noted: a check is late or it isn't)
        let is_over = self.is_over();
        if *is_over {
            return None;
        }
        let (said, right) = match said {
            Ok(t) => {
                eprintln!("pre-push: {name}: right, {took:.1} s");
                (Said::Right, Some(t))
            }
            Err(why) => {
                let (Red::Wrong(says) | Red::Broken(says) | Red::Unbuilt(says)) = &why;
                eprintln!("pre-push: {name}: RED, {took:.1} s: {says}");
                (Said::Wrong(why), None)
            }
        };
        self.said.lock().unwrap_or_else(|e| e.into_inner())[place].1 = said;
        right
    }

    /// All that's red, each with its reason. What didn't build where another check says why the code doesn't compile counts as not asked.
    fn verdict(&self) -> Result<(), String> {
        let broken = self.is_broken();
        let said = self.said.lock().unwrap_or_else(|e| e.into_inner());
        let (mut all, mut not_asked) = (Vec::new(), Vec::new());
        for (name, said) in said.iter() {
            match said {
                Said::Nothing | Said::Right => {}
                Said::Wrong(Red::Unbuilt(_)) if broken => not_asked.push(*name),
                Said::Wrong(Red::Wrong(says) | Red::Broken(says) | Red::Unbuilt(says)) => {
                    all.push(format!("{}. {name}: {}", all.len() + 1, says.trim_end()));
                }
            }
        }
        if all.is_empty() {
            return Ok(());
        }
        let not_asked = match &not_asked[..] {
            [] => String::new(),
            names => format!(
                "\nNot asked, because the code doesn't compile: {}",
                names.join(", ")
            ),
        };
        let are = if all.len() == 1 {
            "check is"
        } else {
            "checks are"
        };
        Err(format!(
            "{} {are} red:\n{}{not_asked}",
            all.len(),
            all.join("\n")
        ))
    }
}

/// What a lane of checks holds of the memory, about: the compiler with the elaborator, `abi-verify`, xtask's tests (4 to 8 GiB each, Dec 27).
const LANE: u64 = 8 * slean_oracle::room::GIB;

/// spec 004 FR1: the toolchain's runtime archive type-checked with its own features: `xtask slean`
/// builds `slean-rt-static --features abi` on its own, where the workspace's feature unification
/// turns its crates' other features on (Dec 18: ccc072c4 type-checked in the workspace and broke every
/// toolchain build, calling a module only slean-rt-core's `lean-lib` has).
fn rt_static_check() -> Result<(), Red> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let (build, _) = crate::stdlib::rt_static_command(&cargo, &repo_root(), false);
    let args = check_args(build.get_args().map(|a| a.to_string_lossy().into_owned()));
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    cargo_in(&args, Some("prepush-rt-static"))
}

/// spec 010 FR51: slean-rt-core's heap alone (`--no-default-features`, slean-kcheck's allocator)
/// type-checked when the commits change slean-rt-core: the workspace's build turns its `runtime`
/// feature on, and a heap-only build broke unseen (Dec 19: c6ff2806c).
fn rt_heap_only_check() -> Result<(), Red> {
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

/// spec 004 FR66: whether the pushed files touch the trusted kernel. Such a push runs its tests before anybody builds on it.
fn touches_tcb(files: &[&str]) -> bool {
    let is_its = |f: &&str| crate::checks::KERNEL.iter().any(|d| f.starts_with(d));
    files.iter().any(is_its)
}

/// spec 004 FR66: what a change of the kernel runs before anybody builds on it, beside the lints (those that slean-kernel denies among them, spec 014
/// FR82: an index read from the input is checked): against a toolchain of these sources, its tests, its adversarial soundness suites among them, and
/// the known proofs of `False`. (The exports that a kernel alone reads, and random declarations and exports, are the landing's: `checks::OF_THE_KERNEL`. Stock Lean's `Init` and `Std`
/// whole, the corpus's packages and the files that need `native_decide` are `main`'s.)
fn tcb_checks(asked: &Asked) -> Result<(), Red> {
    let root = &repo_root();
    eprintln!("pre-push: the commits touch the trusted kernel (spec 004 FR66)");
    // The kernel's checks read verdicts, not what a module's build makes: another compiler's library
    // will do (spec 004 FR81), four minutes saved each time a source of the compiler moved.
    crate::tcb::toolchain(root, true).map_err(Red::Unbuilt)?;
    let this = std::env::current_exe().map_err(|e| e.to_string())?;
    let oracle = |of: &'static [&'static str]| {
        let this = &this;
        whole(move || {
            let ran = Command::new(this).arg("oracle").args(of).status();
            match ran.is_ok_and(|status| status.success()) {
                true => Ok(()),
                false => Err(format!("`cargo xtask oracle {}` failed", of.join(" "))),
            }
        })
    };
    let limit = Duration::from_secs(600);
    let asked = asked.within();
    asked.ask_beside(vec![
        vec![(
            "the kernel's tests",
            whole(
                || match crate::tcb::tests(root, crate::tcb::KERNEL_CRATES, limit)? {
                    0 => Err("no test ran".to_string()),
                    tests => Ok(eprintln!("pre-push: {tests} tests of the kernel's passed")),
                },
            ),
        )],
        vec![(
            "the known proofs of `False`",
            oracle(&["soundness-corpus", "--filter", "tests/soundness/lean/"]),
        )],
    ]);
    asked.verdict().map_err(Red::Wrong)
}

/// The checks of the sources, which take seconds each: every push, and once more in the full check (each has a row of
/// its own in `checks.rs`).
fn sources<'a>(root: &'a Path, since: &'a str) -> Vec<(&'static str, Check<'a>)> {
    vec![
        // spec 003 FR1: the crates that forbid unsafe code, the budgets of those that may not, the glue's lint.
        (
            "unsafe-report",
            whole(|| crate::unsafe_report::run(&["--check".to_string()])),
        ),
        // spec 040 FR40: no lookup by name whose names cannot be enumerated.
        ("byname-check", whole(|| crate::byname::check(root))),
        // spec 007 FR8: every SLEAN_* variable, log area, feature, key and flag is listed.
        ("env-check", whole(|| crate::env_check::check(root))),
        // spec 010 FR58: every thread count from slean-base's budget.
        (
            "concurrency-check",
            whole(|| crate::concurrency_check::check(root)),
        ),
        // spec 036 FR10: the panic positions ports write are the branch's stdlib's.
        (
            "panic-positions",
            whole(|| crate::panic_positions::check(root, false)),
        ),
        // spec 002 FR19: what the ports' builtin attributes register is the release's.
        (
            "builtin-attrs",
            whole(|| crate::builtin_attr_check::run(std::iter::empty())),
        ),
        // spec 036 FR5: every lean_const! that stands for a Lean constant builds what the branch's IR builds (a transcription from an older release keeps its
        // old layout).
        (
            "const-check",
            whole(|| {
                crate::const_check::run(["--strict".to_string(), "--quiet".to_string()].into_iter())
            }),
        ),
        // spec 014 FR78: the trusted core reads no Lean number with a default.
        ("lossy-check", whole(|| crate::lossy_check::check(root))),
        // spec 043 FR34: who reaches the imports is in the proof's table.
        ("import-doors", whole(|| crate::import_doors::check(root))),
        // spec 006 FR18: nothing answers a question that has an answer, or does what another function does.
        (
            "one-answer",
            whole(|| crate::one_answer::pre_push(root, since)),
        ),
        // spec 044 FR13, FR14, spec 003 FR22: every global and every use of the system has a line that says why no
        // session sees another's.
        (
            "global-state",
            whole(|| crate::global_state::check(root)?.verdict()),
        ),
    ]
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let began = Instant::now();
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
    asked.verdict()?;
    let range = &format!("{base}..HEAD");
    let ahead = git(&["rev-list", "--count", range])?;
    eprintln!("pre-push: HEAD {head}, {ahead} commit(s) on {base} {at}");
    let changed = git(&["diff", "--name-only", range])?;
    let changed: &Vec<&str> = &changed.lines().collect();
    let ok = || println!("pre-push: OK, {ahead} commit(s) ({head}) on {base} {at}");
    let asked = &Asked::default();
    let before = &git(&["rev-parse", base])?;
    // (beside a Lean version's branch)
    let main = (base != "origin/main").then_some("origin/main");
    let documentation = changed.iter().all(|f| crate::commits::is_doc_path(f));
    // spec 004: a Lean module swapped by two crates defines its exports twice (a link error
    // in any binary holding both; Dec 10: 6343478a's slean-data block for Lean.Meta.Tactic.Grind.Extension,
    // which slean-grind swaps, broke every push's workspace build).
    let mut quick: Vec<(&str, Check)> = vec![
        (
            "no module in two crates",
            whole(|| check_unique_swaps(root)),
        ),
        // spec 006 FR15: refuse pushing when target/slean/gate-unresolved.txt holds any unresolved
        // symbol so missing Rust exports never silently ship as gate traps.
        (
            "no unresolved symbol",
            whole(|| crate::stdlib::check_gate_unresolved(&root.join("target/slean"))),
        ),
        (
            "no file back that main deleted",
            whole(|| nothing_back(base, range)),
        ),
        (
            "the commits' messages and names",
            whole(|| crate::commits::check(root, before, "HEAD", main)),
        ),
        (
            "spec-check",
            whole(|| crate::specs::run(std::iter::empty())),
        ),
    ];
    // Documentation alone needs no build (vjeux, Dec 11: a Markdown commit took a 17-minute build).
    if documentation {
        asked.ask_beside(vec![quick]);
        eprintln!("pre-push: documentation only");
        asked.verdict()?;
        ok();
        return Ok(());
    }
    quick.push((
        "cargo fmt --check",
        Box::new(|| fmt_changed(base).map(|()| None)),
    ));
    quick.push((
        "stage5-ratchet",
        whole(|| crate::stage5_ratchet::pre_push(base)),
    ));
    quick.push((
        "what is built again",
        whole(|| crate::rebuilds::pre_push(base)),
    ));
    let packages = touched_packages(changed);
    let packages: &Vec<&str> = &packages.iter().map(String::as_str).collect();
    // spec 004 FR57: what a line behind a `cfg` or of the system's own makes of the other systems' builds.
    let lines = git(&["diff", "-U0", range, "--", "*.rs", "*Cargo.toml"])?;
    let mut systems = lines
        .lines()
        .filter(|l| l.starts_with(['+', '-']))
        .filter(|l| crate::other_systems::depends_on_the_system(l));
    let systems = systems.next().is_some() || changed.iter().any(|f| f.ends_with("Cargo.toml"));
    // Beside one another, but for two of cargo's in one directory, which wait for each other by themselves. What one of them can't have broken is left
    // out: the code compiled anew (`lints`) where no code changed, and the generators' check where no file of theirs did.
    let mut lanes: Vec<Vec<(&str, Check)>> = vec![quick, sources(root, base)];
    if asks_abi_verify(changed) {
        // spec 016: every #[lean_export] and every import!'s ownership against the IR, and
        // every lean_ports! table's marks against the attributes (spec 016 FR15).
        lanes.push(vec![(
            "abi-verify",
            whole(|| crate::lean_export::verify_cmd(std::iter::empty())),
        )]);
    }
    if compiles_anew(changed) {
        // (every target of the workspace type-checked, and what the compiler and clippy say of it: spec 004 FR1, FR87)
        lanes.push(vec![(
            "lints",
            Box::new(|| crate::lints::check(root).map(|_| None)),
        )]);
        let mut runtime: Vec<(&str, Check)> = vec![(
            "the runtime's archive with its own features",
            Box::new(|| rt_static_check().map(|()| None)),
        )];
        if touches_rt_core(changed) {
            runtime.push((
                "the runtime's heap alone",
                Box::new(|| rt_heap_only_check().map(|()| None)),
            ));
        }
        lanes.push(runtime);
    }
    if systems {
        lanes.push(vec![(
            "other-systems",
            whole(|| crate::other_systems::check(root)),
        )]);
    }
    // xtask's own tests hold every file of the tree against what xtask knows of it: each crate's place, where random numbers come from, how a check
    // starts a toolchain's tools. (Dec 25: three of the five faults that sent a group of commits back to its build were one author's, and would have
    // been said here.) In the profile in which a landing asks them, where a sum that overflows ends a test, and a call takes more of its stack.
    let mut tests: Vec<(&str, Check)> = vec![(
        "xtask's own tests",
        Box::new(|| {
            let args = ["test", "--no-fail-fast", "-p", "xtask"];
            cargo(&args).map(|()| None)
        }),
    )];
    if !packages.is_empty() {
        tests.push((
            "the examples in the documentation",
            whole(|| crate::tcb::examples(root, packages)),
        ));
    }
    if !packages.is_empty() && args.has("tests") {
        tests.push((
            "the tests of the crates",
            Box::new(|| {
                let mut test = vec!["test", "--no-fail-fast"];
                test.extend(packages.iter().flat_map(|p| ["-p", p]));
                cargo(&test).map(|()| None)
            }),
        ));
    }
    lanes.push(tests);
    // What runs a slean of these sources: the proofs, and spec 004 DEC-12, the elaborator's fifteen-second smoke check when the commits touch its sources.
    let mut own: Vec<(&str, Check)> = vec![(
        "the proofs and what they are tied to",
        Box::new(|| crate::proof_check::pre_push(root, changed).map_err(Red::Wrong)),
    )];
    let smoke: (&str, Check) = (
        "elab-smoke",
        Box::new(|| crate::elab_smoke::pre_push(root, changed).map_err(Red::Wrong)),
    );
    // (It goes by the clock, and the kernel's checks take every processor: behind them, not beside. Dec 29: a file that takes 9 to 12 s here was over its 15.)
    if touches_tcb(changed) {
        let kernels: Check = Box::new(|| tcb_checks(asked).map(|()| None));
        lanes.push(vec![("the kernel's checks", kernels), smoke]);
    } else {
        own.push(smoke);
    }
    lanes.push(own);
    let most = AT_MOST.saturating_sub(began.elapsed());
    let mut not_run = asked.ask_for(most, lanes, |late| {
        // (what cargo and the checks have started goes with them; what's red by now is said, and for the rest who asks it)
        let red = asked.verdict();
        let others = left_to_others(late, changed, |f| root.join(f).exists());
        // (each of the two that's an error, the red ones first)
        let others = match (others, &red) {
            (Ok(others), _) => others,
            (Err(alone), Err(red)) => return Err(format!("{red}\n{alone}")),
            (alone, Ok(())) => alone?,
        };
        println!(
            "pre-push: NOT ASKED TO THE END, since {} s were over: {others}",
            AT_MOST.as_secs()
        );
        red.map(|()| ok())
    });
    if !packages.is_empty() && !args.has("tests") {
        not_run.push(format!("the tests of {} (--tests)", packages.join(", ")));
    }
    asked.verdict()?;
    ok();
    // Last, where it is read: twice on Dec 22 "all checks passed" was said of a run that had left one out.
    if !not_run.is_empty() {
        println!("pre-push: NOT RUN: {}", not_run.join("; "));
    }
    Ok(())
}

/// Whether some target of the workspace is compiled from a file of `changed`: whatever lies in a crate but its documentation, which may be the same
/// ([`crate::commits::is_doc_path`]), and what a crate takes in from beside it ([`TAKEN_IN`]).
fn compiles_anew(changed: &[&str]) -> bool {
    let mut code = changed.iter().filter(|f| !crate::commits::is_doc_path(f));
    code.any(|f| in_a_crate(f).is_some() || TAKEN_IN.iter().any(|d| f.starts_with(d)))
}

/// Where the files lie that crates are compiled with though they're in none (`include_str!`), and what cargo itself goes by.
const TAKEN_IN: &[&str] = &[
    ".cargo/",
    ".github/workflows/",
    "Cargo.",
    "clippy.toml",
    "fuzz/Cargo.toml",
    "rust-toolchain",
    "specs/044-session-isolated-refs/global-state.tsv",
    "stdlib/",
    "tests/",
];

/// The place of `file` within its crate, if it's in one.
fn in_a_crate(file: &str) -> Option<&str> {
    let (dir, rest) = file.split_once('/')?;
    match dir {
        "crates" | "engines" | "ports" => rest.split_once('/').map(|(_, own)| own),
        "xtask" => Some(rest),
        _ => None,
    }
}

/// Whether `abi-verify` may say something else because of `changed`: it reads all sources of every crate and what lies beside them, and is one of xtask's.
/// Tests, proofs and lists of projects are nothing to it.
fn asks_abi_verify(changed: &[&str]) -> bool {
    const NOTHING_TO_IT: [&str; 3] = ["tests/", "benches/", "examples/"];
    let read = |f: &&str| {
        in_a_crate(f).is_some_and(|own| !NOTHING_TO_IT.iter().any(|d| own.starts_with(d)))
    };
    let mut code = changed.iter().filter(|f| !crate::commits::is_doc_path(f));
    code.any(read)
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
fn fmt_changed(base: &str) -> Result<(), Red> {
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
        assert_eq!(asked.verdict(), Ok(()));
        assert_eq!(check("two", Err("a line\nand another\n")), None);
        assert_eq!(
            asked.ask("three", || -> Result<(), String> { panic!("no") }),
            None
        );
        assert_eq!(check("four", Err("wrong")), None);
        assert_eq!(check("five", Ok(5)), Some(5));
        assert_eq!(*run.borrow(), ["one", "two", "four", "five"]);
        assert_eq!(
            asked.verdict().unwrap_err(),
            "3 checks are red:\n1. two: a line\nand another\n2. three: it panicked\n3. four: wrong"
        );
        // (one that says nothing is red all the same)
        assert_eq!(check("six", Err("")), None);
        assert!(asked.verdict().unwrap_err().ends_with("\n4. six: "));
    }

    /// spec 004 FR1: checks run beside one another and stand in the list as they were named, whoever ended first; each lane's go one after the other; what
    /// they left out is told. Where the code doesn't compile, that's said once, by the check that names every place, and what didn't build for it counts as
    /// not asked; what doesn't build though the code compiles is red by itself.
    #[test]
    fn checks_beside_one_another_are_told_in_their_order() {
        use super::{Asked, Check, Red, whole};
        let (began, ended) = std::sync::mpsc::channel();
        let ended = std::sync::Mutex::new(ended);
        let late = |asked: &Asked, broken: bool| {
            let first: Check = Box::new(|| {
                // (it ends after the other lane's last)
                ended.lock().unwrap().recv().unwrap();
                Err(Red::Wrong("late".into()))
            });
            let (told, says) = (began.clone(), move || match broken {
                true => Err(Red::Broken("a.rs:1: no".into())),
                false => Ok(None),
            });
            let lanes: Vec<Vec<(&'static str, Check)>> = vec![
                vec![
                    ("one", first),
                    ("two", Box::new(|| Ok(Some("left".into())))),
                ],
                vec![
                    (
                        "three",
                        Box::new(|| Err(Red::Unbuilt("its tests: a.rs:1: no".into()))),
                    ),
                    ("four", Box::new(says)),
                    (
                        "five",
                        whole(move || told.send(()).map_err(|e| e.to_string())),
                    ),
                ],
            ];
            // (both at once, however little memory is free: the first one waits for the other)
            asked.ask_lanes(lanes, 2)
        };
        let asked = Asked::default();
        assert_eq!(late(&asked, true), ["left"]);
        let said = "2 checks are red:\n1. one: late\n2. four: a.rs:1: no\nNot asked, because the code doesn't compile: three";
        assert_eq!(asked.verdict().unwrap_err(), said);
        let asked = Asked::default();
        late(&asked, false);
        let said = "2 checks are red:\n1. one: late\n2. three: its tests: a.rs:1: no";
        assert_eq!(asked.verdict().unwrap_err(), said);
    }

    /// spec 004 FR1: when the time is over, whoever hasn't said anything is named, one that hasn't begun among them; a red one is no late one. From then on nobody says anything, whatever becomes of
    /// it, no check within a late one either, and none begins. (What they run is ended then: "the kernel's checks: RED" stood behind the last line, "OK"; md-block, Dec 30, 2026.)
    #[test]
    fn who_is_late_is_named() {
        use super::{Asked, Check, Red};
        use std::sync::mpsc::channel;
        let most = std::time::Duration::from_millis(50);
        let (ended, waits) = channel();
        let (asked, inner) = (Asked::default(), super::Mutex::new(None));
        let ((begins, begun), (go, goes)) = (channel::<()>(), channel::<()>());
        let has_begun = std::sync::atomic::AtomicBool::new(false);
        slean_base::sync::scope(|s| {
            let (asked, inner, has_begun) = (&asked, &inner, &has_begun);
            let begins_nothing = || {
                has_begun.store(true, std::sync::atomic::Ordering::SeqCst);
                Ok(None)
            };
            let has_checks = move || {
                let within = asked.within();
                let is_ended = move || {
                    begins.send(()).unwrap();
                    let _ = goes.recv();
                    Err(Red::Wrong("it was ended".into()))
                };
                within.ask_lanes(
                    vec![vec![
                        ("its first", Box::new(is_ended) as Check),
                        ("its second", Box::new(begins_nothing)),
                    ]],
                    1,
                );
                let says = within.verdict().map(|()| None).map_err(Red::Wrong);
                *inner.lock().unwrap() = Some(within);
                says
            };
            let lanes: Vec<Vec<(&'static str, Check)>> = vec![vec![
                ("one", Box::new(|| Err(Red::Wrong("no".into())))),
                ("two", Box::new(|| Ok(None))),
                ("three", Box::new(has_checks)),
                ("four", Box::new(begins_nothing)),
            ]];
            let lanes = s.spawn(|| asked.ask_lanes(lanes, 1));
            begun.recv().unwrap();
            assert_eq!(asked.late(most, &waits), ["three", "four"]);
            go.send(()).unwrap();
            lanes.join().unwrap();
        });
        assert!(asked.verdict().unwrap_err().ends_with("1. one: no"));
        let inner = inner.into_inner().unwrap().unwrap();
        assert!(inner.verdict().is_ok(), "what was ended isn't red");
        assert!(!has_begun.load(std::sync::atomic::Ordering::SeqCst));
        // (all of them have ended in time)
        let asked = Asked::default();
        asked.ask("one", || Ok(()));
        ended.send(()).unwrap();
        assert!(asked.late(most, &waits).is_empty());
        assert!(asked.ask("two", || Ok(())).is_some());
    }

    /// spec 004 FR1: whoever is late is said with who asks it now: the landing of exactly these files, or `main`. What nobody asks again is an error, and so is a check that isn't in the
    /// list. Each line of the list is a check of a push's, and is asked by a line of the checks' table whatever a commit changes.
    #[test]
    fn who_is_late_is_asked_by_somebody() {
        use super::{AGAIN, left_to_others};
        let says = |late: &[&'static str], file: &str| left_to_others(late, &[file], |_| true);
        let lean = "ports/slean-lean/src/elab/a.rs";
        assert_eq!(
            says(&["lints", "other-systems", "elab-smoke"], lean).unwrap(),
            "lints (its landing asks it), other-systems (`main` asks it, once it has landed), elab-smoke (`main` asks it, once it has landed)"
        );
        let kernels = says(&["the kernel's checks"], "engines/slean-kernel/src/a.rs");
        assert_eq!(
            kernels.unwrap(),
            "the kernel's checks (its landing asks it)"
        );
        for alone in [
            "the commits' messages and names",
            "stage5-ratchet",
            "what is built again",
            "a new one",
        ] {
            let e = says(&["lints", alone], lean).unwrap_err();
            assert!(e.ends_with(&format!("nobody asks it again: {alone}. Run this once more, with fewer others on the machine")), "{e}");
        }
        let source = include_str!("prepush.rs");
        for (check, _) in AGAIN {
            // (in the list, and where it's asked)
            let named = source.matches(&format!("\"{check}\"")).count();
            assert!(named >= 2, "{check} is no check of a push's");
            for file in ["proofs/a.lean", "corpus/a.toml", lean] {
                let said = says(&[check], file);
                assert!(said.is_ok(), "{check}, {file}: {said:?}");
            }
        }
    }

    /// spec 004 FR1: what a push can't have broken isn't asked: no code is compiled where none changed, and `abi-verify` where nothing of a crate did but its
    /// tests. Every file that some crate is compiled with, though it lies in none, is on the list.
    #[test]
    fn a_push_asks_what_it_can_have_broken() {
        use super::{asks_abi_verify, compiles_anew};
        let asks = |f: &str| {
            (
                compiles_anew(&["README.md", f]),
                asks_abi_verify(&["README.md", f]),
            )
        };
        for code in [
            "engines/slean-base/src/ac.rs",
            "ports/slean-init/gen/noop-initializers.txt",
            "ports/slean-lean/Cargo.toml",
            "xtask/src/abi/updates.txt",
            "xtask/src/land.rs",
        ] {
            assert_eq!(asks(code), (true, true), "{code}");
        }
        for code in [
            "Cargo.lock",
            "engines/slean-rt/tests/nat.rs",
            "tests/lean/a.lean",
            ".cargo/config.toml",
        ] {
            assert_eq!(asks(code), (true, false), "{code}");
        }
        for other in [
            "proofs/TreeMaps.lean",
            "corpus/a.json",
            "specs/004-gates-and-benchmarks/spec.md",
            "engines/slean-base/README.md",
        ] {
            assert_eq!(asks(other), (false, false), "{other}");
        }
        // What the crates' code takes in, wherever it lies.
        let root = super::repo_root();
        let mut files = vec![];
        crate::util::walk_crates(&root, &mut files);
        crate::util::walk(&root.join("xtask"), &mut files);
        let mut beside = std::collections::BTreeSet::new();
        for f in files
            .iter()
            .filter(|f| f.extension().is_some_and(|e| e == "rs"))
        {
            let text = std::fs::read_to_string(f).unwrap_or_default();
            for (at, _) in text.match_indices("!(\"../") {
                let macros = ["include", "include_str", "include_bytes"];
                if !macros.iter().any(|m| text[..at].ends_with(m)) {
                    continue;
                }
                let path = text[at + 3..].split('"').next().unwrap();
                let mut to = f.parent().unwrap().to_path_buf();
                for part in path.split('/') {
                    if part == ".." {
                        to.pop();
                    } else {
                        to.push(part);
                    }
                }
                if to.is_file() {
                    beside.insert(
                        to.strip_prefix(&root)
                            .unwrap()
                            .to_string_lossy()
                            .into_owned(),
                    );
                }
            }
        }
        assert!(beside.len() > 5, "{beside:?}");
        let not_there: Vec<&String> = beside.iter().filter(|f| !compiles_anew(&[f])).collect();
        assert!(not_there.is_empty(), "TAKEN_IN lacks {not_there:?}");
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

    /// spec 004 FR1: a test of xtask's that failed is told by its name with what it said, and stands in the list where the code doesn't compile, too;
    /// what cargo writes when tests fail counts them, and is no error of the compiler's. (Cargo's own words of Dec 27, of one test that fails and of one
    /// that ends its program.)
    #[test]
    fn a_test_that_failed_is_told_by_its_name() {
        use super::{Asked, Red};
        let args = ["test", "-p", "xtask"];
        let out = "running 2 tests\ntest a::good ... ok\ntest undone::red_on_purpose::a_red_one ... FAILED\n\nfailures:\n\n\
                   ---- undone::red_on_purpose::a_red_one stdout ----\n\n\
                   thread 'undone::red_on_purpose::a_red_one' (381968) panicked at xtask/src/undone.rs:715:9:\n\
                   assertion `left == right` failed: red on purpose\n  left: 1\n right: 2\n\n\n\
                   failures:\n    undone::red_on_purpose::a_red_one\n\n\
                   test result: FAILED. 1 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n";
        let err = "     Running unittests src/main.rs (target/xtask/build/xtask/69107d/out/xtask-69107d)\n\
                   error: test failed, to rerun pass `-p xtask --bin xtask`\n\
                   \u{20}    Running tests/oracle_die_with.rs (target/xtask/build/xtask/8927f1/out/oracle_die_with-8927f1)\n\
                   error: 1 target failed:\n    `-p xtask --bin xtask`\n";
        let Red::Wrong(says) = super::red(&args, out, err) else {
            panic!("no error of the compiler's")
        };
        assert!(
            says.contains("undone::red_on_purpose::a_red_one ... FAILED"),
            "{says}"
        );
        assert!(says.contains("red on purpose"), "{says}");
        let asked = Asked::default();
        let broken = || Err::<(), _>(Red::Broken("a/src/lib.rs:3:5: error".into()));
        asked.ask_at(asked.place("lints"), "lints", broken);
        let red = || Err::<(), _>(super::red(&args, out, err));
        asked.ask_at(asked.place("xtask's own tests"), "xtask's own tests", red);
        let list = asked.verdict().unwrap_err();
        assert!(list.starts_with("2 checks are red:"), "{list}");
        assert!(
            list.contains("red on purpose") && !list.contains("Not asked"),
            "{list}"
        );
        // One that ended its program says no name, and is no error of the compiler's either.
        let ended = "error: test failed, to rerun pass `-p xtask --bin xtask`\n\nCaused by:\n  process didn't exit successfully: \
                     `/r/target/xtask/build/xtask/69107d/out/xtask-69107d` (signal: 6, SIGABRT: process abort signal)\n\
                     error: 2 targets failed:\n    `-p xtask --bin xtask`\n    `-p xtask --test lints`\n";
        assert!(super::errors(ended).is_empty());
        assert!(matches!(
            super::red(&args, "running 1 test\n", ended),
            Red::Wrong(_)
        ));
        assert_eq!(super::errors("error: 2 files differ\n").len(), 1);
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
