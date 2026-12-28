//! spec 004 FR78: Lean's own `tests/elab` files as the modules of one package, built by one `lake
//! build`, many at a time in Lake's process, as a user's modules are. What the build says of each module,
//! and whether it fails, is compared with stock Lean's `lake build` of the same package.
//!
//! Dec 21: slean built 3,323 of the 3,338 in a minute and then stood still, and a file's second `#eval`
//! printed its first one's value; both only in a process that builds many modules. The test corpus runs
//! each file in a `lean` of its own.

use crate::util::{Args, repo_root};
use slean_oracle::corpora::lean_tests;
use slean_oracle::normalize::{self, KernelComparison};
use slean_oracle::process::{self, Exit, Spec};
use slean_oracle::toolchain::{Reference, clean_env};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  lake-tests-check [--toolchain DIR] [--filter TEXT]
      Builds Lean's own tests/elab files that need nothing beside them (3,525) as the modules of one
      package with the slean toolchain's `lake build` (default target/slean-toolchain), and compares what
      it says of each with stock Lean's `lake build` of the same package, kept from run to run. Fails when
      a module's messages or outcome are not stock's, when the build does not end, or when slean makes all the entries at once
      that imports leave for later, in the middle of a file (spec 004 FR78).
      A test whose own `unsafe` code breaks memory is built after the others, in a process of its own.
      --filter builds only the files whose names hold TEXT.
";

/// The library whose modules the files are.
const LIB: &str = "T";

const LAKEFILE: &str =
    "name = \"tests\"\ndefaultTargets = [\"T\"]\n\n[[lean_lib]]\nname = \"T\"\nglobs = [\"T.+\"]\n";

/// What a test has beside it when it needs more than a build of its module: a script, an input, a
/// directory, or an output that its own check ignores.
const BESIDE: &[&str] = &[
    "init.sh",
    "before.sh",
    "after.sh",
    "input",
    "dir",
    "serial",
    "out.ignored",
];

/// The tests that count on something being done by the clock (another task having gone on while one sleeps, a solver having ended),
/// which a busy machine doesn't promise, whoever's Lean it is: what the file has, how often, and what both sides build in its place.
const GIVES_TIME: [(&str, &str, usize, &str); 15] = [
    // Its `select` is given up after 5 ms, so that the first task sends its chunk before the test does. Where that one starts later,
    // the test's own `send` takes the stream's one place and waits for ever for somebody to receive. Stock Lean stands still at the
    // same `#eval` when the first task is held up by 200 ms, and slean did, once in some hundred builds, which looked like a lost task
    // (Dec 23 2026).
    (
        "async_http_body",
        "    .case (← Selector.sleep 5) pure\n",
        1,
        "    .case (← Selector.sleep 2000) pure\n",
    ),
    // It asserts that one of three waiting tasks has ended 100 ms after they are told.
    ("sync_notify", "  IO.sleep 100\n", 1, "  IO.sleep 2000\n"),
    // Of two tasks the first is done after 200 ms, and it counts on the second having begun by then. Stock Lean's assertion fails with
    // slean's words where the second one is held up by 300 ms (Dec 24 2026: 3 tries of 3).
    (
        "async_base_functions",
        "wait 200 ref 1",
        6,
        "wait 3000 ref 1",
    ),
    (
        "async_base_functions",
        "wait 1000 ref 2",
        4,
        "wait 6000 ref 2",
    ),
    // (and once a task that throws has to be there first: held up by 600 ms, stock Lean prints nothing, 3 times of 3)
    (
        "async_base_functions",
        "wait 400 ref 2",
        2,
        "wait 6000 ref 2",
    ),
    (
        "async_base_functions",
        "wait 700 ref 2",
        1,
        "wait 6000 ref 2",
    ),
    (
        "async_base_functions",
        "  IO.sleep 1000\n",
        1,
        "  IO.sleep 6000\n",
    ),
    (
        "async_base_functions",
        "IO.sleep 1000; throw",
        1,
        "IO.sleep 6000; throw",
    ),
    // It asserts that a send has ended 100 ms after its channel was closed. (Stock Lean's fails where 4,000 tasks sleep meanwhile.)
    (
        "channel_close_wakes_producers",
        "  IO.sleep 100\n",
        1,
        "  IO.sleep 2000\n",
    ),
    // It asserts that the server heeds a `keepAliveTimeout` of 100 ms, by a connection that has ended within 2 s. It has to stay under the
    // 12 s that the server takes without that setting: with 20 s here one that ignores it would pass.
    (
        "async_http_idle_timeout",
        "        sleep 2000\n",
        1,
        "        sleep 10000\n",
    ),
    // Its server waits 1 s for what the handler says of an `Expect: 100-continue`, and refuses the request then. Stock Lean's fails with slean's words where the
    // handler is held up by 1.5 s; slean's was once, beside other checks (Dec 28 2026).
    (
        "async_http_expect",
        "(config : Config := defaultConfig)",
        1,
        "(config : Config := { defaultConfig with lingeringTimeout := 60000 })",
    ),
    // `bv_decide` gives its solver 10 s by the clock. These need the longest of all the tests here, 0.4 to 1.5 s of a
    // processor, and where hundreds of processes share them they don't get that much: a check that
    // compiled the package's modules hundreds at a time was red by the first in 28 of 83 runs beside others (frontend, Dec 24 2026), and a
    // full check once by `5664` (Dec 26 2026).
    (
        "bv_bitblast_stress",
        "  bv_decide\n",
        5,
        "  bv_decide (timeout := 300)\n",
    ),
    (
        "bv_popcount",
        "  bv_decide\n",
        1,
        "  bv_decide (timeout := 300)\n",
    ),
    ("5664", "  bv_decide\n", 1, "  bv_decide (timeout := 300)\n"),
    (
        "bv_arith",
        "  bv_decide\n",
        24,
        "  bv_decide (timeout := 300)\n",
    ),
];

/// The tests whose outcome a heartbeat count decides (deferred, spec 040 FR8), each with what slean says of
/// it now: that is approved, and nothing else it might say.
const HEARTBEATS: [(&str, &str); 3] = [
    // It asserts that a deep term ends at a heartbeat limit; slean's ends at the recursion limit first.
    (
        "3554",
        "error: T/3554.lean:16:34: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: T/3554.lean:13:0: ❌️ Docstring on `#guard_msgs` does not match generated message:

- error: (deterministic) timeout, maximum number of heartbeats (100) has been reached
-
- Note: Use `set_option maxHeartbeats <num>` to set the limit.
-
- Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
+ error: maximum recursion depth has been reached
+ use `set_option maxRecDepth <num>` to increase limit
+ use `set_option diagnostics true` to get diagnostic information
",
    ),
    // Stock Lean's kernel runs out of heartbeats, which the test asserts; slean's does not.
    ("grind_nestedDecidable_kernel_issue", ""),
    // Slean's `try?` finds the second suggestion's proof within the heartbeats stock Lean's runs out of.
    (
        "try_heartbeats",
        "info: T/try_heartbeats.lean:78:2: Try this:
  [apply] exact customGoalHolds
error: T/try_heartbeats.lean:75:0: ❌️ Docstring on `#guard_msgs` does not match generated message:

- info: Try these:
-   [apply] expensive_meta_tactic
-   [apply] exact customGoalHolds✝
+ info: Try this:
+   [apply] exact customGoalHolds
",
    ),
];

/// The tests that each get a `lake build` of their own once the others are built, and why.
const APART: [(&str, &str); 1] = [(
    "interp_prims",
    "its `unsafe` function `firstBorrowed` (new in v4.37.0) hands `String.push` a string that an array still holds, which frees it. \
     Stock Lean ends with signal 11 too once the program goes on allocating; with other modules in the process the memory is theirs",
)];

/// Whether a build says that a module's `lean` ended without an answer: a panic, or an exit code that is
/// not an elaboration's.
fn crashed(text: &str) -> bool {
    let code = |l: &str| {
        l.split("Lean exited with code ")
            .nth(1)
            .map(|c| c.trim() != "1")
    };
    ["Rust panic", "INTERNAL PANIC", "PANIC at"]
        .iter()
        .any(|p| text.contains(p))
        || text.lines().filter_map(code).any(|other| other)
}

/// What a build said of a module.
#[derive(Clone, Debug, Default, PartialEq)]
struct Said {
    failed: bool,
    text: String,
}

/// How often slean's build of these files makes every array of entries that its imports left for later (spec 017 FR59) at once, at most: for
/// `stored_traces` alone, on some versions of Lean, whose native code may read any of them. Whatever else a file does at that moment waits for it, some hundred
/// milliseconds, and most tests don't notice. (Dec 27: on 4.35.0 every file whose program asks for an environment's extensions made them all, a
/// hundred times in one build. What showed it was Lean's test of an HTTP server, which gives a request 100 ms, and only on a busy machine.)
const ALL_ENTRIES: usize = 1;

/// The area of slean's log that says so.
const ENTRIES: &str = "deferred-entries";

/// How often `log`, slean's own of its deferred entries (`SLEAN_LOG=deferred-entries=FILE`), says that all of them were made.
fn all_entries_made(log: &str) -> usize {
    let says =
        |l: &&str| l.contains("slean: all ") && l.contains(" deferred arrays of entries built");
    log.lines().filter(says).count()
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["toolchain", "filter"])?;
    let root = repo_root();
    let toolchain = match args.value("toolchain") {
        Some(t) => std::path::absolute(t).map_err(|e| format!("{t}: {e}"))?,
        None => root.join("target/slean-toolchain"),
    };
    let work = crate::oracle::work_dir(None);
    // The oracle's checkout of Lean's sources, which holds another release's where a branch for it ran last:
    // slean and stock Lean may agree on those files all the same.
    let lean4 = work.join("src").join("lean4");
    slean_oracle::fetch::git_checkout(
        lean_tests::URL,
        lean_tests::REV,
        &lean4,
        &work.join("logs"),
    )?;
    let sources = lean4.join("tests/elab");
    let files = tests(&sources, args.value("filter").unwrap_or(""))?;
    if files.is_empty() {
        return Err(format!("{}: no such test", sources.display()));
    }
    let scratch = root.join("target/lake-tests");
    // Both sides build in one directory, one after the other: what a test prints of its path is the same.
    let package = scratch.join("package");
    let key = write_package(&package, &sources, &files)?;
    let reference = Reference::locate(None, false, &scratch)?;
    // Stock Lean's side, built twice: a test that prints the time, an address or a process id says
    // something else each time.
    let kept = work.join("cache/lake-tests").join(&key);
    if !kept.join("done").is_file() {
        let _ = std::fs::remove_dir_all(&kept);
        std::fs::create_dir_all(&kept).map_err(|e| at(&kept, e))?;
        let started = Instant::now();
        for run in ["first.log", "second.log"] {
            clear(&package)?;
            build(
                reference.spec("lake", &package),
                None,
                &scratch,
                &kept.join(run),
                Duration::from_secs(3600),
            )?;
        }
        let each = (started.elapsed().as_secs() / 2).to_string();
        std::fs::write(kept.join("done"), each).map_err(|e| at(&kept, e))?;
    }
    let read = |f: PathBuf| std::fs::read_to_string(&f).map_err(|e| at(&f, e));
    let stock_s: u64 = read(kept.join("done"))?.trim().parse().unwrap_or(0);
    let stock = per_module(&read(kept.join("first.log"))?);
    let again = per_module(&read(kept.join("second.log"))?);
    let missing: Vec<&String> = files.iter().filter(|f| !stock.contains_key(*f)).collect();
    if !missing.is_empty() {
        return Err(format!(
            "stock Lean's build ({}) says nothing of {missing:?}",
            kept.join("first.log").display()
        ));
    }
    clear(&package)?;
    let bin = toolchain.join("bin");
    let log = scratch.join("slean.log");
    let entries = scratch.join("deferred-entries.log");
    let _ = std::fs::remove_file(&entries);
    let slean = |target: Option<&str>, log: &Path, limit: u64| {
        build(
            clean_env(Spec::new(bin.join("lake"), &package))
                .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
                .env("SLEAN_LOG", format!("{ENTRIES}={}", entries.display()))
                .env("SLEAN_CDN", "0"),
            target,
            &scratch,
            log,
            Duration::from_secs(limit),
        )
    };
    let apart: Vec<_> = (APART.iter().filter(|(t, _)| files.contains(*t))).collect();
    let module = |t: &str| package.join(LIB).join(format!("{t}.lean"));
    for (t, _) in &apart {
        std::fs::remove_file(module(t)).map_err(|e| at(&module(t), e))?;
    }
    let started = Instant::now();
    let ended = if files.len() > apart.len() {
        slean(None, &log, 600.max(5 * stock_s))
    } else {
        std::fs::write(&log, "").map_err(|e| at(&log, e))
    };
    let secs = started.elapsed().as_secs();
    let mut said = std::fs::read_to_string(&log).unwrap_or_default();
    if let Err(e) = ended {
        let own = per_module(&said);
        let mut left: Vec<&String> = files.iter().filter(|f| !own.contains_key(*f)).collect();
        left.retain(|f| apart.iter().all(|(t, _)| t != f));
        return Err(format!(
            "{e}\n{} of {} modules were not built: {left:?}",
            left.len(),
            files.len() - apart.len()
        ));
    }
    for (t, why) in &apart {
        println!("lake-tests-check: {t} is built in a process of its own: {why}");
        std::fs::copy(sources.join(format!("{t}.lean")), module(t))
            .map_err(|e| at(&module(t), e))?;
        let log = scratch.join(format!("slean-{t}.log"));
        slean(Some(&format!("{LIB}.{t}")), &log, 600)?;
        said += &std::fs::read_to_string(&log).map_err(|e| at(&log, e))?;
    }
    let own = per_module(&said);
    let (approved, compared) = verdicts(&files, &stock, &again, &own);
    println!(
        "lake-tests-check: {} modules built by one `lake build` in {secs} s (stock Lean's: {stock_s} s), {} by one of their own; {} differ by an approved difference: {}",
        files.len() - apart.len(),
        apart.len(),
        approved.len(),
        approved.join(", ")
    );
    let wrong: Vec<&(String, String)> = compared.iter().filter(|(_, d)| !d.is_empty()).collect();
    if !wrong.is_empty() {
        for (m, d) in &wrong {
            println!("{m}:\n{d}");
        }
        let names: Vec<&str> = wrong.iter().map(|(m, _)| m.as_str()).collect();
        return Err(format!(
            "{} of {} modules are not built as by stock Lean: {} (the outputs: {} and {})",
            wrong.len(),
            files.len(),
            names.join(", "),
            log.display(),
            kept.join("first.log").display()
        ));
    }
    let made = all_entries_made(&std::fs::read_to_string(&entries).unwrap_or_default());
    if made > ALL_ENTRIES {
        return Err(format!(
            "slean made all the entries that its imports leave for later {made} times in this build, where one file at most asks for them \
             (spec 017 FR59): a test that counts on a moment's time fails by that on a busy machine ({})",
            entries.display()
        ));
    }
    println!(
        "lake-tests-check: ok: {} modules, every message stock Lean's; all deferred entries made {made} time(s)",
        files.len()
    );
    Ok(())
}

/// The tests of `dir` whose names hold `filter`, without `.lean`: those with nothing beside them.
fn tests(dir: &Path, filter: &str) -> Result<BTreeSet<String>, String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut out = BTreeSet::new();
    for e in entries {
        let name = e.map_err(|e| at(dir, e))?.file_name();
        let name = name.to_string_lossy();
        let Some(test) = name.strip_suffix(".lean") else {
            continue;
        };
        let alone = !BESIDE
            .iter()
            .any(|b| dir.join(format!("{name}.{b}")).exists());
        if alone && test.contains(filter) {
            out.insert(test.to_string());
        }
    }
    Ok(out)
}

/// The package of `files` in `package`; its key, by which stock Lean's build of it is kept.
fn write_package(
    package: &Path,
    sources: &Path,
    files: &BTreeSet<String>,
) -> Result<String, String> {
    let _ = std::fs::remove_dir_all(package);
    let modules = package.join(LIB);
    std::fs::create_dir_all(&modules).map_err(|e| at(&modules, e))?;
    std::fs::write(package.join("lakefile.toml"), LAKEFILE).map_err(|e| at(package, e))?;
    let mut key = slean_base::hash::fnv1a(
        slean_base::hash::FNV1A_OFFSET,
        slean_oracle::toolchain::TAG.as_bytes(),
    );
    for f in files {
        let name = format!("{f}.lean");
        let mut text =
            std::fs::read(sources.join(&name)).map_err(|e| at(&sources.join(&name), e))?;
        for (_, has, times, given) in GIVES_TIME.iter().filter(|(test, ..)| test == f) {
            text = given_time(&text, has, *times, given).map_err(|e| format!("{name}: {e}"))?;
        }
        for part in [name.as_bytes(), &text] {
            key = slean_base::hash::fnv1a(key, &(part.len() as u64).to_le_bytes());
            key = slean_base::hash::fnv1a(key, part);
        }
        std::fs::write(modules.join(&name), text).map_err(|e| at(&modules, e))?;
    }
    Ok(format!("{key:016x}"))
}

/// `text`, a test of [`GIVES_TIME`], with `given` in the place of `has`, which it has `times` times.
fn given_time(text: &[u8], has: &str, times: usize, given: &str) -> Result<Vec<u8>, String> {
    let text = String::from_utf8_lossy(text);
    match text.matches(has).count() {
        n if n == times => Ok(text.replace(has, given).into_bytes()),
        n => Err(format!(
            "{has:?} is there {n} times, and not {times}: look again at what this test waits for (GIVES_TIME)"
        )),
    }
}

/// Removes what an earlier build of the package left.
fn clear(package: &Path) -> Result<(), String> {
    for f in [".lake", "lake-manifest.json"] {
        let f = package.join(f);
        let gone = if f.is_dir() {
            std::fs::remove_dir_all(&f)
        } else {
            std::fs::remove_file(&f)
        };
        if let Err(e) = gone
            && f.exists()
        {
            return Err(at(&f, e));
        }
    }
    Ok(())
}

/// `lake build`, of `target` alone if one is given, with the side's `lake` and an empty cache: `Err` when it
/// does not end by itself. It exits 1 on either side, some of the tests being of errors.
fn build(
    lake: Spec,
    target: Option<&str>,
    scratch: &Path,
    log: &Path,
    limit: Duration,
) -> Result<(), String> {
    let cache = scratch.join("cache");
    let _ = std::fs::remove_dir_all(&cache);
    let mut lake = lake
        .args(std::iter::once("build").chain(target))
        .env("CI", "1")
        .env("XDG_CACHE_HOME", &cache)
        .timeout(limit);
    lake.max_rss_kb = crate::mathlib_edits::BUILD_RSS_KB;
    match process::run(&lake, log)?.exit {
        Exit::Code(0 | 1) => Ok(()),
        other => Err(format!(
            "`lake build` of the package: {other} (its output: {})",
            log.display()
        )),
    }
}

/// The modules an approved difference covers (spec 040 FR88; a deferred heartbeat count, FR8), and each
/// other one with what its build says otherwise than stock Lean's: nothing when they agree. Where stock
/// Lean itself says something else each time, only the outcomes are compared.
fn verdicts(
    files: &BTreeSet<String>,
    stock: &BTreeMap<String, Said>,
    again: &BTreeMap<String, Said>,
    own: &BTreeMap<String, Said>,
) -> (Vec<String>, Vec<(String, String)>) {
    let listed = |list: &str, f: &str| {
        let id = format!("tests/elab/{f}.lean");
        slean_oracle::deferred::parse(list).contains_key(&("lean-tests".to_string(), id))
    };
    let (mut approved, mut compared) = (vec![], vec![]);
    let nothing = Said::default();
    for f in files {
        let (theirs, ours) = (stock.get(f).unwrap_or(&nothing), own.get(f));
        let difference = match ours {
            None => "slean's build says nothing of it".to_string(),
            Some(ours) if ours.failed != theirs.failed => format!(
                "it {} with slean and {} with stock Lean\n{}",
                outcome(ours),
                outcome(theirs),
                normalize::line_diff(&theirs.text, &ours.text, 12)
            ),
            Some(_) if again.get(f) != Some(theirs) => String::new(),
            Some(ours) if normalize::same_output(&theirs.text, &ours.text) => String::new(),
            Some(ours) => normalize::line_diff(&theirs.text, &ours.text, 12),
        };
        // Approved is the difference that is named, of a module slean built: another outcome only where a
        // heartbeat count decides it, saying what is named, or where a test holds its text to the kernel's
        // `diagnostics` counters (spec 001 DEC-6), and never an abort.
        let approved_here = ours.is_some_and(|o| {
            let named = |(t, says): &(&str, &str)| t == f && normalize::same_output(says, &o.text);
            let heartbeats = HEARTBEATS.iter().any(named);
            let printed = |s: &Said| as_lean_prints(&s.text);
            let counters = o.failed
                && normalize::kernel_comparison(&printed(theirs), &printed(o))
                    == KernelComparison::KernelCounters;
            let text = o.failed == theirs.failed
                && listed(slean_oracle::differences::LIST, f)
                && !crashed(&o.text);
            heartbeats || counters || text
        });
        if !difference.is_empty() && approved_here {
            approved.push(f.clone());
        } else {
            compared.push((f.clone(), difference));
        }
    }
    (approved, compared)
}

/// Lake's messages of a module as `lean` prints them: `<position>: error: …`, and an information's text
/// alone.
fn as_lean_prints(text: &str) -> String {
    let line = |l: &str| {
        let (severity, rest) = l.split_once(": ")?;
        let (position, message) = rest.split_once(": ")?;
        let at = position.split_once(".lean:")?.1;
        at.split(':')
            .all(|n| n.parse::<u32>().is_ok())
            .then_some(())?;
        match severity {
            "info" => Some(message.to_string()),
            "error" | "warning" => Some(format!("{position}: {severity}: {message}")),
            _ => None,
        }
    };
    let lines = text.split('\n');
    lines
        .map(|l| line(l).unwrap_or_else(|| l.to_string()))
        .collect::<Vec<_>>()
        .join("\n")
}

fn outcome(s: &Said) -> &'static str {
    if s.failed { "fails" } else { "builds" }
}

/// What a `lake build` said of each module of [`LIB`], by its file's name: its messages up to the next
/// job's line, normalized as the test corpus's are (`run_test.sh`), without the failed command (each
/// side's own) and without exit code 1, which is its outcome (Lakes before Lean 4.34 give it after the errors).
fn per_module(log: &str) -> BTreeMap<String, Said> {
    let mut out: BTreeMap<String, Said> = BTreeMap::new();
    let mut now: Option<String> = None;
    for line in log.split_inclusive('\n') {
        if let Some((mark, target)) = job(line) {
            now = target
                .strip_prefix(LIB)
                .and_then(|m| m.strip_prefix('.'))
                .map(|m| m.replace(['«', '»'], ""));
            if let Some(m) = &now {
                out.entry(m.clone()).or_default().failed |= mark == '✖';
            }
        } else if line.starts_with("Some required targets logged failures")
            || line.starts_with("Build completed successfully")
        {
            now = None;
        } else if let Some(m) = &now
            && !line.starts_with("trace: .> ")
            && line.trim_end() != "error: Lean exited with code 1"
        {
            out.entry(m.clone()).or_default().text.push_str(line);
        }
    }
    for said in out.values_mut() {
        said.text = normalize::measurements(&normalize::reference_urls(&normalize::mvar_suffixes(
            &said.text,
        )));
    }
    out
}

/// `⚠ [16/6110] Built T.«1022» (310ms)` as its mark and its target; `None` for another line.
fn job(line: &str) -> Option<(char, &str)> {
    let mark = line.chars().next().filter(|c| "✔⚠✖ℹ".contains(*c))?;
    let (count, rest) = line[mark.len_utf8()..]
        .strip_prefix(" [")?
        .split_once("] ")?;
    let (done, all) = count.split_once('/')?;
    if ![done, all]
        .iter()
        .all(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
    {
        return None;
    }
    let target = rest.trim_end().split_once(' ')?.1;
    Some((mark, target.split_once(" (").map_or(target, |(t, _)| t)))
}

fn at(p: &Path, e: std::io::Error) -> String {
    format!("{}: {e}", p.display())
}

#[cfg(test)]
mod tests {
    use super::*;

    const STOCK: &str = "✔ [1/4] Built T.«1020» (20ms)\n⚠ [2/4] Built T.sorried (247ms)\nwarning: T/sorried.lean:1:0: declaration uses `sorry`\nℹ [3/4] Built T.evals (12ms)\ninfo: T/evals.lean:1:0: 5\ninfo: T/evals.lean:2:0: 6\n✖ [4/4] Building T.refused (3ms)\ntrace: .> LEAN_PATH=a lean refused.lean\nerror: T/refused.lean:1:0: type mismatch ?m.12\nerror: Lean exited with code 1\nSome required targets logged failures:\n- T.refused\nerror: build failed\n";

    fn names() -> BTreeSet<String> {
        ["1020", "sorried", "evals", "refused"]
            .map(String::from)
            .into()
    }

    /// The modules that differ in `own`, stock Lean having said [`STOCK`] twice.
    fn differ(own: &str) -> Vec<String> {
        let stock = per_module(STOCK);
        let (approved, compared) = verdicts(&names(), &stock, &stock, &per_module(own));
        assert!(approved.is_empty());
        let wrong = compared.into_iter().filter(|(_, d)| !d.is_empty());
        wrong.map(|(m, _)| m).collect()
    }

    /// spec 004 FR78: the messages compared are each module's own, whatever the order of the jobs, their
    /// times and the command a failed one ran (each side's).
    #[test]
    fn a_builds_messages_are_read_by_module() {
        let said = per_module(STOCK);
        assert_eq!(said.len(), 4, "{said:?}");
        assert!(said["refused"].failed && !said["sorried"].failed);
        assert_eq!(said["1020"], Said::default());
        assert!(!said["refused"].text.contains("trace"), "{said:?}");
        assert!(!said["refused"].text.contains("exited"), "{said:?}");
        assert!(!said["refused"].text.contains("?m.12"), "{said:?}");
        let other_order = "ℹ [1/9] Built T.evals (1.2s)\ninfo: T/evals.lean:1:0: 5\ninfo: T/evals.lean:2:0: 6\n✖ [5/9] Building T.refused (3ms)\ntrace: .> LEAN_PATH=b slean refused.lean\nerror: T/refused.lean:1:0: type mismatch ?m.7\nerror: Lean exited with code 1\n✔ [6/9] Built T.«1020»\n⚠ [9/9] Built T.sorried (2ms)\nwarning: T/sorried.lean:1:0: declaration uses `sorry`\nerror: build failed\n";
        let own = other_order.replace(
            "error: build failed\n",
            "Some required targets logged failures:\n- T.refused\nerror: build failed\n",
        );
        assert_eq!(differ(&own), Vec::<String>::new());
        // The log of a module built by itself follows the others'.
        let by_itself = "✖ [2/2] Building T.refused (3ms)\nerror: T/refused.lean:1:0: type mismatch ?m.7\nerror: Lean exited with code 1\nSome required targets logged failures:\n- T.refused\nerror: build failed\n";
        let others = "✔ [1/3] Built T.«1020» (20ms)\n⚠ [2/3] Built T.sorried (247ms)\nwarning: T/sorried.lean:1:0: declaration uses `sorry`\nℹ [3/3] Built T.evals (12ms)\ninfo: T/evals.lean:1:0: 5\ninfo: T/evals.lean:2:0: 6\nBuild completed successfully (3 jobs).\n";
        assert_eq!(
            differ(&format!("{others}{by_itself}")),
            Vec::<String>::new()
        );
        assert_eq!(differ(others), ["refused"]);
    }

    /// spec 004 FR78: a build that makes all deferred entries at once is counted by slean's own log; one module's by themselves aren't.
    #[test]
    fn a_build_that_makes_all_entries_at_once_is_counted() {
        let one = "slean: a module's 12 deferred entries (row 3 of /a/b.slean) built whole\n";
        let all = "slean: all 214 deferred arrays of entries built\n";
        assert_eq!(super::all_entries_made(""), 0);
        assert_eq!(super::all_entries_made(&one.repeat(5)), 0);
        let log = format!("{all}{one}{all}{}", one.repeat(3));
        assert_eq!(super::all_entries_made(&log), 2);
        // (slean's line is still this one, and the check asks for it by a word that slean knows: else it would count none for ever)
        let knows = |area: &slean_base::env::Entry| area.name == ENTRIES;
        assert!(slean_base::env::LOG_AREAS.iter().any(knows));
        let its = include_str!("../../ports/slean-lean/src/env/pack_read.rs");
        assert!(its.contains("\"slean: all {} deferred arrays of entries built\""));
    }

    /// spec 004 FR78: a test that counts on milliseconds gets more of them, on both sides, and one that has changed is looked at
    /// again. (These are the lines of Lean's own files: the check reads them there.)
    #[test]
    fn a_test_that_counts_on_milliseconds_gets_more_of_them() {
        for (test, has, times, given) in GIVES_TIME {
            let of = |what: &str, times: usize| format!("one\n{}two\n", what.repeat(times));
            let gets = given_time(of(has, times).as_bytes(), has, times, given).unwrap();
            assert_eq!(String::from_utf8(gets).unwrap(), of(given, times));
            assert!(
                given_time(b"another text", has, times, given).is_err(),
                "{test}"
            );
            let more = given_time(of(has, times + 1).as_bytes(), has, times, given);
            let said = format!("{} times, and not {times}", times + 1);
            assert!(more.unwrap_err().contains(&said), "{test}");
        }
    }

    /// spec 004 FR78: a wrong value, another outcome and a module that was not built each fail the check;
    /// where stock Lean says something else each time, its outcome still counts.
    #[test]
    fn a_module_built_otherwise_than_by_stock_lean_fails_the_check() {
        assert_eq!(differ(&STOCK.replace("2:0: 6", "2:0: 5")), ["evals"]);
        assert_eq!(
            differ(&STOCK.replace("⚠ [2/4] Built", "✖ [2/4] Building")),
            ["sorried"]
        );
        assert_eq!(
            differ(&STOCK.replace("✔ [1/4] Built T.«1020» (20ms)\n", "")),
            ["1020"]
        );
        let (stock, again) = (
            per_module(STOCK),
            per_module(&STOCK.replace("1:0: 5", "1:0: 7")),
        );
        let own = per_module(&STOCK.replace("1:0: 5", "1:0: 9"));
        let (_, compared) = verdicts(&names(), &stock, &again, &own);
        assert!(compared.iter().all(|(_, d)| d.is_empty()), "{compared:?}");
        let own = per_module(&STOCK.replace("ℹ [3/4] Built", "✖ [3/4] Building"));
        let (_, compared) = verdicts(&names(), &stock, &again, &own);
        assert!(compared.iter().any(|(m, d)| m == "evals" && !d.is_empty()));
        // A deferred heartbeat count may decide the outcome, and then slean says what is named: neither an
        // abort nor another error is approved. Every deferred test of these files is named.
        // (The lines of `oracle heartbeats` are about counts, which decide no outcome.)
        let deferred = slean_oracle::deferred::parse(slean_oracle::deferred::LIST);
        for (_, id) in deferred.into_keys().filter(|(c, _)| c != "heartbeats") {
            if let Some(f) = id
                .strip_prefix("tests/elab/")
                .and_then(|f| f.strip_suffix(".lean"))
            {
                assert!(HEARTBEATS.iter().any(|(t, _)| *t == f), "{f}");
            }
        }
        for (test, says) in HEARTBEATS {
            let said = |failed: bool, text: &str| {
                let text = text.to_string();
                BTreeMap::from([(test.to_string(), Said { failed, text })])
            };
            let files = [test.to_string()].into();
            let stock = said(
                says.is_empty(),
                "error: T/x.lean:1:0: (deterministic) timeout\n",
            );
            let approved = |own: &BTreeMap<String, Said>| verdicts(&files, &stock, &stock, own).0;
            assert_eq!(approved(&said(!says.is_empty(), says)), [test]);
            for other in [
                "error: Lean exited with code 139\n",
                "INTERNAL PANIC: x\n",
                "error: unknown identifier 'x'\n",
            ] {
                assert!(approved(&said(true, other)).is_empty(), "{test}: {other}");
            }
        }
        // The kernel's own counters may fail a `#guard_msgs` of them; another line of it may not.
        let files = ["counts".to_string()].into();
        let said = |failed: bool, text: String| {
            BTreeMap::from([("counts".to_string(), Said { failed, text })])
        };
        let stock = said(false, String::new());
        let own = "info: T/counts.lean:7:0: [diag] Diagnostics
  [reduction] unfolded declarations (max: 40, num: 1):
    [reduction] fib ↦ 40
  [kernel] unfolded declarations (max: 62, num: 1):
    [kernel] Nat.rec ↦ 62
  use `set_option diagnostics.threshold <num>` to control threshold for reporting counters
error: T/counts.lean:4:0: ❌️ Docstring on `#guard_msgs` does not match generated message:

  trace: [diag] Diagnostics
    [reduction] unfolded declarations (max: 40, num: 1):
      [reduction] fib ↦ 40
-   [kernel] unfolded declarations (max: 80, num: 1):
-     [kernel] Nat.rec ↦ 80
+   [kernel] unfolded declarations (max: 62, num: 1):
+     [kernel] Nat.rec ↦ 62
    use `set_option diagnostics.threshold <num>` to control threshold for reporting counters
";
        let approved = |own: &str| {
            let own = said(true, own.to_string());
            verdicts(&files, &stock, &stock, &own).0
        };
        assert_eq!(approved(own), ["counts"]);
        let other = own.replace(
            "      [reduction] fib ↦ 40",
            "-     [reduction] fib ↦ 39\n+     [reduction] fib ↦ 40",
        );
        assert_ne!(other, own);
        assert!(approved(&other).is_empty());
        assert!(
            crashed("a\nerror: Lean exited with code 134\n")
                && crashed("slean: Rust panic in thread 'x'\n")
        );
        assert!(!crashed(
            "error: T/x.lean:1:0: no\nerror: Lean exited with code 1\n"
        ));
    }
}
