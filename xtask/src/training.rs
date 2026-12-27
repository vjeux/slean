//! spec 004 FR21: the training of a build with profile-guided optimization: an instrumented `lean` elaborates some of Lean's own
//! tests and counts what it runs, and the counts of its processes are merged into the profile that the shipped build is compiled
//! with. What another platform's `lean` counts is trained where that one runs (spec 035 FR42): in an emulator (ARM's Linux), or
//! on a Mac, which has nothing to compile then.

use std::ffi::OsString;
use std::io::{Read as _, Seek as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

use slean_oracle::process::{Exit, Outcome, Spec};

/// How many programs this machine runs at once.
pub(crate) fn every_core() -> usize {
    let cores = std::thread::available_parallelism();
    cores.map(usize::from).unwrap_or(4)
}

/// The PGO training directory under `root`: `target/lean4/tests/elab` when present, else
/// `target/lean4-<major>.<minor>/tests/elab` (for workflows that clone non-default versions there),
/// else `tests/lean/run` under either checkout (older Lean layouts; spec 035 FR1, spec 036 FR5).
pub(crate) fn tests_dir(root: &Path, lean_version: &str) -> PathBuf {
    let minor = lean_version
        .rsplit_once('.')
        .map(|(m, _)| m)
        .unwrap_or(lean_version);
    let versioned = format!("target/lean4-{minor}");
    let candidates = [
        root.join("target/lean4/tests/elab"),
        root.join(&versioned).join("tests/elab"),
        root.join("target/lean4/tests/lean/run"),
        root.join(&versioned).join("tests/lean/run"),
    ];
    candidates
        .iter()
        .find(|p| p.is_dir())
        .cloned()
        .unwrap_or_else(|| root.join("target/lean4/tests/elab"))
}

/// The training files of `--pgo`: every eighth `.lean` file of `tests` (lean4's `tests/elab`) by
/// name, skipping any with a `.init.sh`/`.before.sh` hook. Keeping all ~424 files (fanned out
/// across all cores) avoids the up to +4.0% instructions:u regressions a 66-file subset showed on
/// same-commit lean-bench A/B (spec 035 DEC-7).
pub(crate) fn files(tests: &Path) -> Result<Vec<String>, String> {
    let mut names: Vec<String> = std::fs::read_dir(tests)
        .map_err(|e| {
            format!(
                "{}: {e} (clone Lean's sources at the version's tag there)",
                tests.display()
            )
        })?
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.ends_with(".lean"))
        .filter(|n| {
            !tests.join(format!("{n}.init.sh")).exists()
                && !tests.join(format!("{n}.before.sh")).exists()
        })
        .collect();
    names.sort();
    Ok(names.into_iter().step_by(8).collect())
}

/// How long a run of the training may take: one that hangs ends there. The slowest takes some seconds, and in an emulator, beside the
/// builds of the other platforms, five minutes and more.
fn longest(in_an_emulator: bool) -> Duration {
    Duration::from_secs(if in_an_emulator { 3600 } else { 300 })
}

/// Refuses a training in which a run was killed, or didn't start: its counts are missing then, and if it was killed while it wrote
/// them, the file that it shares with others can't be read.
fn all_ended(runs: &[(&str, Result<Exit, String>)]) -> Result<(), String> {
    let why = |run: &Result<Exit, String>| match run {
        Err(e) => Some(e.clone()),
        Ok(Exit::Timeout) => Some("too slow".to_string()),
        Ok(Exit::Memory) => Some("too much memory".to_string()),
        Ok(Exit::Deadlock) => Some("it stood still".to_string()),
        // (the system's own kill, where memory runs out or the machine goes; a panic's end writes no counts and breaks none)
        Ok(Exit::Signal(9)) => Some("killed".to_string()),
        Ok(Exit::Code(_) | Exit::Signal(_)) => None,
    };
    let without: Vec<String> = runs
        .iter()
        .filter_map(|(file, run)| Some(format!("{file} ({})", why(run)?)))
        .collect();
    if without.is_empty() {
        return Ok(());
    }
    Err(format!(
        "pgo: no counts of {} of {} runs: {} (spec 004 FR21)",
        without.len(),
        runs.len(),
        without.join(", ")
    ))
}

/// Runs the instrumented `lean` (its path, the last of `lean`, with what runs it before) over the training files of `tests`, `jobs`
/// at once: their counts are in `raw`, those of every one ([`all_ended`]).
pub(crate) fn train(
    lean: &[OsString],
    tests: &Path,
    raw: &Path,
    jobs: usize,
) -> Result<(), String> {
    let logs = raw.with_extension("logs");
    let mut files = files(tests)?;
    for d in [raw, &logs] {
        let _ = std::fs::remove_dir_all(d);
        std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
    }
    let raw = std::path::absolute(raw).map_err(|e| format!("{}: {e}", raw.display()))?;
    // Also train on `import Lean` so module import + core startup paths carry real PGO counts.
    let import_lean =
        std::path::absolute(logs.join("ImportLean.lean")).map_err(|e| e.to_string())?;
    std::fs::write(
        &import_lean,
        "import Lean\n#check Lean.Elab.Term.elabTerm\n",
    )
    .map_err(|e| format!("{}: {e}", import_lean.display()))?;
    files.push(import_lean.display().to_string());
    let shown = tests.display();
    eprintln!(
        "pgo: training on {} files of {shown} ({jobs} jobs)",
        files.len()
    );
    let started = std::time::Instant::now();
    // `%4m`: per binary, four raw profiles that the processes merge into as they exit (one per
    // process would take hundreds of MB each)
    let pattern = raw.join("slean-%4m.profraw");
    let (program, before) = lean.split_first().ok_or("pgo: no `lean` to train")?;
    let outcomes = crate::util::par_map(&files, jobs, |name| {
        let log_name = Path::new(name)
            .file_name()
            .map(|f| f.to_string_lossy().into_owned())
            .unwrap_or_else(|| name.clone());
        let mut spec = Spec::new(Path::new(program), tests);
        for arg in before {
            spec = spec.arg(arg);
        }
        let longest = longest(!before.is_empty());
        let mut spec = spec
            .arg(name)
            .env("LLVM_PROFILE_FILE", &pattern)
            .timeout(longest);
        // (a run stands still while others write their counts into the file that it waits for)
        spec.stall_after = longest;
        let run = slean_oracle::process::run(&spec, &logs.join(format!("{log_name}.log")));
        run.map(|Outcome { exit, .. }| exit)
    });
    let runs: Vec<_> = files.iter().map(String::as_str).zip(outcomes).collect();
    all_ended(&runs)?;
    eprintln!("pgo: trained in {:.0}s", started.elapsed().as_secs_f64());
    Ok(())
}

/// How much of all that a profile counts LLVM wants in the largest counts, in millionths, before it takes the rest for cold
/// (its `-profile-summary-cutoff-cold`).
const WARM: u128 = 999_999;

/// The largest count that is cold to LLVM among `counts`, those of a whole profile: from the largest one down, the one with which they come to
/// [`WARM`] (`computeDetailedSummary` and `isColdCount` in its `ProfileSummaryBuilder` and `ProfileSummaryInfo`).
fn coldest(mut counts: Vec<u64>) -> u64 {
    counts.sort_unstable_by(|a, b| b.cmp(a));
    let total: u128 = counts.iter().map(|&c| u128::from(c)).sum();
    let (warm, mut sum) = (total * WARM / 1_000_000, 0);
    let is_wanted = |&&c: &&u64| {
        let is = sum < warm;
        sum += u128::from(c);
        is
    };
    counts
        .iter()
        .take_while(is_wanted)
        .last()
        .copied()
        .unwrap_or(0)
}

/// How much of all that a profile counts a function of the runtime needs to have, in millionths, for its counts to say how it's run: LLVM lays out
/// a function by them, however few they are, and what Lean's tests hardly do a program may do all the time. `lean_string_push` had 10,882
/// of 316 billion on 4.35.0, and by these a letter of two bytes took a way with twice the jumps: 1.0 or 1.3 times as long as without a training, by
/// where the linker had put it. (For all of slean, not the runtime alone, Lean's tests take a hundredth longer.)
const KNOWN: u128 = 1;

/// The name of a function whose counts are `function`, as [`without_the_unseen`] reads them: `SYMBOL`, or `FILE;SYMBOL` where it's local.
fn name_of(function: &str) -> &str {
    function.lines().next().unwrap_or_default()
}

/// Whether `name` ([`name_of`]) is one that a compiled program calls or that these are made of: the runtime's, and what the library's own
/// functions are ported to. (A Mac's C symbols have an underscore before them.)
fn is_a_programs(name: &str) -> bool {
    let symbol = name.rsplit(';').next().unwrap_or(name);
    let is_c = |c: &&str| symbol.trim_start_matches('_').starts_with(*c);
    let is_ours = |krate: &&str| symbol.contains(*krate);
    ["lean_", "l_"].iter().any(is_c) || ["_8slean_rt", "_13slean_rt_core"].iter().any(is_ours)
}

/// What's compiled as without a training, whatever it ran of that, each by a part of its functions' names in a symbol. Which way their loops go is a
/// matter of what they're given, and LLVM shapes a loop by the way that it went: it makes two of one, or one with jumps where it takes none.
///
/// - The arithmetic of numbers, `slean_base::mag` and `slean_rt::nat`. The few that Lean's tests have say nothing of a user's: with their counts
///   `gcd` of 100 digits took 1.4 times as long, and `gcd` of small numbers 1.27.
/// - What lets go of an array's elements and what copies them: whether they're objects, and shared, goes by the array (1.12 to 1.15).
const NOT_BY_COUNTS: [&str; 4] = [
    "10slean_base3mag",
    "8slean_rt3nat",
    "13slean_rt_core6object19lean_del_core_other",
    "lean_copy_expand_array",
];

/// spec 004 FR21: `profile`, a merged one as text (`llvm-profdata merge --text`), without the functions that the training hardly ever
/// ran ([`KNOWN`]) and those of [`NOT_BY_COUNTS`], and how many of how many those are. LLVM takes a function for cold where all its counts are ([`coldest`]):
/// it makes it small, inlines next to nothing into it, and nothing of another crate's. Of one that the profile doesn't have it knows nothing, and
/// compiles it as without a profile. The training isn't all that slean does.
fn without_the_unseen(profile: &str) -> Result<(String, usize, usize), String> {
    let is_head = |l: &str| l.starts_with(['#', ':']);
    let head: usize = profile
        .split_inclusive('\n')
        .take_while(|l| is_head(l))
        .map(str::len)
        .sum();
    let (head, functions) = profile.split_at(head);
    // (each up to an empty line: its name, its hash, how many counts it has, these, and what else is known of it)
    let with_counts = |function| -> Option<(&str, Vec<u64>)> {
        let function: &str = function;
        let (_, after) = function.split_once("\n# Num Counters:\n")?;
        let (n, after) = after.split_once("\n# Counter Values:\n")?;
        let n: usize = n.parse().ok()?;
        let counts = after.lines().take(n).map(|c| c.parse().ok());
        let counts: Vec<u64> = counts.collect::<Option<_>>()?;
        (counts.len() == n).then_some((function, counts))
    };
    let functions = functions.split_inclusive("\n\n").map(with_counts);
    let mut functions: Vec<(&str, Vec<u64>)> = functions.collect::<Option<_>>().ok_or(
        "pgo: a function's counts in what `llvm-profdata merge --text` prints can't be read",
    )?;
    let all = functions.len();
    functions.retain(|(function, _)| {
        !NOT_BY_COUNTS
            .iter()
            .any(|part| name_of(function).contains(part))
    });
    let sum = |counts: &[u64]| counts.iter().map(|&c| u128::from(c)).sum::<u128>();
    // (without them the total is less and the limits others, so that a few more are cold in what's left)
    loop {
        let before = functions.len();
        let counts: Vec<u64> = functions.iter().flat_map(|(_, c)| c).copied().collect();
        let least = sum(&counts) * KNOWN / 1_000_000;
        let cold = coldest(counts);
        functions.retain(|(function, c)| {
            c.iter().any(|&c| c > cold) && (sum(c) >= least || !is_a_programs(name_of(function)))
        });
        if functions.len() == before {
            break;
        }
    }
    let seen: Vec<&str> = functions.iter().map(|(f, _)| *f).collect();
    Ok((format!("{head}{}", seen.concat()), all - seen.len(), all))
}

/// Merges the counts in `raw` into the profile `out`, of `lean`s built from the sources of the key `sources`, by the
/// `llvm-profdata` of rustc's LLVM. It has the functions that the training ran ([`without_the_unseen`]).
pub(crate) fn merge(
    llvm_profdata: &Path,
    raw: &Path,
    out: &Path,
    sources: &str,
) -> Result<(), String> {
    let run = |args: &[&std::ffi::OsStr]| {
        let done = Command::new(llvm_profdata).args(args).output();
        let done = done.map_err(|e| format!("{}: {e}", llvm_profdata.display()))?;
        match done.status.success() {
            true => Ok(String::from_utf8_lossy(&done.stdout).into_owned()),
            false => Err(format!(
                "{} {args:?}: {}",
                llvm_profdata.display(),
                String::from_utf8_lossy(&done.stderr)
            )),
        }
    };
    let text = out.with_extension("proftext");
    let named = |e: std::io::Error| format!("{}: {e}", text.display());
    let as_text = ["merge".as_ref(), "--text".as_ref(), "-o".as_ref()];
    run(&[&as_text[..], &[text.as_ref(), raw.as_ref()]].concat())?;
    let all = std::fs::read_to_string(&text).map_err(named)?;
    let (seen, unseen, functions) = without_the_unseen(&all)?;
    std::fs::write(&text, seen).map_err(named)?;
    run(&["merge".as_ref(), "-o".as_ref(), out.as_ref(), text.as_ref()])?;
    std::fs::remove_file(&text).map_err(named)?;
    // (a file that `lean` was trained on has a log)
    let logs = raw.with_extension("logs");
    let logs = std::fs::read_dir(&logs).map_err(|e| format!("{}: {e}", logs.display()))?;
    let is_log = |f: &std::fs::DirEntry| f.path().extension().is_some_and(|e| e == "log");
    let files = logs.flatten().filter(is_log).count();
    let counts = trained_counts(&run(&["show".as_ref(), out.as_ref()])?, files)?;
    say_sources(out, sources)?;
    eprintln!(
        "pgo: profile {} ({counts} counts; without {unseen} functions of {functions}, which the training didn't run or doesn't shape)",
        out.display()
    );
    Ok(())
}

/// Beside the logs of a training: the key of the sources of the toolchain that was trained, by its own stamp.
const SOURCES: &str = "sources";

/// `cargo xtask release train TOOLCHAIN [--elab-tests DIR] --out RAW [--run-with COMMAND] [--jobs N]`: [`train`] of a toolchain that
/// was built elsewhere, by its `lean` or by `command` with that. What [`pack`] made of one has the tests too.
pub fn train_elsewhere(
    toolchain: &Path,
    tests: Option<&Path>,
    raw: &Path,
    command: Option<&str>,
    jobs: usize,
) -> Result<(), String> {
    let absolute = |p: &Path| std::path::absolute(p).map_err(|e| format!("{}: {e}", p.display()));
    let words = command.into_iter().flat_map(str::split_whitespace);
    let mut lean: Vec<OsString> = words.map(OsString::from).collect();
    let unpacked = absolute(&raw.with_extension("unpacked"))?;
    let (toolchain, tests) = if toolchain.is_file() {
        unpack(toolchain, &unpacked)?;
        (unpacked.join(TOOLCHAIN), unpacked.join(TESTS))
    } else {
        let tests = tests.ok_or("release train: --elab-tests DIR (Lean's tests/elab)")?;
        (absolute(toolchain)?, absolute(tests)?)
    };
    lean.push(toolchain.join("bin/lean").into_os_string());
    let stamp = toolchain.join(crate::util::BUILD_STAMP);
    let trained = train(&lean, &tests, raw, jobs).and_then(|()| {
        let stamp = std::fs::read_to_string(&stamp).unwrap_or_default();
        let stamp: serde_json::Value = serde_json::from_str(&stamp).unwrap_or_default();
        let sources = raw.with_extension("logs").join(SOURCES);
        std::fs::write(&sources, stamp["source"].as_str().unwrap_or_default())
            .map_err(|e| format!("{}: {e}", sources.display()))
    });
    let _ = std::fs::remove_dir_all(&unpacked);
    trained
}

/// `cargo xtask release profile RAW --out FILE`: [`merge`] of the counts that [`train_elsewhere`] left, once they're known to be of
/// the tree's sources, whose key is `sources`, or of what's as good ([`crate::same_but_release::is_trained_for`]).
pub fn profile_of(
    llvm_profdata: &Path,
    raw: &Path,
    out: &Path,
    sources: &str,
) -> Result<(), String> {
    let of = raw.with_extension("logs").join(SOURCES);
    let of = std::fs::read_to_string(of).unwrap_or_default();
    if !crate::same_but_release::is_trained_for(&crate::util::repo_root(), &of, sources) {
        return Err(format!(
            "{}: counts of a `lean` made of the sources {of:?}, and these are {sources} (spec 035 FR29)",
            raw.display()
        ));
    }
    merge(llvm_profdata, raw, out, &of)
}

/// The two directories in what [`pack`] writes.
const TOOLCHAIN: &str = "toolchain";
const TESTS: &str = "elab";

/// Packs `toolchain` (what a run of `lean` reads: its programs and `lib`; and its stamp) and Lean's tests `tests` into `file`,
/// for [`train_elsewhere`].
pub fn pack(toolchain: &Path, tests: &Path, file: &Path, jobs: usize) -> Result<(), String> {
    let why = |e: &dyn std::fmt::Display| format!("{}: {e}", file.display());
    if let Some(dir) = file.parent() {
        std::fs::create_dir_all(dir).map_err(|e| why(&e))?;
    }
    let threads = format!("-T{jobs}");
    let mut zstd = Command::new("zstd")
        .args(["-3", &threads, "-q", "-f", "-o"])
        .arg(file)
        .stdin(Stdio::piped())
        .spawn()
        .map_err(|e| format!("zstd: {e}"))?;
    let into = zstd.stdin.take().ok_or("zstd: no standard input")?;
    let mut tar = tar::Builder::new(std::io::BufWriter::with_capacity(1 << 20, into));
    tar.follow_symlinks(false);
    let parts = [
        (toolchain.join("bin"), Path::new(TOOLCHAIN).join("bin")),
        (toolchain.join("lib"), Path::new(TOOLCHAIN).join("lib")),
        (tests.to_path_buf(), PathBuf::from(TESTS)),
    ];
    for (from, to) in &parts {
        tar.append_dir_all(to, from)
            .map_err(|e| format!("{}: {e}", from.display()))?;
    }
    let stamp = toolchain.join(crate::util::BUILD_STAMP);
    tar.append_path_with_name(&stamp, Path::new(TOOLCHAIN).join(crate::util::BUILD_STAMP))
        .map_err(|e| format!("{}: {e}", stamp.display()))?;
    let written = tar.into_inner().and_then(|mut w| w.flush());
    let ended = zstd.wait().map_err(|e| why(&e))?;
    written.map_err(|e| why(&e))?;
    if !ended.success() {
        return Err(why(&format!("zstd: {ended}")));
    }
    let size = std::fs::metadata(file).map_or(0, |m| m.len());
    eprintln!("pgo: {} ({} MB)", file.display(), size >> 20);
    Ok(())
}

/// Unpacks what [`pack`] wrote into `dir`, in the place of whatever was there.
fn unpack(file: &Path, dir: &Path) -> Result<(), String> {
    let _ = std::fs::remove_dir_all(dir);
    let read = std::fs::File::open(file).and_then(zstd::stream::read::Decoder::new);
    read.and_then(|read| tar::Archive::new(read).unpack(dir))
        .map_err(|e| format!("{} into {}: {e}", file.display(), dir.display()))
}

/// spec 004 FR21: the counts in a merged profile, from what `llvm-profdata show` prints of it.
/// Refused when they are too few for `files` training files, about a billion each: then a process
/// whose counts were lost did the work, and the build would be optimized for next to nothing.
fn trained_counts(shown: &str, files: usize) -> Result<u64, String> {
    const OF_A_FILE: u64 = 100_000_000;
    let counts: u64 = shown
        .lines()
        .find_map(|l| l.strip_prefix("Total count: "))
        .and_then(|n| n.trim().parse().ok())
        .ok_or("pgo: `llvm-profdata show` gives no total count of the merged profile")?;
    if counts < OF_A_FILE * files as u64 {
        return Err(format!(
            "pgo: the profile holds {counts} counts from {files} files, about a billion each when \
             training counts: `lean` must do its work in the process that is started, whose counts \
             are written when it ends (spec 004 FR21)"
        ));
    }
    Ok(counts)
}

/// What stands behind a merged profile's own bytes, before the key of the sources it was trained on ([`util::source_key`]).
/// (In the file itself, so that it goes wherever that goes. LLVM reads a profile by the places that its head names, and
/// nothing behind them.)
const TRAINED_ON: &[u8] = b"slean trained on ";

/// How long that key is.
const KEY: usize = 16;

/// Writes behind the profile `file` that it was trained on the sources of the key `sources`.
fn say_sources(file: &Path, sources: &str) -> Result<(), String> {
    let profile = std::fs::OpenOptions::new().append(true).open(file);
    profile
        .and_then(|mut f| f.write_all(&[TRAINED_ON, sources.as_bytes()].concat()))
        .map_err(|e| format!("{}: {e}", file.display()))
}

/// The key of the sources that the profile `file` was trained on, if it says so.
pub(crate) fn trained_on(file: &Path) -> Result<Option<String>, String> {
    let read = || {
        let mut profile = std::fs::File::open(file)?;
        let len = profile.metadata()?.len();
        let said = (TRAINED_ON.len() + KEY) as u64;
        profile.seek(std::io::SeekFrom::Start(len.saturating_sub(said)))?;
        let mut end = Vec::new();
        profile.read_to_end(&mut end)?;
        Ok::<_, std::io::Error>(end)
    };
    let end = read().map_err(|e| format!("{}: {e}", file.display()))?;
    let key = end.strip_prefix(TRAINED_ON);
    Ok(key.map(|key| String::from_utf8_lossy(key).into_owned()))
}

/// spec 004 FR21: refuses the profile `file` unless it was trained on the sources of the key `sources`, or on what's as good
/// ([`crate::same_but_release::is_trained_for`]).
pub(crate) fn of_these_sources(file: &Path, sources: &str) -> Result<(), String> {
    let of = trained_on(file)?;
    let root = crate::util::repo_root();
    let is_for = |of: &str| crate::same_but_release::is_trained_for(&root, of, sources);
    if of.as_deref().is_some_and(is_for) {
        return Ok(());
    }
    let of = of.map_or("sources that it doesn't name".into(), |of| {
        format!("the sources {of}")
    });
    Err(format!(
        "{} was trained on {of}, and these are {sources}: a build with it is slower than it could be. Train one of these \
         (--pgo), or say that it's meant (--pgo-of-other-sources)",
        file.display()
    ))
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    /// spec 035 FR1, spec 036 FR5: PGO training locates Lean's `tests/elab` under `target/lean4`
    /// first, falling back to `target/lean4-<minor>/tests/elab` and `tests/lean/run`.
    #[test]
    fn pgo_tests_dir_finds_target_lean4_and_versioned_fallback() {
        let base = std::env::temp_dir().join(format!("slean-pgo-tests-dir-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let versioned = base.join("target/lean4-4.33/tests/elab");
        std::fs::create_dir_all(&versioned).unwrap();
        assert_eq!(super::tests_dir(&base, "4.33.1"), versioned);
        let primary = base.join("target/lean4/tests/elab");
        std::fs::create_dir_all(&primary).unwrap();
        assert_eq!(super::tests_dir(&base, "4.33.1"), primary);
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 004 FR21: a merged profile with too few counts for its training files is refused, and
    /// so is one whose total isn't known.
    #[test]
    fn a_profile_of_next_to_no_training_is_refused() {
        let shown = |n: u64| {
            format!(
                "Instrumentation level: IR  entry_first = 0\nTotal functions: 276836\nTotal count: {n}\n"
            )
        };
        // Linux and macOS profiles whose training counted, and two of 1.9.0's Linux archives', from
        // the same number of files.
        for n in [377_167_720_345, 427_253_444_460] {
            assert_eq!(super::trained_counts(&shown(n), 425), Ok(n));
        }
        for n in [2_707_186_619, 1_968_763_833, 0] {
            assert!(super::trained_counts(&shown(n), 425).is_err());
        }
        assert!(super::trained_counts("Total functions: 3\n", 1).is_err());
    }

    /// spec 004 FR21: a function whose counts are all cold, by LLVM's own measure, isn't in the profile, nor one that is so once the others are gone;
    /// one with a warm block is, with all that's known of it, and what the head says stays; none of [`super::NOT_BY_COUNTS`] is. What can't be read is refused.
    #[test]
    fn a_function_that_the_training_did_not_run_is_left_out() {
        let head = "# IR level Instrumentation Flag\n:ir\n";
        let function = |name: &str, counts: &[u64], more: &str| {
            let n = counts.len();
            let counts: String = counts.iter().map(|c| format!("{c}\n")).collect();
            format!(
                "{name}\n# Func Hash:\n77\n# Num Counters:\n{n}\n# Counter Values:\n{counts}{more}\n"
            )
        };
        let sites = "# Num Value Kinds:\n1\n# ValueKind = IPVK_IndirectCallTarget:\n0\n# NumValueSites:\n1\n0\n";
        let hot = function(
            "hot",
            &[90, 9_000_000, 900_000, 0, 90_000, 9_000, 900],
            sites,
        );
        let warm = function("a.rs;warm", &[0, 100], "");
        // (what goes by what it's given isn't there, however often it ran)
        let by_what_they_get = [
            "_RNvNtNtCs6F3rUSWMbcy_10slean_base3mag3gcd8gcd_wide",
            "_RNvNtCs7HRSUmCGaRG_8slean_rt3nat3gcd",
            "slean_rt_core.43fab8360efa6f4b-cgu.02;_RNvNtCs5PQRqDg1VX3_13slean_rt_core6object19lean_del_core_other",
            "lean_copy_expand_array",
        ];
        let by_what_they_get = by_what_they_get.map(|name| function(name, &[9_000_000, 0], ""));
        // (All but a millionth of the 10,000,114 are there with the 6, so that 6 and less is cold. Of the 10,000,099 that stay they are with the 90: 9 is cold then.)
        let few = [("nine", 9), ("six", 6), ("five", 5), ("four", 4)];
        let few = few.map(|(name, c)| function(name, &[c, 0], ""));
        let never = function("never", &[0, 0], sites);
        let all = [
            head,
            &never,
            &hot,
            &by_what_they_get.concat(),
            &few.concat(),
            &warm,
        ]
        .concat();
        let seen = [head, &hot, &warm].concat();
        assert_eq!(super::without_the_unseen(&all), Ok((seen.clone(), 9, 11)));
        assert_eq!(super::without_the_unseen(&seen), Ok((seen, 0, 2)));
        // (600 of a billion counts aren't cold where others have 10, and of the runtime's functions they say too little all the same)
        let often = function("often", &[1_000_000_000], "");
        let wide = function("wide", &[&[5_000][..], &[10; 2_000]].concat(), "");
        let kept = [
            "_RNvNtCsiAbCdEfGhIj_10slean_lean4meta4simp",
            "a.rs;_RNvNtCsiAbCdEfGhIj_10slean_base5names",
            "slean_rt",
        ];
        let not = [
            "lean_string_push",
            "_lean_string_push",
            "l_List_reverse",
            "b.rs;_RNvNtCsiAbCdEfGhIj_8slean_rt6string",
            "_RNvNtCsiAbCdEfGhIj_13slean_rt_core6object3del",
        ];
        let thin = |names: &[&str]| -> String {
            names
                .iter()
                .map(|name| function(name, &[600], ""))
                .collect()
        };
        let all = [head, &often, &thin(&not), &thin(&kept), &wide].concat();
        let seen = [head, &often, &thin(&kept), &wide].concat();
        assert!(super::without_the_unseen(&all) == Ok((seen, 5, 10)));
        // (as `llvm-profdata show --detailed-summary` of LLVM 23.1.5 has it)
        let counts = |counts: &[u64]| super::coldest(counts.to_vec());
        assert_eq!(counts(&[9_000_000, 1_000_000, 6, 5]), 1_000_000);
        assert_eq!(counts(&[9_000_000, 1_000_000, 7, 6, 5]), 7);
        assert_eq!((counts(&[]), counts(&[0, 0])), (0, 0));
        let short = "f\n# Func Hash:\n77\n# Num Counters:\n3\n# Counter Values:\n1\n2\n\n";
        for unread in [short, "f\n# Func Hash:\n77\n\n"] {
            assert!(super::without_the_unseen(&[head, unread].concat()).is_err());
        }
    }

    /// spec 004 FR21: a training is refused when a run of it was ended by a limit or didn't start, and says which; a run that ended by
    /// itself counts, whatever Lean's test makes of it.
    #[test]
    fn a_training_without_the_counts_of_a_run_is_refused() {
        use slean_oracle::process::Exit;
        let ended = [("a.lean", Ok(Exit::Code(0))), ("b.lean", Ok(Exit::Code(1)))];
        assert_eq!(super::all_ended(&ended), Ok(()));
        assert_eq!(super::all_ended(&[("a.lean", Ok(Exit::Signal(6)))]), Ok(()));
        for (run, why) in [
            (Ok(Exit::Timeout), "too slow"),
            (Ok(Exit::Memory), "too much memory"),
            (Ok(Exit::Deadlock), "it stood still"),
            (Ok(Exit::Signal(9)), "killed"),
            (Err("sh: not found".to_string()), "sh: not found"),
        ] {
            let said = super::all_ended(&[ended[0].clone(), ("c.lean", run)]).unwrap_err();
            let expected = format!("pgo: no counts of 1 of 2 runs: c.lean ({why}) (spec 004 FR21)");
            assert_eq!(said, expected);
        }
        assert!(super::longest(true) > super::longest(false));
    }

    /// spec 035 FR42: what is packed for another machine is trained there: a toolchain whose `lean` counts nothing here, with links
    /// as they were, and Lean's tests; nothing of it stays.
    #[cfg(unix)]
    #[test]
    fn a_packed_toolchain_is_trained_where_it_arrives() {
        let dir = std::env::temp_dir().join(format!("slean-pack-training-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (bin, lib) = (dir.join("tc/bin"), dir.join("tc/lib/lean"));
        for d in [&bin, &lib, &dir.join("elab")] {
            std::fs::create_dir_all(d).unwrap();
        }
        let write = |f: PathBuf, text: &str| std::fs::write(f, text).unwrap();
        write(
            bin.join("lean"),
            "#!/bin/sh\ncat \"$(dirname \"$0\")/../lib/lean/Init.olean\" > \"$LLVM_PROFILE_FILE.$$\"\n",
        );
        let run = std::os::unix::fs::PermissionsExt::from_mode(0o755);
        std::fs::set_permissions(bin.join("lean"), run).unwrap();
        std::os::unix::fs::symlink("lean", bin.join("lake")).unwrap();
        write(lib.join("Init.olean"), "counts");
        write(
            dir.join("tc").join(crate::util::BUILD_STAMP),
            "{\"source\": \"0123456789abcdef\"}",
        );
        write(dir.join("elab/a.lean"), "");
        let (packed, raw) = (dir.join("away/train.tar.zst"), dir.join("counts"));
        super::pack(&dir.join("tc"), &dir.join("elab"), &packed, 2).unwrap();
        std::fs::remove_dir_all(dir.join("tc")).unwrap();
        super::train_elsewhere(&packed, None, &raw, None, 2).unwrap();
        let counts: Vec<_> = std::fs::read_dir(&raw).unwrap().flatten().collect();
        // (the one test, and `import Lean`)
        assert_eq!(counts.len(), 2);
        assert_eq!(std::fs::read(counts[0].path()).unwrap(), b"counts");
        assert!(!raw.with_extension("unpacked").exists());
        // (they say of which sources they are, and no profile is made of others)
        let others = super::profile_of(Path::new("none"), &raw, &dir.join("p"), "fedcba9876543210");
        let others = others.unwrap_err();
        assert!(others.contains("0123456789abcdef"), "{others}");
        let ours = super::profile_of(Path::new("none"), &raw, &dir.join("p"), "0123456789abcdef");
        assert!(ours.unwrap_err().starts_with("none: "));
        super::unpack(&packed, &dir.join("tc")).unwrap();
        let link = std::fs::read_link(dir.join("tc/toolchain/bin/lake")).unwrap();
        assert_eq!(link, Path::new("lean"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR21: a profile that says no sources, or others than the tree's, is refused; what one says is behind its
    /// own bytes, which stay.
    #[test]
    fn a_profile_says_which_sources_it_was_trained_on() {
        let file = std::env::temp_dir().join(format!("slean-trained-{}", std::process::id()));
        let (ours, others) = ("0123456789abcdef", "fedcba9876543210");
        for profile in [&b""[..], b"short", &[0xff; 100]] {
            std::fs::write(&file, profile).unwrap();
            let why = super::of_these_sources(&file, ours).unwrap_err();
            assert!(why.contains("sources that it doesn't name"), "{why}");
            super::say_sources(&file, ours).unwrap();
            assert_eq!(super::of_these_sources(&file, ours), Ok(()));
            let why = super::of_these_sources(&file, others).unwrap_err();
            assert!(why.contains(&format!("the sources {ours}, and these are {others}")));
            assert!(std::fs::read(&file).unwrap().starts_with(profile));
        }
        let _ = std::fs::remove_file(file);
    }
}
