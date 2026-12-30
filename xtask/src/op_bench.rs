//! `cargo xtask op-bench`: what ordinary programs do with strings, lists, arrays, maps, numbers, monads
//! and structures (the operations of `tests/op-bench/*.lean`), each timed in stock Lean's build and in
//! slean's (spec 004 FR84): compiled (Lean's C by its clang `-O3`, slean's objects from IR); compiled
//! with `import Lean`, as the tools that work on Lean code are, which slean links against its
//! `libleanshared` and Lean statically; and run by `lean --run`. Those of `interpreted.lean`, each a kind of step that an
//! interpreter takes, are only run so, by slean without its just-in-time compiler: most of what a tactic, a linter or a macro runs is
//! never compiled.
//!
//! The two sides run in turns, each operation keeping its fewest nanoseconds; those that look too slow
//! are measured again. Both sides MUST compute the same. `perf/op-bench.tsv` lists the
//! operations slower than Lean's by more than a tenth: one that gets slower than its line there, or
//! than a tenth without a line, fails the command. A time differs from run to run by a tenth and more; what a compiled
//! operation's call takes in instructions doesn't, and with `--costs` that has a line too (spec 040 FR101).
//!
//! `--untrained DIR`: a release's build beside `DIR`, one of the same commit that no training's counts went into (spec 004 FR21).
//! What the training didn't run must be as fast as there; `perf/op-bench-trained.tsv` lists what isn't.
//!
//! `--older DIR`: slean's toolchain beside `DIR`, that of the release before: what got slower since. An operation far quicker than stock Lean's
//! may lose most of that and no line of the other lists says so.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use slean_oracle::toolchain::users_command;

use crate::aot_bench::{Build, build_exe, counts_instructions, instructions};
use crate::rt::toolchain_dir;
use crate::util::{Args, repo_root};

pub const USAGE: &str = "  op-bench [--toolchain DIR] [--untrained DIR | --older DIR] [--filter TEXT] [--rounds N] [--keep DIR] [--write] [--costs | --write-costs]
      Time each operation of tests/op-bench/*.lean (strings, lists, arrays, maps, numbers, ...) in
      stock Lean's build and in slean's toolchain's (default target/slean-toolchain): compiled,
      compiled with `import Lean`, and with `lean --run`; in turns (default 2 rounds, more for the
      slow ones). Fails on an operation that is more than a tenth slower than Lean's and than its line
      in perf/op-bench.tsv, which --write writes. With --costs, on one whose call takes too many more instructions
      than its line in perf/instructions.tsv says, too, which --write-costs writes (where `perf stat` counts).
      --untrained DIR: beside slean's toolchain DIR, built without a training, in place of stock Lean's; fails on an
      operation that is more than a tenth slower than there and than its line in perf/op-bench-trained.tsv.
      --older DIR: beside slean's toolchain DIR of the release before; names each operation that got slower by more than a tenth,
      and fails on one that did by more than a quarter and than its line in perf/op-bench-older.tsv.
";

/// What slean's toolchain is timed beside.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Beside {
    /// Stock Lean's.
    Stock,
    /// slean's of the same commit, built without a training: what one spoils (spec 004 FR21).
    Untrained,
    /// slean's of the release before: what got slower since.
    Older,
}

impl Beside {
    /// The file listing the operations slower than there, with their ratios.
    fn list(self) -> &'static str {
        match self {
            Beside::Stock => "perf/op-bench.tsv",
            Beside::Untrained => "perf/op-bench-trained.tsv",
            Beside::Older => "perf/op-bench-older.tsv",
        }
    }

    /// Whose time it is.
    fn whose(self) -> &'static str {
        match self {
            Beside::Stock => "Lean's",
            Beside::Untrained => "the untrained build's",
            Beside::Older => "the release before's",
        }
    }

    /// The other side, in a table's head.
    fn other(self) -> &'static str {
        match self {
            Beside::Stock => "lean",
            Beside::Untrained => "untrained",
            Beside::Older => "before",
        }
    }

    /// How a program is run. (One that doesn't import Lean has nothing in it that was compiled with a training's counts: it's
    /// the same with either build.)
    fn modes(self) -> &'static [Mode] {
        match self {
            Beside::Stock | Beside::Older => {
                &[Mode::Compiled, Mode::Lean, Mode::Run, Mode::Interpreted]
            }
            Beside::Untrained => &[Mode::Lean, Mode::Run, Mode::Interpreted],
        }
    }

    /// The ratio that an operation may measure whose line is `line`: what one run differs from another by, more. (Two builds of slean
    /// do the same in the same order, which leaves less to chance: without a line a tenth is all.)
    fn allows(self, line: Option<f64>) -> f64 {
        match (self, line) {
            (Beside::Untrained, None) => SLOWER,
            (Beside::Older, None) => LOST,
            _ => line.unwrap_or(SLOWER).max(SLOWER) * NOISE,
        }
    }

    /// What the file says first.
    fn head(self) -> &'static str {
        match self {
            Beside::Stock => {
                "# Operations of tests/op-bench/ slower than stock Lean's by more than a tenth, with slean's time\n\
                 # over Lean's (cargo xtask op-bench --write; spec 004 FR84). None may get slower; the aim is none.\n"
            }
            Beside::Untrained => {
                "# Operations of tests/op-bench/ slower by more than a tenth in a release than in a build without a training, with the\n\
                 # one's time over the other's (cargo xtask op-bench --untrained DIR --write; spec 004 FR21). The aim is none.\n\
                 # (An archive has Lean's library in one file, and each import makes room for all that it could build of that: 1 ms more for a small one, and\n\
                 # less for all of Lean.)\n"
            }
            Beside::Older => {
                "# Operations of tests/op-bench/ that got slower than in the release before by more than a quarter, with the one's time over the\n\
                 # other's (cargo xtask op-bench --older DIR --write; spec 004 FR84). A release's page names them; its lines go with the release\n\
                 # after it. The aim is none.\n"
            }
        }
    }

    /// From which ratio on an operation is in the list.
    fn listed(self) -> f64 {
        match self {
            Beside::Stock | Beside::Untrained => SLOWER,
            Beside::Older => LOST,
        }
    }
}

/// The ratio to the other side's time from which an operation is listed.
const SLOWER: f64 = 1.1;
/// The same beside the release before. Each release has a training of its own, and what LLVM makes of its counts moves many an operation by a tenth or two,
/// one way and the other: of 620, thirteen by more than a tenth on Lean 4.35.0, twice the same ones, by a fifth at most (1.28.0 beside 1.27.0).
const LOST: f64 = 1.25;
/// How much slower than its line (or than [`SLOWER`]) an operation may measure: what one run differs
/// from another by.
const NOISE: f64 = 1.1;
/// And by how much more than its line allows at least, in hundredths of a nanosecond: where a program's
/// code and strings happen to lie makes a call of 15 ns one of 20.
const FEW: f64 = 500.0;
/// The most rounds an operation that looks too slow is measured again, and how many times one that still does is asked by its middle time ([`middle`]).
const AGAIN: usize = 8;

/// How a program runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Mode {
    /// Built by `lake build`.
    Compiled,
    /// Built by `lake build`, with `import Lean`.
    Lean,
    /// By `lean --run`.
    Run,
    /// The same without slean's just-in-time compiler: the operations of [`INTERPRETED`], and no others.
    Interpreted,
}

/// The program whose operations are an interpreter's steps.
const INTERPRETED: &str = "interpreted";

impl Mode {
    fn name(self) -> &'static str {
        match self {
            Mode::Compiled => "compiled",
            Mode::Lean => "imports Lean",
            Mode::Run => "run",
            Mode::Interpreted => "interpreted",
        }
    }
}

/// `source` with `import Lean` after its imports.
fn importing_lean(source: &str) -> String {
    let at = source.rfind("\nimport ").map_or(0, |i| i + 1);
    let end = source[at..].find('\n').map_or(source.len(), |n| at + n + 1);
    let end = if source[at..].starts_with("import ") {
        end
    } else {
        0
    };
    format!("{}import Lean\n{}", &source[..end], &source[end..])
}

/// An operation in a mode.
type Op = (Mode, String);

/// What the two sides (Lean, slean) took for an operation, in hundredths of a nanosecond, and the sum of
/// its results; and which of the programs has it.
#[derive(Clone, Debug, Default, PartialEq)]
struct Timed {
    program: usize,
    check: [Option<String>; 2],
    time: [Option<u64>; 2],
}

impl Timed {
    /// slean's time over Lean's.
    fn ratio(&self) -> Option<f64> {
        match self.time {
            [Some(lean), Some(slean)] => Some(slean as f64 / lean.max(1) as f64),
            _ => None,
        }
    }
}

/// The lines a program printed: the operation, the sum of its results, hundredths of a nanosecond.
fn parse(out: &str) -> Result<Vec<(String, String, u64)>, String> {
    out.lines()
        .filter(|l| !l.is_empty())
        .map(|l| match l.split('\t').collect::<Vec<_>>()[..] {
            [name, check, time] => time
                .parse()
                .map(|t| (name.to_string(), check.to_string(), t))
                .map_err(|e| format!("{l}: {e}")),
            _ => Err(format!("not an operation's line: {l}")),
        })
        .collect()
}

/// The list of a file of [`Beside::list`]: `mode <tab> operation <tab> ratio` lines.
fn parse_list(text: &str) -> Result<BTreeMap<Op, f64>, String> {
    text.lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| {
            let bad = || format!("not `mode<tab>operation<tab>ratio`: {l}");
            let [mode, name, ratio] = l.split('\t').collect::<Vec<_>>()[..] else {
                return Err(bad());
            };
            let mode = [Mode::Compiled, Mode::Lean, Mode::Run, Mode::Interpreted]
                .into_iter()
                .find(|m| m.name() == mode)
                .ok_or_else(bad)?;
            let ratio = ratio.parse().map_err(|_| bad())?;
            Ok(((mode, name.to_string()), ratio))
        })
        .collect()
}

/// The middle one of each operation's times in `runs`, on each side.
fn middle(runs: &[BTreeMap<Op, Timed>]) -> BTreeMap<Op, Timed> {
    let mut all: BTreeMap<Op, (Timed, [Vec<u64>; 2])> = BTreeMap::new();
    for (op, timed) in runs.iter().flatten() {
        let (_, times) = all
            .entry(op.clone())
            .or_insert_with(|| (timed.clone(), Default::default()));
        for (times, time) in times.iter_mut().zip(timed.time) {
            times.extend(time);
        }
    }
    let of = |mut times: Vec<u64>| {
        times.sort_unstable();
        times.get(times.len() / 2).copied()
    };
    all.into_iter()
        .map(|(op, (timed, times))| {
            let time = times.map(of);
            (op, Timed { time, ..timed })
        })
        .collect()
}

/// The operations that take more than `than` of the other side's time, with slean's time over that.
fn slower(times: &BTreeMap<Op, Timed>, than: f64) -> impl Iterator<Item = (&Op, f64)> {
    let ratios = times.iter().filter_map(|(op, t)| Some((op, t.ratio()?)));
    ratios.filter(move |&(_, r)| r > than)
}

/// The list [`parse_list`] reads, of the operations [`slower`] than `beside`'s.
fn render_list(beside: Beside, times: &BTreeMap<Op, Timed>) -> String {
    let mut s = String::from(beside.head());
    for ((mode, name), r) in slower(times, beside.listed()) {
        s.push_str(&format!("{}\t{name}\t{r:.2}\n", mode.name()));
    }
    s
}

/// The operations slower than their line in `list` allows, or without one than `beside`'s by more than [`Beside::allows`].
fn too_slow(beside: Beside, times: &BTreeMap<Op, Timed>, list: &BTreeMap<Op, f64>) -> BTreeSet<Op> {
    let slow = |(op, t): &(&Op, &Timed)| {
        let line = list.get(*op).copied();
        let [Some(lean), Some(slean)] = t.time.map(|t| t.map(|t| t as f64)) else {
            return false;
        };
        slean > lean * beside.allows(line)
            && slean > lean * line.unwrap_or(SLOWER).max(SLOWER) + FEW
    };
    times
        .iter()
        .filter(slow)
        .map(|(op, _)| op.clone())
        .collect()
}

/// A program: its file's stem, and its executable by side, without and with `import Lean`. (One that imports Lean itself has no other, and
/// [`INTERPRETED`] none.)
struct Program {
    stem: String,
    exes: Option<[PathBuf; 2]>,
    with_lean: Option<[PathBuf; 2]>,
}

/// Runs each program once on each side in each mode, all its operations or those in `only`, and keeps
/// what is new or faster in `times`. The sides go by turns: `at` counts the rounds.
fn round(
    at: usize,
    beside: Beside,
    builds: &[Build; 2],
    programs: &[Program],
    only: Option<&BTreeSet<Op>>,
    times: &mut BTreeMap<Op, Timed>,
) -> Result<(), String> {
    for &mode in beside.modes() {
        let names: Option<Vec<&str>> = only.map(|ops| {
            let of_mode = ops.iter().filter(|(m, _)| *m == mode);
            of_mode.map(|(_, name)| name.as_str()).collect()
        });
        if names.as_ref().is_some_and(|n| n.is_empty()) {
            continue;
        }
        for (k, p) in programs.iter().enumerate() {
            if (mode == Mode::Interpreted) != (p.stem == INTERPRETED) {
                continue;
            }
            for side in slean_oracle::turns::order(builds.len(), at) {
                let b = &builds[side];
                let mut cmd = match mode {
                    Mode::Compiled => match &p.exes {
                        Some(exes) => users_command(&exes[side]),
                        None => continue,
                    },
                    Mode::Lean => match &p.with_lean {
                        Some(exes) => users_command(&exes[side]),
                        None => continue,
                    },
                    Mode::Run | Mode::Interpreted => {
                        let mut c = users_command(b.toolchain.join("bin").join("lean"));
                        c.arg("--run").arg(format!("{}.lean", p.stem));
                        if mode == Mode::Interpreted {
                            // (stock Lean has none to turn off)
                            c.env("SLEAN_JIT", "0");
                        }
                        c
                    }
                };
                if let Some(names) = &names {
                    cmd.env("OP_BENCH_ONLY", names.join(";"));
                }
                // (for a program that asks where Lean's modules are)
                cmd.env("LEAN_SYSROOT", &b.toolchain);
                let what = format!("{}: {} ({})", b.name, p.stem, mode.name());
                for (name, check, time) in parse(&output(cmd.current_dir(&b.dir), &what)?)? {
                    let t = times.entry((mode, name)).or_default();
                    t.program = k;
                    t.check[side] = Some(check);
                    t.time[side] = Some(t.time[side].map_or(time, |old| old.min(time)));
                }
            }
        }
    }
    Ok(())
}

/// spec 040 FR101: how many instructions a call of each compiled operation takes in slean's build: what 4,000 calls more take.
fn count(
    b: &Build,
    programs: &[Program],
    times: &BTreeMap<Op, Timed>,
) -> Result<Vec<crate::costs::Cost>, String> {
    let to = b.dir.join("instructions.txt");
    if !counts_instructions(&b.dir) {
        return Err(
            "op-bench: `perf stat -e instructions:u` counts nothing on this machine".into(),
        );
    }
    let compiled = times
        .iter()
        .filter(|((mode, _), _)| *mode == Mode::Compiled);
    let of = |((_, name), t): (&Op, &Timed)| {
        let run = |calls: u32| {
            let mut cmd = users_command("perf");
            cmd.args(["stat", "-x,", "-e", "instructions:u", "-o"])
                .arg(&to);
            let exes = programs[t.program].exes.as_ref();
            cmd.arg("--")
                .arg(&exes.ok_or("not a compiled operation's program")?[1])
                .current_dir(&b.dir);
            cmd.env("OP_BENCH_ONLY", name)
                .env("OP_BENCH_COUNT", calls.to_string());
            output(&mut cmd, name)?;
            let text = std::fs::read_to_string(&to).map_err(|e| format!("perf stat: {e}"))?;
            instructions(&text).ok_or_else(|| format!("{name}: perf stat counted nothing: {text}"))
        };
        Ok((name.clone(), Some((run(6000)? - run(2000)?) / 4000.0), None))
    };
    compiled.map(of).collect()
}

/// What `cmd` prints, which must succeed.
fn output(cmd: &mut Command, what: &str) -> Result<String, String> {
    let out = cmd.output().map_err(|e| format!("{what}: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "{what}: {}: {}",
            out.status,
            slean_oracle::slean::truncate(&String::from_utf8_lossy(&out.stderr), 600)
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Copies the programs into a Lake package for each side (`other`'s toolchain, or stock Lean's, then slean's) and builds them, each by its own.
fn build(
    work: &Path,
    beside: Beside,
    other: Option<PathBuf>,
    slean: PathBuf,
    args: &Args,
) -> Result<([Build; 2], Vec<Program>), String> {
    let dir = repo_root().join("tests").join("op-bench");
    let stems: Vec<String> = std::fs::read_dir(&dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .flatten()
        .filter_map(|e| Some(e.file_name().to_str()?.strip_suffix(".lean")?.to_string()))
        .collect();
    let stems = crate::util::filtered(args, "program of tests/op-bench", stems)?;
    let other = match other {
        Some(other) => (beside.other(), other, true),
        None => (beside.other(), toolchain_dir()?, false),
    };
    let builds = [other, ("slean", slean, true)].map(|(name, toolchain, from_ir)| Build {
        name,
        toolchain,
        dir: work.join(name),
        from_ir,
    });
    let with_lean = |stem: &str| format!("{stem}_lean");
    let mut sources = vec![];
    for s in &stems {
        let file = dir.join(format!("{s}.lean"));
        let source =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        let imports_lean = source.lines().any(|l| l == "import Lean");
        sources.push((source, imports_lean));
    }
    let mut lakefile = String::from("name = \"opbench\"\n");
    for (s, (_, imports_lean)) in stems.iter().zip(&sources) {
        if s == INTERPRETED {
            continue;
        }
        for s in [s.clone(), with_lean(s)] {
            lakefile.push_str(&format!("\n[[lean_exe]]\nname = \"{s}\"\nroot = \"{s}\"\n"));
            if *imports_lean {
                // (it runs Lean's own code, which calls some of itself by name)
                lakefile.push_str("supportInterpreter = true\n");
            }
        }
    }
    for b in &builds {
        let write = |name: &str, bytes: &[u8]| {
            std::fs::write(b.dir.join(name), bytes)
                .map_err(|e| format!("{}: {e}", b.dir.join(name).display()))
        };
        std::fs::create_dir_all(&b.dir).map_err(|e| format!("{}: {e}", b.dir.display()))?;
        write("lakefile.toml", lakefile.as_bytes())?;
        write("lean-toolchain", crate::util::TOOLCHAIN_FILE.as_bytes())?;
        for (s, (source, imports_lean)) in stems.iter().zip(&sources) {
            write(&format!("{s}.lean"), source.as_bytes())?;
            let twin = match imports_lean {
                true => source.clone(),
                false => importing_lean(source),
            };
            write(&format!("{}.lean", with_lean(s)), twin.as_bytes())?;
        }
    }
    let mut programs = vec![];
    for (stem, (_, imports_lean)) in stems.into_iter().zip(sources) {
        let exes = |exe: &str| -> Result<[PathBuf; 2], String> {
            Ok([build_exe(&builds[0], exe)?, build_exe(&builds[1], exe)?])
        };
        let built = stem != INTERPRETED;
        let without = built && beside.modes().contains(&Mode::Compiled) && !imports_lean;
        programs.push(Program {
            exes: without.then(|| exes(&stem)).transpose()?,
            with_lean: built.then(|| exes(&with_lean(&stem))).transpose()?,
            stem,
        });
    }
    Ok((builds, programs))
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let known = [
        "toolchain",
        "untrained",
        "older",
        "filter",
        "rounds",
        "keep",
        "write",
        "costs",
        "write-costs",
    ];
    let of_values = [
        "toolchain",
        "untrained",
        "older",
        "filter",
        "rounds",
        "keep",
    ];
    let args = Args::parse(args, &of_values)?;
    args.check(&known)?;
    let slean = match args.value("toolchain") {
        Some(dir) => PathBuf::from(dir),
        None => repo_root().join("target").join("slean-toolchain"),
    };
    let rounds: usize = match args.value("rounds") {
        Some(n) => n.parse().map_err(|e| format!("--rounds: {e}"))?,
        None => 2,
    };
    let keep = args.value("keep").map(PathBuf::from);
    let work = keep.clone().unwrap_or_else(|| {
        std::env::temp_dir().join(format!("slean-op-bench-{}", std::process::id()))
    });
    let given = |name: &str| args.value(name).map(PathBuf::from);
    let (beside, other) = match (given("untrained"), given("older")) {
        (Some(_), Some(_)) => return Err(format!("op-bench: one other side at a time\n{USAGE}")),
        (Some(dir), None) => {
            of_one_commit(&dir, &slean)?;
            (Beside::Untrained, Some(dir))
        }
        (None, Some(dir)) => {
            // spec 004 FR94
            crate::alike::check_since(&slean.join("bin/lean"), &dir.join("bin/lean"))?;
            (Beside::Older, Some(dir))
        }
        (None, None) => (Beside::Stock, None),
    };
    let list_file = repo_root().join(beside.list());
    // (--write: the run writes the list, so nothing is slower than it says)
    let list = match args.has("write") {
        true => None,
        false => Some(parse_list(
            &std::fs::read_to_string(&list_file).unwrap_or_default(),
        )?),
    };
    let (builds, programs) = build(&work, beside, other, slean, &args)?;
    let mut times = BTreeMap::new();
    for at in 0..rounds.max(1) {
        round(at, beside, &builds, &programs, None, &mut times)?;
    }
    // Another program on the machine makes a time longer, never shorter: an operation that looks too
    // slow is measured until it does not, and one that is stays so.
    for at in 0..AGAIN {
        let slow = match &list {
            Some(list) => too_slow(beside, &times, list),
            None => (slower(&times, beside.listed()))
                .map(|(op, _)| op.clone())
                .collect(),
        };
        if slow.is_empty() {
            break;
        }
        round(at, beside, &builds, &programs, Some(&slow), &mut times)?;
    }
    // (The fewest of many times goes by one run that was lucky, too: in one of four `any` over a list took less than in the others, on one side, and
    // slean looked slow for good. What's slow is so by the middle one of eight runs, too.)
    if let Some(list) = &list {
        let slow = too_slow(beside, &times, list);
        let mut runs = vec![];
        while !slow.is_empty() && runs.len() < AGAIN {
            let mut run = BTreeMap::new();
            round(
                runs.len(),
                beside,
                &builds,
                &programs,
                Some(&slow),
                &mut run,
            )?;
            runs.push(run);
        }
        let middle = middle(&runs);
        let still = too_slow(beside, &middle, list);
        for (op, timed) in middle.into_iter().filter(|(op, _)| !still.contains(op)) {
            let ratio = |timed: Option<&Timed>| timed.and_then(Timed::ratio).unwrap_or(f64::NAN);
            println!(
                "{} ({}): {:.2} by the fewest of {} times, {:.2} by the middle one of {AGAIN} more, which counts",
                op.1,
                op.0.name(),
                ratio(times.get(&op)),
                rounds.max(1) + AGAIN,
                ratio(Some(&timed))
            );
            times.insert(op, timed);
        }
    }
    let write_costs = args.has("write-costs");
    let counted = match write_costs || args.has("costs") {
        true => Some(count(&builds[1], &programs, &times)),
        false => None,
    };
    if keep.is_none() {
        let _ = std::fs::remove_dir_all(&work);
    }
    report(beside, &times)?;
    let timed = match list {
        Some(list) => against(beside, &times, &list, rounds.max(1) + AGAIN),
        None => std::fs::write(&list_file, render_list(beside, &times))
            .map_err(|e| format!("{}: {e}", list_file.display())),
    };
    let counted = counted.map_or(Ok(()), |now| {
        crate::costs::check(&repo_root(), crate::costs::OPERATIONS, &now?, write_costs)
    });
    let wrong: Vec<String> = [timed, counted]
        .into_iter()
        .filter_map(Result::err)
        .collect();
    match wrong.is_empty() {
        true => Ok(()),
        false => Err(wrong.join("\n")),
    }
}

/// Prints the table and, for each way to run, the mean and how many are slower than `beside`'s; an error for
/// an operation one side lacks or that gives another result.
fn report(beside: Beside, times: &BTreeMap<Op, Timed>) -> Result<(), String> {
    let ns = |t: Option<u64>| t.map_or("-".to_string(), |t| format!("{:.1}", t as f64 / 100.0));
    let (other, whose) = (beside.other(), beside.whose());
    println!(
        "{:<13} {:<40} {other:>10} {:>10} {:>6}",
        "ns a call", "", "slean", "ratio"
    );
    let mut wrong = vec![];
    for ((mode, name), t) in times {
        let ratio = t.ratio().map_or("-".to_string(), |r| format!("{r:.2}"));
        println!(
            "{:<13} {name:<40} {:>10} {:>10} {ratio:>6}",
            mode.name(),
            ns(t.time[0]),
            ns(t.time[1])
        );
        if t.check[0] != t.check[1] {
            wrong.push(format!("{} ({}): {:?}", name, mode.name(), t.check));
        }
    }
    if !wrong.is_empty() {
        return Err(format!(
            "op-bench: another result than {whose}: {}",
            wrong.join("; ")
        ));
    }
    for &mode in beside.modes() {
        let ratios: Vec<f64> = times
            .iter()
            .filter(|((m, _), _)| *m == mode)
            .filter_map(|(_, t)| t.ratio())
            .collect();
        if ratios.is_empty() {
            continue;
        }
        let mean = (ratios.iter().map(|r| r.ln()).sum::<f64>() / ratios.len() as f64).exp();
        println!(
            "{}: {} operations, geometric mean slean/{other} {mean:.3}; {} more than a tenth slower than {whose}",
            mode.name(),
            ratios.len(),
            ratios.iter().filter(|&&r| r > SLOWER).count()
        );
    }
    Ok(())
}

/// An error unless `untrained` and `trained` are toolchains of one commit's sources, and no training went into the first.
fn of_one_commit(untrained: &Path, trained: &Path) -> Result<(), String> {
    let stamp = |dir: &Path| -> Result<serde_json::Value, String> {
        let at = dir.join(crate::util::BUILD_STAMP);
        let text = std::fs::read_to_string(&at).map_err(|e| format!("{}: {e}", at.display()))?;
        serde_json::from_str(&text).map_err(|e| format!("{}: {e}", at.display()))
    };
    let (without, with) = (stamp(untrained)?, stamp(trained)?);
    let (without_, with_) = (untrained.display(), trained.display());
    if without["source"] != with["source"] || without["source"].is_null() {
        return Err(format!(
            "op-bench: {without_} is of other sources than {with_}"
        ));
    }
    match without[crate::util::TRAINED_ON].is_null() {
        true => Ok(()),
        false => Err(format!("op-bench: a training went into {without_}")),
    }
}

/// The run's `times` against the `list`: prints the operations that need not be in it any more; an error
/// for one too slow ([`too_slow`]), whose time is the fewest of `runs`.
fn against(
    beside: Beside,
    times: &BTreeMap<Op, Timed>,
    list: &BTreeMap<Op, f64>,
    runs: usize,
) -> Result<(), String> {
    let named = |(mode, name): &Op| format!("{name} ({})", mode.name());
    let better: Vec<String> = list
        .keys()
        .filter(|op| {
            times
                .get(op)
                .and_then(Timed::ratio)
                .is_some_and(|r| r <= beside.listed())
        })
        .map(named)
        .collect();
    if !better.is_empty() {
        println!(
            "no longer in {} (--write): {}",
            beside.list(),
            better.join(", ")
        );
    }
    if beside == Beside::Older {
        // (what a release's page may name, and what nobody has to do anything about)
        let some: Vec<String> = slower(times, SLOWER)
            .map(|(op, r)| format!("{} {r:.2}", named(op)))
            .collect();
        println!(
            "slower than in the release before by more than a tenth: {}",
            match some.is_empty() {
                true => "none".to_string(),
                false => some.join(", "),
            }
        );
    }
    let slow = too_slow(beside, times, list);
    if slow.is_empty() {
        return Ok(());
    }
    let say = |op: &Op| {
        let was = list
            .get(op)
            .map_or(String::new(), |r| format!(", was {r:.2}"));
        let now = times[op].ratio().unwrap_or(f64::NAN);
        format!("{} {now:.2}{was}", named(op))
    };
    Err(format!(
        "op-bench: {} operation(s) slower against {} than {} says: {} (each the fewest of {runs} times, and too slow by the middle one of {AGAIN} more)",
        slow.len(),
        beside.whose(),
        beside.list(),
        slow.iter().map(say).collect::<Vec<_>>().join(", ")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn timed(lean: u64, slean: u64) -> Timed {
        Timed {
            check: [Some("7".into()), Some("7".into())],
            time: [Some(lean), Some(slean)],
            program: 0,
        }
    }

    fn op(name: &str) -> Op {
        (Mode::Compiled, name.to_string())
    }

    /// spec 004 FR84: a program's twin imports Lean after its own imports, or first where it has none.
    #[test]
    fn a_twin_imports_lean() {
        assert_eq!(
            importing_lean("import Std\nimport Init\n\n/-! import x -/\ndef a := 1\n"),
            "import Std\nimport Init\nimport Lean\n\n/-! import x -/\ndef a := 1\n"
        );
        assert_eq!(importing_lean("def a := 1\n"), "import Lean\ndef a := 1\n");
        assert_eq!(importing_lean("import Std\n"), "import Std\nimport Lean\n");
    }

    /// spec 004 FR84: a program's lines, and a line that is none.
    #[test]
    fn an_operations_line_is_read() {
        assert_eq!(
            parse("list: map\t120\t10450\n\nb\t3\t0\n").unwrap(),
            [
                ("list: map".to_string(), "120".to_string(), 10450),
                ("b".to_string(), "3".to_string(), 0)
            ]
        );
        assert!(parse("uncaught exception: x\n").is_err());
        assert!(parse("a\tb\tc\n").is_err());
    }

    /// spec 004 FR84: an operation fails when it is slower than its line, or than Lean's by more than a
    /// tenth without one, and what a run differs from another by; the list holds those over a tenth.
    #[test]
    fn an_operation_may_not_get_slower() {
        let times: BTreeMap<Op, Timed> = [
            (op("as fast"), timed(10_000, 9_000)),
            (op("nearly"), timed(10_000, 12_000)),
            (op("new"), timed(10_000, 13_000)),
            (op("listed"), timed(10_000, 15_000)),
            (op("listed, slower"), timed(10_000, 18_000)),
            (op("a few ns"), timed(1_200, 1_800)),
            (
                op("not run by one side"),
                Timed {
                    time: [Some(1), None],
                    ..timed(1, 1)
                },
            ),
        ]
        .into();
        let list =
            parse_list("# a comment\ncompiled\tlisted\t1.45\ncompiled\tlisted, slower\t1.5\n");
        let list = list.unwrap();
        assert_eq!(
            too_slow(Beside::Stock, &times, &list),
            [op("listed, slower"), op("new")].into()
        );
        // (beside a build of slean's own: a tenth is all that one without a line may take more)
        assert_eq!(
            too_slow(Beside::Untrained, &times, &list),
            [op("listed, slower"), op("nearly"), op("new")].into()
        );
        let again = parse_list(&render_list(Beside::Stock, &times)).unwrap();
        assert_eq!(
            again.keys().cloned().collect::<Vec<_>>(),
            [
                op("a few ns"),
                op("listed"),
                op("listed, slower"),
                op("nearly"),
                op("new")
            ]
        );
        assert!(too_slow(Beside::Stock, &times, &again).is_empty());
        assert!(parse_list("neither\ta\t1.2\n").is_err() && parse_list("run\ta\n").is_err());
    }

    /// spec 004 FR84: beside the release before an operation fails when it lost a quarter, and one that lost a tenth or two, as a training alone may have it, is
    /// named. The numbers are 1.28.0's beside 1.27.0 for Lean 4.35.0 and 4.36.0, of Dec 29, 2026.
    #[test]
    fn an_operation_that_lost_much_since_the_release_before_fails() {
        let times: BTreeMap<Op, Timed> = [
            (op("closures: compose 10"), timed(19_990, 91_350)),
            (op("list: toArray, toList"), timed(105_480, 127_100)),
            (op("numbers: +"), timed(500, 480)),
            // (some 4 ns are where a program's code happens to lie)
            (op("a few ns"), timed(900, 1_300)),
        ]
        .into();
        let none = BTreeMap::new();
        let lost = [op("closures: compose 10")];
        assert_eq!(too_slow(Beside::Older, &times, &none), lost.clone().into());
        let said = against(Beside::Older, &times, &none, 11).unwrap_err();
        assert!(
            said.contains("the release before's") && said.contains("compose 10 (compiled) 4.57"),
            "{said}"
        );
        // stock Lean's takes 3,662 ns for it: no line of the other list would have said a word
        let stock: BTreeMap<Op, Timed> = [(lost[0].clone(), timed(366_270, 91_350))].into();
        assert!(too_slow(Beside::Stock, &stock, &none).is_empty());
        let named: Vec<&Op> = slower(&times, SLOWER).map(|(op, _)| op).collect();
        assert_eq!(
            named,
            [
                &op("a few ns"),
                &op("closures: compose 10"),
                &op("list: toArray, toList")
            ]
        );
        // what's published with it has a line, which goes with the release after
        let list = parse_list(&render_list(Beside::Older, &times)).unwrap();
        assert!(list.contains_key(&lost[0]) && !list.contains_key(&op("list: toArray, toList")));
        assert!(too_slow(Beside::Older, &times, &list).is_empty());
        // (all four ways to run, as beside stock Lean's)
        assert_eq!(Beside::Older.modes(), Beside::Stock.modes());
    }

    /// spec 004 FR84: one lucky run of the other side makes nothing slow: the middle one of the runs has to say so, too.
    #[test]
    fn the_middle_run_is_asked_too() {
        let run = |lean: &[u64], slean: &[u64], i: usize| -> BTreeMap<Op, Timed> {
            [
                (op("lucky once"), timed(lean[i], 45_000)),
                (op("slow"), timed(44_000, slean[i])),
            ]
            .into()
        };
        let (lean, slean) = (
            [44_000, 40_000, 44_500, 43_800, 44_100],
            [56_000, 55_000, 90_000, 56_100, 55_800],
        );
        let runs: Vec<_> = (0..5).map(|i| run(&lean, &slean, i)).collect();
        let list = BTreeMap::new();
        let slow = |times: &BTreeMap<Op, Timed>| too_slow(Beside::Untrained, times, &list);
        assert_eq!(slow(&runs[1]), [op("lucky once"), op("slow")].into());
        let middle = middle(&runs);
        assert_eq!(middle[&op("lucky once")].time, [Some(44_000), Some(45_000)]);
        assert_eq!(middle[&op("slow")].time, [Some(44_000), Some(56_000)]);
        assert_eq!(slow(&middle), [op("slow")].into());
        // (one side that has none stays without one)
        let none = Timed {
            time: [Some(1), None],
            ..timed(1, 1)
        };
        let alone = super::middle(&[[(op("a"), none.clone())].into()]);
        assert_eq!(alone[&op("a")], none);
        assert!(super::middle(&[]).is_empty());
    }

    /// spec 004 FR84: another result than Lean's fails, whatever the times.
    #[test]
    fn another_result_fails() {
        let wrong = Timed {
            check: [Some("7".into()), Some("8".into())],
            ..timed(100, 50)
        };
        let r = report(Beside::Stock, &[(op("a"), wrong)].into());
        assert!(
            r.unwrap_err()
                .contains("another result than Lean's: a (compiled)")
        );
        assert!(report(Beside::Stock, &[(op("a"), timed(100, 50))].into()).is_ok());
    }

    /// spec 004 FR21: a release's build is timed beside one of the same sources into which no training went, and beside no other.
    #[test]
    fn an_untrained_build_is_one_of_the_same_sources() {
        let dir = std::env::temp_dir().join(format!("op-bench-untrained-{}", std::process::id()));
        let toolchain = |name: &str, stamp: &str| {
            let at = dir.join(name);
            std::fs::create_dir_all(&at).unwrap();
            std::fs::write(at.join(crate::util::BUILD_STAMP), stamp).unwrap();
            at
        };
        let trained = toolchain("trained", r#"{"source": "a1", "trained_on": "a1"}"#);
        let plain = toolchain("plain", r#"{"source": "a1", "trained_on": null}"#);
        let other = toolchain("other", r#"{"source": "b2", "trained_on": null}"#);
        assert_eq!(of_one_commit(&plain, &trained), Ok(()));
        let why = |untrained: &Path| of_one_commit(untrained, &trained).unwrap_err();
        assert!(why(&other).contains("of other sources"));
        assert!(why(&trained).contains("a training went into"));
        assert!(why(&dir).contains(crate::util::BUILD_STAMP));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 004 FR84: the committed list names operations there are.
    #[test]
    fn the_list_names_operations_there_are() {
        let dir = repo_root().join("tests").join("op-bench");
        let mut text = String::new();
        for e in std::fs::read_dir(&dir).unwrap().flatten() {
            text += &std::fs::read_to_string(e.path()).unwrap();
        }
        for beside in [Beside::Stock, Beside::Untrained, Beside::Older] {
            let list = std::fs::read_to_string(repo_root().join(beside.list())).unwrap();
            for (mode, name) in parse_list(&list).unwrap().keys() {
                // (`{w}: ` stands for the string an operation is timed on; and `of ++ ` for how large its numbers are)
                let rest = ["ascii: ", "utf8: "]
                    .iter()
                    .find_map(|w| name.strip_prefix(w));
                let of = name.split_once(" digits: ").map(|(_, what)| what);
                let there = |n: &str| text.contains(&format!("\"{n}\""));
                assert!(
                    beside.modes().contains(mode)
                        && (there(name)
                            || rest.is_some_and(|r| there(&format!("{{w}}: {r}")))
                            || of.is_some_and(there)),
                    "{name}: no operation of tests/op-bench/"
                );
            }
        }
    }
}
