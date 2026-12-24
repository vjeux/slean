//! `cargo xtask op-bench`: what ordinary programs do with strings, lists, arrays, maps, numbers, monads
//! and structures (the operations of `tests/op-bench/*.lean`), each timed in stock Lean's build and in
//! slean's (spec 004 FR84): compiled (Lean's C by its clang `-O3`, slean's objects from IR); compiled
//! with `import Lean`, as the tools that work on Lean code are, which slean links against its
//! `libleanshared` and Lean statically; and run by `lean --run`.
//!
//! The two sides run in turns, each operation keeping its fewest nanoseconds; those that look too slow
//! are measured again. Both sides MUST compute the same. `perf/op-bench.tsv` lists the
//! operations slower than Lean's by more than a tenth: one that gets slower than its line there, or
//! than a tenth without a line, fails the command. A time differs from run to run by a tenth and more; what a compiled
//! operation's call takes in instructions doesn't, and with `--costs` that has a line too (spec 040 FR101).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use slean_oracle::toolchain::users_command;

use crate::aot_bench::{Build, build_exe, counts_instructions, instructions};
use crate::rt::toolchain_dir;
use crate::util::{Args, repo_root};

pub const USAGE: &str = "  op-bench [--toolchain DIR] [--filter TEXT] [--rounds N] [--keep DIR] [--write] [--costs | --write-costs]
      Time each operation of tests/op-bench/*.lean (strings, lists, arrays, maps, numbers, ...) in
      stock Lean's build and in slean's toolchain's (default target/slean-toolchain): compiled,
      compiled with `import Lean`, and with `lean --run`; in turns (default 2 rounds, more for the
      slow ones). Fails on an operation that is more than a tenth slower than Lean's and than its line
      in perf/op-bench.tsv, which --write writes. With --costs, on one whose call takes too many more instructions
      than its line in perf/instructions.tsv says, too, which --write-costs writes (where `perf stat` counts).
";

/// The file listing the operations slower than Lean's, with their ratios.
const LIST: &str = "perf/op-bench.tsv";
/// The ratio to Lean's time from which an operation is listed.
const SLOWER: f64 = 1.1;
/// How much slower than its line (or than [`SLOWER`]) an operation may measure: what one run differs
/// from another by.
const NOISE: f64 = 1.1;
/// And by how much more than its line allows at least, in hundredths of a nanosecond: where a program's
/// code and strings happen to lie makes a call of 15 ns one of 20.
const FEW: f64 = 500.0;
/// The most rounds an operation that looks too slow is measured again.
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
}

impl Mode {
    const ALL: [Mode; 3] = [Mode::Compiled, Mode::Lean, Mode::Run];

    fn name(self) -> &'static str {
        match self {
            Mode::Compiled => "compiled",
            Mode::Lean => "imports Lean",
            Mode::Run => "run",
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

/// The list of `perf/op-bench.tsv`: `mode <tab> operation <tab> ratio` lines.
fn parse_list(text: &str) -> Result<BTreeMap<Op, f64>, String> {
    text.lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| {
            let bad = || format!("{LIST}: not `mode<tab>operation<tab>ratio`: {l}");
            let [mode, name, ratio] = l.split('\t').collect::<Vec<_>>()[..] else {
                return Err(bad());
            };
            let mode = Mode::ALL
                .into_iter()
                .find(|m| m.name() == mode)
                .ok_or_else(bad)?;
            let ratio = ratio.parse().map_err(|_| bad())?;
            Ok(((mode, name.to_string()), ratio))
        })
        .collect()
}

/// The operations slower than Lean's by more than a tenth, with slean's time over Lean's.
fn slower(times: &BTreeMap<Op, Timed>) -> impl Iterator<Item = (&Op, f64)> {
    let ratios = times.iter().filter_map(|(op, t)| Some((op, t.ratio()?)));
    ratios.filter(|&(_, r)| r > SLOWER)
}

/// The list [`parse_list`] reads, of the operations [`slower`] than Lean's.
fn render_list(times: &BTreeMap<Op, Timed>) -> String {
    let mut s = String::from(
        "# Operations of tests/op-bench/ slower than stock Lean's by more than a tenth, with slean's time\n\
         # over Lean's (cargo xtask op-bench --write; spec 004 FR84). None may get slower; the aim is none.\n",
    );
    for ((mode, name), r) in slower(times) {
        s.push_str(&format!("{}\t{name}\t{r:.2}\n", mode.name()));
    }
    s
}

/// The operations slower than their line in `list` allows, or than Lean's by more than a tenth without
/// one.
fn too_slow(times: &BTreeMap<Op, Timed>, list: &BTreeMap<Op, f64>) -> BTreeSet<Op> {
    let slow = |(op, t): &(&Op, &Timed)| {
        let line = list.get(*op).copied().unwrap_or(SLOWER).max(SLOWER);
        let [Some(lean), Some(slean)] = t.time.map(|t| t.map(|t| t as f64)) else {
            return false;
        };
        slean > lean * line * NOISE && slean > lean * line + FEW
    };
    times
        .iter()
        .filter(slow)
        .map(|(op, _)| op.clone())
        .collect()
}

/// A program: its file's stem, and its executable by side, without and with `import Lean`.
struct Program {
    stem: String,
    exes: [PathBuf; 2],
    with_lean: [PathBuf; 2],
}

/// Runs each program once on each side in each mode, all its operations or those in `only`, and keeps
/// what is new or faster in `times`.
fn round(
    builds: &[Build; 2],
    programs: &[Program],
    only: Option<&BTreeSet<Op>>,
    times: &mut BTreeMap<Op, Timed>,
) -> Result<(), String> {
    for mode in Mode::ALL {
        let names: Option<Vec<&str>> = only.map(|ops| {
            let of_mode = ops.iter().filter(|(m, _)| *m == mode);
            of_mode.map(|(_, name)| name.as_str()).collect()
        });
        if names.as_ref().is_some_and(|n| n.is_empty()) {
            continue;
        }
        for (k, p) in programs.iter().enumerate() {
            for (side, b) in builds.iter().enumerate() {
                let mut cmd = match mode {
                    Mode::Compiled => users_command(&p.exes[side]),
                    Mode::Lean => users_command(&p.with_lean[side]),
                    Mode::Run => {
                        let mut c = users_command(b.toolchain.join("bin").join("lean"));
                        c.arg("--run").arg(format!("{}.lean", p.stem));
                        c
                    }
                };
                if let Some(names) = &names {
                    cmd.env("OP_BENCH_ONLY", names.join(";"));
                }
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
            cmd.arg("--")
                .arg(&programs[t.program].exes[1])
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

/// Copies the programs into a Lake package for each side and builds them.
fn build(work: &Path, slean: PathBuf, filter: &str) -> Result<([Build; 2], Vec<Program>), String> {
    let dir = repo_root().join("tests").join("op-bench");
    let mut stems: Vec<String> = std::fs::read_dir(&dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .flatten()
        .filter_map(|e| Some(e.file_name().to_str()?.strip_suffix(".lean")?.to_string()))
        .filter(|s| s.contains(filter))
        .collect();
    stems.sort();
    let builds = [("lean", toolchain_dir()?, false), ("slean", slean, true)].map(
        |(name, toolchain, from_ir)| Build {
            name,
            toolchain,
            dir: work.join(name),
            from_ir,
        },
    );
    let with_lean = |stem: &str| format!("{stem}_lean");
    let mut lakefile = String::from("name = \"opbench\"\n");
    for s in stems.iter().flat_map(|s| [s.clone(), with_lean(s)]) {
        lakefile.push_str(&format!("\n[[lean_exe]]\nname = \"{s}\"\nroot = \"{s}\"\n"));
    }
    for b in &builds {
        let write = |name: &str, bytes: &[u8]| {
            std::fs::write(b.dir.join(name), bytes)
                .map_err(|e| format!("{}: {e}", b.dir.join(name).display()))
        };
        std::fs::create_dir_all(&b.dir).map_err(|e| format!("{}: {e}", b.dir.display()))?;
        write("lakefile.toml", lakefile.as_bytes())?;
        write("lean-toolchain", crate::util::TOOLCHAIN_FILE.as_bytes())?;
        for s in &stems {
            let file = format!("{s}.lean");
            let source =
                std::fs::read_to_string(dir.join(&file)).map_err(|e| format!("{file}: {e}"))?;
            write(&file, source.as_bytes())?;
            let twin = format!("{}.lean", with_lean(s));
            write(&twin, importing_lean(&source).as_bytes())?;
        }
    }
    let mut programs = vec![];
    for stem in stems {
        let exes = |exe: &str| -> Result<[PathBuf; 2], String> {
            Ok([build_exe(&builds[0], exe)?, build_exe(&builds[1], exe)?])
        };
        programs.push(Program {
            exes: exes(&stem)?,
            with_lean: exes(&with_lean(&stem))?,
            stem,
        });
    }
    Ok((builds, programs))
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let known = [
        "toolchain",
        "filter",
        "rounds",
        "keep",
        "write",
        "costs",
        "write-costs",
    ];
    let args = Args::parse(args, &["toolchain", "filter", "rounds", "keep"])?;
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
    let list_file = repo_root().join(LIST);
    // (--write: the run writes the list, so nothing is slower than it says)
    let list = match args.has("write") {
        true => None,
        false => Some(parse_list(
            &std::fs::read_to_string(&list_file).unwrap_or_default(),
        )?),
    };
    let (builds, programs) = build(&work, slean, args.value("filter").unwrap_or(""))?;
    let mut times = BTreeMap::new();
    for _ in 0..rounds.max(1) {
        round(&builds, &programs, None, &mut times)?;
    }
    // Another program on the machine makes a time longer, never shorter: an operation that looks too
    // slow is measured until it does not, and one that is stays so.
    for _ in 0..AGAIN {
        let slow = match &list {
            Some(list) => too_slow(&times, list),
            None => slower(&times).map(|(op, _)| op.clone()).collect(),
        };
        if slow.is_empty() {
            break;
        }
        round(&builds, &programs, Some(&slow), &mut times)?;
    }
    let write_costs = args.has("write-costs");
    let counted = match write_costs || args.has("costs") {
        true => Some(count(&builds[1], &programs, &times)),
        false => None,
    };
    if keep.is_none() {
        let _ = std::fs::remove_dir_all(&work);
    }
    report(&times)?;
    let timed = match list {
        Some(list) => against(&times, &list),
        None => std::fs::write(&list_file, render_list(&times))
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

/// Prints the table and, for each way to run, the mean and how many are slower than Lean's; an error for
/// an operation one side lacks or that gives another result.
fn report(times: &BTreeMap<Op, Timed>) -> Result<(), String> {
    let ns = |t: Option<u64>| t.map_or("-".to_string(), |t| format!("{:.1}", t as f64 / 100.0));
    println!(
        "{:<13} {:<40} {:>10} {:>10} {:>6}",
        "ns a call", "", "lean", "slean", "ratio"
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
            "op-bench: another result than Lean's: {}",
            wrong.join("; ")
        ));
    }
    for mode in Mode::ALL {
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
            "{}: {} operations, geometric mean slean/lean {mean:.3}; {} more than a tenth slower than Lean's",
            mode.name(),
            ratios.len(),
            ratios.iter().filter(|&&r| r > SLOWER).count()
        );
    }
    Ok(())
}

/// The run's `times` against the `list`: prints the operations that need not be in it any more; an error
/// for one too slow ([`too_slow`]).
fn against(times: &BTreeMap<Op, Timed>, list: &BTreeMap<Op, f64>) -> Result<(), String> {
    let named = |(mode, name): &Op| format!("{name} ({})", mode.name());
    let better: Vec<String> = list
        .keys()
        .filter(|op| {
            times
                .get(op)
                .and_then(Timed::ratio)
                .is_some_and(|r| r <= SLOWER)
        })
        .map(named)
        .collect();
    if !better.is_empty() {
        println!("no longer in {LIST} (--write): {}", better.join(", "));
    }
    let slow = too_slow(times, list);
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
        "op-bench: {} operation(s) slower against Lean's than {LIST} says: {}",
        slow.len(),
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
        assert_eq!(
            too_slow(&times, &list.unwrap()),
            [op("listed, slower"), op("new")].into()
        );
        let again = parse_list(&render_list(&times)).unwrap();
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
        assert!(too_slow(&times, &again).is_empty());
        assert!(parse_list("neither\ta\t1.2\n").is_err() && parse_list("run\ta\n").is_err());
    }

    /// spec 004 FR84: another result than Lean's fails, whatever the times.
    #[test]
    fn another_result_fails() {
        let wrong = Timed {
            check: [Some("7".into()), Some("8".into())],
            ..timed(100, 50)
        };
        let r = report(&[(op("a"), wrong)].into());
        assert!(
            r.unwrap_err()
                .contains("another result than Lean's: a (compiled)")
        );
        assert!(report(&[(op("a"), timed(100, 50))].into()).is_ok());
    }

    /// spec 004 FR84: the committed list names operations there are.
    #[test]
    fn the_list_names_operations_there_are() {
        let dir = repo_root().join("tests").join("op-bench");
        let mut text = String::new();
        for e in std::fs::read_dir(&dir).unwrap().flatten() {
            text += &std::fs::read_to_string(e.path()).unwrap();
        }
        let list = std::fs::read_to_string(repo_root().join(LIST)).unwrap();
        for (_, name) in parse_list(&list).unwrap().keys() {
            // (`{w}: ` stands for the string an operation is timed on)
            let rest = ["ascii: ", "utf8: "]
                .iter()
                .find_map(|w| name.strip_prefix(w));
            let there = |n: &str| text.contains(&format!("\"{n}\""));
            assert!(
                there(name) || rest.is_some_and(|r| there(&format!("{{w}}: {r}"))),
                "{name}: no operation of tests/op-bench/"
            );
        }
    }
}
