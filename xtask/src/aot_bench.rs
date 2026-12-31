//! `cargo xtask aot-bench`: Lean's benchmark programs (`tests/compile_bench`) built as Lake
//! executables twice and run against each other (spec 004 FR60).
//!
//! - stock Lean's build: each module compiled to C and by its bundled clang `-O3`, as Lean's users
//!   get it.
//! - slean's: each module's object compiled from its IR by Cranelift (spec 017 DEC-10), linked with
//!   slean's static runtime.
//!
//! Lean's tests that are compiled (`tests/compile`) are built and run the same way with `--pile compile`: their code from
//! slean's own compiler is tested nowhere else, since Lean's suite compiles their C.
//!
//! Each build's output at the test size MUST be the expected one, the two builds' outputs at the
//! benchmark size MUST be equal, and both run by turns, their median wall times compared, and their
//! instructions where the machine counts them: those tell a difference under 10%, which a time does not
//! (where a program's code lies in memory changes it by as much).
//!
//! Three of Lean's programs have to end in a panic that slean's code doesn't come to ([`GOES_ON`]): slean's build has to go on there, and say so.

use slean_oracle::toolchain::users_command;
use slean_oracle::turns;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use crate::rt::{Init, normalize, parse_init, run_capture, toolchain_dir, with_suffix};
use crate::util::{Args, repo_root};

pub const USAGE: &str = "  aot-bench --lean-src <lean4 checkout> [--pile compile_bench|compile] [--toolchain DIR] [--filter TEXT] [--runs N] [--keep DIR]
      Build each benchmark program of Lean's tests/compile_bench as a Lake executable with stock
      Lean (its C, clang -O3) and with slean's toolchain (default target/slean-toolchain:
      objects compiled from IR, which Cranelift's verifier looks at), check each build's output at the test size against the expected
      one and the builds' outputs at the benchmark size against each other, then run both
      by turns N times (default 5): median wall times and instructions, their ratios and the
      geometric means of those.
      --pile compile takes the programs of tests/compile, which have one size.
";

/// Programs of `tests/compile` that end in a panic with stock Lean's code, because an array, a scalar array or a string that they have marked is copied
/// (`Array.markLinear`, `LEAN_ABORT_ON_NONLINEAR`), and what slean's build of each says in place of that: where a function gives an array to one that
/// changes it, and only asks for its length behind that, code that's compiled ahead of time asks for the length first and copies nothing (spec 015
/// FR127; DIFFERENCES.md, "Whether a value is shared"). An entry goes with that difference: slean's build may end in no other way, not in Lean's either.
///
/// Difference-Approved: coordinator, Dec 31 2026, 04:13 Paris
const GOES_ON: &[(&str, &str)] = &[
    ("array_mark_linear_panic.lean", "10\n"),
    ("sarray_mark_linear_panic.lean", "10\n"),
    ("string_mark_linear_panic.lean", "11\n"),
];

/// What slean's build of the program in `file` has to say and how it has to end, where Lean's has to say `expected` and to end as `init` has it.
fn wanted_of_sleans(file: &str, expected: &str, init: &Init) -> (String, Init) {
    match GOES_ON.iter().find(|(f, _)| *f == file) {
        Some((_, says)) => {
            let init = Init {
                exit: None,
                ..init.clone()
            };
            (says.to_string(), init)
        }
        None => (expected.to_string(), init.clone()),
    }
}

/// One of the two builds.
pub(crate) struct Build {
    /// What the report calls it.
    pub(crate) name: &'static str,
    pub(crate) toolchain: PathBuf,
    /// The Lake package it builds in.
    pub(crate) dir: PathBuf,
    /// Whether its modules must be compiled from IR (slean's: `lake build -v` says so).
    pub(crate) from_ir: bool,
}

/// A benchmark program: its file in the pile and the Lake executable it is built as.
struct Program {
    file: String,
    exe: String,
}

/// Whether `file` of the pile is a program Lean's suite compiles and benchmarks: a `.lean` file
/// with no setup step of its own (`.before.sh`) and not left out (`.no_compile`, `.no_bench`), and
/// not one of the scratch files (`_tmp_*`) its programs write while they run and remove at their
/// end (incr_header_save's source is left behind when it fails).
fn is_program(pile: &Path, file: &str) -> bool {
    let test = pile.join(file);
    file.ends_with(".lean")
        && !file.starts_with("_tmp_")
        && ![".no_compile", ".no_bench", ".before.sh"]
            .iter()
            .any(|s| with_suffix(&test, s).exists())
}

/// The module and executable name of the pile's file `file`: its stem, every character Lean's
/// names would read otherwise (`.`, `-`) an underscore (`binarytrees.st.lean`: `binarytrees_st`), and one before a
/// number (`534.lean`: `_534`).
fn exe_name(file: &str) -> String {
    let stem = file.strip_suffix(".lean").unwrap_or(file);
    let number = stem.starts_with(|c: char| c.is_ascii_digit());
    let name = stem
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' });
    number.then_some('_').into_iter().chain(name).collect()
}

/// The Lake package's `lakefile.toml`: one executable per program, each its own root module,
/// with its `TEST_LEAN_ARGS`.
fn lakefile(programs: &[(Program, Init)]) -> String {
    let mut s = String::from("name = \"aotbench\"\n");
    for (p, init) in programs {
        s.push_str(&format!(
            "\n[[lean_exe]]\nname = \"{}\"\nroot = \"{}\"\n",
            p.exe, p.exe
        ));
        if !init.lean_args.is_empty() {
            let args: Vec<String> = init.lean_args.iter().map(|a| format!("{a:?}")).collect();
            s.push_str(&format!("moreLeanArgs = [{}]\n", args.join(", ")));
        }
    }
    s
}

/// Whether `log`, `lake build -v`'s of the executable `exe`, has its module compiled from its IR. One with an extern of its
/// own is compiled from its C, as it should be: only the C compiler knows that function's types (spec 003 FR26).
fn is_from_ir(exe: &str, log: &str) -> bool {
    let has_c = |l: &str| {
        let said = l.split_once(&format!("{exe}: compiled from its C (the extern "));
        said.is_some_and(|(_, l)| l.trim_end().ends_with(" is C code)"))
    };
    log.contains(&format!("{exe}: compiled from its IR")) || log.lines().any(has_c)
}

/// Builds `exe` in `b`'s package; for slean's, checks that its module was compiled from its IR ([`is_from_ir`]), which it
/// isn't where Cranelift's verifier refuses the code.
pub(crate) fn build_exe(b: &Build, exe: &str) -> Result<PathBuf, String> {
    let out = users_command(b.toolchain.join("bin").join("lake"))
        .args(["build", "-v", exe])
        .current_dir(&b.dir)
        .env("SLEAN_DEBUG", "cranelift-verify")
        .env("XDG_CACHE_HOME", b.dir.join(".xdg"))
        .output()
        .map_err(|e| format!("{}: lake: {e}", b.name))?;
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    if !out.status.success() {
        let tail: Vec<&str> = log.lines().rev().take(12).collect();
        return Err(format!(
            "{}: lake build failed:\n{}",
            b.name,
            tail.into_iter().rev().collect::<Vec<_>>().join("\n")
        ));
    }
    if b.from_ir && !is_from_ir(exe, &log) {
        return Err(format!(
            "{}: {exe} was not compiled from its IR (its C instead?)",
            b.name
        ));
    }
    Ok(b.dir.join(".lake").join("build").join("bin").join(exe))
}

/// What a run took.
#[derive(Clone, Copy)]
struct Took {
    seconds: f64,
    /// Instructions in its own code, 0 where nothing counts them.
    instructions: f64,
}

/// Runs `exe`, built by `b`, as the pile's test runner does (`init`'s arguments and environment,
/// in the pile's directory): what it took and its output (stdout and stderr together).
fn run_exe(
    b: &Build,
    exe: &Path,
    init: &Init,
    pile: &Path,
    out: &Path,
    timeout: Duration,
    counted: bool,
) -> Result<(Took, String), String> {
    let count = b.dir.join("instructions.txt");
    let mut cmd = if counted {
        let mut cmd = users_command("perf");
        cmd.args(["stat", "-x,", "-e", "instructions:u", "-o"]);
        cmd.arg(&count).arg("--").arg(exe);
        cmd
    } else {
        users_command(exe)
    };
    // As the pile's runner does: its toolchain's `lean` first on `PATH`, for programs that run it.
    let path = format!(
        "{}:{}",
        b.toolchain.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    cmd.args(&init.args).current_dir(pile).env("PATH", path);
    for (k, v) in &init.env {
        match v {
            Some(v) => cmd.env(k, v),
            None => cmd.env_remove(k),
        };
    }
    let start = std::time::Instant::now();
    let (code, text) = run_capture(cmd, out, timeout, init.max_stack)?;
    let seconds = start.elapsed().as_secs_f64();
    init.exits(code).map_err(|e| format!("{e}: {text}"))?;
    let instructions = if counted {
        let text = std::fs::read_to_string(&count).map_err(|e| format!("perf stat: {e}"))?;
        instructions(&text).ok_or_else(|| format!("perf stat counted nothing: {text}"))?
    } else {
        0.0
    };
    let took = Took {
        seconds,
        instructions,
    };
    Ok((took, text))
}

/// Whether this machine counts instructions (many virtual ones do not).
pub(crate) fn counts_instructions(dir: &Path) -> bool {
    let to = dir.join("counts.txt");
    let mut cmd = Command::new("perf");
    cmd.args(["stat", "-x,", "-e", "instructions:u", "-o"]);
    let ran = cmd.arg(&to).args(["--", "true"]).output();
    ran.is_ok_and(|o| o.status.success())
        && std::fs::read_to_string(&to).is_ok_and(|t| instructions(&t).is_some())
}

/// The count in what `perf stat -x, -e instructions:u` writes.
pub(crate) fn instructions(text: &str) -> Option<f64> {
    let line = text.lines().find(|l| l.contains("instructions"))?;
    line.split(',').next()?.parse().ok()
}

/// The geometric mean of `v`, 1 of none.
fn geomean(v: &[f64]) -> f64 {
    (v.iter().map(|r| r.ln()).sum::<f64>() / v.len().max(1) as f64).exp()
}

/// The median of what `of` says of the runs of one side.
fn middle(runs: &[Took], of: fn(&Took) -> f64) -> f64 {
    turns::median(runs.iter().map(of).collect()).unwrap_or(f64::NAN)
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let known = ["lean-src", "pile", "toolchain", "filter", "runs", "keep"];
    let args = Args::parse(args, &known)?;
    args.check(&known)?;
    let lean_src = PathBuf::from(
        args.value("lean-src")
            .ok_or_else(|| format!("--lean-src is required\n{USAGE}"))?,
    );
    let pile = args.value("pile").unwrap_or("compile_bench");
    let pile = lean_src.join("tests").join(pile);
    let slean = args
        .value("toolchain")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target").join("slean-toolchain"));
    if !slean.join("bin").join("lake").exists() {
        return Err(format!(
            "{}: no slean toolchain (cargo xtask slean)",
            slean.display()
        ));
    }
    let runs: usize = args
        .value("runs")
        .map(|r| r.parse().map_err(|e| format!("--runs: {e}")))
        .transpose()?
        .unwrap_or(5)
        .max(1);
    let keep = args.value("keep").map(PathBuf::from);
    let work = keep.clone().unwrap_or_else(|| {
        std::env::temp_dir().join(format!("slean-aot-bench-{}", std::process::id()))
    });
    let files: Vec<String> = std::fs::read_dir(&pile)
        .map_err(|e| format!("{}: {e}", pile.display()))?
        .flatten()
        .filter_map(|e| e.file_name().into_string().ok())
        .filter(|n| is_program(&pile, n))
        .collect();
    let files = crate::util::filtered(&args, "program", files)?;
    let mut programs = Vec::new();
    for file in files {
        let test = pile.join(&file);
        let init = parse_init(&with_suffix(&test, ".init.sh"), true)?;
        let exe = exe_name(&file);
        programs.push((Program { file, exe }, init));
    }
    let builds = [
        Build {
            name: "lean",
            toolchain: toolchain_dir()?,
            dir: work.join("lean"),
            from_ir: false,
        },
        Build {
            name: "slean",
            toolchain: slean,
            dir: work.join("slean"),
            from_ir: true,
        },
    ];
    for b in &builds {
        std::fs::create_dir_all(&b.dir).map_err(|e| e.to_string())?;
        std::fs::write(b.dir.join("lakefile.toml"), lakefile(&programs))
            .map_err(|e| e.to_string())?;
        let lean = format!("{}\n", slean_base::lean_release::TOOLCHAIN);
        std::fs::write(b.dir.join("lean-toolchain"), lean).map_err(|e| e.to_string())?;
        for (p, _) in &programs {
            std::fs::copy(pile.join(&p.file), b.dir.join(format!("{}.lean", p.exe)))
                .map_err(|e| format!("{}: {e}", p.file))?;
        }
    }
    let timeout = Duration::from_secs(1800);
    let counted = counts_instructions(&work);
    println!(
        "{:<28} {:>11} {:>11} {:>8} {:>13}",
        "benchmark", "lean (s)", "slean (s)", "ratio", "instructions"
    );
    let (mut ratios, mut instruction_ratios) = (Vec::new(), Vec::new());
    let mut failed = 0;
    for (p, bench) in &programs {
        let res = (|| -> Result<[Took; 2], String> {
            let exes = [
                build_exe(&builds[0], &p.exe)?,
                build_exe(&builds[1], &p.exe)?,
            ];
            // The test size, against Lean's expected output.
            let test = pile.join(&p.file);
            let goes_on = GOES_ON.iter().any(|(file, _)| *file == p.file);
            let sleans = wanted_of_sleans(&p.file, "", bench).1;
            let benches = [bench, &sleans];
            if let Ok(expected) = std::fs::read_to_string(with_suffix(&test, ".out.expected")) {
                let init = parse_init(&with_suffix(&test, ".init.sh"), false)?;
                let sleans = wanted_of_sleans(&p.file, &expected, &init);
                let wanted = [(expected, init), sleans];
                for ((b, exe), (says, init)) in builds.iter().zip(&exes).zip(&wanted) {
                    let to = b.dir.join("test.txt");
                    let (_, out) = run_exe(b, exe, init, &pile, &to, timeout, false)
                        .map_err(|e| format!("{}: {e}", b.name))?;
                    if normalize(&out) != normalize(says) {
                        return Err(format!(
                            "{}: unexpected output at the test size:\n{out}",
                            b.name
                        ));
                    }
                }
            }
            // The benchmark size, the builds against each other, interleaved.
            let mut took = [Vec::new(), Vec::new()];
            for round in 0..runs {
                let mut outs = [String::new(), String::new()];
                for side in turns::order(2, round) {
                    let (b, exe) = (&builds[side], &exes[side]);
                    let to = b.dir.join("bench.txt");
                    let init = benches[side];
                    let (t, out) = run_exe(b, exe, init, &pile, &to, timeout, counted)?;
                    took[side].push(t);
                    outs[side] = out;
                }
                if !goes_on && normalize(&outs[0]) != normalize(&outs[1]) {
                    return Err(format!(
                        "the builds' outputs differ:\n--- lean\n{}--- slean\n{}",
                        outs[0], outs[1]
                    ));
                }
            }
            Ok(took.map(|t| Took {
                seconds: middle(&t, |t| t.seconds),
                instructions: middle(&t, |t| t.instructions),
            }))
        })();
        match res {
            Ok([l, s]) => {
                let ratio = s.seconds / l.seconds;
                ratios.push(ratio);
                let count = counted.then(|| s.instructions / l.instructions);
                instruction_ratios.extend(count);
                println!(
                    "{:<28} {:>11.3} {:>11.3} {ratio:>8.3} {:>13}",
                    p.file,
                    l.seconds,
                    s.seconds,
                    count.map_or("not counted".into(), |c| format!("{c:.3}"))
                );
            }
            Err(e) => {
                failed += 1;
                println!(
                    "{}: error: {}",
                    p.file,
                    e.lines().take(14).collect::<Vec<_>>().join("\n")
                );
            }
        }
    }
    if keep.is_none() {
        let _ = std::fs::remove_dir_all(&work);
    }
    if !ratios.is_empty() {
        let counted = match instruction_ratios.is_empty() {
            true => String::new(),
            false => format!(", instructions {:.3}", geomean(&instruction_ratios)),
        };
        println!(
            "geomean slean/lean over {} programs: {:.3}{counted}{}",
            ratios.len(),
            geomean(&ratios),
            if failed > 0 {
                format!(" ({failed} not measured)")
            } else {
                String::new()
            }
        );
    }
    if failed > 0 {
        return Err(format!("{failed} program(s) not measured"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR60: each program is its own executable and root module, named so Lean reads
    /// it as one name, with its Lean arguments.
    #[test]
    fn each_benchmark_is_an_executable_of_its_own() {
        assert_eq!(exe_name("binarytrees.st.lean"), "binarytrees_st");
        assert_eq!(exe_name("rbmap_checkpoint2.lean"), "rbmap_checkpoint2");
        assert_eq!(exe_name("534.lean"), "_534");
        let init = Init {
            lean_args: vec!["-DmaxRecDepth=10000".to_string()],
            ..Init::default()
        };
        let toml = lakefile(&[
            (
                Program {
                    file: "qsort.lean".to_string(),
                    exe: exe_name("qsort.lean"),
                },
                Init::default(),
            ),
            (
                Program {
                    file: "deriv.lean".to_string(),
                    exe: exe_name("deriv.lean"),
                },
                init,
            ),
        ]);
        assert!(toml.contains("[[lean_exe]]\nname = \"qsort\"\nroot = \"qsort\"\n"));
        assert!(toml.contains(
            "name = \"deriv\"\nroot = \"deriv\"\nmoreLeanArgs = [\"-DmaxRecDepth=10000\"]\n"
        ));
        assert_eq!(toml.matches("[[lean_exe]]").count(), 2);
    }

    /// spec 004 FR60: a program is compiled from its IR, or it has an extern of its own; another reason to take its C is a fault.
    #[test]
    fn a_program_is_made_by_slean_s_compiler() {
        let said = |of: &str, why: &str| format!("info\ntrace: {of}: compiled from its {why}\n");
        assert!(is_from_ir("p", &said("p", "IR to p.o")));
        assert!(is_from_ir(
            "p",
            &said("p", "C (the extern _private.p.0.f is C code)")
        ));
        assert!(!is_from_ir(
            "p",
            &said("p", "C (Cranelift's verifier refuses f)")
        ));
        assert!(!is_from_ir("p", &said("q", "IR to q.o")));
        assert!(!is_from_ir("p", "nothing"));
    }

    /// spec 004 FR60: the programs are the pile's `.lean` files but those left out, those with a
    /// setup step of their own, and its programs' scratch files.
    #[test]
    fn the_programs_are_the_piles_benchmarks() {
        let d = std::env::temp_dir().join(format!("slean-aot-bench-pile-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        for f in [
            "qsort.lean",
            "skip.lean",
            "skip.lean.no_bench",
            "setup.lean",
            "setup.lean.before.sh",
            "_tmp_incr_header_save_src.lean",
            "notes.md",
        ] {
            std::fs::write(d.join(f), "").unwrap();
        }
        let mut picked: Vec<&str> = [
            "qsort.lean",
            "skip.lean",
            "setup.lean",
            "_tmp_incr_header_save_src.lean",
            "notes.md",
        ]
        .into_iter()
        .filter(|f| super::is_program(&d, f))
        .collect();
        picked.sort();
        assert_eq!(picked, ["qsort.lean"]);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 004 FR60: a program that has to fail is right when it does, with any code or with its own.
    #[test]
    fn a_program_may_have_to_fail() {
        let exits = |want: Option<&str>, code| {
            let exit = want.map(str::to_string);
            let init = Init {
                exit,
                ..Init::default()
            };
            init.exits(code).is_ok()
        };
        assert_eq!([0, 1].map(|code| exits(None, code)), [true, false]);
        let nonzero = [0, 1, 134].map(|code| exits(Some("nonzero"), code));
        assert_eq!(nonzero, [false, true, true]);
        assert_eq!([0, 3].map(|code| exits(Some("3"), code)), [false, true]);
    }

    /// spec 015 FR127: a program that ends in Lean's panic and not in slean's code has to go on there, by its own list and no other's: it ends well, and says
    /// what comes behind.
    #[test]
    fn a_program_that_copies_nothing_has_to_go_on() {
        let panics = Init {
            exit: Some("nonzero".to_string()),
            ..Init::default()
        };
        let lean = "INTERNAL PANIC: array marked by `Array.markLinear` was used non-linearly";
        for (file, says) in GOES_ON {
            let (wanted, init) = wanted_of_sleans(file, lean, &panics);
            assert_eq!(&wanted, says);
            assert!(init.exits(0).is_ok() && init.exits(1).is_err(), "{file}");
        }
        // (these two hold the array for more than its length)
        for file in [
            "vector_mark_linear_panic.lean",
            "hashmap_mark_linear_panic.lean",
        ] {
            let (wanted, init) = wanted_of_sleans(file, lean, &panics);
            assert_eq!(wanted, lean);
            assert!(init.exits(0).is_err() && init.exits(1).is_ok(), "{file}");
        }
    }

    /// spec 004 FR60: the instructions are read from what `perf stat` writes, and a line that has no count
    /// (a machine without counters) is none.
    #[test]
    fn the_instructions_perf_counted() {
        let text = "# started on Tue Dec 22\n\n52458049442,,instructions:u,720182000,100.00,,\n";
        assert_eq!(instructions(text), Some(52458049442.0));
        assert_eq!(
            instructions("<not supported>,,instructions:u,0,100.00,,\n"),
            None
        );
        assert_eq!(instructions(""), None);
        assert!((geomean(&[0.5, 2.0]) - 1.0).abs() < 1e-9);
    }
}
