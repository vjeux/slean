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
//! benchmark size MUST be equal, and both run interleaved, their median wall times compared.

use slean_oracle::toolchain::users_command;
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
      interleaved N times (default 5): median wall times, their ratio and its geometric mean.
      --pile compile takes the programs of tests/compile, which have one size.
";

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

/// Builds `exe` in `b`'s package; for slean's, checks that its module was compiled from its IR, which it isn't where
/// Cranelift's verifier refuses the code.
pub(crate) fn build_exe(b: &Build, exe: &str) -> Result<PathBuf, String> {
    let path = format!(
        "{}:{}",
        b.toolchain.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let out = users_command(b.toolchain.join("bin").join("lake"))
        .args(["build", "-v", exe])
        .current_dir(&b.dir)
        .env("PATH", path)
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
    if b.from_ir && !log.contains(&format!("{exe}: compiled from its IR")) {
        return Err(format!(
            "{}: {exe} was not compiled from its IR (its C instead?)",
            b.name
        ));
    }
    Ok(b.dir.join(".lake").join("build").join("bin").join(exe))
}

/// Runs `exe`, built by `b`, as the pile's test runner does (`init`'s arguments and environment,
/// in the pile's directory): its wall time and output (stdout and stderr together).
fn run_exe(
    b: &Build,
    exe: &Path,
    init: &Init,
    pile: &Path,
    out: &Path,
    timeout: Duration,
) -> Result<(Duration, String), String> {
    let mut cmd = Command::new(exe);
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
    let t = start.elapsed();
    init.exits(code).map_err(|e| format!("{e}: {text}"))?;
    Ok((t, text))
}

/// The median of `v`.
fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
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
    let mut files: Vec<String> = std::fs::read_dir(&pile)
        .map_err(|e| format!("{}: {e}", pile.display()))?
        .flatten()
        .filter_map(|e| e.file_name().into_string().ok())
        .filter(|n| is_program(&pile, n))
        .filter(|n| args.value("filter").is_none_or(|f| n.contains(f)))
        .collect();
    files.sort();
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
    println!(
        "{:<28} {:>11} {:>11} {:>8}",
        "benchmark", "lean (s)", "slean (s)", "ratio"
    );
    let mut ratios = Vec::new();
    let mut failed = 0;
    for (p, bench) in &programs {
        let res = (|| -> Result<(f64, f64), String> {
            let exes = [
                build_exe(&builds[0], &p.exe)?,
                build_exe(&builds[1], &p.exe)?,
            ];
            // The test size, against Lean's expected output.
            let test = pile.join(&p.file);
            if let Ok(expected) = std::fs::read_to_string(with_suffix(&test, ".out.expected")) {
                let init = parse_init(&with_suffix(&test, ".init.sh"), false)?;
                for (b, exe) in builds.iter().zip(&exes) {
                    let (_, out) = run_exe(b, exe, &init, &pile, &b.dir.join("test.txt"), timeout)
                        .map_err(|e| format!("{}: {e}", b.name))?;
                    if normalize(&out) != normalize(&expected) {
                        return Err(format!(
                            "{}: unexpected output at the test size:\n{out}",
                            b.name
                        ));
                    }
                }
            }
            // The benchmark size, the builds against each other, interleaved.
            let (mut tl, mut ts) = (Vec::new(), Vec::new());
            for _ in 0..runs {
                let (a, out_a) = run_exe(
                    &builds[0],
                    &exes[0],
                    bench,
                    &pile,
                    &builds[0].dir.join("bench.txt"),
                    timeout,
                )?;
                let (b, out_b) = run_exe(
                    &builds[1],
                    &exes[1],
                    bench,
                    &pile,
                    &builds[1].dir.join("bench.txt"),
                    timeout,
                )?;
                if normalize(&out_a) != normalize(&out_b) {
                    return Err(format!(
                        "the builds' outputs differ:\n--- lean\n{out_a}--- slean\n{out_b}"
                    ));
                }
                tl.push(a.as_secs_f64());
                ts.push(b.as_secs_f64());
            }
            Ok((median(tl), median(ts)))
        })();
        match res {
            Ok((l, s)) => {
                println!("{:<28} {:>11.3} {:>11.3} {:>8.3}", p.file, l, s, s / l);
                ratios.push(s / l);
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
        let geo = (ratios.iter().map(|r| r.ln()).sum::<f64>() / ratios.len() as f64).exp();
        println!(
            "geomean slean/lean over {} programs: {geo:.3}{}",
            ratios.len(),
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

    /// spec 004 FR60: the median of the runs.
    #[test]
    fn the_median_of_the_runs() {
        assert_eq!(median(vec![3.0, 1.0, 2.0]), 2.0);
        assert_eq!(median(vec![5.0]), 5.0);
    }
}
