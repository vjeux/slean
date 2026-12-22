//! `slean build`, `slean setup-file` and `slean serve`: slean's commands over its Lake (spec 031
//! FR84, DEC-1: slean-lake is the one Lake), plus the AOT library (spec 015).

use crate::aot::AotWorkspace;
use slean_lake::toolchain::Toolchain;
use std::path::{Path, PathBuf};
use std::time::Instant;

const USAGE: &str = "usage: slean build [<target>...] [options]

Builds Lake targets (libraries `Lib`, `pkg/Lib`, packages `@pkg`, modules `+Mod`) with slean's
`lake build`, then, with `SLEAN_AOT=1`, compiles the packages' modules to native code (the AOT
library). Without targets, builds the root package's default targets.

options:
  -d, --dir <dir>   the workspace (default: the current directory)
  -j <n>            parallel jobs (default: the number of cores; `LEAN_NUM_THREADS`)
  -H, --rehash      rehash outputs instead of trusting `.hash` files
  --no-build        fail if anything is out of date
  --aot             compile the packages' modules to native code (slean-ir, Cranelift) into
                    `<root>/.lake/build/slean/lib<root>.slean.so` (`.dylib` on macOS) now, and wait for it; without
                    it, `SLEAN_AOT=1` has the library updated in the background after the build
                    (its log: `aot.log` beside it). slean loads it with `SLEAN_AOT=1` alone, while
                    every imported module's IR is unchanged
  -v, --verbose     Lake's verbose output
  -h, --help        this message";

/// What `lake build` runs at once (spec 031 FR37, spec 010 FR58: the process's thread budget,
/// `LEAN_NUM_THREADS`, else the machine's parallelism).
pub(crate) fn default_jobs() -> usize {
    slean_base::concurrency::budget()
}

/// How `lake` is given its workspace.
#[derive(Clone, Copy)]
enum Workspace {
    /// As its working directory: spec 031 FR106's plan cache serves `lake build` with target
    /// specs only (`-d` is an option), which `slean build` then is too.
    Cwd,
    /// As `-d dir`, the caller's own paths in `args` kept relative to its directory.
    Dir,
}

/// The command running `lake` (the toolchain's, slean-lake) for the workspace `dir` with `args`;
/// `jobs` caps its task pool (`LEAN_NUM_THREADS`).
fn lake_command(
    lake: &Path,
    dir: &Path,
    ws: Workspace,
    args: &[String],
    jobs: Option<usize>,
) -> std::process::Command {
    let mut cmd = std::process::Command::new(lake);
    match ws {
        Workspace::Cwd => cmd.current_dir(dir),
        Workspace::Dir => cmd.arg("-d").arg(dir),
    };
    cmd.args(args);
    if let Some(j) = jobs {
        cmd.env("LEAN_NUM_THREADS", j.to_string());
    }
    cmd
}

/// [`lake_command`] run: its exit code.
fn run_lake(
    toolchain: &Toolchain,
    dir: &Path,
    ws: Workspace,
    args: &[String],
    jobs: Option<usize>,
) -> i32 {
    match lake_command(&toolchain.lake, dir, ws, args, jobs).status() {
        Ok(s) => s.code().unwrap_or(1),
        Err(e) => fail(&format!("{}: {e}", toolchain.lake.display())),
    }
}

/// `slean build`: the targets built by slean's `lake build` (spec 031 FR84), then the AOT library
/// brought up to date when asked for (spec 015 FR4, FR7: by `--aot` now, else by `SLEAN_AOT=1` in
/// the background).
pub fn main(args: &[String]) -> i32 {
    let mut dir = PathBuf::from(".");
    let mut targets = Vec::new();
    let mut lake_args: Vec<String> = Vec::new();
    let mut no_build = false;
    let mut jobs: Option<usize> = None;
    // `--aot`: build it now and wait; otherwise in the background (spec 015 FR7).
    let mut aot_now = false;
    let mut aot_update: Option<u64> = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                return 0;
            }
            "-d" | "--dir" => match it.next() {
                Some(d) => dir = PathBuf::from(d),
                None => return usage_error("missing argument to --dir"),
            },
            "-j" => match it.next().and_then(|n| n.parse().ok()) {
                Some(n) => {
                    // spec 010 FR58: the process's thread budget, its ahead-of-time builds' too.
                    slean_base::concurrency::set_budget(n);
                    jobs = Some(n);
                }
                None => return usage_error("-j expects a number"),
            },
            "-H" | "--rehash" => lake_args.push("-H".into()),
            "--no-build" => {
                no_build = true;
                lake_args.push("--no-build".into());
            }
            "--aot" => aot_now = true,
            "--aot-update" => match it.next().and_then(|g| g.parse().ok()) {
                Some(g) => aot_update = Some(g),
                None => return usage_error("--aot-update expects a generation"),
            },
            "-v" | "--verbose" => lake_args.push("-v".into()),
            s if s.starts_with('-') => return usage_error(&format!("unknown option '{s}'")),
            t => targets.push(t.to_string()),
        }
    }
    let toolchain = match Toolchain::detect(&dir) {
        Ok(t) => t,
        Err(e) => return fail(&e),
    };
    let jobs_n = jobs.unwrap_or_else(default_jobs);
    if let Some(generation) = aot_update {
        return match AotWorkspace::scan(&dir, &toolchain.sysroot) {
            Ok(ws) => run_update(&ws, generation),
            Err(e) => fail(&e),
        };
    }
    let mut build = vec!["build".to_string()];
    build.extend(lake_args);
    build.extend(targets.iter().cloned());
    let code = run_lake(&toolchain, &dir, Workspace::Cwd, &build, jobs);
    let used = slean_base::env::aot_asked_for();
    if code != 0 || no_build || !(aot_now || used) {
        return code;
    }
    let ws = match AotWorkspace::scan(&dir, &toolchain.sysroot) {
        Ok(ws) => ws,
        Err(e) => {
            eprintln!("warning: aot: {e}");
            return 0;
        }
    };
    if !aot_now {
        if let Err(e) = crate::aot::spawn_update(&ws, &dir, jobs_n, &targets) {
            eprintln!("warning: aot: {e}");
        }
        return 0;
    }
    let t = Instant::now();
    match crate::aot::build(&ws) {
        Ok(r) => {
            eprintln!(
                "aot: {} modules, {} compiled; {} {} ({:.1} s)",
                r.modules,
                r.compiled,
                r.lib.display(),
                if r.linked { "linked" } else { "up to date" },
                t.elapsed().as_secs_f64()
            );
            if !used {
                eprintln!("aot: nothing loads this library without SLEAN_AOT=1");
            }
            0
        }
        Err(e) => {
            eprintln!("error: aot: {e}");
            1
        }
    }
}

fn usage_error(msg: &str) -> i32 {
    eprintln!("slean build: {msg}\n\n{USAGE}");
    2
}

fn fail(msg: &str) -> i32 {
    eprintln!("error: {msg}");
    1
}

/// `slean serve [args]`: slean's `lake serve -- args` (spec 031 FR84), the Lean server in the
/// workspace's environment.
pub fn serve(args: &[String]) -> i32 {
    let dir = PathBuf::from(".");
    let toolchain = match Toolchain::detect(&dir) {
        Ok(t) => t,
        Err(e) => return fail(&e),
    };
    let mut lake = vec!["serve".to_string(), "--".to_string()];
    lake.extend(args.iter().cloned());
    run_lake(&toolchain, &dir, Workspace::Dir, &lake, None)
}

/// `slean setup-file <file> [-] [--no-build] [--no-cache]`: slean's `lake setup-file` (spec 031
/// FR84), the file's module setup on standard output; `-` reads its header from standard input.
pub fn setup_file(args: &[String]) -> i32 {
    let mut file = None;
    let mut header_from_stdin = false;
    let mut options: Vec<String> = Vec::new();
    for a in args {
        match a.as_str() {
            "-" => header_from_stdin = true,
            "--no-build" | "--no-cache" => options.push(a.clone()),
            f => file = Some(f.to_string()),
        }
    }
    let Some(file) = file else {
        eprintln!("usage: slean setup-file <file> [-] [--no-build] [--no-cache]");
        return 1;
    };
    let dir = PathBuf::from(".");
    let toolchain = match Toolchain::detect(&dir) {
        Ok(t) => t,
        Err(e) => return fail(&e),
    };
    let mut lake = vec!["setup-file".to_string()];
    lake.extend(options);
    lake.push(file);
    if header_from_stdin {
        let mut s = String::new();
        if let Err(e) = std::io::Read::read_to_string(&mut std::io::stdin(), &mut s) {
            return fail(&format!("reading the header from stdin: {e}"));
        }
        lake.push(s.trim().to_string());
    }
    run_lake(&toolchain, &dir, Workspace::Dir, &lake, None)
}

/// `slean build --aot-update <generation>`: the background library update
/// [`crate::aot::spawn_update`] starts, reporting to its log.
fn run_update(ws: &AotWorkspace, generation: u64) -> i32 {
    let t = Instant::now();
    match crate::aot::update(ws, generation) {
        Ok(r) => {
            eprintln!(
                "aot (generation {generation}): {} modules, {} compiled; {} {} ({:.1} s)",
                r.modules,
                r.compiled,
                r.lib.display(),
                if r.linked { "linked" } else { "up to date" },
                t.elapsed().as_secs_f64()
            );
            0
        }
        Err(e) if e == crate::aot::SUPERSEDED => {
            eprintln!("aot (generation {generation}): {e}");
            0
        }
        Err(e) => {
            eprintln!("error: aot (generation {generation}): {e}");
            1
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Workspace, lake_command};
    use std::path::Path;

    /// spec 031 FR106: `slean build` runs `lake build` in the workspace's directory with its target
    /// specs only, the command line the plan cache serves (it declines any option, `-d` included);
    /// `slean setup-file` and `slean serve` keep `-d`, so that their file arguments stay relative to
    /// the caller's directory.
    #[test]
    fn slean_build_runs_a_lake_build_the_plan_cache_serves() {
        let args = ["build".to_string(), "Probe".to_string()];
        let build = lake_command(
            Path::new("lake"),
            Path::new("/w"),
            Workspace::Cwd,
            &args,
            None,
        );
        assert_eq!(build.get_current_dir(), Some(Path::new("/w")));
        assert_eq!(
            build.get_args().collect::<Vec<_>>(),
            ["build", "Probe"].map(std::ffi::OsStr::new)
        );
        let serve = lake_command(
            Path::new("lake"),
            Path::new("/w"),
            Workspace::Dir,
            &args,
            None,
        );
        assert_eq!(serve.get_current_dir(), None);
        assert_eq!(
            serve.get_args().collect::<Vec<_>>(),
            ["-d", "/w", "build", "Probe"].map(std::ffi::OsStr::new)
        );
    }
}
