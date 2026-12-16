//! `slean build`, `slean setup-file` and `slean serve`: slean's commands over its Lake (spec 031
//! FR84, DEC-1: slean-lake is the one Lake), plus the AOT library (spec 015).

use crate::aot::AotWorkspace;
use crate::lake::toolchain::Toolchain;
use std::path::{Path, PathBuf};
use std::time::Instant;

const USAGE: &str = "usage: slean build [<target>...] [options]

Builds Lake targets (libraries `Lib`, `pkg/Lib`, packages `@pkg`, modules `+Mod`) with slean's
`lake build`, then compiles the packages' modules to native code (the AOT library). Without
targets, builds the root package's default targets.

options:
  -d, --dir <dir>   the workspace (default: the current directory)
  -j <n>            parallel jobs (default: the number of cores; `LEAN_NUM_THREADS`)
  -H, --rehash      rehash outputs instead of trusting `.hash` files
  --no-build        fail if anything is out of date
  --aot             compile the packages' modules to native code (slean-ir, Cranelift) into
                    `<root>/.lake/build/slean/lib<root>.slean.so` (`.dylib` on macOS) now, and wait for it; without
                    it, unless SLEAN_OFF=aot, the library is updated in the background after the
                    build (its log: `aot.log` beside it). slean loads it while every imported
                    module's IR is unchanged
  -v, --verbose     Lake's verbose output
  --hash-file <file>...  print Lake's content hash of each file, as in its `.hash` files
  -h, --help        this message";

/// What `lake build` runs at once (spec 031 FR37: `LEAN_NUM_THREADS`, else the machine's
/// parallelism).
fn default_jobs() -> usize {
    std::env::var("LEAN_NUM_THREADS")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .filter(|n| *n > 0)
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(4, |n| n.get()))
}

/// The toolchain's `lake` (slean's, slean-lake) run in `dir` with `args`: its exit code. `jobs`
/// caps its task pool (`LEAN_NUM_THREADS`).
fn run_lake(toolchain: &Toolchain, dir: &Path, args: &[String], jobs: Option<usize>) -> i32 {
    let mut cmd = std::process::Command::new(&toolchain.lake);
    cmd.arg("-d").arg(dir).args(args);
    if let Some(j) = jobs {
        cmd.env("LEAN_NUM_THREADS", j.to_string());
    }
    match cmd.status() {
        Ok(s) => s.code().unwrap_or(1),
        Err(e) => fail(&format!("{}: {e}", toolchain.lake.display())),
    }
}

/// `slean build`: the targets built by slean's `lake build` (spec 031 FR84), then the AOT library
/// brought up to date (spec 015 FR4, FR7: in the background unless `--aot`).
pub fn main(args: &[String]) -> i32 {
    let mut dir = PathBuf::from(".");
    let mut targets = Vec::new();
    let mut lake_args: Vec<String> = Vec::new();
    let mut no_build = false;
    let mut jobs: Option<usize> = None;
    // spec 015 FR4: the AOT library is built unless `SLEAN_OFF=aot`.
    let mut aot = crate::aot::aot_enabled();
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
                Some(n) => jobs = Some(n),
                None => return usage_error("-j expects a number"),
            },
            "-H" | "--rehash" => lake_args.push("-H".into()),
            "--hash-file" => {
                // Lake's content hash of a file, as in its `.hash` files (for comparing
                // artifacts with another build's).
                for f in it.by_ref() {
                    match std::fs::read(f) {
                        Ok(b) => println!("{} {f}", crate::lake::hash::Hash::of_bytes(&b)),
                        Err(e) => return fail(&format!("{f}: {e}")),
                    }
                }
                return 0;
            }
            "--no-build" => {
                no_build = true;
                lake_args.push("--no-build".into());
            }
            "--aot" => {
                aot = true;
                aot_now = true;
            }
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
            Ok(ws) => run_update(&ws, jobs_n, generation),
            Err(e) => fail(&e),
        };
    }
    let mut build = vec!["build".to_string()];
    build.extend(lake_args);
    build.extend(targets.iter().cloned());
    let code = run_lake(&toolchain, &dir, &build, jobs);
    if code != 0 || !aot || no_build {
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
    match crate::aot::build(&ws, jobs_n) {
        Ok(r) => {
            eprintln!(
                "aot: {} modules, {} compiled; {} {} ({:.1} s)",
                r.modules,
                r.compiled,
                r.lib.display(),
                if r.linked { "linked" } else { "up to date" },
                t.elapsed().as_secs_f64()
            );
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
    run_lake(&toolchain, &dir, &lake, None)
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
    run_lake(&toolchain, &dir, &lake, None)
}

/// `slean build --aot-update <generation>`: the background library update
/// [`crate::aot::spawn_update`] starts, reporting to its log.
fn run_update(ws: &AotWorkspace, jobs: usize, generation: u64) -> i32 {
    let t = Instant::now();
    match crate::aot::update(ws, jobs, generation) {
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
