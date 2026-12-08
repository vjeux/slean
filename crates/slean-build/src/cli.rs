//! `slean build`: the command-line entry point.

use crate::lake::build::{BuildOptions, Plan, Toolchain};
use crate::lake::workspace::Workspace;
use std::path::PathBuf;
use std::time::Instant;

const USAGE: &str = "usage: slean build [<target>...] [options]

Builds Lake targets (libraries `Lib`, `pkg/Lib`, packages `@pkg`, modules `+Mod`) with Lake's
traces, so that `lake build` and `slean build` agree on what is up to date. Without targets,
builds the root package's default targets.

options:
  -d, --dir <dir>   the workspace (default: the current directory)
  -j <n>            parallel jobs (default: the number of cores)
  -H, --rehash      rehash outputs instead of trusting `.hash` files
  --no-build        fail if anything is out of date
  --dry-run         compute every module's trace and compare it with its `.trace` file,
                    without building or writing anything
  -v, --verbose     print every module's depHash
  -h, --help        this message";

/// Runs `slean build` with the arguments after `build`; returns the exit code.
pub fn main(args: &[String]) -> i32 {
    let mut dir = PathBuf::from(".");
    let mut targets = Vec::new();
    let mut opts = BuildOptions {
        jobs: std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1),
        rehash: false,
        no_build: false,
        verbose: false,
        dry_run: false,
    };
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
                Some(n) => opts.jobs = n,
                None => return usage_error("-j expects a number"),
            },
            "-H" | "--rehash" => opts.rehash = true,
            "--no-build" => opts.no_build = true,
            "--dry-run" => opts.dry_run = true,
            "-v" | "--verbose" => opts.verbose = true,
            s if s.starts_with('-') => return usage_error(&format!("unknown option '{s}'")),
            t => targets.push(t.to_string()),
        }
    }
    let start = Instant::now();
    let toolchain = match Toolchain::detect(&dir) {
        Ok(t) => t,
        Err(e) => return fail(&e),
    };
    let ws = match Workspace::load(&dir, &toolchain.lake) {
        Ok(ws) => ws,
        Err(e) => return fail(&e.0),
    };
    let plan = match Plan::new(ws, toolchain, &targets) {
        Ok(p) => p,
        Err(e) => return fail(&e),
    };
    let loaded = start.elapsed();
    let report = plan.build(&opts);
    if opts.verbose {
        let mut hs = report.dep_hashes.clone();
        hs.sort_by_key(|a| a.0.to_string());
        for (n, h) in hs {
            println!("{h} {n}");
        }
    }
    let total = start.elapsed();
    eprintln!(
        "{} modules: {} up to date, {} built, {} failed ({:.3} s, {:.3} s loading the workspace)",
        report.modules,
        report.up_to_date,
        report.built,
        report.failed.len(),
        total.as_secs_f64(),
        loaded.as_secs_f64()
    );
    if report.failed.is_empty() {
        0
    } else {
        eprintln!("error: build failed");
        1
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
