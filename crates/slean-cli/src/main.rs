//! The `slean` command. Arguments that are not a slean subcommand go to Lean's frontend, so
//! `slean` accepts the same command line as Lean v4.36.0's `lean` (`slean File.lean`,
//! `slean --githash`, the flags Lake passes, ...).
//!
//! Conventions the oracle (slean-oracle) relies on:
//! - A command that cannot handle its input prints `slean: unsupported: <reason>` on stderr
//!   and exits with code 2 (`export` is reserved for the olean track and declines until it
//!   exists).
//! - When `SLEAN_TRACE` names a file, every invocation appends its arguments to it, so that
//!   the oracle can tell a test that ran slean from one that did not.
//!
//! `slean check FILE.ndjson [-j THREADS] [--stats]` checks a lean4export NDJSON export with
//! slean's kernel, with the Lean Kernel Arena's exit codes: 0 accepted, 1 rejected,
//! 2 declined.
//!
//! `slean check --olean --roots=A,B <search dir>...` re-verifies the declarations of .olean files
//! (see `olean_check`).

mod olean_check;

use std::io::Write;
use std::path::PathBuf;
use std::time::Instant;

fn unsupported(reason: &str) -> ! {
    eprintln!("slean: unsupported: {reason}");
    std::process::exit(2);
}

fn main() {
    let args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    let version = env!("CARGO_PKG_VERSION");
    if let Some(trace) = std::env::var_os("SLEAN_TRACE") {
        if let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(trace)
        {
            let line: Vec<String> = args
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            let _ = writeln!(f, "{}", line.join(" "));
        }
    }
    match args.get(1).and_then(|a| a.to_str()) {
        Some("--slean-version") => {
            println!("slean {version}");
            return;
        }
        Some("check") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            if rest.iter().any(|a| a == "--olean") {
                std::process::exit(olean_check::main(&rest));
            }
            std::process::exit(check(&rest));
        }
        Some(cmd @ "export") => unsupported(&format!(
            "`slean {cmd}` is not implemented yet (slean {version})"
        )),
        Some("build") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            std::process::exit(slean_build::cli::main(&rest));
        }
        Some("setup-file") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            std::process::exit(slean_build::cli::setup_file(&rest));
        }
        Some("serve") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .filter(|a| a != "--")
                .collect();
            std::process::exit(slean_build::cli::serve(&rest));
        }
        _ => {}
    }
    match slean_frontend::lean_main_with(&args) {
        Some(code) => std::process::exit(code),
        None => unsupported(&format!(
            "this build of slean {version} does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md)"
        )),
    }
}

struct CheckArgs {
    file: PathBuf,
    threads: usize,
    stats: bool,
}

fn parse_check_args(args: &[String]) -> Result<CheckArgs, String> {
    let mut file = None;
    let mut threads = std::thread::available_parallelism().map_or(4, |n| n.get().min(4));
    let mut stats = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-j" | "--threads" => {
                let v = it.next().ok_or("-j needs a value")?;
                threads = v.parse().map_err(|_| format!("bad thread count {v:?}"))?;
            }
            "--stats" => stats = true,
            s if s.starts_with('-') => return Err(format!("unknown option {s}")),
            s => {
                if file.replace(PathBuf::from(s)).is_some() {
                    return Err("more than one input file".into());
                }
            }
        }
    }
    Ok(CheckArgs {
        file: file.ok_or("missing input file")?,
        threads: threads.max(1),
        stats,
    })
}

/// `slean check`; returns the exit code.
fn check(args: &[String]) -> i32 {
    let a = match parse_check_args(args) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("usage: slean check FILE.ndjson [-j THREADS] [--stats]");
            unsupported(&e);
        }
    };
    let t0 = Instant::now();
    let export = match slean_export::read_file(&a.file, a.threads) {
        Ok(e) => e,
        Err(e) => {
            println!("rejected: malformed export: {e}");
            return 1;
        }
    };
    if a.stats {
        eprintln!(
            "read {} lines, {} declarations, {} expression ids in {:.2?}",
            export.lines,
            export.decls.len(),
            export.store.expr_capacity(),
            t0.elapsed()
        );
    }
    let t1 = Instant::now();
    let result = slean_kernel::check_export(&export.store, &export.decls, a.threads);
    if a.stats {
        eprintln!("checked in {:.2?}", t1.elapsed());
    }
    match result {
        Ok(()) => {
            println!("accepted {} declarations", export.decls.len());
            0
        }
        Err(e) => match e.error.failure {
            slean_kernel::Failure::Reject => {
                println!("rejected: declaration #{} {e}", e.decl);
                1
            }
            slean_kernel::Failure::Decline => {
                println!("declined: declaration #{} {e}", e.decl);
                eprintln!("slean: unsupported: {}", e.error.msg);
                2
            }
        },
    }
}
