//! The `slean` command. Arguments that are not a slean subcommand go to Lean's frontend, so
//! `slean` accepts the same command line as Lean v4.36.0's `lean` (`slean File.lean`,
//! `slean --githash`, the flags Lake passes, ...).
//!
//! Conventions the oracle (slean-oracle) relies on:
//! - A command that cannot handle its input prints `slean: unsupported: <reason>` on stderr
//!   and exits with code 2 (`check` and `export` are reserved for the kernel and olean
//!   tracks and decline until they exist).
//! - When `SLEAN_TRACE` names a file, every invocation appends its arguments to it, so that
//!   the oracle can tell a test that ran slean from one that did not.

use std::io::Write;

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
        Some(cmd @ ("check" | "export")) => unsupported(&format!(
            "`slean {cmd}` is not implemented yet (slean {version})"
        )),
        _ => {}
    }
    match slean_frontend::lean_main_with(&args) {
        Some(code) => std::process::exit(code),
        None => unsupported(&format!(
            "this build of slean {version} does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md)"
        )),
    }
}
