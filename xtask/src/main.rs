//! Development tasks: `cargo xtask <task>`. All slean tooling lives here, in Rust.

mod c_scan;
mod externs;
mod ir;
mod lean_build;
mod lean_scan;
mod oracle;
mod perf;
mod rt;
mod stdlib;
mod symbols;
mod util;

fn usage() -> String {
    format!(
        "usage: cargo xtask <task> [args]

tasks:
{}{}  externs --lean-src <lean4 checkout> [--lean-lib DIR] [--out FILE] [--check]
      Regenerate crates/slean-frontend/EXTERNS.md: every C/C++ function Lean's Lean code
      relies on, with its owner track. --lean-lib defaults to the checkout's
      build/release/stage1/lib/lean.
{}{}{}{}{}",
        lean_build::USAGE,
        stdlib::USAGE,
        oracle::USAGE,
        perf::USAGE,
        ir::USAGE,
        rt::USAGE,
        rt::BENCH_USAGE
    )
}

fn main() {
    let mut args = std::env::args().skip(1);
    let task = args.next();
    let result = match task.as_deref() {
        None | Some("help" | "--help" | "-h") => {
            print!("{}", usage());
            Ok(())
        }
        Some("lean-deps") => lean_build::deps(args),
        Some("lean-build") => lean_build::build(args),
        Some("stdlib") => stdlib::run(args),
        Some("slean") => stdlib::build_slean(args),
        Some("externs") => externs::run(args),
        Some("oracle") => oracle::run(args),
        Some("perf") => perf::run(args),
        Some("ir-tests") => ir::run(args),
        Some("rt-tests") => rt::run(args),
        Some("rt-bench") => rt::bench(args),
        Some(task) => Err(format!("unknown task: {task}\n\n{}", usage())),
    };
    if let Err(e) = result {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}
