//! The `slean` command. Arguments that are not a slean subcommand go to Lean's frontend, so
//! `slean` accepts the same command line as Lean v4.36.0's `lean` (`slean File.lean`,
//! `slean --githash`, the flags Lake passes, ...).

fn main() {
    let args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    let version = env!("CARGO_PKG_VERSION");
    if args.get(1).and_then(|a| a.to_str()) == Some("--slean-version") {
        println!("slean {version}");
        return;
    }
    match slean_frontend::lean_main_with(&args) {
        Some(code) => std::process::exit(code),
        None => {
            eprintln!(
                "slean {version}: this build does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md)"
            );
            std::process::exit(2);
        }
    }
}
