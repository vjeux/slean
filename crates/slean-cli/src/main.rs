//! The `slean` command.

fn main() {
    let version = env!("CARGO_PKG_VERSION");
    match std::env::args().nth(1).as_deref() {
        Some("--version" | "-V") => println!("slean {version}"),
        _ => {
            eprintln!(
                "slean {version}: nothing is implemented yet; see https://github.com/vjeux/slean"
            );
            std::process::exit(2);
        }
    }
}
