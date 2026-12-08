//! Development tasks: `cargo xtask <task>`. All slean tooling lives here, in Rust.

fn main() {
    match std::env::args().nth(1).as_deref() {
        None | Some("help" | "--help") => println!("usage: cargo xtask <task>\n\nNo tasks yet."),
        Some(task) => {
            eprintln!("unknown task: {task}");
            std::process::exit(2);
        }
    }
}
