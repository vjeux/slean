//! `slean-ir`: development commands for the IR engine.
//!
//! - `slean-ir dump FILE...`: print the IR declarations of `.ir` or `.olean` files, one per
//!   declaration, exactly as Lean's `toString` prints them.

use std::path::Path;
use std::process::ExitCode;

fn dump(files: &[String]) -> Result<(), String> {
    use std::io::Write;
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    for f in files {
        let p = Path::new(f);
        let m = if p.extension().is_some_and(|e| e == "ir") {
            slean_ir::load::read_ir_file(p)
        } else {
            slean_ir::load::read_olean(p)
        }
        .map_err(|e| format!("{f}: {e}"))?;
        for d in &m.decls {
            writeln!(out, "{d}").map_err(|e| e.to_string())?;
        }
    }
    out.flush().map_err(|e| e.to_string())
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let r = match args.first().map(String::as_str) {
        Some("dump") => dump(&args[1..]),
        _ => Err("usage: slean-ir dump FILE...".to_string()),
    };
    match r {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("slean-ir: {e}");
            ExitCode::FAILURE
        }
    }
}
