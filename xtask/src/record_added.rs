//! `cargo xtask record-added [--lean <toolchain lean>]`: a recorded elaboration of a file with
//! constant-adding commands (`def`, `theorem`, `structure`) must see each command add its
//! constants (`slean_record::const_added`, reported as each command's `"added"` count in the
//! `SLEAN_LOG=record` lines), and a command that adds nothing must report none (spec 002 FR9:
//! `registerConstAdded` is reached from `Lean.Environment`'s own `addDeclCore`, so the port's
//! hook runs on internal paths).

use std::path::PathBuf;
use std::process::Command;

/// The test file: each command with the least number of constants it adds.
const COMMANDS: &[(&str, usize)] = &[
    ("def foo : Nat := 1", 1),
    ("theorem bar : foo = 1 := rfl", 1),
    ("structure P where\n  x : Nat", 3),
    ("#check foo", 0),
];

pub fn run(args: &[String]) -> Result<(), String> {
    let lean = match args.iter().position(|a| a == "--lean") {
        Some(i) => PathBuf::from(args.get(i + 1).ok_or("--lean needs a path")?),
        None => PathBuf::from("target/slean-toolchain/bin/lean"),
    };
    let dir = std::env::temp_dir().join(format!("slean-record-added-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let file = dir.join("Added.lean");
    let log = dir.join("record.jsonl");
    let src: String = COMMANDS.iter().map(|(c, _)| format!("{c}\n")).collect();
    std::fs::write(&file, &src).map_err(|e| e.to_string())?;
    let out = Command::new(&lean)
        .arg(&file)
        .env("SLEAN_LOG", format!("record={}", log.display()))
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    if !out.status.success() {
        return Err(format!(
            "{} {} failed ({}):\n{}{}",
            lean.display(),
            file.display(),
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let text = std::fs::read_to_string(&log).map_err(|e| format!("{}: {e}", log.display()))?;
    let added: Vec<usize> = text
        .lines()
        .map(|l| {
            let v: serde_json::Value =
                serde_json::from_str(l).map_err(|e| format!("{}: {e}", log.display()))?;
            v["added"]
                .as_u64()
                .map(|n| n as usize)
                .ok_or_else(|| format!("{}: a line without \"added\"", log.display()))
        })
        .collect::<Result<_, String>>()?;
    let _ = std::fs::remove_dir_all(&dir);
    // The commands, then the end of input (a command that adds nothing).
    if added.len() != COMMANDS.len() + 1 || added[COMMANDS.len()] != 0 {
        return Err(format!(
            "record-added: recorded {added:?}, expected {} commands and the end of input",
            COMMANDS.len()
        ));
    }
    let mut bad = Vec::new();
    for ((cmd, least), n) in COMMANDS.iter().zip(&added) {
        let ok = if *least == 0 { *n == 0 } else { *n >= *least };
        println!(
            "{:>3} added  {}{}",
            n,
            cmd.lines().next().unwrap_or(""),
            if ok { "" } else { "  <- wrong" }
        );
        if !ok {
            bad.push(*cmd);
        }
    }
    if bad.is_empty() {
        scope_writes(&lean, &dir)?;
        println!("record-added: OK");
        Ok(())
    } else {
        Err(format!(
            "record-added: {} command(s) with a wrong added count (spec 002 FR9)",
            bad.len()
        ))
    }
}

/// spec 030 FR3: `namespace` pushes a scope on every scoped extension, and `end` pops it. Each
/// write is versioned by its operation, as an entry (its effect depends only on the state before
/// it), never as an opaque write, which would version it by the whole command's input.
fn scope_writes(lean: &PathBuf, dir: &std::path::Path) -> Result<(), String> {
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let file = dir.join("Scopes.lean");
    let log = dir.join("scopes.jsonl");
    std::fs::write(&file, "namespace Foo\nend Foo\n").map_err(|e| e.to_string())?;
    let out = Command::new(lean)
        .arg(&file)
        .env("SLEAN_LOG", format!("record={}", log.display()))
        .env("SLEAN_DEBUG", "record-names")
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    if !out.status.success() {
        return Err(format!(
            "{} {} failed ({})",
            lean.display(),
            file.display(),
            out.status
        ));
    }
    let text = std::fs::read_to_string(&log).map_err(|e| format!("{}: {e}", log.display()))?;
    let _ = std::fs::remove_dir_all(dir);
    let mut opaque = Vec::new();
    let mut entries = 0;
    for (i, l) in text.lines().take(2).enumerate() {
        let v: serde_json::Value = serde_json::from_str(l).map_err(|e| e.to_string())?;
        for w in v["writes"].as_array().into_iter().flatten() {
            let w = w.as_str().unwrap_or("");
            if w.contains(" opaque") {
                opaque.push(format!("command {}: {w}", i + 1));
            } else if w.contains(" entries") {
                entries += 1;
            }
        }
    }
    println!(
        "scope writes: {entries} versioned by operation, {} opaque",
        opaque.len()
    );
    if entries == 0 || !opaque.is_empty() {
        return Err(format!(
            "record-added: `namespace`/`end` scope writes must be versioned by operation: {entries} were, opaque: {opaque:?}"
        ));
    }
    Ok(())
}
