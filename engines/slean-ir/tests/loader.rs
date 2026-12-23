//! The IR loader against Lean's own reading and printing of the same files.

use std::path::PathBuf;
use std::process::Command;

fn lean_lib() -> (PathBuf, PathBuf) {
    let dir = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let lib = dir.join("lib").join("lean");
    (dir, lib)
}

/// Prints the IR of `files` with slean-ir and with Lean (`tests/lean/IrDump.lean`) and compares.
fn check(files: &[&str]) {
    let (dir, lib) = lean_lib();
    let paths: Vec<PathBuf> = files.iter().map(|f| lib.join(f)).collect();
    let mut ours = String::new();
    for p in &paths {
        let m = if p.extension().is_some_and(|e| e == "ir") {
            slean_ir::load::read_ir_file(p)
        } else {
            slean_ir::load::read_olean(p)
        }
        .unwrap_or_else(|e| panic!("{}: {e}", p.display()));
        assert!(!m.decls.is_empty(), "{}: no IR", p.display());
        for d in &m.decls {
            ours.push_str(&format!("{d}\n"));
        }
    }
    let oracle = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/lean/IrDump.lean");
    let out = Command::new(dir.join("bin").join("lean"))
        .arg("--run")
        .arg(&oracle)
        .args(&paths)
        .output()
        .expect("run lean");
    assert!(
        out.status.success(),
        "lean failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let theirs = String::from_utf8(out.stdout).unwrap();
    if ours != theirs {
        let line = ours
            .lines()
            .zip(theirs.lines())
            .position(|(a, b)| a != b)
            .unwrap_or(ours.lines().count().min(theirs.lines().count()));
        panic!(
            "IR differs at line {}:\n  slean-ir: {:?}\n  lean:     {:?}",
            line + 1,
            ours.lines().nth(line),
            theirs.lines().nth(line)
        );
    }
}

#[test]
fn ir_files_match_lean() {
    check(&[
        "Init/Prelude.ir",
        "Init/Data/UInt/Basic.ir",
        "Init/Data/Repr.ir",
        "Std/Data/HashMap/Basic.ir",
        "Lean/Compiler/IR/Basic.ir",
        "Init/Data/Array/Basic.ir",
    ]);
}

#[test]
fn olean_files_match_lean() {
    check(&["Init/Prelude.olean", "Lean/Elab/Command.olean"]);
}
