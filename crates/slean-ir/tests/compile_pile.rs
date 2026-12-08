//! Lean's interpreter tests (a copy of part of `tests/compile`, see `tests/compile/README.md`)
//! with slean-ir's interpreter.

use std::path::PathBuf;
use std::time::Duration;

use slean_ir::harness::{Outcome, Tools, run_pile};

#[test]
fn compile_pile() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/compile");
    let tools = Tools {
        lean: sysroot.join("bin").join("lean"),
        slean_ir: PathBuf::from(env!("CARGO_BIN_EXE_slean-ir")),
        sysroot,
        tmp: std::env::temp_dir().join(format!("slean-ir-compile-pile-{}", std::process::id())),
        timeout: Duration::from_secs(300),
    };
    let jobs = std::thread::available_parallelism().map_or(4, |n| n.get());
    let results = run_pile(&dir, &tools, None, jobs);
    let _ = std::fs::remove_dir_all(&tools.tmp);
    assert!(results.len() >= 30, "found only {} tests", results.len());
    let failures: Vec<String> = results
        .iter()
        .filter_map(|(name, o)| match o {
            Outcome::Fail(msg) => Some(format!("{name}: {msg}")),
            _ => None,
        })
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
