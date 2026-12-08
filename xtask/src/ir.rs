//! `cargo xtask ir-tests`: Lean's interpreter tests, run with slean-ir's interpreter.

use std::path::PathBuf;
use std::process::Command;
use std::time::Duration;

use slean_ir::harness::{Outcome, Tools, run_pile};

pub const USAGE: &str =
    "  ir-tests --lean-src <lean4 checkout> [--pile compile] [--filter TEXT] [--jobs N] [--no-native] [--jit] [--verbose]
      Run the interpreted half of a Lean test pile (default tests/compile: each test's `main`
      under `lean --run`) with slean-ir instead of Lean's interpreter, against the expected
      outputs. Lean v4.36.0 elaborates the tests ($LEAN_SYSROOT or `lean --print-prefix`).
      --no-native interprets everything but externs and initializers (prefer_native false).
      --jit compiles each test's own functions with Cranelift before running them.
";

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut lean_src = None;
    let mut pile = "compile".to_string();
    let mut filter = None;
    let mut jobs = std::thread::available_parallelism().map_or(8, |n| n.get());
    let mut verbose = false;
    let mut no_native = false;
    let mut jit = false;
    while let Some(a) = args.next() {
        let mut val = || args.next().ok_or_else(|| format!("{a} needs a value"));
        match a.as_str() {
            "--lean-src" => lean_src = Some(PathBuf::from(val()?)),
            "--pile" => pile = val()?,
            "--filter" => filter = Some(val()?),
            "--jobs" => jobs = val()?.parse().map_err(|e| format!("--jobs: {e}"))?,
            "--verbose" => verbose = true,
            "--no-native" => no_native = true,
            "--jit" => jit = true,
            _ => return Err(format!("unknown argument {a}\n{USAGE}")),
        }
    }
    let lean_src = lean_src.ok_or_else(|| format!("--lean-src is required\n{USAGE}"))?;
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let st = Command::new(cargo)
        .args(["build", "--release", "-p", "slean-ir"])
        .current_dir(&root)
        .status()
        .map_err(|e| e.to_string())?;
    if !st.success() {
        return Err("building slean-ir failed".to_string());
    }
    let toolchain = slean_ir::abi::toolchain_dir()?;
    let tools = Tools {
        lean: toolchain.join("bin").join("lean"),
        slean_ir: root.join("target").join("release").join("slean-ir"),
        sysroot: toolchain.clone(),
        run_args: [no_native.then_some("--no-native"), jit.then_some("--jit")]
            .into_iter()
            .flatten()
            .map(str::to_string)
            .collect(),
        tmp: std::env::temp_dir().join(format!("slean-ir-tests-{}", std::process::id())),
        timeout: Duration::from_secs(300),
    };
    let dir = lean_src.join("tests").join(&pile);
    let results = run_pile(&dir, &tools, filter.as_deref(), jobs);
    let _ = std::fs::remove_dir_all(&tools.tmp);
    let (mut pass, mut not_interp, mut fail) = (0, 0, 0);
    for (name, o) in &results {
        match o {
            Outcome::Pass => {
                pass += 1;
                if verbose {
                    println!("PASS {name}");
                }
            }
            Outcome::NotInterpreted => not_interp += 1,
            Outcome::Fail(msg) => {
                fail += 1;
                let msg: String = msg.lines().take(40).collect::<Vec<_>>().join("\n    ");
                println!("FAIL {name}\n    {msg}");
            }
        }
    }
    println!(
        "tests/{pile}: {pass} passed, {fail} failed, {not_interp} not interpreted by Lean's suite ({} total)",
        results.len()
    );
    if fail > 0 {
        Err(format!("{fail} tests failed"))
    } else {
        Ok(())
    }
}
