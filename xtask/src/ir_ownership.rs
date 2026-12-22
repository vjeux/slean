//! `cargo xtask oracle ir-ownership` (spec 048 FR3): runs the ownership checker
//!
//! (`proofs/ir-ownership/IrOwnership.lean`, built by stock Lean) on the IR slean lowers for `Init`, as
//! a library, as an executable and just in time, and on the IR of known bugs, which it must refuse.
//!
//! The checker is not proved: its "yes" is evidence, not a proof. A "no" is one instruction to look
//! at.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use crate::rt::run_capture;

/// Stock Lean's own wrappers that release an array and return an element of it, on the paths that
/// compile wrappers: the only functions of `Init` the checker refuses.
const EXPECTED: [&str; 3] = [
    "Array.get!InternalBorrowed._boxed",
    "Array.getInternalBorrowed._boxed",
    "Array.ugetBorrowed._boxed",
];

/// The IR of known bugs (`proofs/ir-ownership/<name>-before.dump`), the function each is in and what is
/// wrong with it: refused for another reason, the bug itself may be accepted.
///
/// The first four and `flag` are refused at the fault. `threads` is only refused: what was wrong is a flag of the
/// whole module (it had one thread, so the lowering skipped counts), not an instruction, and every
/// function of it that counts references gets the same answer. A lowering that skips a count again
/// has to write it down on the instruction. `flag` is written by hand: it asks whether an object is
/// shared, counts it once more and then changes it, which the checker once accepted.
const BUGS: [(&str, &str, &str); 6] = [
    ("chain", "a04", "is claimed to be unique, returned"),
    (
        "many",
        "f._slean_uniq",
        "is claimed to be unique, given to upd",
    ),
    ("turn", "f", "by a jump that ends the frame"),
    (
        "types",
        "mk",
        "is returned in registers laid out for others",
    ),
    ("threads", "par", "as if no other thread held any"),
    ("flag", "f", "is changed, and something else may hold it"),
];

/// How long each step may take.
const LIMIT: Duration = Duration::from_secs(300);

/// What the checker said of a file.
#[derive(Debug, PartialEq, Eq)]
struct Said {
    /// Functions read.
    read: usize,
    /// The functions refused, each with the reasons given.
    no: BTreeMap<String, String>,
    /// How many checks ended with neither yes nor no.
    unsupported: usize,
}

/// Reads the checker's output; an error when it could not read a line, or read none.
fn parse(out: &str) -> Result<Said, String> {
    if let Some(l) = out
        .lines()
        .find(|l| l.starts_with("UNREADABLE") || l.starts_with("MISREAD"))
    {
        return Err(format!("the checker could not read the dump: {l}"));
    }
    let total = out
        .lines()
        .find_map(|l| l.split_once(" functions read, "))
        .ok_or("the checker printed no total")?;
    let read: usize = total
        .0
        .trim()
        .parse()
        .map_err(|e| format!("{}: {e}", total.0))?;
    if read == 0 {
        return Err("the checker read no function".into());
    }
    let mut no: BTreeMap<String, String> = BTreeMap::new();
    for l in out.lines().filter_map(|l| l.strip_prefix("NO ")) {
        let Some((f, why)) = l.split_once(' ').and_then(|(_, l)| l.split_once(": ")) else {
            return Err(format!("a refusal without a reason: {l}"));
        };
        // (a function checked again as the callee of another says so after its name)
        let f = f.split(' ').next().unwrap_or(f);
        *no.entry(f.to_string()).or_default() += &format!("{why}\n");
    }
    let unsupported = out
        .lines()
        .filter_map(|l| l.trim().split_once(" unsupported: "))
        .filter_map(|(_, r)| r.split(' ').next()?.parse::<usize>().ok())
        .sum();
    Ok(Said {
        read,
        no,
        unsupported,
    })
}

/// Fails when what is refused on a path is not what is expected, either way.
fn as_expected(path: &str, said: &Said) -> Result<(), String> {
    let want: BTreeSet<String> = EXPECTED.iter().map(|s| s.to_string()).collect();
    // (the JIT compiles no declaration whose code is C's, these among them)
    let want = if path == "jit" { BTreeSet::new() } else { want };
    let refused: BTreeSet<String> = said.no.keys().cloned().collect();
    let new: Vec<_> = refused.difference(&want).cloned().collect();
    let gone: Vec<_> = want.difference(&refused).cloned().collect();
    if !new.is_empty() {
        return Err(format!("{path}: refused: {}", new.join(", ")));
    }
    if !gone.is_empty() {
        return Err(format!(
            "{path}: no longer refused, take them off the list: {}",
            gone.join(", ")
        ));
    }
    if said.unsupported > 0 {
        return Err(format!(
            "{path}: {} functions unsupported",
            said.unsupported
        ));
    }
    Ok(())
}

/// Builds the checker with stock Lean in `dir`.
fn build_checker(root: &Path, stock: &Path, dir: &Path) -> Result<PathBuf, String> {
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    std::fs::copy(
        root.join("proofs")
            .join("ir-ownership")
            .join("IrOwnership.lean"),
        dir.join("IrOwnership.lean"),
    )
    .map_err(|e| format!("IrOwnership.lean: {e}"))?;
    std::fs::write(
        dir.join("lakefile.toml"),
        "name = \"irownership\"\n\n[[lean_exe]]\nname = \"irownership\"\nroot = \"IrOwnership\"\n",
    )
    .map_err(|e| e.to_string())?;
    let bin = stock.join("bin");
    let mut cmd = Command::new(bin.join("lake"));
    let path = std::env::var("PATH").unwrap_or_default();
    cmd.args(["build", "irownership"])
        .current_dir(dir)
        .env("PATH", format!("{}:{path}", bin.display()))
        .env_remove("LEAN_SYSROOT")
        .env_remove("LEAN_PATH");
    let (code, out) = run_capture(cmd, &dir.join("build.log"), LIMIT, false)?;
    if code != 0 {
        return Err(format!("stock Lean did not build the checker:\n{out}"));
    }
    Ok(dir
        .join(".lake")
        .join("build")
        .join("bin")
        .join("irownership"))
}

/// The checker's answer on `dump`.
fn check(checker: &Path, dump: &Path, dir: &Path) -> Result<Said, String> {
    let mut cmd = Command::new(checker);
    cmd.arg(dump);
    let (code, out) = run_capture(cmd, &dir.join("check.log"), LIMIT, true)?;
    let said = parse(&out).map_err(|e| format!("{}: {e}", dump.display()))?;
    if code != 0 {
        return Err(format!("{}: the checker ended with {code}", dump.display()));
    }
    Ok(said)
}

/// An error when `dir` is a slean toolchain: slean prints the version and commit of the Lean it stands
/// for, and a checker it compiled would be judged by the compiler it checks.
fn refuse_slean(dir: &Path) -> Result<(), String> {
    if dir.join("lib").join("lean").join("core.slean").exists() {
        return Err(format!(
            "{}: a slean toolchain; the checker is built by stock Lean only",
            dir.display()
        ));
    }
    Ok(())
}

/// Runs the command with stock's toolchain `stock`.
pub fn run(stock: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    refuse_slean(stock)?;
    let root = crate::util::repo_root();
    let dir = std::env::temp_dir().join(format!("slean-ir-ownership-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let checker = build_checker(&root, stock, &dir)?;
    let mut red = Vec::new();
    // The known bugs first: a checker that accepts one says nothing about `Init`.
    for (bug, function, why) in BUGS {
        let file = |when: &str| {
            root.join("proofs")
                .join("ir-ownership")
                .join(format!("{bug}-{when}.dump"))
        };
        let before = check(&checker, &file("before"), &dir)?;
        if !before.no.get(function).is_some_and(|w| w.contains(why)) {
            red.push(format!(
                "known bug {bug}: {function} not refused because it `{why}`"
            ));
        }
        let after = check(&checker, &file("after"), &dir)?;
        if !after.no.is_empty() || after.unsupported > 0 {
            red.push(format!("{bug}, fixed: refused: {after:?}"));
        }
    }
    println!("ir-ownership: {} known bugs run", BUGS.len());
    let mut build = Command::new("cargo");
    build
        .args(["build", "--release", "-p", "slean-ir", "--bin", "slean-ir"])
        .current_dir(&root);
    let (code, out) = run_capture(
        build,
        &dir.join("cargo.log"),
        Duration::from_secs(1800),
        false,
    )?;
    if code != 0 {
        return Err(format!("building slean-ir failed:\n{out}"));
    }
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target"));
    for path in ["lib", "exe", "jit"] {
        let dump = dir.join(format!("{path}.dump"));
        let mut cmd = Command::new(target.join("release").join("slean-ir"));
        cmd.args(["lower", path, "Init"])
            .env("LEAN_SYSROOT", stock)
            .env("SLEAN_LOG", format!("ir-dump={}", dump.display()));
        let (code, out) = run_capture(cmd, &dir.join("lower.log"), LIMIT, false)?;
        if code != 0 {
            return Err(format!("{path}: slean-ir lower ended with {code}:\n{out}"));
        }
        if !dump.is_file() {
            return Err(format!("{path}: no IR was written (SLEAN_LOG=ir-dump)"));
        }
        let said = check(&checker, &dump, &dir)?;
        println!(
            "ir-ownership: {path}: {} functions read, {} refused as expected",
            said.read,
            said.no.len()
        );
        if let Err(e) = as_expected(path, &said) {
            red.push(e);
        }
    }
    if !red.is_empty() {
        return Err(format!(
            "ir-ownership: FAILED ({} kept): {}",
            dir.display(),
            red.join("; ")
        ));
    }
    let _ = std::fs::remove_dir_all(&dir);
    println!(
        "ir-ownership: OK in {:.0} s (the checker is not proved: evidence, not a proof)",
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn said(out: &str) -> Result<Said, String> {
        parse(out)
    }

    /// spec 048 FR3: a run that read nothing, or could not read a line, is an error, not a pass.
    #[test]
    fn a_run_that_checked_nothing_fails() {
        assert!(said("").is_err());
        assert!(said("0 functions read, 0 not; 0 checks\n").is_err());
        assert!(
            said("UNREADABLE line ends early: fn\n3 functions read, 1 not; 3 checks\n").is_err()
        );
        assert!(said("MISREAD f\n3 functions read, 0 not; 3 checks\n").is_err());
    }

    /// spec 048 FR3: the checker is never compiled by slean, whose `lean --version` is stock Lean's.
    #[test]
    fn a_slean_toolchain_does_not_build_the_checker() {
        let dir = std::env::temp_dir().join(format!("slean-iro-{}", std::process::id()));
        let lib = dir.join("lib").join("lean");
        std::fs::create_dir_all(&lib).unwrap();
        assert_eq!(refuse_slean(&dir), Ok(()));
        std::fs::write(lib.join("core.slean"), b"").unwrap();
        assert!(
            refuse_slean(&dir)
                .unwrap_err()
                .contains("a slean toolchain")
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 048 FR3: the functions refused must be the expected ones: one more fails, and so does
    /// one less, and anything unsupported.
    #[test]
    fn a_new_refusal_and_a_missing_one_both_fail() {
        let no = |names: &[&str]| -> String {
            names
                .iter()
                .map(|n| format!("NO lib {n}: why\n"))
                .collect::<String>()
                + "9 functions read, 0 not; 9 checks\n  lib no: 3 functions, 14 lines of IR\n"
        };
        let run = |path: &str, out: &str| as_expected(path, &said(out).unwrap());
        assert_eq!(run("lib", &no(&EXPECTED)), Ok(()));
        let more: Vec<&str> = EXPECTED.iter().copied().chain(["f"]).collect();
        assert!(run("lib", &no(&more)).unwrap_err().contains("refused: f"));
        assert!(
            run("lib", &no(&EXPECTED[1..]))
                .unwrap_err()
                .contains("no longer refused")
        );
        assert_eq!(run("jit", &no(&[])), Ok(()));
        assert!(run("jit", &no(&["f"])).is_err());
        // the reason is kept, for the known bugs
        assert_eq!(said(&no(&["g"])).unwrap().no["g"], "why\n");
        let unsupported = no(&EXPECTED) + "  lib unsupported: 2 functions, 7 lines of IR\n";
        assert!(
            run("lib", &unsupported)
                .unwrap_err()
                .contains("2 functions unsupported")
        );
    }
}
