//! `cargo xtask oracle ir-ownership` (spec 048 FR3, FR4, FR6): the checks of slean's IR.
//!
//! The first checker (`proofs/ir-ownership/IrOwnership.lean`, built by stock Lean) reads the IR slean
//! lowers for `Init`, as a library, as an executable and just in time, and the IR of known bugs, which
//! it must refuse. It is not proved: its "yes" is evidence. A "no" is one instruction to look at.
//!
//! The other three are proved (`proofs/ir-ownership/Own/`), and slean has them in Rust: here the two
//! versions must say the same, down to the certificate, of every function of `Init`, and of copies
//! damaged on purpose of those whose cells it reuses and of those whose loops it unpacks.

use rayon::prelude::*;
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
/// shared, counts it once more and then changes it, which the checker once accepted. The two `cell`s are
/// what the reuse of cells (spec 048 FR5) must not do: write into a cell of another layout but the same
/// size, and into one nobody asked whether it is shared.
const BUGS: [(&str, &str, &str); 8] = [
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
    (
        "cell-layout",
        "String.Pos.Raw.utf8SetAux",
        "a cell laid out for List.cons, is reused for",
    ),
    (
        "cell-shared",
        "f",
        "is changed, and something else may hold it",
    ),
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

/// The programs built from `proofs/ir-ownership`.
struct Checkers {
    /// The first checker, not proved.
    unproved: PathBuf,
    /// Slean's checks compared with the proved ones.
    tie: PathBuf,
}

/// How many theorems the proofs end in, each printed with the axioms it rests on.
const THEOREMS: usize = 5;

/// Copies the project's sources from `from` to `to`, refusing a proof that is none.
fn copy_sources(from: &Path, to: &Path) -> Result<(), String> {
    let error = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    std::fs::create_dir_all(to).map_err(|e| error(to, e))?;
    for f in std::fs::read_dir(from).map_err(|e| error(from, e))? {
        let f = f.map_err(|e| error(from, e))?.path();
        let to = to.join(f.file_name().unwrap_or_default());
        if f.is_dir() {
            copy_sources(&f, &to)?;
        } else if f.extension().is_some_and(|e| e == "lean" || e == "toml") {
            let text = std::fs::read_to_string(&f).map_err(|e| error(&f, e))?;
            if f.extension().is_some_and(|e| e == "lean") {
                crate::proof_check::check_source_clean(&text)
                    .map_err(|e| format!("{}: {e}", f.display()))?;
            }
            std::fs::write(&to, text).map_err(|e| error(&to, e))?;
        }
    }
    Ok(())
}

/// Builds the checkers and their proofs with stock Lean in `dir`.
fn build_checkers(root: &Path, stock: &Path, dir: &Path) -> Result<Checkers, String> {
    copy_sources(&root.join("proofs").join("ir-ownership"), dir)?;
    let bin = stock.join("bin");
    let mut cmd = Command::new(bin.join("lake"));
    let path = std::env::var("PATH").unwrap_or_default();
    cmd.arg("build")
        .current_dir(dir)
        .env("PATH", format!("{}:{path}", bin.display()))
        .env_remove("LEAN_SYSROOT")
        .env_remove("LEAN_PATH");
    let (code, out) = run_capture(cmd, &dir.join("build.log"), LIMIT, false)?;
    if code != 0 {
        return Err(format!("stock Lean did not build the checkers:\n{out}"));
    }
    let proved = crate::proof_check::check_axioms_output(&out)?;
    if proved != THEOREMS {
        return Err(format!(
            "{proved} theorems with their axioms, not {THEOREMS}:\n{out}"
        ));
    }
    let bin = dir.join(".lake").join("build").join("bin");
    Ok(Checkers {
        unproved: bin.join("irownership"),
        tie: bin.join("tie"),
    })
}

/// What `tie` counted.
#[derive(Debug, Default, PartialEq, Eq)]
struct Tied {
    functions: usize,
    /// Those slean's first check, and the proved one, say yes to.
    yes: usize,
    /// How often the second check was asked, and how often both checks said yes.
    asked: usize,
    both: usize,
    /// How often the loops' check was asked, and how often it said yes.
    loops: usize,
    loops_yes: usize,
}

impl std::iter::Sum for Tied {
    fn sum<I: Iterator<Item = Tied>>(each: I) -> Tied {
        each.fold(Tied::default(), |a, b| Tied {
            functions: a.functions + b.functions,
            yes: a.yes + b.yes,
            asked: a.asked + b.asked,
            both: a.both + b.both,
            loops: a.loops + b.loops,
            loops_yes: a.loops_yes + b.loops_yes,
        })
    }
}

/// Reads `tie`'s output: an error when the two versions differ on anything, or nothing was compared.
fn tied(out: &str) -> Result<Tied, String> {
    let numbers = |start: &str| -> Option<Vec<usize>> {
        let l = out.lines().find(|l| l.contains(start))?;
        let words = l.split(|c: char| !c.is_ascii_digit());
        Some(words.filter_map(|w| w.parse().ok()).collect())
    };
    let differ = || {
        let shown = out.lines().filter(|l| l.contains("DIFFERENT"));
        shown.collect::<Vec<_>>().join("; ")
    };
    let first = numbers(" functions: ");
    let Some(&[functions, yes, _, _, different]) = first.as_deref() else {
        return Err(format!("no comparison:\n{out}"));
    };
    // (none in a file without damaged copies)
    let second = numbers("second check: ").unwrap_or_else(|| vec![0; 4]);
    let &[asked, _, both, different2] = second.as_slice() else {
        return Err(format!("no comparison of the second check:\n{out}"));
    };
    let third = numbers("loop check: ").unwrap_or_else(|| vec![0; 5]);
    let &[loops, loops_yes, _, _, different3] = third.as_slice() else {
        return Err(format!("no comparison of the loops' check:\n{out}"));
    };
    if different + different2 + different3 > 0 {
        return Err(format!(
            "slean's checks and the proved ones differ on {different} functions, the second on {different2}, \
             the loops' on {different3}: {}",
            differ()
        ));
    }
    Ok(Tied {
        functions,
        yes,
        asked,
        both,
        loops,
        loops_yes,
    })
}

/// Compares what slean's checks say in `file` with what the proved ones do, a part of the file on each of
/// [`PARTS`] processes.
fn tie(checkers: &Checkers, file: &Path, dir: &Path) -> Result<Tied, String> {
    let failed = |e: String| format!("{}: {e}", file.display());
    let text = std::fs::read_to_string(file).map_err(|e| failed(e.to_string()))?;
    let one = |(k, part): (usize, &str)| -> Result<Tied, String> {
        let at = dir.join(format!("tie-{k}"));
        std::fs::write(&at, part).map_err(|e| e.to_string())?;
        let mut cmd = Command::new(&checkers.tie);
        cmd.arg(&at);
        let (code, out) = run_capture(cmd, &at.with_extension("log"), LIMIT, true)?;
        let t = tied(&out)?;
        match code {
            0 => Ok(t),
            _ => Err(format!("the comparison ended with {code}")),
        }
    };
    let each = parts(&text).into_par_iter().enumerate().map(one);
    let all = each.collect::<Result<Vec<Tied>, String>>();
    compared(all.map_err(failed)?).map_err(failed)
}

/// The parts of a file together: an error when no function of any was accepted.
fn compared(parts: Vec<Tied>) -> Result<Tied, String> {
    let all: Tied = parts.into_iter().sum();
    match all.yes {
        0 => Err("no function was accepted: nothing was compared".into()),
        _ => Ok(all),
    }
}

/// How many parts a file is compared in.
const PARTS: usize = 12;

/// `text`, slean's log of functions and damaged copies, in at most [`PARTS`] parts of about one size. One starts
/// at a function that says nothing of those before it: `was` in a log of damaged copies.
fn parts(text: &str) -> Vec<&str> {
    let start = if text.starts_with("was ") {
        "\nwas "
    } else {
        "\nfn "
    };
    let size = text.len() / PARTS + 1;
    let mut parts = Vec::new();
    let mut rest = text;
    while rest.len() > size {
        let near = rest.floor_char_boundary(size);
        let Some(at) = rest[near..].find(start) else {
            break;
        };
        let (part, others) = rest.split_at(near + at + 1);
        parts.push(part);
        rest = others;
    }
    parts.push(rest);
    parts
}

/// The fewest functions of `Init` in which a new object is written into a cell it frees (17 when this was
/// written): below it, the pass no longer applies where it did.
const REUSES: usize = 12;

/// The fewest functions of `Init` whose loop is unpacked (15 when this was written).
const LOOPS: usize = 12;

/// Whether slean changed enough functions of `Init` (`damage` has a `waits ` for the damaged copies of each that
/// reuses a cell, and `says nothing: yes` for each whose loop is unpacked), and the comparison of the checks on
/// the damaged copies of those, which must refuse most.
fn passes_as_expected(damage: &Path, t: Result<Tied, String>) -> Result<String, String> {
    let text = std::fs::read_to_string(damage)
        .map_err(|e| format!("no function was changed: {}: {e}", damage.display()))?;
    let count = |start: &str| text.lines().filter(|l| l.starts_with(start)).count();
    let unpacked = count("says nothing: yes");
    // (each `was ` of a loop is followed by what its copy is for)
    let changed = count("was ") - count("shapes ");
    let t = t?;
    if changed < REUSES || unpacked < LOOPS {
        return Err(format!(
            "{changed} functions reuse a cell and {unpacked} unpack a loop, {REUSES} and {LOOPS} at least expected"
        ));
    }
    if t.loops_yes < unpacked || t.loops_yes * 4 > t.loops {
        return Err(format!(
            "{unpacked} functions unpack a loop, and of {t:?} damaged copies the wrong number is accepted"
        ));
    }
    if t.asked != t.functions || t.both < changed || t.both * 4 > t.asked {
        return Err(format!(
            "{changed} functions reuse a cell, and of {t:?} damaged copies the wrong number is accepted"
        ));
    }
    Ok(format!(
        "{changed} functions reuse a cell and {unpacked} unpack a loop; the two versions of the checks agree on \
         {} and {} damaged copies, {} and {} accepted",
        t.asked, t.loops, t.both, t.loops_yes
    ))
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
    let checkers = build_checkers(&root, stock, &dir)?;
    let checker = checkers.unproved.clone();
    println!(
        "ir-ownership: the proofs hold, on Lean's three axioms ({:.0} s)",
        t0.elapsed().as_secs_f64()
    );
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
    // (the passes that the proved checks watch are an executable's, spec 048 FR6)
    for (name, path) in [("lib", "lib"), ("exe", "exe"), ("jit", "jit")] {
        let dump = dir.join(format!("{name}.dump"));
        let damage = dir.join(format!("{name}.damage"));
        let mut cmd = Command::new(target.join("release").join("slean-ir"));
        let mut log = format!("ir-dump={}", dump.display());
        if path == "exe" {
            log += &format!(",ir-damage={}", damage.display());
        }
        cmd.args(["lower", path, "Init"])
            .env("LEAN_SYSROOT", stock)
            .env("SLEAN_LOG", log);
        let (code, out) = run_capture(cmd, &dir.join("lower.log"), LIMIT, false)?;
        if code != 0 {
            return Err(format!("{name}: slean-ir lower ended with {code}:\n{out}"));
        }
        if !dump.is_file() {
            return Err(format!("{name}: no IR was written (SLEAN_LOG=ir-dump)"));
        }
        let said = check(&checker, &dump, &dir)?;
        println!(
            "ir-ownership: {name}: {} functions read, {} refused as expected",
            said.read,
            said.no.len()
        );
        if let Err(e) = as_expected(path, &said) {
            red.push(format!("{name}: {e}"));
        }
        match tie(&checkers, &dump, &dir) {
            Ok(t) => println!(
                "ir-ownership: {name}: slean's checker says what the proved one does of {} functions, yes to {}",
                t.functions, t.yes
            ),
            Err(e) => red.push(e),
        }
        if path == "exe" {
            match passes_as_expected(&damage, tie(&checkers, &damage, &dir)) {
                Ok(told) => println!("ir-ownership: {told}"),
                Err(e) => red.push(e),
            }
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
        "ir-ownership: OK in {:.0} s (the first checker is not proved: evidence, not a proof)",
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

    /// spec 048 FR4, FR6: one difference between slean's checks and the proved ones fails, whichever check it
    /// is in, and so does a comparison of nothing, or a pass that stopped applying.
    #[test]
    fn a_difference_from_the_proved_checks_fails() {
        let out = |differ: usize, differ2: usize, differ3: usize| {
            format!(
                "90 functions: 60 yes, 20 no, 10 not in the proof; {differ} differ\n\
                 second check: 90 asked, 16 yes, 15 with a yes of both; {differ2} differ\n\
                 loop check: 80 asked, 14 yes, 3 refused by slean alone, 2 earlier; {differ3} differ\n"
            )
        };
        let all = tied(&out(0, 0, 0)).unwrap();
        assert_eq!(
            (all.functions, all.yes, all.asked, all.both),
            (90, 60, 90, 15)
        );
        assert_eq!((all.loops, all.loops_yes), (80, 14));
        assert!(tied(&out(1, 0, 0)).unwrap_err().contains("on 1 functions"));
        assert!(tied(&out(0, 2, 0)).unwrap_err().contains("the second on 2"));
        assert!(tied(&out(0, 0, 3)).unwrap_err().contains("the loops' on 3"));
        assert!(tied("").is_err());
        let nothing = "0 functions: 0 yes, 0 no, 0 not in the proof; 0 differ\n";
        let parts = |some: &str| compared(vec![tied(nothing).unwrap(), tied(some).unwrap()]);
        assert!(parts(nothing).unwrap_err().contains("nothing was compared"));
        assert_eq!(parts(&out(0, 0, 0)).unwrap(), all);

        let file = std::env::temp_dir().join(format!("slean-iro-damage-{}", std::process::id()));
        let expected = |changed: usize, unpacked: usize, t: Result<Tied, String>| {
            let text = "was fn f\nfn f\n".repeat(changed)
                + &"was fn g\nshapes 0\nalone\nloop fn g\nsays nothing: yes\n".repeat(unpacked);
            std::fs::write(&file, text).unwrap();
            passes_as_expected(&file, t)
        };
        let agree = || tied(&out(0, 0, 0));
        assert!(expected(REUSES, LOOPS, agree()).is_ok());
        assert!(expected(REUSES - 1, LOOPS, agree()).is_err());
        assert!(expected(REUSES, LOOPS - 1, agree()).is_err());
        assert!(expected(REUSES, LOOPS, tied(&out(1, 0, 0))).is_err());
        // a check that accepts everything, or not even what the pass made
        for (both, loops_yes) in [(90, 14), (3, 14), (15, 80), (15, 3)] {
            let accepts = Tied {
                both,
                loops_yes,
                ..agree().unwrap()
            };
            assert!(expected(REUSES, LOOPS, Ok(accepts)).is_err());
        }
        let _ = std::fs::remove_file(&file);
    }

    /// spec 048 FR3: the checker is never compiled by slean, whose `lean --version` is stock Lean's.
    /// spec 048 FR4: a log is compared whole when it is compared in parts.
    #[test]
    fn a_log_in_parts_is_the_whole_log() {
        for (one, start) in [
            ("fn f of é\nown yes\n", "fn "),
            ("was fn f\nshapes 0\nfn g\nown yes\nsame yes\n", "was "),
        ] {
            for n in [1, 5, 1000] {
                let text = one.repeat(n);
                let parts = super::parts(&text);
                assert_eq!(parts.concat(), text);
                assert!(parts.iter().all(|p| p.starts_with(start)));
                assert!(parts.len() <= super::PARTS && (n < 1000 || parts.len() > 6));
            }
        }
    }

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
