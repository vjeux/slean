//! `cargo xtask oracle registers` (spec 048 FR11, FR12): the check of the registers that a function's variables were given.
//!
//! The check is proved (`proofs/registers/Registers.lean`, built here by stock Lean) and slean has it in Rust. Here slean compiles `Init` for
//! each platform that has a release, and just in time with both of Cranelift's allocators, and writes down each function as the allocator
//! left it and copies with a fault planted, each with what paths taken at random say of it. The check has to say yes to what was compiled
//! and no to each copy that such a path went astray in, and Rust's answer has to be the proved one's on all of them.

use rayon::prelude::*;
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use crate::rt::run_capture;

/// What is compiled: a name, how (`slean-ir lower`), and the platform of an object file (`None`: this one's).
const RUNS: [(&str, &str, Option<&str>); 6] = [
    ("Linux x86-64", "exe", Some("x86_64-unknown-linux-gnu")),
    ("Linux ARM64", "exe", Some("aarch64-unknown-linux-gnu")),
    ("macOS ARM64", "exe", Some("aarch64-apple-darwin")),
    ("Windows x86-64", "exe", Some("x86_64-pc-windows-gnu")),
    ("just in time", "jit", None),
    ("just in time, quick", "quick", None),
];

/// How many theorems the proof ends in, each printed with the axioms it rests on.
const THEOREMS: usize = 2;

const LIMIT: Duration = Duration::from_secs(600);

/// How many parts a log is compared in.
const PARTS: usize = 12;

/// What a log says of the functions as compiled, and of the copies with each kind of fault.
#[derive(Debug, Default, PartialEq, Eq)]
struct Counted {
    /// The functions as they were compiled.
    compiled: usize,
    /// Of the copies: how many of a kind a path went astray in, each refused.
    refused: BTreeMap<String, usize>,
}

/// Counts the lines of a log, each into one of `parts` too; an error at a function that was compiled and isn't right, and at a copy that a
/// path went astray in and the check let through.
fn count(log: impl BufRead, parts: &mut [impl Write]) -> Result<Counted, String> {
    let mut c = Counted::default();
    for (n, l) in log.lines().enumerate() {
        let l = l.map_err(|e| e.to_string())?;
        let mut words = l.splitn(4, ' ');
        let mut word = || words.next().ok_or(format!("line {n}: {}", l.len()));
        match (word()?, word()?, word()?) {
            ("none", "right", "yes") => c.compiled += 1,
            ("none", judge, says) => {
                return Err(format!(
                    "line {n}: compiled, but {judge}, and the check says {says}"
                ));
            }
            (kind, "stray", "yes") => {
                return Err(format!(
                    "line {n}: a fault ({kind}) that the check lets through"
                ));
            }
            (kind, "stray", _) => *c.refused.entry(kind.to_string()).or_default() += 1,
            (_, "right", _) => {}
            (kind, judge, _) => return Err(format!("line {n}: {kind} {judge}")),
        }
        let k = n % parts.len();
        writeln!(parts[k], "{l}").map_err(|e| e.to_string())?;
    }
    match c.compiled {
        0 => Err("no function was compiled: nothing was checked".into()),
        _ => Ok(c),
    }
}

/// How many functions the proved check was asked about by what `tie` printed; an error where it says something else than slean's.
fn agreed(out: &str) -> Result<usize, String> {
    let numbers = |l: &str| -> Vec<usize> {
        l.split(|c: char| !c.is_ascii_digit())
            .filter_map(|w| w.parse().ok())
            .collect()
    };
    let last = out
        .lines()
        .find(|l| l.contains(" functions: "))
        .map(numbers);
    match last.as_deref() {
        Some(&[asked, _, 0]) => Ok(asked),
        _ => Err(format!("slean's check and the proved one: {out}")),
    }
}

/// The kinds of faults that must be in each run and be refused. (An instruction that works in the register of what it reads: x86-64's have
/// that, the few of ARM64 that `Init` needs are other ones.)
const FAULTS: [&str; 7] = [
    "dropped",
    "turned",
    "swapped",
    "elsewhere",
    "later",
    "over",
    "slot",
];

fn has_faults(name: &str, c: &Counted) -> Result<(), String> {
    let none = FAULTS
        .iter()
        .chain(name.contains("x86").then_some(&"apart"))
        .find(|k| !c.refused.contains_key(**k));
    none.map_or(Ok(()), |k| {
        Err(format!(
            "no copy with the fault `{k}` went astray: the test tests less than it says"
        ))
    })
}

/// Runs the command with stock's toolchain `stock`.
pub fn run(stock: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    slean_test_env::is_stock(stock)?;
    let root = crate::util::repo_root();
    let dir = std::env::temp_dir().join(format!("slean-registers-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let out =
        crate::ir_ownership::build_proofs(&root.join("proofs").join("registers"), stock, &dir)?;
    let proved = crate::proof_check::check_axioms_output(&out)?;
    if proved != THEOREMS {
        return Err(format!(
            "{proved} theorems with their axioms, not {THEOREMS}:\n{out}"
        ));
    }
    println!(
        "registers: the proof holds, on Lean's three axioms ({:.0} s)",
        t0.elapsed().as_secs_f64()
    );
    let tie = dir.join(".lake").join("build").join("bin").join("tie");
    // (a build of its own: no other knows every platform's processor)
    let target = root.join("target").join("registers");
    let mut build = Command::new("cargo");
    let what = [
        "build",
        "--release",
        "-p",
        "slean-ir",
        "--bin",
        "slean-ir",
        "--features",
        "every-platform",
        "--target-dir",
    ];
    build.args(what).arg(&target).current_dir(&root);
    let (code, said) = run_capture(
        build,
        &dir.join("cargo.log"),
        Duration::from_secs(1800),
        false,
    )?;
    if code != 0 {
        return Err(format!("building slean-ir failed:\n{said}"));
    }
    let slean_ir = target.join("release").join("slean-ir");
    for (name, how, platform) in RUNS {
        let log = dir.join("registers.log");
        let _ = std::fs::remove_file(&log);
        let mut cmd = Command::new(&slean_ir);
        cmd.args(["lower", how, "Init"])
            .env("LEAN_SYSROOT", stock)
            .env("SLEAN_LOG", format!("registers={}", log.display()));
        cmd.env_remove(slean_base::env::SLEAN_INTERNAL_OBJECTS_FOR.name);
        if let Some(p) = platform {
            cmd.env(slean_base::env::SLEAN_INTERNAL_OBJECTS_FOR.name, p);
        }
        let failed = |e: String| format!("registers: {name}: FAILED ({} kept): {e}", dir.display());
        let (code, said) = run_capture(cmd, &dir.join("lower.log"), LIMIT, false)?;
        if code != 0 {
            return Err(failed(format!("slean-ir lower ended with {code}:\n{said}")));
        }
        let file = |k: usize| dir.join(format!("part-{k}"));
        let made = (0..PARTS).map(|k| std::fs::File::create(file(k)).map(BufWriter::new));
        let mut parts = made
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| e.to_string())?;
        let read =
            std::fs::File::open(&log).map_err(|e| failed(format!("{}: {e}", log.display())))?;
        let counted = count(BufReader::new(read), &mut parts).map_err(failed)?;
        drop(parts);
        has_faults(name, &counted).map_err(failed)?;
        let one = |k: usize| -> Result<usize, String> {
            let mut cmd = Command::new(&tie);
            cmd.arg(file(k));
            let log: PathBuf = file(k).with_extension("log");
            let (_, said) = run_capture(cmd, &log, LIMIT, true)?;
            agreed(&said)
        };
        let asked = (0..PARTS)
            .into_par_iter()
            .map(one)
            .collect::<Result<Vec<_>, _>>();
        let asked: usize = asked.map_err(failed)?.iter().sum();
        println!(
            "registers: {name}: {} functions right; {} copies that go wrong refused; the proved check says the same of {asked}",
            counted.compiled,
            counted.refused.values().sum::<usize>()
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
    println!("registers: OK in {:.0} s", t0.elapsed().as_secs_f64());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 048 FR12: the comparison fails at a function that was compiled wrong, at a fault that the check lets through, at an answer other
    /// than the proved check's, and where nothing was checked or a kind of fault isn't there.
    #[test]
    fn what_the_check_of_registers_lets_through_fails() {
        let of = |log: &str| count(log.as_bytes(), &mut [Vec::new(), Vec::new()]);
        let every: String = FAULTS
            .iter()
            .map(|k| format!("{k} stray no 1 2\n"))
            .collect();
        let right =
            "none right yes 1 2\ndropped right yes 1\nturned right no 1\nlater stray unread\n";
        let c = of(right).unwrap();
        assert_eq!((c.compiled, c.refused.len()), (1, 1));
        assert!(
            has_faults("Linux ARM64", &c)
                .unwrap_err()
                .contains("dropped")
        );
        assert!(has_faults("Linux ARM64", &of(&(right.to_string() + &every)).unwrap()).is_ok());
        let x86 = has_faults("Linux x86-64", &of(&(right.to_string() + &every)).unwrap());
        assert!(x86.unwrap_err().contains("apart"));
        for wrong in [
            "",
            "none stray yes 1\n",
            "none right no 1\n",
            "none right yes 1\nslot stray yes 1\n",
            "none right\n",
        ] {
            assert!(of(wrong).is_err(), "{wrong}");
        }
        assert_eq!(agreed("DIFFERENT\n7 functions: 5 yes; 0 differ\n"), Ok(7));
        assert!(agreed("7 functions: 5 yes; 1 differ\n").is_err());
        assert!(agreed("unreadable: 3 numbers left\n").is_err());
        assert!(agreed("").is_err());
    }
}
