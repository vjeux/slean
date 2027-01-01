//! `cargo xtask oracle registers` (spec 048 FR11 to FR16, FR19, FR20, FR23, FR24): the checks that slean makes of code it has finished,
//! beside the proved ones: of the registers that a function's variables were given, of the moves between them that were left out, of the
//! slots of its frame that are one, of the choices that were written into it without a branch, and of the tests of numbers that were left
//! out. And where a function begins in an object is held to what was compiled ([`places`]).
//!
//! Each check is proved (`proofs/registers`, `proofs/choices`, `proofs/known`, built here by stock Lean) and slean has it in Rust. Here slean compiles `Init`,
//! for each platform that has a release or just in time, and writes down each function that a check is about, and copies with a fault
//! planted, each with what runs at random say of it. The check has to say yes to what was compiled and no to each copy that such a run went
//! astray in, and Rust's answer has to be the proved one's on all of them.

use rayon::prelude::*;
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use crate::rt::run_capture;

mod places;

/// A proof, and the checks in it that slean has in Rust.
struct Proof {
    /// Its directory in `proofs`.
    dir: &'static str,
    /// How many theorems it ends in, each printed with the axioms it rests on.
    theorems: usize,
    checks: &'static [Checked],
}

/// What is compiled: a name, how (`slean-ir lower`), and the platform of an object file (`None`: this one's).
type Run = (&'static str, &'static str, Option<&'static str>);

struct Checked {
    /// The area of `SLEAN_LOG` that has its functions, which the proof's `tie` is given first.
    area: &'static str,
    runs: &'static [Run],
    /// The kinds of faults that must be in each run and be refused; those of an x86-64 processor's.
    faults: (&'static [&'static str], &'static [&'static str]),
}

const LINUX: Run = ("Linux x86-64", "exe", Some("x86_64-unknown-linux-gnu"));
const LINUX_ARM: Run = ("Linux ARM64", "exe", Some("aarch64-unknown-linux-gnu"));
const IN_TIME: Run = ("just in time", "jit", None);
const QUICK: Run = ("just in time, quick", "quick", None);

const REGISTERS: Checked = Checked {
    area: "registers",
    runs: &[
        LINUX,
        LINUX_ARM,
        ("macOS ARM64", "exe", Some("aarch64-apple-darwin")),
        ("Windows x86-64", "exe", Some("x86_64-pc-windows-gnu")),
        IN_TIME,
        QUICK,
    ],
    // (an instruction that works in the register of what it reads: x86-64's have that, the few of ARM64 that `Init` needs are other ones)
    faults: (
        &[
            "dropped",
            "turned",
            "swapped",
            "elsewhere",
            "later",
            "over",
            "slot",
        ],
        &["apart"],
    ),
};

const MOVES: Checked = Checked {
    area: "moves",
    runs: &[LINUX, LINUX_ARM, IN_TIME],
    faults: (&["goes", "stored", "taken", "believed"], &[]),
};

const SLOTS: Checked = Checked {
    area: "frame-slots",
    runs: &[LINUX, LINUX_ARM, IN_TIME, QUICK],
    faults: (&["one", "step", "believed"], &[]),
};

const CHOICES: Checked = Checked {
    area: "choices",
    runs: &[LINUX, LINUX_ARM, IN_TIME],
    faults: (
        &[
            "swapped",
            "condition",
            "chosen",
            "dropped",
            "read",
            "early",
            "given",
            "elsewhere",
            "written",
        ],
        &[],
    ),
};

const KNOWN: Checked = Checked {
    area: "known",
    runs: &[LINUX, LINUX_ARM, IN_TIME],
    faults: (
        &[
            "way",
            "read",
            "dropped",
            "written",
            "given",
            "elsewhere",
            "chosen",
            "asked",
            "order",
            "narrow",
        ],
        &[],
    ),
};

const PROOFS: [Proof; 3] = [
    Proof {
        dir: "registers",
        theorems: 9,
        checks: &[REGISTERS, MOVES, SLOTS],
    },
    Proof {
        dir: "choices",
        theorems: 2,
        checks: &[CHOICES],
    },
    Proof {
        dir: "known",
        theorems: 3,
        checks: &[KNOWN],
    },
];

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

fn has_faults(check: &Checked, run: &str, c: &Counted) -> Result<(), String> {
    let (any, x86) = check.faults;
    let of = any.iter().chain(x86.iter().filter(|_| run.contains("x86")));
    let none = { of }.find(|k| !c.refused.contains_key(**k));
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
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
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
    let slean_ir = &target.join("release").join("slean-ir");
    let built = t0.elapsed().as_secs_f64();
    let proofs = PROOFS.par_iter();
    let proofs = proofs.map(|p| p.build(stock, &root, &dir.join(p.dir)));
    let proofs: Vec<String> = proofs.collect::<Result<_, _>>()?;
    println!("slean-ir: built ({built:.0} s)\n{}", proofs.join("\n"));
    // (each compiles `Init` on one processor, for one platform and one check: one after the other they were six minutes, and a landing has five)
    let mut jobs: Vec<Job> = Vec::new();
    for (name, platform) in places::RUNS {
        let dir = dir.join(format!("places-{platform}"));
        jobs.push(Box::new(move || {
            places::run(name, platform, stock, slean_ir, &dir)
        }));
    }
    for proof in &PROOFS {
        for check in proof.checks {
            for &of in check.runs {
                let dir = dir.join(proof.dir);
                jobs.push(Box::new(move || check.run(of, stock, slean_ir, &dir)));
            }
        }
    }
    let said: Vec<String> = (jobs.par_iter())
        .map(|job| timed(job))
        .collect::<Result<_, _>>()?;
    println!("{}", said.join("\n"));
    let _ = std::fs::remove_dir_all(&dir);
    println!("registers: OK in {:.0} s", t0.elapsed().as_secs_f64());
    Ok(())
}

/// One thing of those that are asked side by side, in a directory of its own, which says what it found.
type Job<'a> = Box<dyn Fn() -> Result<String, String> + Send + Sync + 'a>;

/// What `job` says, and how long it took beside the others.
fn timed(job: &Job) -> Result<String, String> {
    let t0 = Instant::now();
    Ok(format!("{} ({:.0} s)", job()?, t0.elapsed().as_secs_f64()))
}

impl Proof {
    /// Builds the proved checks in the directory `dir` by stock Lean, with their proofs.
    fn build(&self, stock: &Path, root: &Path, dir: &Path) -> Result<String, String> {
        let t0 = Instant::now();
        let proof = self.dir;
        let out = crate::ir_ownership::build_proofs(&root.join("proofs").join(proof), stock, dir)?;
        let proved = crate::proof_check::check_axioms_output(&out)?;
        if proved != self.theorems {
            let all = self.theorems;
            return Err(format!(
                "{proof}: {proved} theorems with their axioms, not {all}:\n{out}"
            ));
        }
        Ok(format!(
            "{proof}: the proof holds, on Lean's three axioms ({:.0} s)",
            t0.elapsed().as_secs_f64()
        ))
    }
}

impl Checked {
    /// Holds the check of `slean_ir` to the proved one, which its proof built in the directory `proof`, for one platform.
    fn run(&self, of: Run, stock: &Path, slean_ir: &Path, proof: &Path) -> Result<String, String> {
        let (check, (name, how, platform)) = (self.area, of);
        // (`SLEAN_LOG` has commas between its areas, so no name with one)
        let dir = proof.join(format!("{check}-{how}-{}", platform.unwrap_or("here")));
        let failed = |e: String| format!("{check}: {name}: FAILED ({} kept): {e}", dir.display());
        std::fs::create_dir_all(&dir).map_err(|e| failed(e.to_string()))?;
        let log = dir.join("functions.log");
        let mut cmd = Command::new(slean_ir);
        cmd.args(["lower", how, "Init"])
            .env("LEAN_SYSROOT", stock)
            .env("SLEAN_LOG", format!("{check}={}", log.display()));
        cmd.env_remove(slean_base::env::SLEAN_INTERNAL_OBJECTS_FOR.name);
        if let Some(p) = platform {
            cmd.env(slean_base::env::SLEAN_INTERNAL_OBJECTS_FOR.name, p);
        }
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
        has_faults(self, name, &counted).map_err(failed)?;
        let tie = proof.join(".lake").join("build").join("bin").join("tie");
        let one = |k: usize| -> Result<usize, String> {
            let mut cmd = Command::new(&tie);
            cmd.arg(check).arg(file(k));
            let log: PathBuf = file(k).with_extension("log");
            let (_, said) = run_capture(cmd, &log, LIMIT, true)?;
            agreed(&said)
        };
        let asked = (0..PARTS)
            .into_par_iter()
            .map(one)
            .collect::<Result<Vec<_>, _>>();
        let asked: usize = asked.map_err(failed)?.iter().sum();
        // (the logs of all of them are some GiB)
        let _ = std::fs::remove_dir_all(&dir);
        Ok(format!(
            "{check}: {name}: {} functions right; {} copies that go wrong refused; the proved check says the same of {asked}",
            counted.compiled,
            counted.refused.values().sum::<usize>()
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 048 FR12, FR14, FR16: the comparison fails at a function that was compiled wrong, at a fault that the check lets through, at an answer other
    /// than the proved check's, and where nothing was checked or a kind of fault isn't there.
    #[test]
    fn what_the_check_of_registers_lets_through_fails() {
        let of = |log: &str| count(log.as_bytes(), &mut [Vec::new(), Vec::new()]);
        let every: String = (REGISTERS.faults.0.iter())
            .map(|k| format!("{k} stray no 1 2\n"))
            .collect();
        let right =
            "none right yes 1 2\ndropped right yes 1\nturned right no 1\nlater stray unread\n";
        let c = of(right).unwrap();
        assert_eq!((c.compiled, c.refused.len()), (1, 1));
        assert!(
            has_faults(&REGISTERS, "Linux ARM64", &c)
                .unwrap_err()
                .contains("dropped")
        );
        let c = of(&(right.to_string() + &every)).unwrap();
        assert!(has_faults(&REGISTERS, "Linux ARM64", &c).is_ok());
        let x86 = has_faults(&REGISTERS, "Linux x86-64", &c);
        assert!(x86.unwrap_err().contains("apart"));
        assert!(has_faults(&CHOICES, "just in time", &c).is_err());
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
