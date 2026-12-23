//! The flat checker against Lean's own compiled `Std.Tactic.BVDecide.LRAT.check`: random checker
//! inputs (valid refutations, near misses, malformed proofs, numbers beyond 64 bits) run through
//! both, plus the reference model. Runs Lean v4.33.1's `lean` (`$LEAN_SYSROOT/bin/lean`, or
//! `SLEAN_SAT_LEAN`), and is skipped without one; `SLEAN_SAT_CASES=100000` runs more cases than
//! the defaults, which are sized for CI.

mod common;

use slean_base::random::Random;
use slean_sat::lrat::Reject;
use slean_sat::lrat::model::{self, Case};
use slean_sat::lrat::random::random_case;

/// Lean's verdicts on `cases`, from `tests/LratDiff.lean` run by `lean`, and the number of
/// `index out of bounds` panics it printed.
fn lean_verdicts(lean: &std::ffi::OsStr, cases: &[Case]) -> (Vec<bool>, usize) {
    let dir = std::env::temp_dir().join(format!("slean-sat-lean-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let input = dir.join("cases.txt");
    let mut text = String::new();
    for c in cases {
        c.to_lines(&mut text);
    }
    std::fs::write(&input, text).unwrap();
    let driver = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/LratDiff.lean");
    let out = std::process::Command::new(lean)
        .arg("--run")
        .arg(&driver)
        .arg(&input)
        .env("LEAN_BACKTRACE", "0")
        .output()
        .expect("run lean");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "lean failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let line = String::from_utf8(out.stdout).unwrap();
    let verdicts: Vec<bool> = line.trim().chars().map(|c| c == '1').collect();
    assert_eq!(verdicts.len(), cases.len(), "one verdict per case");
    let panics = String::from_utf8_lossy(&out.stderr)
        .matches("index out of bounds")
        .count();
    (verdicts, panics)
}

/// spec 028 FR1, FR3: the flat checker's verdict is Lean's on every input it encodes, and its
/// deletions past the clauses are as many as Lean's `index out of bounds` panics.
#[test]
fn lrat_random_cases_match_lean() {
    let Some(lean) = common::lean() else { return };
    let n = common::cases(1000);
    let mut rng = Random::new(0x1ea4_d1ff);
    let cases: Vec<Case> = (0..n).map(|_| random_case(&mut rng)).collect();
    let (lean_says, lean_panics) = lean_verdicts(&lean, &cases);
    let deletes: u64 = cases
        .iter()
        .map(|c| model::check_counting(c).out_of_bounds_deletes)
        .sum();
    assert_eq!(deletes as usize, lean_panics, "deletions past the clauses");
    assert!(deletes > 0, "the cases delete past the clauses");
    let (mut yes, mut no, mut declined) = (0, 0, 0);
    for (c, &l) in cases.iter().zip(&lean_says) {
        assert_eq!(
            model::check(c),
            l,
            "the model disagrees with Lean on {c:#?}"
        );
        match c.encode() {
            Ok(p) => {
                let v = slean_sat::lrat::check(&p);
                assert_eq!(v.valid, l, "the flat checker disagrees with Lean on {c:#?}");
                assert_eq!(
                    v.out_of_bounds_deletes,
                    model::check_counting(c).out_of_bounds_deletes,
                    "the flat checker's deletions past the clauses on {c:#?}"
                );
                if l { yes += 1 } else { no += 1 }
            }
            Err(_) => declined += 1,
        }
    }
    eprintln!(
        "{n} cases: Lean valid {yes}, invalid {no}; declined by the flat encoding {declined}"
    );
    assert!(yes > n / 10 && no > n / 10);
}

/// Runs a framed-input driver (`tests/<driver>`) on `inputs` and returns its output blocks, one
/// per input (each ends before its `=` line), and how often it panicked.
fn lean_blocks(lean: &std::ffi::OsStr, driver: &str, inputs: &[Vec<u8>]) -> (Vec<String>, usize) {
    let dir = std::env::temp_dir().join(format!("slean-sat-{driver}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("inputs.bin");
    let mut framed = Vec::new();
    for i in inputs {
        framed.extend_from_slice(&(i.len() as u32).to_le_bytes());
        framed.extend_from_slice(i);
    }
    std::fs::write(&file, framed).unwrap();
    let driver = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join(driver);
    let out = std::process::Command::new(lean)
        .arg("--run")
        .arg(&driver)
        .arg(&file)
        .env("LEAN_BACKTRACE", "0")
        .output()
        .expect("run lean");
    let _ = std::fs::remove_dir_all(&dir);
    let told = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "lean failed: {told}");
    let text = String::from_utf8(out.stdout).unwrap();
    let mut blocks: Vec<String> = text.split("=\n").map(String::from).collect();
    assert_eq!(blocks.pop().as_deref(), Some(""), "output ends with `=`");
    assert_eq!(blocks.len(), inputs.len(), "one block per input");
    let panics = told.lines().filter(|l| {
        [
            "index out of bounds",
            "value is none",
            "assertion violation",
        ]
        .iter()
        .any(|w| l.contains(w))
    });
    (blocks, panics.count())
}

/// spec 028 FR2: `slean_sat::lrat::parse` accepts exactly the inputs Lean's own
/// `LRAT.parseLRATProof` accepts, with the same actions, and rejects the others with the same
/// error, on random bytes near both formats.
#[test]
fn lrat_parser_matches_lean() {
    use slean_sat::lrat::format::Recorder;
    use slean_sat::lrat::random::random_proof_bytes;
    let Some(lean) = common::lean() else { return };
    let n = common::cases(1000);
    let mut rng = Random::new(0x9a45_e5ed);
    let inputs: Vec<Vec<u8>> = (0..n).map(|_| random_proof_bytes(&mut rng)).collect();
    let (blocks, _) = lean_blocks(&lean, "LratParseDiff.lean", &inputs);
    let (mut accepted, mut rejected) = (0, 0);
    for (input, lean_says) in inputs.iter().zip(&blocks) {
        let mut r = Recorder::default();
        let says = match slean_sat::lrat::parse(input, &mut r) {
            Ok(_) => {
                accepted += 1;
                r.0
            }
            Err(Reject::Lean(e)) => {
                rejected += 1;
                format!("E {e}\n")
            }
            Err(e) => panic!("{e:?}"),
        };
        let input = String::from_utf8_lossy(input);
        assert_eq!(says, *lean_says, "parse differs on {input:?}");
    }
    eprintln!("{n} inputs: both accept {accepted}, both reject {rejected}");
    assert!(accepted > n / 10 && rejected > n / 10);
}

/// spec 028 FR4: parse + trim + print gives exactly the text of Lean's `lratProofToString (trim
/// proof)`, and without trimming that of `lratProofToString proof`; `lratProofToBinary proof` is the
/// same bytes; and Lean's code panics as often. Random solver-like proofs, mutated, in both formats,
/// and proofs that no solver writes, whose ids have gaps, repeat or go down, and whose hints name no
/// step.
#[test]
fn lrat_trim_matches_lean() {
    use slean_sat::lrat::format::{to_binary, to_text};
    use slean_sat::lrat::random::{dense, odd};
    use slean_sat::lrat::{Binary, Proof, Text};
    let Some(lean) = common::lean() else { return };
    let n = common::cases(500);
    let mut rng = Random::new(0x7417_d1ff);
    let mut inputs: Vec<Vec<u8>> = Vec::new();
    for i in 0..2 * n {
        let proof = match i % 2 {
            0 => dense(&random_case(&mut rng)),
            _ => odd(&mut rng),
        };
        let small = proof.iter().all(|a| {
            format!("{a:?}")
                .split(|c: char| !c.is_ascii_digit())
                .filter(|d| !d.is_empty())
                .all(|d| d.parse::<u128>().is_ok_and(|v| v < 1 << 31))
        });
        inputs.push(if small && rng.chance(1, 2) {
            to_binary(&proof)
        } else {
            to_text(&proof).into_bytes()
        });
    }
    let (blocks, lean_panics) = lean_blocks(&lean, "LratTrimDiff.lean", &inputs);
    let (mut trimmed, mut failed, mut panics) = (0, 0, 0);
    for (input, lean_says) in inputs.iter().zip(&blocks) {
        let says = match Proof::parse(input) {
            Err(_) => "P\n".to_string(),
            Ok(p) => {
                let (mut text, mut after) = (Text::default(), Text::default());
                p.each(&mut text).unwrap();
                let after = match p.trim(&mut after, &mut |_| panics += 1) {
                    Ok(_) => after.into_string(),
                    Err(Reject::Lean(e)) => format!("T {e}\n"),
                    Err(e) => panic!("{e:?}"),
                };
                match after.starts_with('T') {
                    true => failed += 1,
                    false => trimmed += 1,
                }
                let mut binary = Binary::default();
                p.each(&mut binary).unwrap();
                panics += binary.failed;
                format!("{}~\n{after}~\n{:?}\n", text.into_string(), binary.bytes)
            }
        };
        let input = String::from_utf8_lossy(input);
        assert_eq!(says, *lean_says, "differs on {input:?}");
    }
    eprintln!(
        "{} proofs: trimmed as Lean trims them {trimmed}, refused as Lean does {failed}, {panics} panics",
        inputs.len()
    );
    assert_eq!(panics, lean_panics);
    assert!(trimmed > inputs.len() / 2 && panics > inputs.len() / 4);
}
