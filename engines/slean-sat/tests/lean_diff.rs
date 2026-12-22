//! The flat checker against Lean's own compiled `Std.Tactic.BVDecide.LRAT.check`: random checker
//! inputs (valid refutations, near misses, malformed proofs, numbers beyond 64 bits) run through
<<<<<<< branch
//! both, plus the reference model. Runs Lean v4.37.0's `lean` (the branch's release) (`$LEAN_SYSROOT/bin/lean`, or
//! `SLEAN_SAT_LEAN`), and is skipped without one; `SLEAN_SAT_CASES=100000` runs more cases than
||||||| base
//! both, plus the reference model. Runs Lean v4.36.0's `lean` (`$LEAN_SYSROOT/bin/lean`, or
//! `SLEAN_SAT_LEAN`), and is skipped without one; `SLEAN_SAT_CASES=100000` runs more cases than
=======
//! both, plus the reference model. Runs Lean v4.36.0's `lean` (spec 004 FR71); `SLEAN_SAT_CASES=100000` runs more cases than
>>>>>>> main
//! the defaults, which are sized for CI.

mod common;

use slean_sat::lrat::model::{self, Case};
use slean_sat::lrat::random::random_case;
use slean_sat::rng::Rng;

/// Lean's verdicts on `cases`, from `tests/LratDiff.lean` run by `lean`.
fn lean_verdicts(lean: &std::ffi::OsStr, cases: &[Case]) -> Vec<bool> {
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
    verdicts
}

/// spec 028 FR1: the flat checker's verdict is Lean's on every input it encodes.
#[test]
fn lrat_random_cases_match_lean() {
    let Some(lean) = common::lean() else { return };
    let n = common::cases(1000);
    let mut rng = Rng::new(0x1ea4_d1ff);
    let cases: Vec<Case> = (0..n).map(|_| random_case(&mut rng)).collect();
    let lean_says = lean_verdicts(&lean, &cases);
    let (mut yes, mut no) = (0, 0);
    for (c, &l) in cases.iter().zip(&lean_says) {
        assert_eq!(
            model::check(c),
            l,
            "the model disagrees with Lean on {c:#?}"
        );
        match c.encode() {
            Ok(p) => {
                assert_eq!(
                    slean_sat::lrat::check(p).expect("a small problem").valid,
                    l,
                    "the flat checker disagrees with Lean on {c:#?}"
                );
                if l { yes += 1 } else { no += 1 }
            }
            Err(e) => panic!("no verdict on {c:#?}: {e:?}"),
        }
    }
    eprintln!("{n} cases: Lean valid {yes}, invalid {no}");
    assert!(yes > n / 10 && no > n / 10);
}

/// spec 028 FR2: `slean_sat::lrat::parse` accepts exactly the inputs Lean's own
/// `LRAT.parseLRATProof` accepts, with the same actions, on random bytes near both formats.
#[test]
fn lrat_parser_matches_lean() {
    use slean_sat::lrat::format::Recorder;
    use slean_sat::lrat::random::random_proof_bytes;
    let Some(lean) = common::lean() else { return };
    let n = common::cases(1000);
    let mut rng = Rng::new(0x9a45_e5ed);
    let inputs: Vec<Vec<u8>> = (0..n).map(|_| random_proof_bytes(&mut rng)).collect();
    let dir = std::env::temp_dir().join(format!("slean-sat-parse-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("inputs.bin");
    let mut framed = Vec::new();
    for i in &inputs {
        framed.extend_from_slice(&(i.len() as u32).to_le_bytes());
        framed.extend_from_slice(i);
    }
    std::fs::write(&file, framed).unwrap();
    let driver = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/LratParseDiff.lean");
    let out = std::process::Command::new(&lean)
        .arg("--run")
        .arg(&driver)
        .arg(&file)
        .output()
        .expect("run lean");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "lean failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8(out.stdout).unwrap();
    let blocks: Vec<&str> = text.split("=\n").collect();
    assert_eq!(blocks.len(), inputs.len() + 1, "one block per input");
    let (mut accepted, mut rejected) = (0, 0);
    for (input, lean_says) in inputs.iter().zip(&blocks) {
        let mut r = Recorder::default();
        match slean_sat::lrat::parse(input, &mut r) {
            Ok(()) => {
                assert_eq!(
                    r.0,
                    *lean_says,
                    "parse differs on {:?}",
                    String::from_utf8_lossy(input)
                );
                accepted += 1;
            }
            Err(e) => {
                assert_eq!(
                    *lean_says,
                    "E\n",
                    "slean-sat rejects ({e:?}) what Lean accepts: {:?}",
                    String::from_utf8_lossy(input)
                );
                rejected += 1;
            }
        }
    }
    eprintln!("{n} inputs: both accept {accepted}, both reject {rejected}");
    assert!(accepted > n / 10 && rejected > n / 10);
}

/// Runs a framed-input driver (`tests/<driver>`) on `inputs` and returns its output blocks, one
/// per input (each ends before its `=` line).
fn lean_blocks(lean: &std::ffi::OsStr, driver: &str, inputs: &[Vec<u8>]) -> Vec<String> {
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
        .output()
        .expect("run lean");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "lean failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8(out.stdout).unwrap();
    let mut blocks: Vec<String> = text.split("=\n").map(String::from).collect();
    assert_eq!(blocks.pop().as_deref(), Some(""), "output ends with `=`");
    assert_eq!(blocks.len(), inputs.len(), "one block per input");
    blocks
}

/// spec 028 FR4: on every proof `IdProof::trim` takes (consecutive ids, hints naming earlier
/// clauses), parse + trim + print gives exactly the text of Lean's `lratProofToString (trim
/// proof)`; random solver-like proofs, mutated, in both formats. (Lean's side takes 10 to 25 ms a
/// proof, hence the smaller default.)
#[test]
fn lrat_trim_matches_lean() {
    use slean_sat::lrat::format::{to_binary, to_text};
    use slean_sat::lrat::random::dense;
    use slean_sat::lrat::{IdProof, parse};
    let Some(lean) = common::lean() else { return };
    let n = common::cases(60);
    let mut rng = Rng::new(0x7417_d1ff);
    let mut inputs: Vec<Vec<u8>> = Vec::new();
    for _ in 0..n {
        let proof = dense(&random_case(&mut rng));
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
    let blocks = lean_blocks(&lean, "LratTrimDiff.lean", &inputs);
    let (mut fast, mut fallback, mut untrimmed) = (0, 0, 0);
    for (input, lean_says) in inputs.iter().zip(&blocks) {
        let (lean_plain, lean_trimmed) = lean_says
            .split_once("~\n")
            .unwrap_or((lean_says.as_str(), lean_says.as_str()));
        // Without trimming, the certificate is the parsed proof printed back.
        if let Some(c) = slean_sat::lrat::cert_of_lrat(input, false) {
            assert_eq!(
                c.text,
                lean_plain,
                "print differs on {:?}",
                String::from_utf8_lossy(input)
            );
            untrimmed += 1;
        }
        let mut p = IdProof::default();
        let trimmed = parse(input, &mut p).ok().and_then(|()| p.trim());
        match trimmed {
            Some(t) => {
                assert_eq!(
                    t.to_text(),
                    lean_trimmed,
                    "trim differs on {:?}",
                    String::from_utf8_lossy(input)
                );
                // The certificate path writes the same text as trimming emits it.
                let c = slean_sat::lrat::cert_of_lrat(input, true).expect("trimmable");
                assert_eq!(c.text, lean_trimmed, "trim_text differs");
                assert_eq!((c.before, c.after), (p.len(), t.len()));
                fast += 1;
            }
            None => fallback += 1,
        }
    }
    eprintln!(
        "{} proofs: printed like Lean {untrimmed}; trimmed like Lean {fast}, left to Lean {fallback}",
        inputs.len()
    );
    assert!(fast > inputs.len() / 2);
}
