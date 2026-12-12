//! The flat checker against Lean's own compiled `Std.Tactic.BVDecide.LRAT.check`: random checker
//! inputs (valid refutations, near misses, malformed proofs, numbers beyond 64 bits) run through
//! both, plus the reference model. Needs a Lean v4.36.0 `lean` (or slean's) in `SLEAN_SAT_LEAN`:
//! `SLEAN_SAT_LEAN=<lean> cargo test -p slean-sat --test lean_diff -- --ignored`
//! (`SLEAN_SAT_CASES`, default 100000, sets the number of cases).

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
#[ignore = "needs a Lean toolchain in SLEAN_SAT_LEAN"]
fn lrat_random_cases_match_lean() {
    let lean = std::env::var_os("SLEAN_SAT_LEAN").expect("SLEAN_SAT_LEAN=<lean binary>");
    let n: usize = std::env::var("SLEAN_SAT_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(100_000);
    let mut rng = Rng::new(0x1ea4_d1ff);
    let cases: Vec<Case> = (0..n).map(|_| random_case(&mut rng)).collect();
    let lean_says = lean_verdicts(&lean, &cases);
    let (mut yes, mut no, mut declined) = (0, 0, 0);
    for (c, &l) in cases.iter().zip(&lean_says) {
        assert_eq!(
            model::check(c),
            l,
            "the model disagrees with Lean on {c:#?}"
        );
        match c.encode() {
            Ok(p) => {
                assert_eq!(
                    slean_sat::lrat::check(&p).valid,
                    l,
                    "the flat checker disagrees with Lean on {c:#?}"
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
