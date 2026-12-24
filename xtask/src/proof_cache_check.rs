//! `cargo xtask proof-cache-check`: what the proof-term cache gives back is what was put in: Lake's own tests and Lean's
//! packages, with an empty cache and again with what the first pass stored.

use std::path::Path;

pub const USAGE: &str = "  proof-cache-check
      Lean's tests/lake and tests/pkg twice with one cache of proofs (spec 017 FR48), empty at first, every theorem stored:
      both passes must be right, and the second must find each proof that the first stored.
";

pub fn run_cmd(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    if let Some(a) = args.next() {
        return Err(format!("unknown argument {a}\n{USAGE}"));
    }
    println!("{}", check(&crate::util::repo_root())?);
    Ok(())
}

/// spec 004 FR6: the proof-term cache's parity at scale (spec 017 DEC-8): Lean's Lake and pkg tests run twice
/// with one fresh cache, cold then warm, each logging every theorem's outcome
/// (`SLEAN_LOG=proof-cache`). Either pass failing (a build output that differs included) fails
/// the check, and so does [`verdict`] on the two logs (perf-meta, Dec 14: a cached
/// body once recorded no info trees, and `.ilean` lost its references). A failing check keeps its
/// directory and names it.
fn check(root: &Path) -> Result<String, String> {
    let dir = std::env::temp_dir().join(format!("slean-proof-cache-check-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let slean = root.join("target/slean-toolchain/bin/lean");
    let slean = slean.to_string_lossy().to_string();
    let cache = format!("SLEAN_PROOF_CACHE={}", dir.join("cache").display());
    for pass in ["cold", "warm"] {
        let log = format!(
            "SLEAN_LOG=proof-cache={}",
            dir.join(format!("{pass}.log")).display()
        );
        let mut args = vec![
            "oracle",
            "lean-tests",
            "--slean",
            &slean,
            "--slean-env",
            &cache,
            "--slean-env",
            &log,
            "--slean-env",
            STORE_ALL,
            "--filter",
            "tests/lake",
            "--filter",
            "tests/pkg",
            "--strict",
            "--no-latest",
        ];
        if pass == "warm" {
            args.push("--rerun");
        }
        let xtask = std::env::current_exe().map_err(|e| e.to_string())?;
        let ended = std::process::Command::new(xtask)
            .args(&args)
            .current_dir(root)
            .status()
            .map_err(|e| format!("xtask oracle: {e}"))?;
        if !ended.success() {
            return Err(format!(
                "proof-cache check: the {pass} pass of Lake's and pkg's tests failed (its directory is kept: {})",
                dir.display()
            ));
        }
    }
    let read = |p: &str| std::fs::read_to_string(dir.join(p)).unwrap_or_default();
    let said = verdict(&read("cold.log"), &read("warm.log"))
        .map_err(|e| format!("{e} (its directory is kept: {})", dir.display()))?;
    let _ = std::fs::remove_dir_all(&dir);
    Ok(said)
}

/// The proof-cache check stores every theorem, however cheap its body (perf-meta, Dec 14: a store
/// threshold, `SLEAN_TUNE=proof-cache-min-ms`, 5 ms by default, would leave Lean's tiny test theorems
/// unstored and the warm pass with nothing to hit).
const STORE_ALL: &str = "SLEAN_TUNE=proof-cache-min-ms=0";

/// The verdict on a cold and a warm pass's proof-cache logs (`proof-cache <event> <decl> <µs>us` lines), by a theorem's name
/// and how often it's there, since names repeat across the tests' projects: every proof that the cold pass stored is hit when
/// warm. Where a `#guard_msgs` or an `#eval` below the theorem ran by the time that its body was elaborated, on
/// another thread, the cache isn't asked (`skip-full-info`, spec 017 FR48): that goes by how busy the machine is. Nor can a proof
/// be used in an environment that a program put together, which the kernel refuses whatever is to be checked in it
/// ([`REFUSED`], spec 014 FR98): Lean's tests/pkg/leanchecker makes one.
fn verdict(cold: &str, warm: &str) -> Result<String, String> {
    use std::collections::BTreeMap;
    let counts = |log: &str, event: &str| -> BTreeMap<String, usize> {
        let mut m = BTreeMap::new();
        for l in log.lines() {
            let mut w = l.split_whitespace();
            if w.next() == Some("proof-cache")
                && w.next() == Some(event)
                && let Some(d) = w.next()
            {
                *m.entry(d.to_string()).or_insert(0) += 1;
            }
        }
        m
    };
    let refused = |log: &str| -> String {
        let of = |l: &str| {
            let (_, rest) = l.split_once("proof-cache reject-kernel(")?;
            let (_, decl) = rest.split_once(REFUSED)?;
            Some(format!("proof-cache refused{decl}\n"))
        };
        log.lines().filter_map(of).collect()
    };
    let (stored, hit) = (counts(cold, "stored"), counts(warm, "hit"));
    let in_no_environment = counts(&refused(warm), "refused");
    let not_asked = counts(warm, "skip-full-info");
    let of = |m: &BTreeMap<String, usize>, d: &str| m.get(d).copied().unwrap_or(0);
    let without = |found: &dyn Fn(&str) -> usize| -> Vec<&str> {
        let all = stored.iter().filter(|(d, n)| found(d) < **n);
        all.map(|(d, _)| d.as_str()).collect()
    };
    let (all, hits): (usize, usize) = (stored.values().sum(), hit.values().sum());
    if hits == 0 {
        return Err(format!(
            "proof-cache check: the warm pass hit no stored proof ({all} stored cold)"
        ));
    }
    let missed = without(&|d| of(&hit, d) + of(&not_asked, d) + of(&in_no_environment, d));
    if !missed.is_empty() {
        return Err(format!(
            "proof-cache check: {} theorem(s) the cold pass stored missed when warm: {}",
            missed.len(),
            missed[..missed.len().min(10)].join(", ")
        ));
    }
    let mut said = format!(
        "proof-cache check: Lake's and pkg's tests pass cold and warm, {all} stored, {hits} hit, every stored theorem hit"
    );
    let beside = without(&|d| of(&hit, d));
    if !beside.is_empty() {
        let these = beside.join(", ");
        said.push_str(&format!(
            " but {these}, beside a command below or in an environment that the kernel refuses"
        ));
    }
    Ok(said)
}

/// The end of what the kernel says of an environment that has a constant it never took in.
const REFUSED: &str = "is in the environment, but the kernel never took it in)";

#[cfg(test)]
mod tests {
    /// spec 004 FR6: with `stored` events, every theorem the cold pass stored must hit when warm,
    /// per name and as often (positive control: all stored theorems hitting, plus a theorem stored
    /// only when warm, passes).
    #[test]
    fn every_stored_theorem_must_hit_when_warm() {
        let cold = "proof-cache stored A 0us\nproof-cache stored A 0us\nproof-cache stored B 0us\nproof-cache miss C 1us\n";
        let ok = super::verdict(
            cold,
            "proof-cache hit A 3us\nproof-cache hit-cost(lookup=1) A 1us\nproof-cache hit A 3us\nproof-cache hit B 2us\nproof-cache stored C 0us\n",
        )
        .unwrap();
        assert!(
            ok.contains("3 stored, 3 hit, every stored theorem hit"),
            "{ok}"
        );
        let e = super::verdict(cold, "proof-cache hit A 3us\nproof-cache hit B 2us\n").unwrap_err();
        assert!(
            e.contains("1 theorem(s) the cold pass stored missed when warm: A"),
            "{e}"
        );
    }

    /// spec 004 FR6: a theorem that the warm pass didn't ask for is no miss, and is named; and a warm pass that hits nothing
    /// fails.
    #[test]
    fn a_theorem_beside_a_command_that_reads_info_trees_is_no_miss() {
        assert_eq!(super::STORE_ALL, "SLEAN_TUNE=proof-cache-min-ms=0");
        let cold = "noise\nproof-cache stored A 0us\nproof-cache stored B 0us\n";
        let hit = "proof-cache hit A 3us\n";
        let ok = super::verdict(cold, &format!("{hit}proof-cache skip-full-info B 0us\n"));
        assert!(ok.unwrap().ends_with(
            " but B, beside a command below or in an environment that the kernel refuses"
        ));
        assert!(super::verdict(cold, &format!("{hit}proof-cache miss B 5us\n")).is_err());
        assert!(super::verdict(cold, "proof-cache skip-full-info A 0us\n").is_err());
    }

    /// spec 004 FR6: a proof that can't be used since the kernel refuses its whole environment is no miss; one that the kernel
    /// refuses for itself is.
    #[test]
    fn a_theorem_in_an_environment_that_is_refused_is_no_miss() {
        let cold = "proof-cache stored A 0us\nproof-cache stored B 0us\n";
        let warm =
            |why: &str| format!("proof-cache hit A 3us\nproof-cache reject-kernel({why}) B 5us\n");
        let never = "other: 'c' is in the environment, but the kernel never took it in";
        assert!(super::verdict(cold, &warm(never)).is_ok());
        assert!(super::verdict(cold, &warm("other: declaration type mismatch")).is_err());
        assert!(super::verdict(cold, &warm(&format!("{never} (deep)"))).is_err());
    }
}
