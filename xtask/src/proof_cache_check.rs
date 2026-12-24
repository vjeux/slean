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

/// The verdict on a cold and a warm pass's proof-cache logs (`proof-cache <event> <decl> <µs>us`
/// lines; `pend` is a body stored once the linters pass): the warm pass must hit at least once.
/// Per theorem name (names repeat across the tests' projects), a warm miss beyond the cold pass's
/// unstored ones (its misses less its stores) is a stored proof that wasn't reused: reported by
/// name, as a cache-effectiveness finding, not a parity failure (Dec 14: `ex1`, `ex2`, stored with
/// `ext-changed`/`mod-uses` events, missed and were stored again when warm).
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
    // With the store's decisions logged (`stored`), the check is exact: each theorem the cold pass
    // stored hits when warm, per name and as often (perf-meta, Dec 14: "stored cold, missed warm"
    // shouldn't happen; the reverse can).
    let cold_stored = counts(cold, "stored");
    if !cold_stored.is_empty() {
        let warm_hits = counts(warm, "hit");
        let missed: Vec<&str> = cold_stored
            .iter()
            .filter(|(d, n)| warm_hits.get(*d).copied().unwrap_or(0) < **n)
            .map(|(d, _)| d.as_str())
            .collect();
        let (stored, hits): (usize, usize) = (cold_stored.values().sum(), warm_hits.values().sum());
        if !missed.is_empty() {
            return Err(format!(
                "proof-cache check: {} theorem(s) the cold pass stored missed when warm: {}",
                missed.len(),
                missed
                    .iter()
                    .take(10)
                    .copied()
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        return Ok(format!(
            "proof-cache check: Lake's and pkg's tests pass cold and warm, {stored} stored, {hits} hit, every stored theorem hit"
        ));
    }
    let (cold_miss, cold_pend) = (counts(cold, "miss"), counts(cold, "pend"));
    let warm_miss = counts(warm, "miss");
    let hits: usize = counts(warm, "hit").values().sum();
    let stored: usize = cold_pend.values().sum();
    if hits == 0 {
        return Err(format!(
            "proof-cache check: the warm pass hit no stored proof ({stored} stored cold)"
        ));
    }
    let unreused: Vec<&str> = warm_miss
        .iter()
        .filter(|(d, n)| {
            let unstored = cold_miss
                .get(*d)
                .copied()
                .unwrap_or(0)
                .saturating_sub(cold_pend.get(*d).copied().unwrap_or(0));
            **n > unstored
        })
        .map(|(d, _)| d.as_str())
        .collect();
    let mut line = format!(
        "proof-cache check: Lake's and pkg's tests pass cold and warm, {stored} stored, {hits} hit"
    );
    if !unreused.is_empty() {
        line.push_str(&format!(
            "; {} stored theorem(s) missed when warm: {}",
            unreused.len(),
            unreused
                .iter()
                .take(10)
                .copied()
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    Ok(line)
}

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

    /// spec 004 FR6: the warm pass must hit; a theorem name missing when warm more often than the
    /// cold pass left it unstored is named (positive control: a name whose warm misses are the
    /// cold pass's unstored ones, as with repeated names, is not; other lines are ignored).
    #[test]
    fn a_warm_pass_must_hit_what_the_cold_pass_stored() {
        assert_eq!(super::STORE_ALL, "SLEAN_TUNE=proof-cache-min-ms=0");
        let cold = "proof-cache miss A 1us\nproof-cache pend A 10us\nproof-cache miss B 1us\nproof-cache pend B 12us\nproof-cache miss C 1us\nproof-cache skip-mvar-sorry C 1us\n";
        let ok = super::verdict(
            cold,
            "noise\nproof-cache hit A 3us\nproof-cache hit B 2us\nproof-cache miss C 1us\n",
        )
        .unwrap();
        assert!(
            ok.contains("2 stored, 2 hit") && !ok.contains("missed"),
            "{ok}"
        );
        let r = super::verdict(cold, "proof-cache hit A 3us\nproof-cache miss B 5us\n").unwrap();
        assert!(r.contains("1 stored theorem(s) missed when warm: B"), "{r}");
        assert!(super::verdict(cold, "proof-cache miss C 1us\n").is_err());
    }
}
