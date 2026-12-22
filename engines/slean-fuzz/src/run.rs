//! The harness: a target run on every seed, the seeds' truncations, then mutations of the seeds,
//! the same inputs on every run of a target (each case's input depends only on the target's name
//! and the case's number, [`input`]). A case whose target panics fails the run with its number and
//! saves its input; an abort or an out-of-memory kill cannot be caught, so the number of the case
//! running is kept in `<temp>/slean-fuzz/<name>.case` beforehand, and [`input`] gives its input
//! back.

use crate::mutate::{Rng, cuts, hash, mutate};
use crate::targets::Outcome;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;

/// What a run did.
#[derive(Debug, Default, Clone)]
pub struct Report {
    /// The inputs run.
    pub cases: usize,
    /// The seeds accepted (every one should be: a seed the target refuses tests nothing past the
    /// check refusing it).
    pub seeds_accepted: usize,
    /// The mutated or truncated inputs accepted, and refused.
    pub accepted: usize,
    pub refused: usize,
}

/// The directory of saved inputs.
pub fn dir() -> PathBuf {
    std::env::temp_dir().join("slean-fuzz")
}

/// What case `case` of a run of `name` over `seeds` feeds the target: the seeds first, then each
/// seed cut at [`cuts`]'s lengths, then mutations.
pub fn input(name: &str, seeds: &[Vec<u8>], case: usize) -> Vec<u8> {
    if case < seeds.len() {
        return seeds[case].clone();
    }
    let mut k = case - seeds.len();
    for s in seeds {
        let c = cuts(s.len());
        if k < c.len() {
            return s[..c[k]].to_vec();
        }
        k -= c.len();
    }
    let mut rng = Rng::new(hash(name) ^ (case as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let s = &seeds[rng.below(seeds.len())];
    mutate(&mut rng, s)
}

/// The number of cases before the mutations: the seeds and their truncations.
pub fn fixed_cases(seeds: &[Vec<u8>]) -> usize {
    seeds.len() + seeds.iter().map(|s| cuts(s.len()).len()).sum::<usize>()
}

/// Runs `target` on the seeds, their truncations and `mutations` mutations. Panics, naming the
/// case and where its input was saved, when the target panics.
pub fn run(
    name: &str,
    seeds: &[Vec<u8>],
    mutations: usize,
    mut target: impl FnMut(&[u8]) -> Outcome,
) -> Report {
    assert!(!seeds.is_empty(), "{name}: no seeds");
    let d = dir();
    let _ = std::fs::create_dir_all(&d);
    let marker = d.join(format!("{name}.case"));
    let total = fixed_cases(seeds) + mutations;
    let mut r = Report::default();
    for case in 0..total {
        let bytes = input(name, seeds, case);
        let _ = std::fs::write(&marker, case.to_string());
        match catch_unwind(AssertUnwindSafe(|| target(&bytes))) {
            Ok(o) => {
                if case < seeds.len() {
                    r.seeds_accepted += (o == Outcome::Accepted) as usize;
                } else if o == Outcome::Accepted {
                    r.accepted += 1;
                } else {
                    r.refused += 1;
                }
            }
            Err(e) => {
                let msg = e
                    .downcast_ref::<String>()
                    .map(String::as_str)
                    .or_else(|| e.downcast_ref::<&str>().copied())
                    .unwrap_or("(no message)");
                let saved = d.join(format!("{name}.{case}.bin"));
                let _ = std::fs::write(&saved, &bytes);
                panic!(
                    "{name}: case {case} ({} bytes) panicked: {msg}; its input is in {}",
                    bytes.len(),
                    saved.display()
                );
            }
        }
        r.cases += 1;
    }
    let _ = std::fs::remove_file(&marker);
    r
}
