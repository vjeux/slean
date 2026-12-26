//! spec 040 FR100: random declarations and questions for the kernel (`cargo xtask oracle kernel-fuzz`),
//! each given to stock Lean's kernel and to slean's, which must answer alike: the verdict, what an
//! accepted declaration adds, and what a rejection's exception holds. Lean files make them (tests/kernel-fuzz/), a case
//! from its number alone, so that a number names one declaration on every machine.

use rayon::prelude::*;
use std::collections::BTreeMap;
use std::path::Path;
use std::time::{Duration, Instant};

use slean_oracle::toolchain::users_command;

/// What is generated: its name, the file that makes it, and what the file is asked for
/// (`KERNEL_FUZZ_<option>=1`).
pub(crate) struct Family {
    pub(crate) name: &'static str,
    pub(crate) file: &'static str,
    options: &'static [&'static str],
}

pub(crate) const FAMILIES: &[Family] = &[
    Family {
        name: "arithmetic",
        file: "arithmetic.lean",
        options: &[],
    },
    Family {
        name: "equations",
        file: "equations.lean",
        options: &[],
    },
    Family {
        name: "equations with a piece that does not fit",
        file: "equations.lean",
        options: &["BAD"],
    },
    Family {
        name: "equations, each checked twice",
        file: "equations.lean",
        options: &["REPEAT"],
    },
    Family {
        name: "declarations of every kind",
        file: "equations.lean",
        options: &["DECLS"],
    },
    Family {
        name: "questions",
        file: "equations.lean",
        options: &["ASK"],
    },
    Family {
        name: "questions with a piece that does not fit",
        file: "equations.lean",
        options: &["ASK", "BAD"],
    },
    Family {
        name: "questions in an odd context",
        file: "equations.lean",
        options: &["ASK", "ODD"],
    },
    Family {
        name: "questions about terms whose parts do not fit",
        file: "shapes.lean",
        options: &[],
    },
    Family {
        name: "long terms",
        file: "long.lean",
        options: &[],
    },
    Family {
        name: "inductive types",
        file: "inductive.lean",
        options: &[],
    },
    Family {
        name: "inductive types with something Lean refuses",
        file: "inductive.lean",
        options: &["ODD"],
    },
    Family {
        name: "proofs",
        file: "proofs.lean",
        options: &[],
    },
    Family {
        name: "variables of binders",
        file: "variables.lean",
        options: &[],
    },
    Family {
        name: "histories of one check",
        file: "history.lean",
        options: &[],
    },
    Family {
        name: "rules met rarely",
        file: "rare.lean",
        options: &[],
    },
];

/// How many cases of each family a run makes when it is not told.
const CASES: usize = 1000;
/// The cases one `lean` is given.
pub(crate) const CHUNK: u64 = 250;
/// Past it a `lean` that has not answered its cases is taken to never answer.
const LIMIT: Duration = Duration::from_secs(900);
/// The cases of one family shown when the two sides differ.
const SHOWN: usize = 5;

/// The answers of `lean` to the `count` cases of `family` from `first` on, by number. `broken`: one more
/// variable of its environment, and how long that `lean` may take instead of [`LIMIT`].
pub(crate) fn answers(
    lean: &Path,
    file: &Path,
    family: &Family,
    first: u64,
    count: u64,
    cache: &Path,
    broken: Option<(&str, String, Duration)>,
) -> Result<BTreeMap<u64, String>, String> {
    let mut cmd = users_command(lean);
    cmd.arg(file)
        .env("KERNEL_FUZZ_SEED", first.to_string())
        .env("KERNEL_FUZZ_COUNT", count.to_string())
        // Each case is checked, whatever an earlier run of the same cases found.
        .env("XDG_CACHE_HOME", cache)
        .env("SLEAN_PROOF_CACHE", "0");
    for o in family.options {
        cmd.env(format!("KERNEL_FUZZ_{o}"), "1");
    }
    let mut limit = LIMIT;
    if let Some((name, value, may_take)) = broken {
        cmd.env(name, value);
        limit = may_take;
    }
    let out = crate::ide_smoke::output_within(cmd, limit)
        .map_err(|e| format!("{}, cases {first} on: {e}", family.name))?;
    Ok(by_case(&String::from_utf8_lossy(&out.stdout)))
}

/// The answers a generator printed, by number: a line `<case>: <answer>` each, and a second one where a
/// case checked twice got two verdicts.
fn by_case(out: &str) -> BTreeMap<u64, String> {
    let mut found: BTreeMap<u64, String> = BTreeMap::new();
    for l in out.lines() {
        if let Some((n, answer)) = l.split_once(": ")
            && let Ok(n) = n.parse()
        {
            let a = found.entry(n).or_default();
            if !a.is_empty() {
                a.push_str("; ");
            }
            a.push_str(answer.trim_end());
        }
    }
    found
}

/// Where the two sides differ on the cases `from..to`: the case, stock Lean's answer and slean's. A side
/// that printed nothing for a case (it crashed) has no answer.
pub(crate) fn differences(
    cases: std::ops::Range<u64>,
    stock: &BTreeMap<u64, String>,
    slean: &BTreeMap<u64, String>,
) -> Vec<(u64, String, String)> {
    let of = |m: &BTreeMap<u64, String>, n: u64| {
        m.get(&n).cloned().unwrap_or_else(|| "no answer".into())
    };
    cases
        .map(|n| (n, of(stock, n), of(slean, n)))
        .filter(|(_, a, b)| a != b || a == "no answer")
        .collect()
}

/// A case that both kernels refuse and whose exceptions differ, which is known: its family, its number, and both answers whole.
const KNOWN: &[(&str, u64, &str, &str)] = &[
    // Difference-Approved: coordinator, Dec 26 2026. The type of the function that the exception holds has other names of bound variables. 1.19.0
    // answers the same. (Stock Lean's are hygienic and carry the module's name: its answer is the one from the tree's root, as this check asks.)
    (
        "declarations of every kind",
        1798255646491777,
        "reject appTypeMismatch [(p, 11166461329023613241)] [2345055313204309083, 3897954661236049553, 421340980] [none, none]",
        "reject appTypeMismatch [(p, 11166461329023613241)] [2345055313204309083, 50865019616918862, 421340980] [none, none]",
    ),
];

/// Whether a difference of `family` is [`KNOWN`]: that case with exactly these answers.
fn is_known(family: &str, (case, stock, slean): &(u64, String, String)) -> bool {
    KNOWN
        .iter()
        .any(|k| *k == (family, *case, stock.as_str(), slean.as_str()))
}

pub fn run(
    slean_arg: Option<&Path>,
    stock_arg: Option<&Path>,
    allow_other_reference: bool,
    jobs: Option<usize>,
    seed: Option<u64>,
    cases: Option<usize>,
    filter: &[String],
) -> Result<(), String> {
    let t0 = Instant::now();
    let families: Vec<&Family> = FAMILIES
        .iter()
        .filter(|f| filter.is_empty() || filter.iter().any(|w| f.name.contains(w.as_str())))
        .collect();
    if families.is_empty() {
        let names: Vec<&str> = FAMILIES.iter().map(|f| f.name).collect();
        return Err(format!(
            "kernel-fuzz: no family is named like {}; there are: {}",
            filter.join(", "),
            names.join(", ")
        ));
    }
    let (slean, stock, _) =
        crate::soundness_corpus::resolve_pair(slean_arg, stock_arg, allow_other_reference)?;
    let dir = crate::util::repo_root().join("tests/kernel-fuzz");
    let first = seed.unwrap_or(1);
    let count = cases.unwrap_or(CASES).max(1) as u64;
    let caches = std::env::temp_dir().join(format!("slean-kernel-fuzz-{}", std::process::id()));
    std::fs::create_dir_all(&caches).map_err(|e| format!("{}: {e}", caches.display()))?;

    let room = || slean_oracle::room::at_once(512 * slean_oracle::room::MIB, 32);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(jobs.unwrap_or_else(room))
        .build()
        .map_err(|e| format!("rayon pool: {e}"))?;
    let chunks: Vec<(usize, u64)> = (0..families.len())
        .flat_map(|f| (0..count.div_ceil(CHUNK)).map(move |k| (f, first + k * CHUNK)))
        .collect();
    let found: Vec<Result<_, String>> = pool.install(|| {
        chunks
            .par_iter()
            .enumerate()
            .map(|(i, &(f, at))| {
                let family = families[f];
                let n = CHUNK.min(first + count - at);
                let file = dir.join(family.file);
                let ask = |lean: &Path, side: &str| {
                    answers(
                        lean,
                        &file,
                        family,
                        at,
                        n,
                        &caches.join(format!("{side}{i}")),
                        None,
                    )
                };
                let (a, b) =
                    rayon::join(|| ask(&stock.lean, "stock"), || ask(&slean.lean, "slean"));
                let a = a?;
                let accepted = a.values().filter(|x| x.starts_with("accept")).count();
                Ok((f, accepted, differences(at..at + n, &a, &b?)))
            })
            .collect()
    });
    let _ = std::fs::remove_dir_all(&caches);

    let mut accepted = vec![0usize; families.len()];
    let mut differ: Vec<Vec<(u64, String, String)>> = vec![Vec::new(); families.len()];
    for r in found {
        let (f, n, d) = r?;
        accepted[f] += n;
        let (known, other): (Vec<_>, Vec<_>) =
            d.into_iter().partition(|d| is_known(families[f].name, d));
        for (n, ..) in known {
            println!(
                "known: {}, case {n} (`KNOWN` in kernel_fuzz.rs)",
                families[f].name
            );
        }
        differ[f].extend(other);
    }
    let mut bad = 0;
    for (family, (accepted, differ)) in families.iter().zip(accepted.iter().zip(&differ)) {
        println!(
            "{}: {count} cases, {accepted} accepted by stock Lean, {} answered otherwise",
            family.name,
            differ.len()
        );
        bad += differ.len();
        for (n, a, b) in differ.iter().take(SHOWN) {
            println!("  case {n}\n    stock Lean: {a}\n    slean:      {b}");
        }
        if let Some((n, ..)) = differ.first() {
            let options = family.options.iter().map(|o| format!("KERNEL_FUZZ_{o}=1 "));
            println!(
                "  to see one: {}KERNEL_FUZZ_SHOW=1 KERNEL_FUZZ_COUNT=1 KERNEL_FUZZ_SEED={n} lean tests/kernel-fuzz/{}",
                options.collect::<String>(),
                family.file
            );
        }
        // A generator whose cases are all refused, or all accepted, would find little.
        if count >= 100
            && (*accepted == 0
                || (family.name.starts_with("equations") && *accepted as u64 == count))
        {
            return Err(format!(
                "kernel-fuzz: {}: stock Lean gave every case one verdict",
                family.name
            ));
        }
    }
    let s = t0.elapsed().as_secs_f64();
    if bad == 0 {
        println!(
            "kernel-fuzz: OK, cases {first} to {} of {} families in {s:.1} s",
            first + count - 1,
            families.len()
        );
        return Ok(());
    }
    Err(format!(
        "kernel-fuzz: {bad} answers are not stock Lean's (--seed {first} --cases {count})"
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR100: answers are compared case by case: another verdict, another message, a second
    /// verdict when a case is checked again, and a case with no answer, on either side, each count.
    #[test]
    fn answers_are_compared_case_by_case() {
        let stock = by_case("1: accept\n2: reject type expected\nnoise\n3: accept\n4: accept 77\n");
        let slean = by_case(
            "1: accept\n2: reject function expected\n3: accept\n4: accept 77\n3: accept first, reject when checked again\n",
        );
        let cases: Vec<u64> = differences(1..6, &stock, &slean)
            .iter()
            .map(|d| d.0)
            .collect();
        assert_eq!(cases, [2, 3, 5]);
        assert!(differences(1..5, &stock, &stock).is_empty());
    }

    /// spec 040 FR100: what is known is one case of one family with both answers whole, and no answer of either that accepts.
    #[test]
    fn a_known_case_excuses_itself_alone() {
        for (family, case, stock, slean) in KNOWN {
            assert!(stock.starts_with("reject ") && slean.starts_with("reject "));
            let is = |family: &str, case: u64, stock: &str, slean: &str| {
                is_known(family, &(case, stock.into(), slean.into()))
            };
            assert!(is(family, *case, stock, slean));
            assert!(!is("equations", *case, stock, slean));
            assert!(!is(family, case + 1, stock, slean));
            assert!(!is(family, *case, slean, stock));
            assert!(!is(family, *case, stock, "accept"));
            assert!(!is(family, *case, "accept", slean));
            assert!(!is(family, *case, stock, "no answer"));
            assert!(!is(family, *case, stock, &format!("{slean}; {slean}")));
        }
    }

    /// spec 040 FR100: every family's generator is in the repository.
    #[test]
    fn every_family_has_its_file() {
        for f in FAMILIES {
            let file = crate::util::repo_root()
                .join("tests/kernel-fuzz")
                .join(f.file);
            let text = std::fs::read_to_string(&file).expect("a generator");
            for o in f.options {
                assert!(
                    text.contains(&format!("\"KERNEL_FUZZ_{o}\"")),
                    "{}: {o}",
                    f.file
                );
            }
        }
    }
}
