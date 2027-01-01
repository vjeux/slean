//! spec 040 FR100: random declarations and questions for the kernel (`cargo xtask oracle kernel-fuzz`),
//! each given to stock Lean's kernel and to slean's, which must answer alike: the verdict, what an
//! accepted declaration adds, and what a rejection's exception holds. Lean files make them (tests/kernel-fuzz/), a case
//! from its number alone, so that a number names one declaration on every machine.

use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::path::Path;
use std::time::{Duration, Instant};

use slean_oracle::asked::Cases;
use slean_oracle::toolchain::users_command;

/// What is generated: its name, the file that makes it, and what the file is asked for
/// (`KERNEL_FUZZ_<option>=1`, or a variable of another name with its value, `NAME=VALUE`).
pub(crate) struct Family {
    pub(crate) name: &'static str,
    pub(crate) file: &'static str,
    options: &'static [&'static str],
}

impl Family {
    /// What its options are in the environment.
    fn variables(&self) -> impl Iterator<Item = (String, &'static str)> {
        (self.options.iter()).map(|o| match o.split_once('=') {
            Some((name, value)) => (name.to_string(), value),
            None => (format!("KERNEL_FUZZ_{o}"), "1"),
        })
    }
}

pub(crate) const FAMILIES: &[Family] = &[
    Family {
        name: "arithmetic",
        file: "arithmetic.lean",
        options: &[],
    },
    Family {
        name: "numbers: products of 24 limbs and more",
        file: "numbers.lean",
        options: &["PRODUCTS"],
    },
    Family {
        name: "numbers: long quotients and remainders by one limb",
        file: "numbers.lean",
        options: &["DIVISIONS"],
    },
    Family {
        name: "numbers: greatest common divisors and fractions",
        file: "numbers.lean",
        options: &["GCDS"],
    },
    Family {
        name: "numbers: in compiled code",
        file: "numbers.lean",
        options: &["COMPILED"],
    },
    Family {
        name: "numbers: in Meta",
        file: "numbers.lean",
        options: &["META"],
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
        name: "questions with metavariables",
        file: "metavariables.lean",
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
    // (spec 014 FR111)
    Family {
        name: "histories of one check with long computations",
        file: "history.lean",
        options: &["LONG"],
    },
    Family {
        name: "histories of one check with long computations, each left at a step by chance",
        file: "history.lean",
        options: &["LONG", "SLEAN_DEBUG=rules-first"],
    },
    Family {
        name: "rules met rarely",
        file: "rare.lean",
        options: &[],
    },
    // (spec 014 FR111, by soundness-redteam)
    Family {
        name: "closed `Bool`s over preludes that aren't Lean's",
        file: "preludes.lean",
        options: &[],
    },
    Family {
        name: "closed `Bool`s over preludes that aren't Lean's, each left at a step by chance",
        file: "preludes.lean",
        options: &["SLEAN_DEBUG=rules-first"],
    },
    Family {
        name: "texts over preludes that aren't Lean's, each left at a step by chance",
        file: "preludes.lean",
        options: &["TEXTS", "SLEAN_DEBUG=rules-first"],
    },
    Family {
        name: "closed `Bool`s over wrong imports",
        file: "preludes.lean",
        options: &["FORGED"],
    },
    Family {
        name: "closed `Bool`s over wrong imports, each left at a step by chance",
        file: "preludes.lean",
        options: &["FORGED", "SLEAN_DEBUG=rules-first"],
    },
];

/// What a generator says of a case in which the kernel came to a limit, where the two sides' limits aren't one: nothing is compared.
const ASIDE: &str = "aside";

/// How many cases of each family a run makes when it is not told.
const CASES: usize = 1000;
/// The cases one `lean` is given.
pub(crate) const CHUNK: u64 = 250;
/// Past it a `lean` that has not answered its cases is taken to never answer.
pub(crate) const LIMIT: Duration = Duration::from_secs(900);
/// How long the cases of one `lean` may take before each is asked by itself (it takes some 7 s for them).
const TOGETHER: Duration = Duration::from_secs(300);
/// How long a case that's asked by itself may take on both sides.
const ALONE: Duration = Duration::from_secs(120);
/// The cases of one family shown when the two sides differ.
const SHOWN: usize = 5;

/// What one side says to each case, by its number.
pub(crate) type Answers = BTreeMap<u64, String>;

/// The answers of `lean` to `cases` of `family`; `None` where it hasn't ended within `limit`. `broken`: one
/// more variable of its environment.
pub(crate) fn answers(
    lean: &Path,
    file: &Path,
    family: &Family,
    cases: Range<u64>,
    cache: &Path,
    broken: Option<(&str, String)>,
    limit: Duration,
) -> Result<Option<Answers>, String> {
    let mut cmd = users_command(lean);
    cmd.arg(file)
        .stdin(std::process::Stdio::null())
        .env("KERNEL_FUZZ_SEED", cases.start.to_string())
        .env("KERNEL_FUZZ_COUNT", (cases.end - cases.start).to_string())
        // Each case is checked, whatever an earlier run of the same cases found.
        .env("XDG_CACHE_HOME", cache)
        .env("SLEAN_PROOF_CACHE", "0");
    for (name, value) in family.variables() {
        cmd.env(name, value);
    }
    if let Some((name, value)) = broken {
        cmd.env(name, value);
    }
    let out = crate::ide_smoke::output_with_timeout(cmd, limit)
        .map_err(|e| format!("{}, cases {} on: {e}", family.name, cases.start))?;
    Ok(out.map(|o| by_case(&String::from_utf8_lossy(&o.stdout))))
}

/// Who is asked: stock Lean or slean.
#[derive(Clone, Copy, PartialEq)]
enum Side {
    Stock,
    Slean,
}

/// Stock Lean's answers to `cases`, slean's, and the cases that neither answers. `ask`: what one `lean`
/// answers to some of them, `None` where it hasn't ended by then. A case can go on without an end (an
/// `unsafe` definition that unfolds to itself), and its `lean` answers none behind it: then each is asked by
/// itself, so that the others are compared all the same, and what a single side answers is told.
fn both_sides(
    ask: impl Fn(Side, Range<u64>, Duration) -> Result<Option<Answers>, String> + Sync,
    cases: Range<u64>,
) -> Result<(Answers, Answers, Vec<u64>), String> {
    let two = |cases: Range<u64>, limit: Duration| {
        let (stock, slean) = rayon::join(
            || ask(Side::Stock, cases.clone(), limit),
            || ask(Side::Slean, cases.clone(), limit),
        );
        Ok::<_, String>((stock?, slean?))
    };
    if let (Some(stock), Some(slean)) = two(cases.clone(), TOGETHER)? {
        return Ok((stock, slean, Vec::new()));
    }
    let alone = |n: u64| {
        let one = n..n + 1;
        Ok(match two(one.clone(), ALONE)? {
            // (A side that is only slower, on a machine that does other work, gets the time to end.)
            (Some(stock), None) => (n, Some(stock), ask(Side::Slean, one, LIMIT)?),
            (None, Some(slean)) => (n, ask(Side::Stock, one, LIMIT)?, Some(slean)),
            (stock, slean) => (n, stock, slean),
        })
    };
    let found: Vec<Result<_, String>> = cases.into_par_iter().map(alone).collect();
    let (mut stock, mut slean, mut neither) = (Answers::new(), Answers::new(), Vec::new());
    for r in found {
        let (n, a, b) = r?;
        if a.is_none() && b.is_none() {
            neither.push(n);
        }
        stock.extend(a.unwrap_or_default());
        slean.extend(b.unwrap_or_default());
    }
    Ok((stock, slean, neither))
}

/// [`both_sides`], where what comes behind a case that took a side to its limit is asked of a `lean` of its own. The
/// heartbeats of one `lean` add up over all of its cases: once they have run out it says "limit" to every case behind, which
/// compares nothing, and only stock Lean goes on refusing a name that's there already, since that costs it none.
fn both_sides_within_the_limit(
    ask: impl Fn(Side, Range<u64>, Duration) -> Result<Option<Answers>, String> + Sync,
    cases: Range<u64>,
) -> Result<(Answers, Answers, Vec<u64>), String> {
    let (mut stock, mut slean, mut neither) = both_sides(&ask, cases.clone())?;
    let at_limit = |m: &Answers, n: u64| {
        let said = m.get(&n).map_or("", String::as_str);
        said.split("; ")
            .any(|a| a == "limit" || a.starts_with("limit "))
    };
    // (the first case of the `lean`s that answered last)
    let mut first = cases.start;
    while let Some(n) = (first..cases.end).find(|&n| at_limit(&stock, n) || at_limit(&slean, n)) {
        // The case itself gets all the heartbeats that there are; one that had them and needs more keeps its answer.
        let next = n + u64::from(n == first);
        if next == cases.end {
            break;
        }
        let (a, b, none) = both_sides(&ask, next..cases.end)?;
        for (all, again) in [(&mut stock, a), (&mut slean, b)] {
            all.split_off(&next);
            all.extend(again);
        }
        neither.retain(|&n| n < next);
        neither.extend(none);
        first = next;
    }
    Ok((stock, slean, neither))
}

/// The answers a generator printed, by number: a line `<case>: <answer>` each, and a second one where a
/// case checked twice got two verdicts.
fn by_case(out: &str) -> Answers {
    let mut found = Answers::new();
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
/// that printed nothing for a case (it crashed) has no answer. A case that one of them puts [`ASIDE`] is none.
pub(crate) fn differences(
    cases: Range<u64>,
    stock: &Answers,
    slean: &Answers,
) -> Vec<(u64, String, String)> {
    let of = |m: &Answers, n: u64| m.get(&n).cloned().unwrap_or_else(|| "no answer".into());
    cases
        .map(|n| (n, of(stock, n), of(slean, n)))
        .filter(|(_, a, b)| a != b || a == "no answer")
        .filter(|(_, a, b)| a != ASIDE && b != ASIDE || [a, b].iter().any(|x| *x == "no answer"))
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

/// Whether an answer is a yes that says something: one to questions alone that end in an error each (`accept ee …`) is the same on a side that can compute nothing at all.
fn is_accepted(answer: &str) -> bool {
    let errors = |said: &str| !said.is_empty() && said.chars().all(|c| c == 'e');
    answer.starts_with("accept") && !answer.split(' ').nth(1).is_some_and(errors)
}

/// The cases that one side puts [`ASIDE`].
fn aside(stock: &Answers, slean: &Answers) -> BTreeSet<u64> {
    let of = |m: &Answers| -> Vec<u64> {
        let its = m.iter().filter(|(_, a)| *a == ASIDE);
        its.map(|(n, _)| *n).collect()
    };
    of(stock).into_iter().chain(of(slean)).collect()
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
                let ask = |side: Side, cases: Range<u64>, limit: Duration| {
                    let (lean, name) = match side {
                        Side::Stock => (&stock.lean, "stock"),
                        Side::Slean => (&slean.lean, "slean"),
                    };
                    let cache = caches.join(format!("{name}{i}-{}", cases.start));
                    answers(lean, &file, family, cases, &cache, None, limit)
                };
                let (a, b, neither) = both_sides_within_the_limit(ask, at..at + n)?;
                let accepted = a.values().filter(|x| is_accepted(x)).count();
                let mut differ = differences(at..at + n, &a, &b);
                differ.retain(|(n, ..)| !neither.contains(n));
                Ok((f, accepted, differ, neither, aside(&a, &b)))
            })
            .collect()
    });
    let _ = std::fs::remove_dir_all(&caches);

    let mut accepted = vec![0usize; families.len()];
    let mut differ: Vec<Vec<(u64, String, String)>> = vec![Vec::new(); families.len()];
    let mut unanswered: Vec<Vec<u64>> = vec![Vec::new(); families.len()];
    let mut put_aside: Vec<BTreeSet<u64>> = vec![BTreeSet::new(); families.len()];
    for r in found {
        let (f, n, d, neither, aside) = r?;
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
        unanswered[f].extend(neither);
        put_aside[f].extend(aside);
    }
    let mut key = slean_oracle::hash::KeyBuilder::new("kernel-fuzz");
    key.u64(first).u64(count);
    for family in &families {
        key.str(family.name).str(&family.options.join(" "));
        key.file(&dir.join(family.file))?;
    }
    let mut said = Cases::new(key.finish());
    let mut bad = 0;
    for (f, (family, (accepted, differ))) in families
        .iter()
        .zip(accepted.iter().zip(&differ))
        .enumerate()
    {
        let neither = &unanswered[f];
        let name = |n: &u64| format!("{}: {n}", family.name);
        (said.wrong).extend(differ.iter().map(|(n, ..)| name(n)));
        let why = "neither side answers";
        (said.left_out).extend(neither.iter().map(|n| (name(n), why.to_string())));
        if !neither.is_empty() {
            let names: Vec<String> = neither.iter().map(u64::to_string).collect();
            println!(
                "{}: neither side answers within {} s, each asked by itself: {}",
                family.name,
                ALONE.as_secs(),
                names.join(", ")
            );
        }
        // One in thousands is chance; more, and the generator makes what nobody can compare.
        if neither.len() as u64 * 500 > count {
            return Err(format!(
                "kernel-fuzz: {}: neither side answers {} of {count} cases",
                family.name,
                neither.len()
            ));
        }
        let why = "a side came to a limit";
        (said.left_out).extend(put_aside[f].iter().map(|n| (name(n), why.to_string())));
        let at_a_limit = match put_aside[f].len() {
            0 => String::new(),
            // (more, and the generator makes what nobody can compare)
            n if n as u64 * 20 > count.max(100) => {
                return Err(format!(
                    "kernel-fuzz: {}: {why} in {n} of {count} cases",
                    family.name
                ));
            }
            n => format!(", {n} at a limit"),
        };
        println!(
            "{}: {count} cases, {accepted} accepted by stock Lean{at_a_limit}, {} answered otherwise",
            family.name,
            differ.len()
        );
        bad += differ.len();
        for (n, a, b) in differ.iter().take(SHOWN) {
            println!("  case {n}\n    stock Lean: {a}\n    slean:      {b}");
        }
        if let Some((n, ..)) = differ.first() {
            let options = family
                .variables()
                .map(|(name, value)| format!("{name}={value} "));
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
                "kernel-fuzz: {}: stock Lean gave every case one verdict, or an error for an answer",
                family.name
            ));
        }
    }
    let s = t0.elapsed().as_secs_f64();
    println!("{}", said.line());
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
        // (stock Lean 4.37 ended with an error at each of a family's questions, and so did slean: nothing was compared)
        let says = ["accept", "accept 10 77", "accept e1 77", "accept f e"];
        assert!(says.into_iter().all(is_accepted));
        let says_nothing = ["accept ee 77", "accept e", "reject type expected", "limit"];
        assert!(!says_nothing.into_iter().any(is_accepted));
        // a limit that one side came to says nothing of the other's answer; no answer at all does
        let stock = by_case("1: accept 10\n2: aside\n3: accept 01\n4: aside\n5: aside\n");
        let slean = by_case("1: aside\n2: accept 10\n3: accept 10\n5: aside\n");
        let cases: Vec<u64> = differences(1..6, &stock, &slean)
            .iter()
            .map(|d| d.0)
            .collect();
        assert_eq!(cases, [3, 4]);
        assert_eq!(aside(&stock, &slean), BTreeSet::from([1, 2, 4, 5]));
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

    /// spec 040 FR100: a case that goes on without an end on both sides keeps no other of its `lean` from being
    /// compared; one that ends on one side alone differs, and one that only takes a side longer doesn't.
    #[test]
    fn a_case_without_an_end_keeps_no_other_from_being_compared() {
        let asked = std::sync::atomic::AtomicUsize::new(0);
        let ask = |side: Side, cases: Range<u64>, limit: Duration| {
            asked.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let ends = |n: u64| match n {
                13 => false,
                14 => side == Side::Stock,
                15 => side == Side::Stock || limit == LIMIT,
                _ => true,
            };
            let says = |n: u64| match (n, side) {
                (17, Side::Slean) => (n, "reject".to_string()),
                _ => (n, "accept".to_string()),
            };
            Ok(cases.clone().all(ends).then(|| cases.map(says).collect()))
        };
        let (stock, slean, neither) = both_sides(ask, 10..20).unwrap();
        assert_eq!(neither, [13]);
        let differ: Vec<u64> = differences(10..20, &stock, &slean)
            .iter()
            .map(|d| d.0)
            .collect();
        assert_eq!(differ, [13, 14, 17]);
        assert_eq!((stock.len(), slean.len()), (9, 8));

        // Where all of them end, each side is asked once.
        asked.store(0, std::sync::atomic::Ordering::Relaxed);
        assert!(both_sides(ask, 20..30).unwrap().2.is_empty());
        assert_eq!(asked.load(std::sync::atomic::Ordering::Relaxed), 2);

        // A `lean` that can't be started is an error, no case without an answer.
        assert!(both_sides(|_, _, _| Err("no such file".into()), 0..9).is_err());
    }

    /// spec 040 FR100: a case that takes a `lean` to its limit of heartbeats keeps none behind it from being compared: they're asked of
    /// a `lean` of their own, and so is a case that had only what the ones before it left. One that needs more by itself says so.
    #[test]
    fn a_case_at_the_limit_keeps_no_other_from_being_compared() {
        let asked = std::sync::Mutex::new(Vec::new());
        // Ten heartbeats for each `lean`; stock Lean refuses the odd cases before it counts any.
        let ask = |side: Side, cases: Range<u64>, _: Duration| {
            if side == Side::Slean {
                asked.lock().unwrap().push(cases.clone());
            }
            let mut left: u64 = 10;
            let says = |n: u64| {
                let costs = match n {
                    12 => 100,
                    15 => 9,
                    16 => 8,
                    _ => 0,
                };
                if n % 2 == 1 && side == Side::Stock && n != 15 {
                    return (n, "reject".to_string());
                }
                let enough = left > 0 && costs <= left;
                left = left.saturating_sub(costs);
                let said = match (enough, n) {
                    (false, _) => "limit",
                    (true, 15) => "accept",
                    (true, 18) if side == Side::Slean => "accept, but wrong",
                    (true, _) if n % 2 == 1 => "reject",
                    (true, _) => "accept",
                };
                (n, said.to_string())
            };
            Ok(Some(cases.map(says).collect()))
        };
        let (stock, slean, neither) = both_sides_within_the_limit(ask, 10..20).unwrap();
        let differ: Vec<u64> = differences(10..20, &stock, &slean)
            .iter()
            .map(|d| d.0)
            .collect();
        assert_eq!(differ, [18]);
        assert!(neither.is_empty());
        assert_eq!(
            (stock[&12].as_str(), stock[&16].as_str()),
            ("limit", "accept")
        );
        assert_eq!(*asked.lock().unwrap(), [10..20, 12..20, 13..20, 16..20]);
    }

    /// spec 040 FR100: every family's generator is in the repository.
    #[test]
    fn every_family_has_its_file() {
        for f in FAMILIES {
            let file = crate::util::repo_root()
                .join("tests/kernel-fuzz")
                .join(f.file);
            let text = std::fs::read_to_string(&file).expect("a generator");
            for o in f.options.iter().filter(|o| !o.contains('=')) {
                assert!(
                    text.contains(&format!("\"KERNEL_FUZZ_{o}\"")),
                    "{}: {o}",
                    f.file
                );
            }
        }
    }
}
