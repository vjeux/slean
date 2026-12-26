//! spec 040 FR108: whether the random declarations of `oracle kernel-fuzz` would notice a rule of the kernel
//! gone wrong (`cargo xtask oracle kernel-rules`). A run that finds no difference from stock Lean's kernel says
//! something about a rule only if it finds one when that rule is wrong: here each is broken alone, in a copy of
//! the tree, and its family must give answers that are not stock Lean's.

use rayon::prelude::*;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use crate::kernel_fuzz::{self, CHUNK, FAMILIES, answers, differences};

mod table;
mod version;

/// The rules that are broken, those every Lean version has and then this one's.
fn rules() -> Vec<&'static Rule> {
    table::RULES.iter().chain(version::RULES).collect()
}

/// A rule of the kernel, and how it is broken.
struct Rule {
    name: &'static str,
    /// The family of `kernel-fuzz` that notices it.
    by: &'static str,
    /// Where it is written: a file in slean-kernel's `src/`, its text there, once, and the same text, wrong
    /// where `BROKEN` holds.
    places: &'static [(&'static str, &'static str, &'static str)],
}

/// Which rule the copy's kernel breaks, by its number in [`rules`] from 1 on.
const BROKEN: &str = "KERNEL_RULE_BROKEN";
/// The cases of a family that a broken rule is looked for in.
const CASES: usize = 2000;
/// Past it a kernel with a rule broken is taken to go on for ever, which is no answer of stock Lean's. (Its cases
/// take some seconds.)
const LIMIT: Duration = Duration::from_secs(120);

/// The kernel's files that `rules` are in, read from `src`, with each rule breakable by its number.
fn breakable(src: &Path, rules: &[&Rule]) -> Result<BTreeMap<&'static str, String>, String> {
    let mut files: BTreeMap<&str, String> = BTreeMap::new();
    for (i, r) in rules.iter().enumerate() {
        for &(file, is, broken) in r.places {
            if !files.contains_key(file) {
                let at = src.join(file);
                let text =
                    std::fs::read_to_string(&at).map_err(|e| format!("{}: {e}", at.display()))?;
                files.insert(file, text);
            }
            let text = files.get_mut(file).expect("read just above");
            let times = text.matches(is).count();
            if times != 1 || !broken.contains("BROKEN") {
                return Err(format!(
                    "kernel-rules: {file}: `{}` is written as its rule says {times} times: where the kernel changed, xtask/src/kernel_rules/ changes with it",
                    r.name
                ));
            }
            let broken = broken.replace("BROKEN", &format!("crate::broken({})", i + 1));
            *text = text.replace(is, &broken);
        }
    }
    Ok(files)
}

/// A copy of HEAD in `tree` whose kernel breaks the rule [`BROKEN`] names, with its toolchain built.
fn build(root: &Path, tree: &Path) -> Result<PathBuf, String> {
    crate::util::worktree_of_head(root, tree)?;
    let src = tree.join("engines/slean-kernel/src");
    let write = |file: &str, text: String| {
        let at = src.join(file);
        std::fs::write(&at, text).map_err(|e| format!("{}: {e}", at.display()))
    };
    for (file, text) in breakable(&src, &rules())? {
        write(file, text)?;
    }
    let lib = src.join("lib.rs");
    let text = std::fs::read_to_string(&lib).map_err(|e| format!("{}: {e}", lib.display()))?;
    write(
        "lib.rs",
        format!(
            r#"{text}
/// Whether the rule numbered `k` is broken in this run.
fn broken(k: u32) -> bool {{
    static RULE: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    let named = || std::env::var("{BROKEN}").ok()?.parse().ok();
    *RULE.get_or_init(|| named().unwrap_or(0)) == k
}}
"#
        ),
    )?;
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    // The kernel's verdicts are read, not what a module's build makes (spec 004 FR81).
    let built = Command::new(cargo)
        .args(["xtask", "slean", "--core-of-any-compiler"])
        .current_dir(tree)
        .env("CARGO_TARGET_DIR", tree.join("target"))
        .status()
        .map_err(|e| format!("cargo xtask slean: {e}"))?;
    if !built.success() {
        return Err(format!(
            "kernel-rules: the kernel with its rules breakable does not build ({built}): see {}",
            tree.display()
        ));
    }
    Ok(tree.join("target/slean-toolchain"))
}

pub fn run(
    slean_arg: Option<&Path>,
    stock_arg: Option<&Path>,
    allow_other_reference: bool,
    jobs: Option<usize>,
    seed: Option<u64>,
    cases: Option<usize>,
) -> Result<(), String> {
    let t0 = Instant::now();
    let rules = rules();
    let root = crate::util::repo_root();
    // (`--slean`: a toolchain an earlier run built.)
    let toolchain = match slean_arg {
        Some(dir) => dir.to_path_buf(),
        None => build(&root, &root.join("target/kernel-rules"))?,
    };
    let built = t0.elapsed().as_secs();
    let (slean, stock, _) =
        crate::soundness_corpus::resolve_pair(Some(&toolchain), stock_arg, allow_other_reference)?;
    let first = seed.unwrap_or(1);
    let count = (cases.unwrap_or(CASES).max(1) as u64).next_multiple_of(CHUNK);
    let caches = std::env::temp_dir().join(format!("slean-kernel-rules-{}", std::process::id()));
    std::fs::create_dir_all(&caches).map_err(|e| format!("{}: {e}", caches.display()))?;
    let room = || slean_oracle::room::at_once(512 * slean_oracle::room::MIB, 64);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(jobs.unwrap_or_else(room))
        .build()
        .map_err(|e| format!("rayon pool: {e}"))?;

    // The answers to families' cases: stock Lean's, or slean's with a rule broken (0: none).
    let dir = root.join("tests/kernel-fuzz");
    let ask = |asked: &[(Option<usize>, usize)]| -> Result<Vec<BTreeMap<u64, String>>, String> {
        let chunks: Vec<(usize, u64)> = (0..asked.len())
            .flat_map(|i| (0..count / CHUNK).map(move |k| (i, first + k * CHUNK)))
            .collect();
        let one = |&(i, at): &(usize, u64)| {
            let (rule, f) = asked[i];
            let lean = rule.map_or(&stock.lean, |_| &slean.lean);
            let broken = rule.filter(|&k| k > 0);
            let limit = broken.map_or(kernel_fuzz::LIMIT, |_| LIMIT);
            let broken = broken.map(|k| (BROKEN, k.to_string()));
            let cache = caches.join(format!("{f}-{at}-{rule:?}"));
            let family = &FAMILIES[f];
            let file = dir.join(family.file);
            // A `lean` that a broken rule keeps from ending has answered otherwise.
            let found = answers(lean, &file, family, at..at + CHUNK, &cache, broken, limit)?;
            if found.is_none() && rule.is_none_or(|k| k == 0) {
                let (name, s) = (family.name, limit.as_secs());
                return Err(format!("{name}, cases {at} on: over {s} s"));
            }
            Ok((i, found.unwrap_or_default()))
        };
        let found: Vec<Result<_, String>> = pool.install(|| chunks.par_iter().map(one).collect());
        let mut all = vec![BTreeMap::new(); asked.len()];
        for r in found {
            let (i, answers) = r?;
            all[i].extend(answers);
        }
        Ok(all)
    };
    let all: Vec<usize> = (0..FAMILIES.len()).collect();
    let stock_s = ask(&all.iter().map(|&f| (None, f)).collect::<Vec<_>>())?;
    let otherwise = |f: usize, answers: &BTreeMap<u64, String>| {
        differences(first..first + count, &stock_s[f], answers).len()
    };
    let of_all = |k: usize| -> Result<Vec<(usize, &str)>, String> {
        let found = ask(&all.iter().map(|&f| (Some(k), f)).collect::<Vec<_>>())?;
        let counts = all
            .iter()
            .map(|&f| (otherwise(f, &found[f]), FAMILIES[f].name));
        Ok(counts.filter(|c| c.0 > 0).collect())
    };
    let wrong = of_all(0)?;
    if !wrong.is_empty() {
        return Err(format!(
            "kernel-rules: with no rule broken, answers are not stock Lean's: {wrong:?} (see `oracle kernel-fuzz`)"
        ));
    }
    let family = |r: &Rule| FAMILIES.iter().position(|f| f.name == r.by).unwrap_or(0);
    let asked: Vec<(Option<usize>, usize)> = (rules.iter().enumerate())
        .map(|(i, r)| (Some(i + 1), family(r)))
        .collect();
    let mut failed = vec![];
    for (i, answers) in ask(&asked)?.iter().enumerate() {
        let (r, f) = (rules[i], asked[i].1);
        let n = otherwise(f, answers);
        println!(
            "{}: {n} of {count} answers not stock Lean's ({})",
            r.name, FAMILIES[f].name
        );
        if n > 0 {
            continue;
        }
        // Another family may meet what its own passes over.
        failed.push(match of_all(i + 1)? {
            by if by.is_empty() => format!("`{}`: no family notices it broken", r.name),
            by => format!(
                "`{}`: not noticed by {}, but by {by:?}",
                r.name, FAMILIES[f].name
            ),
        });
    }
    let _ = std::fs::remove_dir_all(&caches);
    let s = t0.elapsed().as_secs();
    if failed.is_empty() {
        println!(
            "kernel-rules: OK, each of {} rules is noticed when it is broken, by {count} cases of its family, in {s} s ({built} s to build)",
            rules.len()
        );
        return Ok(());
    }
    Err(format!(
        "kernel-rules: {} of {} rules could be wrong unnoticed: {}",
        failed.len(),
        rules.len(),
        failed.join("; ")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR108: a rule that is written another way now, moved or deleted, is found before a cycle's
    /// run: each is where the table says, once, can be broken, and names a family.
    #[test]
    fn every_rule_is_in_the_kernel_once() {
        let src = crate::util::repo_root().join("engines/slean-kernel/src");
        let rules = rules();
        breakable(&src, &rules).expect("every rule");
        for (i, r) in rules.iter().enumerate() {
            assert!(
                FAMILIES.iter().any(|f| f.name == r.by),
                "{}: {}",
                r.name,
                r.by
            );
            assert!(
                rules[..i].iter().all(|x| x.name != r.name),
                "two rules named {}",
                r.name
            );
        }
        // A rule that is not there, or there twice, is said by its name.
        let gone = |is| Rule {
            name: "gone",
            by: "",
            places: Box::leak(Box::new([("lib.rs", is, "BROKEN")])),
        };
        for is in ["no such text in this file", "fn "] {
            let e = breakable(&src, &[&gone(is)]).expect_err("not once");
            assert!(e.contains("`gone`"), "{e}");
        }
    }
}
