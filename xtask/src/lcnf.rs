//! `cargo xtask oracle lcnf` (spec 048 FR17): what the compiler's passes on pure code do, compared.
//!
//! `proofs/lcnf` has a comparison of two codes that's proved: where it says yes, the new one gives whatever the old one gives. Here stock
//! Lean builds it, slean compiles `Init` and writes each step of its passes down (`SLEAN_LOG=lcnf-dump`), and the comparison says of each
//! that changed something whether it's right. What it doesn't say yes to isn't shown to be wrong. Of some steps it says yes only if what the
//! types say is true: that a variable was made by its type's one constructor, that a call that gives an instance has a value. In code that
//! never runs a type can be wrong, so such a yes is no proof. And some it doesn't compare, since it reads both codes as one: a structure
//! that is its one field once types are gone is that field to it from the start. How many of each there are, pass for pass, may only fall.
//!
//! A pass that `proofs/lcnf` has written again and proves is held against that one: each step has to be what it makes of the same choices ([`PROVED`]).

use rayon::prelude::*;
use slean_oracle::toolchain::users_command;
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

use crate::rt::run_capture;

/// What the comparison says of a pass's steps in `Init`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
struct Count {
    /// How many change something.
    steps: usize,
    /// How many of these it doesn't say yes to.
    left: usize,
    /// How many it says yes to only if what the types say is true.
    by_types: usize,
    /// How many change the code only in what it reads as one, besides `steps`.
    as_one: usize,
}

const fn of(steps: usize, left: usize, by_types: usize, as_one: usize) -> Count {
    Count {
        steps,
        left,
        by_types,
        as_one,
    }
}

const PASSES: [(&str, Count); 18] = [
    ("simp", of(17281, 15, 33, 55)),
    ("extractClosed", of(3677, 0, 0, 0)),
    ("reduceArity", of(3173, 1, 0, 0)),
    ("cse", of(1740, 0, 0, 0)),
    ("pullInstances", of(1032, 0, 199, 0)),
    ("lambdaLifting", of(1646, 0, 0, 0)),
    ("structProjCases", of(1313, 0, 1310, 0)),
    ("floatLetIn", of(1183, 0, 0, 0)),
    ("pullFunDecls", of(865, 3, 0, 0)),
    // (Until Lean 4.34 this pass also calls `f._redArg` at once where `f` does nothing but call that, and takes `Decidable` for `Bool`. The comparison
    // doesn't know what `f._redArg` does, nor that the two types are one, so it says yes to few of its steps. That says nothing of the others, neither
    // that they're right nor that they aren't.)
    ("toMono", of(2531, 2055, 69, 2040)),
    ("jp-cases", of(1254, 0, 0, 0)),
    ("extendJoinPointContext", of(331, 0, 0, 0)),
    ("specialize", of(271, 47, 0, 0)),
    ("jp-arity", of(903, 0, 0, 0)),
    ("findJoinPoints", of(68, 0, 0, 0)),
    ("reduceJpArity", of(31, 0, 0, 0)),
    ("elimDeadBranches", of(8, 1, 0, 0)),
    ("commonJoinPointArgs", of(2, 0, 0, 0)),
];

/// The passes that `proofs/lcnf` has written again and proves, and what their steps in `Init` are: how many change something, and how many functions they
/// make.
const PROVED: [(&str, usize, usize); 1] = [("extractClosed", 3677, 40221)];

/// How many theorems the proofs end in, each printed with the axioms it rests on.
const THEOREMS: usize = 6;

const LIMIT: Duration = Duration::from_secs(900);

type Counts = BTreeMap<String, Count>;

/// Reads what the comparison says at its end, three lines for each pass: `pass PASS steps right`, `looks PASS any by-types` and
/// `read PASS as-one`.
fn counted(out: &str) -> Result<Counts, String> {
    let lines = |word: &'static str| {
        let words = out.lines().map(|l| l.split_whitespace().collect());
        words.filter(move |l: &Vec<&str>| l.first() == Some(&word))
    };
    let unread = |l: &[&str]| format!("the comparison's line can't be read: {}", l.join(" "));
    let number = |l: &[&str], n: &str| n.parse::<usize>().map_err(|_| unread(l));
    let (mut by_types, mut as_one) = (BTreeMap::new(), BTreeMap::new());
    for l in lines("looks") {
        match l[..] {
            [_, pass, "any", n] => by_types.insert(pass, number(&l, n)?),
            // (of them, those with one kind of look)
            [_, _, _, _] => continue,
            _ => return Err(unread(&l)),
        };
    }
    for l in lines("read") {
        let [_, pass, n] = l[..] else {
            return Err(unread(&l));
        };
        as_one.insert(pass, number(&l, n)?);
    }
    let mut counts = Counts::new();
    for l in lines("pass") {
        let [_, pass, steps, right] = l[..] else {
            return Err(unread(&l));
        };
        let (steps, right) = (number(&l, steps)?, number(&l, right)?);
        let left = steps.checked_sub(right).ok_or_else(|| unread(&l))?;
        let (Some(by_types), Some(as_one)) = (by_types.get(pass), as_one.get(pass)) else {
            return Err(format!(
                "{pass}: nothing said of what was taken for granted"
            ));
        };
        counts.insert(pass.to_owned(), of(steps, left, *by_types, *as_one));
    }
    if counts.is_empty() {
        return Err(format!("the comparison counted nothing:\n{out}"));
    }
    Ok(counts)
}

/// Whether the comparison says of each pass what [`PASSES`] does. Saying yes to fewer steps, or to more only by their types, is a mistake,
/// and where it says yes to more it's written down, so that it can't be lost again.
fn as_expected(counts: &Counts) -> Result<String, String> {
    let mut wrong = Vec::new();
    for (pass, expected) in PASSES {
        let found = counts.get(pass).copied().unwrap_or_default();
        if found != expected {
            wrong.push(format!("{pass}: {found:?}, not {expected:?}"));
        }
    }
    let new = counts.keys().filter(|k| PASSES.iter().all(|p| p.0 != **k));
    wrong.extend(new.map(|k| format!("{k}: a pass that has no line")));
    if !wrong.is_empty() {
        return Err(wrong.join("; "));
    }
    let sum = |f: fn(&Count) -> usize| counts.values().map(f).sum::<usize>();
    let (steps, left) = (sum(|c| c.steps), sum(|c| c.left));
    let (by_types, as_one) = (sum(|c| c.by_types), sum(|c| c.as_one));
    Ok(format!(
        "of {} steps that change code {} compare, {by_types} more if the types are true, {left} don't, {as_one} are read as one code",
        steps + as_one,
        steps - left - by_types
    ))
}

/// Whether each step of a pass that's proved is what the proved one makes of the same choices, and has each function that it makes with that one's code: a
/// line `proved PASS steps right functions right` for each pass, and one for each step that isn't.
fn as_proved(out: &str) -> Result<String, String> {
    let not: Vec<&str> = (out.lines())
        .filter(|l| l.starts_with("NOT AS THE PROVED PASS"))
        .collect();
    if let Some(first) = not.first() {
        return Err(format!("{} times, the first: {first}", not.len()));
    }
    let said: Vec<&str> = (out.lines())
        .filter_map(|l| l.strip_prefix("proved "))
        .collect();
    let of = |(pass, steps, made): &(&str, usize, usize)| {
        format!("{pass} {steps} {steps} {made} {made}")
    };
    let expected: Vec<String> = PROVED.iter().map(of).collect();
    if said != expected {
        return Err(format!("{said:?}, not {expected:?}"));
    }
    let told = |(pass, steps, made): &(&str, usize, usize)| {
        format!(
            "the {steps} steps of {pass} are the proved one's, with the {made} functions that they make"
        )
    };
    Ok(PROVED.iter().map(told).collect::<Vec<_>>().join("; "))
}

/// Compiles the module `module` of stock's sources `src` with slean's `lean`, its steps into `dir`.
fn dump(lean: &Path, src: &Path, module: &str, dir: &Path) -> Result<(), String> {
    let mut cmd = users_command(lean);
    cmd.arg("-R")
        .arg(src)
        .arg("-o")
        .arg(dir.join(format!("{module}.olean")))
        .arg(src.join(module.replace('.', "/")).with_extension("lean"))
        .env(
            "SLEAN_LOG",
            format!("lcnf-dump={}", dir.join(format!("{module}.dump")).display()),
        );
    let (code, out) = run_capture(cmd, &dir.join(format!("{module}.log")), LIMIT, false)?;
    match code {
        0 => Ok(()),
        _ => Err(format!("{module}: slean ended with {code}:\n{out}")),
    }
}

/// Runs the command with stock's toolchain `stock` and slean's `lean`.
pub fn run(stock: &Path, lean: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    slean_test_env::is_stock(stock)?;
    let root = crate::util::repo_root();
    let dir = std::env::temp_dir().join(format!("slean-lcnf-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let proofs = dir.join("proofs");
    let out = crate::ir_ownership::build_proofs(&root.join("proofs").join("lcnf"), stock, &proofs)?;
    let proved = crate::proof_check::check_axioms_output(&out)?;
    if proved != THEOREMS {
        return Err(format!(
            "{proved} theorems with their axioms, not {THEOREMS}:\n{out}"
        ));
    }
    println!(
        "lcnf: the proof holds, on Lean's three axioms ({:.0} s)",
        t0.elapsed().as_secs_f64()
    );
    let src = stock.join("src").join("lean");
    let modules = crate::compiler_diff::source_modules(&src)?;
    let modules: Vec<&String> = modules.iter().filter(|m| m.starts_with("Init.")).collect();
    let steps = dir.join("steps");
    std::fs::create_dir_all(&steps).map_err(|e| format!("{}: {e}", steps.display()))?;
    modules
        .par_iter()
        .try_for_each(|m| dump(lean, &src, m, &steps))?;
    let mut cmd = Command::new(proofs.join(".lake").join("build").join("bin").join("lcnf"));
    cmd.arg(&steps);
    let (code, out) = run_capture(cmd, &dir.join("compare.log"), LIMIT, false)?;
    if code != 0 {
        return Err(format!("the comparison ended with {code}:\n{out}"));
    }
    let compared = counted(&out).and_then(|counts| as_expected(&counts));
    match compared.and_then(|told| Ok((told, as_proved(&out)?))) {
        Ok((told, proved)) => {
            println!("lcnf: {} modules of Init: {told}", modules.len());
            println!("lcnf: {proved}");
        }
        Err(e) => return Err(format!("lcnf: FAILED ({} kept): {e}", dir.display())),
    }
    let _ = std::fs::remove_dir_all(&dir);
    println!("lcnf: OK in {:.0} s", t0.elapsed().as_secs_f64());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 048 FR17: a step that doesn't compare any more fails, and one that does only by its types or that's read as unchanged; so does
    /// one that compares now until the number says so, a pass without a number, and one of which something isn't said.
    #[test]
    fn a_step_more_or_less_than_the_number_fails() {
        let said = |change: &dyn Fn(Count) -> Count| {
            let line = |(pass, c): &(&str, Count)| {
                let c = change(*c);
                let looks = format!("looks {pass} any {}\nlooks {pass} made 1", c.by_types);
                let right = c.steps - c.left;
                format!(
                    "pass {pass} {} {right}\n{looks}\nread {pass} {}\n",
                    c.steps, c.as_one
                )
            };
            PASSES.iter().map(line).collect::<String>()
        };
        let as_it_is = said(&|c| c);
        let of = |out: &str| counted(out).and_then(|c| as_expected(&c));
        assert!(of(&(as_it_is.clone() + "the rest\n")).is_ok());
        let less = |n: usize| n.saturating_sub(1);
        for change in [
            |c: &mut Count| c.steps += 1,
            |c: &mut Count| c.left += 1,
            |c: &mut Count| c.by_types += 1,
            |c: &mut Count| c.as_one += 1,
        ] {
            let changed = said(&|mut c| {
                change(&mut c);
                c
            });
            assert!(of(&changed).unwrap_err().contains(", not Count"));
        }
        for (steps, left, by_types, as_one) in
            [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
        {
            let fewer = said(&|c| {
                let of = |n: usize, one: usize| if one == 1 { less(n) } else { n };
                self::of(
                    of(c.steps, steps),
                    of(c.left, left),
                    of(c.by_types, by_types),
                    of(c.as_one, as_one),
                )
            });
            assert!(of(&fewer).unwrap_err().contains(", not Count"));
        }
        let refused = |more: &str| of(&(as_it_is.clone() + more)).unwrap_err();
        assert!(refused("pass other 1 1\nlooks other any 0\nread other 0\n").contains("no line"));
        assert!(refused("pass other 1 1\nlooks other any 0\n").contains("nothing said"));
        assert!(
            refused("pass other 1 1\nlooks other made 0\nread other 0\n").contains("nothing said")
        );
        for unread in [
            "pass other 1 2\nlooks other any 0\nread other 0",
            "pass simp 1",
            "looks simp any",
            "looks simp any many",
            "read simp",
        ] {
            assert!(refused(unread).contains("can't be read"), "{unread}");
        }
        assert!(of("nothing\n").unwrap_err().contains("counted nothing"));
    }

    /// spec 048 FR17: a step that isn't what the proved pass makes of its choices fails, and so does one fewer, or a function without its code.
    #[test]
    fn a_step_that_is_not_the_proved_passs_fails() {
        // (each Lean version has steps and functions of its own number)
        let [(pass, steps, codes)] = PROVED;
        let said =
            |of: [usize; 4]| format!("proved {pass} {}\n", of.map(|n| n.to_string()).join(" "));
        let right = format!("pass simp 1 1\n{}", said([steps, steps, codes, codes]));
        assert!(
            as_proved(&right)
                .unwrap()
                .contains(&format!("the {steps} steps"))
        );
        for other in [
            said([steps, steps - 1, codes, codes]),
            said([steps - 1, steps - 1, codes, codes]),
            said([steps, steps, codes, codes - 1]),
            String::new(),
        ] {
            assert!(as_proved(&other).unwrap_err().contains("not"), "{other}");
        }
        let one = format!("{right}NOT AS THE PROVED PASS MAKES IT: A {pass} f: another code\n");
        assert!(as_proved(&one).unwrap_err().contains("1 times"));
    }
}
