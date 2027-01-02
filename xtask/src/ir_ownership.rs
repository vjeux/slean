//! `cargo xtask oracle ir-ownership` (spec 048 FR3, FR4, FR6): the checks of slean's IR.
//!
//! The first checker (`proofs/ir-ownership/IrOwnership.lean`, built by stock Lean) reads the IR slean
//! lowers for `Init`, as a library, as an executable and just in time, and the IR of known bugs, which
//! it must refuse. It is not proved: its "yes" is evidence. A "no" is one instruction to look at.
//!
//! The other three are proved (`proofs/ir-ownership/Own/`), and slean has them in Rust. Here every yes of
//! slean's first check, for each function of `Init` as it's lowered, comes with a certificate that the proved
//! one must accept; the other two must say the same in both versions. So it is for copies damaged on purpose,
//! too, of the functions whose cells slean reuses, of those with fewer counts and of those whose loops it unpacks.

use rayon::prelude::*;
use slean_oracle::toolchain::users_command;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use crate::rt::run_capture;

/// Stock Lean's own wrappers that release an array and return an element of it, on the paths that
/// compile wrappers: the only functions of `Init` the checker refuses.
const EXPECTED: [&str; 3] = [
    "Array.get!InternalBorrowed._boxed",
    "Array.getInternalBorrowed._boxed",
    "Array.ugetBorrowed._boxed",
];

/// The IR of known bugs (`proofs/ir-ownership/<name>-before.dump`), the function each is in and what is
/// wrong with it: refused for another reason, the bug itself may be accepted.
///
/// The first two are of an analysis that is gone, which took a value for held once that was not: its search over the
/// calls ended after eight rounds, and what it knew of eight constructors it took for all of them. The first
/// four and `flag` are refused at the fault. `threads` is only refused: what was wrong is a flag of the
/// whole module (it had one thread, so the lowering skipped counts), not an instruction, and every
/// function of it that counts references gets the same answer. A lowering that skips a count again
/// has to write it down on the instruction. `flag` is written by hand: it asks whether an object is
/// shared, counts it once more and then changes it, which the checker once accepted. The two `cell`s are
/// what the reuse of cells (spec 048 FR5) must not do: write into a cell of another layout but the same
/// size, and into one nobody asked whether it is shared. `frame` reads an object of the function's frame that
/// is gone (spec 015 FR25). `constant`, by hand too, gives a constant away without counting it, just in time, where that is
/// an object that the interpreter holds; the same in an object file is right, and stands with the fixed one. `place` makes two objects
/// that are there at once in one place of the frame.
const BUGS: [(&str, &str, &str); 11] = [
    (
        "chain",
        "a04",
        "is returned to be held once, and something else may hold it",
    ),
    (
        "many",
        "f._slean_uniq",
        "is given to upd._slean_uniq to be held once",
    ),
    ("turn", "f", "by a jump that ends the frame"),
    (
        "types",
        "mk",
        "is returned in registers laid out for others",
    ),
    ("threads", "par", "as if no other thread held any"),
    ("flag", "f", "is changed, and something else may hold it"),
    (
        "cell-layout",
        "String.Pos.Raw.utf8SetAux",
        "a cell laid out for List.cons, is reused for",
    ),
    (
        "cell-shared",
        "f",
        "is changed, and something else may hold it",
    ),
    (
        "frame",
        "String.Pos.get!",
        "is read after it may have been freed",
    ),
    ("constant", "f", "is returned, but it is only borrowed"),
    (
        "place",
        "both",
        "is made where another object of the frame is still there",
    ),
];

/// What the proved checks refuse of what the passes make of `Init`, on each path: functions with an object in
/// their frame, other functions, functions with fewer counts, loops with their state in variables, functions that
/// write into a freed cell (spec 048 FR9), functions with others' code in the place of calls (FR10), functions in which somebody who's told of the
/// read of an object's field may look into the object (spec 043 FR20), places where a field would be taken out (FR22), and functions in which what an
/// object has would go over to the function at the object's release (spec 015 FR130). Each is compiled as it was,
/// which is right and slower, and nothing else says so: these numbers may only fall.
const REFUSED: [(&str, [usize; 9]); 3] = [
    ("lib", [0, 0, 0, 0, 0, 1, 0, 0, 0]),
    // (loops: with others' code in them more functions have cells to unpack. 20 are, where 16 were, and one more isn't, since it calls what isn't C's. With imports' code in them one more isn't, since it applies a closure.
    // Others' code: three are copies of `Lean.expandMacros` for closures that hold a `Bool`, which aren't made any more (spec 046 FR18). The copy takes that as what may be an object, and calls a function that takes it as a number.)
    ("exe", [0, 0, 0, 11, 0, 4, 0, 0, 0]),
    ("told", [0, 0, 0, 0, 0, 1, 0, 0, 0]),
];

/// How long each step may take.
const LIMIT: Duration = Duration::from_secs(300);

/// What the checker said of a file.
#[derive(Debug, PartialEq, Eq)]
struct Said {
    /// Functions read.
    read: usize,
    /// The functions refused, each with the reasons given.
    no: BTreeMap<String, String>,
    /// How many checks ended with neither yes nor no.
    unsupported: usize,
}

/// Reads the checker's output; an error when it could not read a line, or read none.
fn parse(out: &str) -> Result<Said, String> {
    if let Some(l) = out
        .lines()
        .find(|l| l.starts_with("UNREADABLE") || l.starts_with("MISREAD"))
    {
        return Err(format!("the checker could not read the dump: {l}"));
    }
    let total = out
        .lines()
        .find_map(|l| l.split_once(" functions read, "))
        .ok_or("the checker printed no total")?;
    let read: usize = total
        .0
        .trim()
        .parse()
        .map_err(|e| format!("{}: {e}", total.0))?;
    if read == 0 {
        return Err("the checker read no function".into());
    }
    let mut no: BTreeMap<String, String> = BTreeMap::new();
    for l in out.lines().filter_map(|l| l.strip_prefix("NO ")) {
        let Some((f, why)) = l.split_once(' ').and_then(|(_, l)| l.split_once(": ")) else {
            return Err(format!("a refusal without a reason: {l}"));
        };
        // (a function checked again as the callee of another says so after its name)
        let f = f.split(' ').next().unwrap_or(f);
        *no.entry(f.to_string()).or_default() += &format!("{why}\n");
    }
    let unsupported = out
        .lines()
        .filter_map(|l| l.trim().split_once(" unsupported: "))
        .filter_map(|(_, r)| r.split(' ').next()?.parse::<usize>().ok())
        .sum();
    Ok(Said {
        read,
        no,
        unsupported,
    })
}

/// Fails when what is refused on a path is not what is expected, either way.
fn as_expected(path: &str, said: &Said) -> Result<(), String> {
    let want: BTreeSet<String> = EXPECTED.iter().map(|s| s.to_string()).collect();
    // (the JIT compiles no declaration whose code is C's, these among them)
    let want = if path == "told" {
        BTreeSet::new()
    } else {
        want
    };
    let refused: BTreeSet<String> = said.no.keys().cloned().collect();
    let new: Vec<_> = refused.difference(&want).cloned().collect();
    let gone: Vec<_> = want.difference(&refused).cloned().collect();
    if !new.is_empty() {
        return Err(format!("{path}: refused: {}", new.join(", ")));
    }
    if !gone.is_empty() {
        return Err(format!(
            "{path}: no longer refused, take them off the list: {}",
            gone.join(", ")
        ));
    }
    if said.unsupported > 0 {
        return Err(format!(
            "{path}: {} functions unsupported",
            said.unsupported
        ));
    }
    Ok(())
}

/// The programs built from `proofs/ir-ownership`.
struct Checkers {
    /// The first checker, not proved.
    unproved: PathBuf,
    /// Slean's checks compared with the proved ones.
    tie: PathBuf,
}

/// How many theorems the proofs end in, each printed with the axioms it rests on.
const THEOREMS: usize = 25;

/// Copies the project's sources from `from` to `to`, refusing a proof that is none.
fn copy_sources(from: &Path, to: &Path) -> Result<(), String> {
    let error = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    std::fs::create_dir_all(to).map_err(|e| error(to, e))?;
    for f in std::fs::read_dir(from).map_err(|e| error(from, e))? {
        let f = f.map_err(|e| error(from, e))?.path();
        let to = to.join(f.file_name().unwrap_or_default());
        if f.is_dir() {
            copy_sources(&f, &to)?;
        } else if f.extension().is_some_and(|e| e == "lean" || e == "toml") {
            let text = std::fs::read_to_string(&f).map_err(|e| error(&f, e))?;
            if f.extension().is_some_and(|e| e == "lean") {
                crate::proof_check::check_source_clean(&text)
                    .map_err(|e| format!("{}: {e}", f.display()))?;
            }
            std::fs::write(&to, text).map_err(|e| error(&to, e))?;
        }
    }
    Ok(())
}

/// Builds the package of proofs `from` with stock Lean in `dir`: what `lake` said.
pub(crate) fn build_proofs(from: &Path, stock: &Path, dir: &Path) -> Result<String, String> {
    copy_sources(from, dir)?;
    lake_build(stock, dir)
}

/// `lake build` by stock Lean in `dir`: what it said.
pub(crate) fn lake_build(stock: &Path, dir: &Path) -> Result<String, String> {
    let bin = stock.join("bin");
    let mut cmd = Command::new(bin.join("lake"));
    let path = std::env::var("PATH").unwrap_or_default();
    cmd.arg("build")
        .current_dir(dir)
        .env("PATH", format!("{}:{path}", bin.display()))
        .env_remove("LEAN_SYSROOT")
        .env_remove("LEAN_PATH");
    let (code, out) = run_capture(cmd, &dir.join("build.log"), LIMIT, false)?;
    match code {
        0 => Ok(out),
        _ => Err(format!(
            "stock Lean did not build {}:\n{out}",
            dir.display()
        )),
    }
}

/// Builds the checkers and their proofs with stock Lean in `dir`.
fn build_checkers(root: &Path, stock: &Path, dir: &Path) -> Result<Checkers, String> {
    let out = build_proofs(&root.join("proofs").join("ir-ownership"), stock, dir)?;
    let proved = crate::proof_check::check_axioms_output(&out)?;
    if proved != THEOREMS {
        return Err(format!(
            "{proved} theorems with their axioms, not {THEOREMS}:\n{out}"
        ));
    }
    let bin = dir.join(".lake").join("build").join("bin");
    Ok(Checkers {
        unproved: bin.join("irownership"),
        tie: bin.join("tie"),
    })
}

/// What `tie` counted.
#[derive(Debug, Default, PartialEq, Eq)]
struct Tied {
    functions: usize,
    /// Those slean's first check, and the proved one, say yes to.
    yes: usize,
    /// How often the second check was asked, and how often both checks said yes.
    asked: usize,
    both: usize,
    /// How often the comparison of two codes was asked, and how often it said yes.
    changes: usize,
    changes_yes: usize,
    /// Functions that both the first check and the proved one refuse, for a promise put in on purpose.
    refused: usize,
    /// Calls that go to the second form of a C function that changes an array (FR18), in functions that both say yes to.
    once: usize,
    /// How often the check of inlining was asked, and how often it said yes.
    inlines: usize,
    inlines_yes: usize,
    /// The same of the check of fields taken out (FR22).
    takes: usize,
    takes_yes: usize,
    /// The same of the check of closures that aren't made (FR25).
    unmade: usize,
    unmade_yes: usize,
}

impl std::iter::Sum for Tied {
    fn sum<I: Iterator<Item = Tied>>(each: I) -> Tied {
        each.fold(Tied::default(), |a, b| Tied {
            functions: a.functions + b.functions,
            yes: a.yes + b.yes,
            asked: a.asked + b.asked,
            both: a.both + b.both,
            changes: a.changes + b.changes,
            changes_yes: a.changes_yes + b.changes_yes,
            refused: a.refused + b.refused,
            once: a.once + b.once,
            inlines: a.inlines + b.inlines,
            inlines_yes: a.inlines_yes + b.inlines_yes,
            takes: a.takes + b.takes,
            takes_yes: a.takes_yes + b.takes_yes,
            unmade: a.unmade + b.unmade,
            unmade_yes: a.unmade_yes + b.unmade_yes,
        })
    }
}

/// Reads `tie`'s output: an error when the two versions differ on anything, or nothing was compared.
fn tied(out: &str) -> Result<Tied, String> {
    let numbers = |start: &str| -> Option<Vec<usize>> {
        let l = out.lines().find(|l| l.contains(start))?;
        let words = l.split(|c: char| !c.is_ascii_digit());
        Some(words.filter_map(|w| w.parse().ok()).collect())
    };
    let differ = || {
        let shown = out.lines().filter(|l| l.contains("DIFFERENT"));
        shown.collect::<Vec<_>>().join("; ")
    };
    let first = numbers(" functions: ");
    let Some(&[functions, yes, _, _, different]) = first.as_deref() else {
        return Err(format!("no comparison:\n{out}"));
    };
    // (none in a file without damaged copies)
    let second = numbers("second check: ").unwrap_or_else(|| vec![0; 4]);
    let &[asked, _, both, different2] = second.as_slice() else {
        return Err(format!("no comparison of the second check:\n{out}"));
    };
    let third = numbers("changed code: ").unwrap_or_else(|| vec![0; 5]);
    let &[changes, changes_yes, _, _, different3] = third.as_slice() else {
        return Err(format!(
            "no comparison of what is said of changed code:\n{out}"
        ));
    };
    let fourth = numbers("promises: ").unwrap_or_else(|| vec![0; 2]);
    let &[refused, _] = fourth.as_slice() else {
        return Err(format!("no comparison of the promises:\n{out}"));
    };
    let once = numbers("second forms: ").map_or(0, |n| n[0]);
    let fifth = numbers("inlining check: ").unwrap_or_else(|| vec![0; 4]);
    let &[inlines, inlines_yes, _, different5] = fifth.as_slice() else {
        return Err(format!("no comparison of the check of inlining:\n{out}"));
    };
    let sixth = numbers("fields taken out: ").unwrap_or_else(|| vec![0; 4]);
    let &[takes, takes_yes, _, different6] = sixth.as_slice() else {
        return Err(format!(
            "no comparison of the check of fields taken out:\n{out}"
        ));
    };
    let seventh = numbers("closures not made: ").unwrap_or_else(|| vec![0; 4]);
    let &[unmade, unmade_yes, _, different7] = seventh.as_slice() else {
        return Err(format!(
            "no comparison of the check of closures that aren't made:\n{out}"
        ));
    };
    if different + different2 + different3 + different5 + different6 + different7 > 0 {
        return Err(format!(
            "slean's checks and the proved ones differ on {different} functions, the second on {different2}, \
             the one of changed code on {different3}, that of inlining on {different5}, that of fields taken out on {different6}, \
             that of closures that aren't made on {different7}: {}",
            differ()
        ));
    }
    Ok(Tied {
        functions,
        yes,
        asked,
        both,
        changes,
        changes_yes,
        refused,
        once,
        inlines,
        inlines_yes,
        takes,
        takes_yes,
        unmade,
        unmade_yes,
    })
}

/// Compares what slean's checks say in `file` with what the proved ones do, a part of the file on each of
/// [`PARTS`] processes.
fn tie(checkers: &Checkers, file: &Path, dir: &Path) -> Result<Tied, String> {
    let failed = |e: String| format!("{}: {e}", file.display());
    let text = std::fs::read_to_string(file).map_err(|e| failed(e.to_string()))?;
    let one = |(k, part): (usize, &str)| -> Result<Tied, String> {
        let at = dir.join(format!("tie-{k}"));
        std::fs::write(&at, part).map_err(|e| e.to_string())?;
        let mut cmd = users_command(&checkers.tie);
        cmd.arg(&at);
        let (code, out) = run_capture(cmd, &at.with_extension("log"), LIMIT, true)?;
        let t = tied(&out)?;
        match code {
            0 => Ok(t),
            _ => Err(format!("the comparison ended with {code}")),
        }
    };
    let each = parts(&text).into_par_iter().enumerate().map(one);
    let all = each.collect::<Result<Vec<Tied>, String>>();
    compared(all.map_err(failed)?).map_err(failed)
}

/// The parts of a file together: an error when no function of any was accepted.
fn compared(parts: Vec<Tied>) -> Result<Tied, String> {
    let all: Tied = parts.into_iter().sum();
    match all.yes {
        0 => Err("no function was accepted: nothing was compared".into()),
        _ => Ok(all),
    }
}

/// How many parts a file is compared in.
const PARTS: usize = 12;

/// `text`, slean's log of functions and damaged copies, in at most [`PARTS`] parts of about one size. One starts
/// at a function that says nothing of those before it: `was` in a log of damaged copies, `before` in one of functions with
/// others' code in them, or with fields taken out.
fn parts(text: &str) -> Vec<&str> {
    let start = match text {
        t if t.starts_with("was ") => "\nwas ",
        t if t.starts_with("before ") => "\nbefore ",
        _ => "\nfn ",
    };
    let size = text.len() / PARTS + 1;
    let mut parts = Vec::new();
    let mut rest = text;
    while rest.len() > size {
        let near = rest.floor_char_boundary(size);
        let Some(at) = rest[near..].find(start) else {
            break;
        };
        let (part, others) = rest.split_at(near + at + 1);
        parts.push(part);
        rest = others;
    }
    parts.push(rest);
    parts
}

/// The fewest functions of `Init` in which a new object is written into a cell it frees (17 when this was
/// written): below it, the pass no longer applies where it did.
const REUSES: usize = 12;

/// The fewest functions of `Init` whose loop is unpacked (16 when this was written).
const LOOPS: usize = 12;

/// The fewest functions of `Init` that count less (6,091 when this was written).
const COUNTS: usize = 5000;

/// Whether slean changed enough functions of `Init` (`damage` has a `waits ` for the damaged copies of each that
/// reuses a cell, `says a loop: yes` for each whose loop is unpacked, and `says a change: yes` for each that counts
/// less), and the comparison of the checks on the damaged copies of those, which must refuse most.
fn passes_as_expected(damage: &Path, t: Result<Tied, String>) -> Result<String, String> {
    let text = std::fs::read_to_string(damage)
        .map_err(|e| format!("no function was changed: {}: {e}", damage.display()))?;
    let count = |start: &str| text.lines().filter(|l| l.starts_with(start)).count();
    let unpacked = count("says a loop: yes");
    let fewer = count("says a change: yes");
    // (each `was ` of the others is followed by what a copy of its loop is for, or by `change`)
    let changed = count("was ") - count("shapes ") - count("change");
    let t = t?;
    if changed < REUSES || unpacked < LOOPS || fewer < COUNTS {
        return Err(format!(
            "{changed} functions reuse a cell, {unpacked} unpack a loop and {fewer} count less, {REUSES}, {LOOPS} and \
             {COUNTS} at least expected"
        ));
    }
    if t.changes_yes < unpacked + fewer || t.changes_yes * 4 > t.changes {
        return Err(format!(
            "{unpacked} functions unpack a loop and {fewer} count less, and of {t:?} damaged copies the wrong number \
             is accepted"
        ));
    }
    if t.asked != t.functions || t.both < changed || t.both * 4 > t.asked {
        return Err(format!(
            "{changed} functions reuse a cell, and of {t:?} damaged copies the wrong number is accepted"
        ));
    }
    Ok(format!(
        "{changed} functions reuse a cell, {unpacked} unpack a loop and {fewer} count less; the two versions of the \
         checks agree on {} and {} damaged copies, {} and {} accepted",
        t.asked, t.changes, t.both, t.changes_yes
    ))
}

/// The fewest calls of `Init` that change an array and needn't ask whether anything else holds it (FR18), on each path (580 in a library,
/// 620 in an executable, 471 just in time when this was written).
const ONCE: usize = 400;

/// What the comparison `t` of the checks on `path` says; an error when fewer such calls than [`ONCE`] are found.
fn functions_as_expected(path: &str, t: Result<Tied, String>) -> Result<String, String> {
    let t = t?;
    if t.once < ONCE {
        return Err(format!(
            "{path}: of the calls that change an array {} needn't ask whether anything else holds it, {ONCE} at least expected",
            t.once
        ));
    }
    Ok(format!(
        "{path}: slean's checker says yes to {} functions of {}, and the proved one to each; {} calls change an array that is held once",
        t.yes, t.functions, t.once
    ))
}

/// The fewest functions of `Init`, on each path, that have others' code in the place of calls (4,869 just in time when this was
/// written, 5,272 and 5,318 on the others), and the fewest damaged copies of them.
const INLINED: [usize; 2] = [4_500, 10_000];

/// The kinds of damage that both versions of the check of inlining accept in some function, since the code does the same with it: an
/// argument whose parameter the callee doesn't use, or that the callee hands on and the caller leaves out itself, the type of a result that is returned at once, and a variable that has another
/// one's number where that isn't read. One of another kind is something new to look at.
const HARMLESS: [&str; 7] = [
    "in the callee, a closure with an argument erased",
    "in the callee, a variable given another's number",
    "in the old code, a call with an argument erased",
    "in the old code, a call with another type",
    "in the old code, a call with another type (beyond the proof)",
    "in the old code, a call with two arguments exchanged",
    "in the old code, a variable given another's number",
];

/// The comparison of the checks on functions with others' code in the place of calls, and on damaged copies of them (`log` has
/// `inline nothing: ` for each function as it is): the two agree, and refuse most of what is damaged; and the first check says yes to
/// each function that was accepted and to those whose code it has, as the theorem asks.
fn inlined_as_expected(path: &str, log: &Path, t: Result<Tied, String>) -> Result<String, String> {
    let text = std::fs::read_to_string(log)
        .map_err(|e| format!("{path}: no function was inlined: {}: {e}", log.display()))?;
    let count = |start: &str| text.lines().filter(|l| l.starts_with(start)).count();
    let (functions, right) = (count("inline nothing: "), count("inline nothing: yes"));
    let accepted = |l: &str| {
        Some(
            l.strip_prefix("inline ")?
                .strip_suffix(": yes")?
                .to_string(),
        )
    };
    let kinds: BTreeSet<String> = text.lines().filter_map(accepted).collect();
    let new = |k: &&String| *k != "nothing" && !HARMLESS.contains(&k.as_str());
    let new: Vec<&str> = kinds.iter().filter(new).map(|k| k.as_str()).collect();
    if !new.is_empty() {
        return Err(format!(
            "{path}: the check of inlining accepts damage of a new kind: {}",
            new.join("; ")
        ));
    }
    let t = t?;
    // (one that's refused undamaged comes without a certificate)
    let damaged = (t.inlines + functions - right).checked_sub(functions);
    let accepted = t.inlines_yes.checked_sub(right);
    match (damaged, accepted) {
        (Some(d), Some(a)) if functions >= INLINED[0] && d >= INLINED[1] && a * 4 <= d => {
            Ok(format!(
                "{path}: {functions} functions have others' code in the place of calls, {right} of them accepted; the two versions of \
             the check agree on these and on {d} damaged copies, {a} accepted"
            ))
        }
        _ => Err(format!(
            "{path}: {functions} functions have others' code in the place of calls, and of {t:?} damaged copies the wrong number is \
             accepted"
        )),
    }
}

/// The fewest functions of `Init` that leave closures out, with the copies of others that are called then (24 when this was written), and the fewest damaged copies of them.
const UNMADE: [usize; 2] = [18, 1_500];

/// The comparison of the checks on functions without some of their closures, and on damaged copies (`log` has `unmake nothing: ` for each function as it is): the two agree, and say yes to
/// each that's compiled so. No damage of the new code alone is accepted, or of the old one, but for one: what stands in another order there and does the same, since the new code has nothing in
/// its place. Where both have the same (`in both, `), they may still do the same.
fn unmade_as_expected(log: &Path, t: Result<Tied, String>) -> Result<String, String> {
    let text = std::fs::read_to_string(log)
        .map_err(|e| format!("no closure was left out: {}: {e}", log.display()))?;
    let count = |start: &str| text.lines().filter(|l| l.starts_with(start)).count();
    let (functions, right) = (count("unmake nothing: "), count("unmake nothing: yes"));
    let of_both = |l: &str| l.starts_with("in both, ");
    let harmless =
        |l: &str| l.starts_with("in the old code, a ") && l.ends_with(" after what follows it");
    let accepted = |l: &str| {
        let l = l.strip_prefix("unmake ")?.strip_suffix(": yes")?;
        (l != "nothing" && !of_both(l) && !harmless(l)).then_some(l.to_owned())
    };
    if let Some(l) = text.lines().find_map(accepted) {
        return Err(format!(
            "the check of closures that aren't made accepts damage: {l}"
        ));
    }
    let t = t?;
    // (one that's refused undamaged comes without a certificate)
    let damaged = t.unmade.saturating_sub(functions);
    match functions == right && functions >= UNMADE[0] && damaged >= UNMADE[1] {
        true => Ok(format!(
            "{functions} functions without some of their closures; the two versions of the check agree on these and on {damaged} damaged copies, {} accepted, of both codes alike",
            t.unmade_yes - right
        )),
        false => Err(format!(
            "{functions} functions are without some of their closures, {right} of them right, and there are {damaged} damaged copies"
        )),
    }
}

/// The fewest functions of `Init` that take fields out of objects (35 when this was written), and the fewest damaged copies of them.
const TAKEN: [usize; 2] = [25, 6_000];

/// A program whose functions have places of a kind that `Init` has none of.
struct Places {
    name: &'static str,
    source: &'static str,
    /// The fewest functions that have some, and the fewest damaged copies of them.
    least: [usize; 2],
    /// Damage of one code alone that changes nothing at such a place.
    harmless: &'static [&'static str],
}

/// The one that empties slots of arrays (22 functions when this was written, with 25 slots), and the one that asks for lengths early (17 functions, 24 lengths): there the old code may
/// let go of the array at any time behind the call, and two lengths may be asked for in any order.
const PLACES: [Places; 2] = [
    Places {
        name: "slots_emptied.lean",
        source: include_str!("../../tests/lean/adversarial/ir/slots_emptied.lean"),
        least: [15, 2_000],
        harmless: &[],
    },
    Places {
        name: "lengths_early.lean",
        source: include_str!("../../tests/lean/adversarial/ir/lengths_early.lean"),
        least: [12, 1_500],
        harmless: &[
            "a call after what follows it",
            "in the old code, a release after what follows it",
        ],
    },
];

/// The comparison of the checks on functions that take fields out of objects, empty slots of arrays or ask for lengths early, and on damaged copies (`log` has `take nothing: ` for each
/// function as it is): the two agree, on yes for each function that is compiled so. No damage of the new code alone is accepted, or of the old one, but the `harmless`; where both have the
/// same (`in both, `), they may still do the same. `least`: the fewest functions and copies.
fn taken_as_expected(
    log: &Path,
    t: Result<Tied, String>,
    least: [usize; 2],
    harmless: &[&str],
) -> Result<String, String> {
    let text = std::fs::read_to_string(log)
        .map_err(|e| format!("no field was taken out: {}: {e}", log.display()))?;
    let count = |start: &str| text.lines().filter(|l| l.starts_with(start)).count();
    let (functions, right) = (count("take nothing: "), count("take nothing: yes"));
    let wrong = |l: &&str| {
        let l = l
            .strip_prefix("take ")
            .and_then(|l| l.strip_suffix(": yes"));
        l.is_some_and(|l| l != "nothing" && !l.starts_with("in both, ") && !harmless.contains(&l))
    };
    if let Some(l) = text.lines().find(wrong) {
        return Err(format!("the check of fields taken out accepts damage: {l}"));
    }
    let t = t?;
    let damaged = t.takes.checked_sub(functions);
    match damaged {
        Some(d) if functions == right && functions >= least[0] && d >= least[1] => Ok(format!(
            "{functions} functions take fields out of objects, empty slots or ask for lengths early; the two versions of the check agree on these and on {d} damaged copies, {} accepted",
            t.takes_yes - functions
        )),
        _ => Err(format!(
            "{functions} functions take fields out of objects, empty slots or ask for lengths early, {right} of them accepted, and of {t:?} damaged copies the wrong number is accepted"
        )),
    }
}

/// The fewest promises put in on purpose in `Init` that are right, and that are wrong (39,193 and 39,797 when this was
/// written): that a function takes or returns something held once, or that one it calls does, or that it changes an array which is
/// held once. With fewer, or with none of one kind, the comparison would say little of the rules they need.
const PROMISES: [usize; 2] = [20_000, 20_000];

/// The comparison of the checks on functions with promises put in on purpose: each that slean refuses, the proved check
/// has to refuse too.
fn promises_as_expected(t: Result<Tied, String>) -> Result<String, String> {
    let t = t?;
    if t.yes < PROMISES[0] || t.refused < PROMISES[1] || t.yes + t.refused != t.functions {
        return Err(format!(
            "of the promises put in on purpose the wrong number is accepted or refused: {t:?}"
        ));
    }
    Ok(format!(
        "{} promises that something is held once, put in on purpose: the two versions accept {} and refuse {}",
        t.functions, t.yes, t.refused
    ))
}

/// What slean's log `jit` tells of functions that the check refused, on `path`; an error unless they are as many
/// as [`REFUSED`] has.
fn refused(path: &str, log: &str) -> Result<String, String> {
    const KINDS: [&str; 9] = [
        "with an object in the frame",
        "other functions",
        "with fewer counts",
        "loops",
        "writes into a freed cell",
        "with others' code",
        "with an object to look into",
        "with a field to take out",
        "with fields that go over",
    ];
    let kind = |l: &str| {
        let made = |what: &str| l.starts_with(what) && l.contains(" refused: ");
        let is = [
            l.starts_with("as it was (frame): "),
            l.starts_with("as it was: "),
            made("counts: "),
            made("loop: "),
            made("reuse: "),
            made("inline: "),
            made("reads: "),
            made("take: "),
            made("hands: "),
        ];
        is.iter().position(|is| *is)
    };
    let mut now = [0; KINDS.len()];
    for k in log.lines().filter_map(kind) {
        now[k] += 1;
    }
    let (_, most) = (REFUSED.iter().find(|r| r.0 == path)).ok_or("no such path")?;
    let told = KINDS.iter().zip(now).map(|(k, n)| format!("{n} {k}"));
    let told = told.collect::<Vec<_>>().join(", ");
    if now == *most {
        return Ok(told);
    }
    let worse = now.iter().zip(most).any(|(n, m)| n > m);
    let which = log.lines().filter(|l| kind(l).is_some());
    Err(format!(
        "{path}: the check refused {told}, {} {most:?}: {}",
        if worse {
            "more than"
        } else {
            "fewer than the test says, write the new number down there instead of"
        },
        which.collect::<Vec<_>>().join("; ")
    ))
}

/// The checker's answer on `dump`.
fn check(checker: &Path, dump: &Path, dir: &Path) -> Result<Said, String> {
    let mut cmd = users_command(checker);
    cmd.arg(dump);
    let (code, out) = run_capture(cmd, &dir.join("check.log"), LIMIT, true)?;
    let said = parse(&out).map_err(|e| format!("{}: {e}", dump.display()))?;
    if code != 0 {
        return Err(format!("{}: the checker ended with {code}", dump.display()));
    }
    Ok(said)
}

/// The comparison on the functions of `p`, a module that stock Lean compiles and `slean_ir` lowers for an executable.
fn places_as_expected(
    p: &Places,
    stock: &Path,
    slean_ir: &Path,
    checkers: &Checkers,
    dir: &Path,
) -> Result<String, String> {
    let at = dir.join(p.name);
    std::fs::create_dir_all(&at).map_err(|e| e.to_string())?;
    std::fs::write(at.join("Places.lean"), p.source).map_err(|e| e.to_string())?;
    let taken = at.join("taken");
    let mut lean = users_command(&stock.join("bin").join("lean"));
    // (with this the `#eval` of the one that panics has nothing to do)
    lean.args(["-o", "Places.olean", "Places.lean"])
        .current_dir(&at)
        .env("LEAN_BACKTRACE", "0");
    let mut lower = Command::new(slean_ir);
    lower
        .args(["lower", "exe", "Places"])
        .env("LEAN_SYSROOT", stock)
        .env("LEAN_PATH", &at)
        .env("SLEAN_LOG", format!("ir-take={}", taken.display()));
    for (cmd, what) in [(lean, "lean"), (lower, "slean-ir lower")] {
        let (code, out) = run_capture(cmd, &at.join("log"), LIMIT, false)?;
        if code != 0 {
            return Err(format!("{}: {what} ended with {code}:\n{out}", p.name));
        }
    }
    let said = taken_as_expected(&taken, tie(checkers, &taken, &at), p.least, p.harmless);
    said.map(|told| format!("{}: {told}", p.name))
        .map_err(|e| format!("{}: {e}", p.name))
}

/// Runs the command with stock's toolchain `stock`.
pub fn run(stock: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    // (slean's would be judged by the compiler it checks)
    slean_test_env::is_stock(stock)?;
    let root = crate::util::repo_root();
    let dir = std::env::temp_dir().join(format!("slean-ir-ownership-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let checkers = build_checkers(&root, stock, &dir)?;
    let checker = checkers.unproved.clone();
    println!(
        "ir-ownership: the proofs hold, on Lean's three axioms ({:.0} s)",
        t0.elapsed().as_secs_f64()
    );
    let mut red = Vec::new();
    // The known bugs first: a checker that accepts one says nothing about `Init`.
    for (bug, function, why) in BUGS {
        let file = |when: &str| {
            root.join("proofs")
                .join("ir-ownership")
                .join(format!("{bug}-{when}.dump"))
        };
        let before = check(&checker, &file("before"), &dir)?;
        if !before.no.get(function).is_some_and(|w| w.contains(why)) {
            red.push(format!(
                "known bug {bug}: {function} not refused because it `{why}`"
            ));
        }
        let after = check(&checker, &file("after"), &dir)?;
        if !after.no.is_empty() || after.unsupported > 0 {
            red.push(format!("{bug}, fixed: refused: {after:?}"));
        }
    }
    println!("ir-ownership: {} known bugs run", BUGS.len());
    let mut build = Command::new("cargo");
    build
        .args(["build", "--release", "-p", "slean-ir", "--bin", "slean-ir"])
        .current_dir(&root);
    let (code, out) = run_capture(
        build,
        &dir.join("cargo.log"),
        Duration::from_secs(1800),
        false,
    )?;
    if code != 0 {
        return Err(format!("building slean-ir failed:\n{out}"));
    }
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target"));
    let slean_ir = target.join("release").join("slean-ir");
    for p in &PLACES {
        match places_as_expected(p, stock, &slean_ir, &checkers, &dir) {
            Ok(told) => println!("ir-ownership: {told}"),
            Err(e) => red.push(e),
        }
    }
    // (the passes that the proved checks watch are an executable's, spec 048 FR6)
    for (name, path) in [("lib", "lib"), ("exe", "exe"), ("jit", "told")] {
        let dump = dir.join(format!("{name}.dump"));
        let damage = dir.join(format!("{name}.damage"));
        let promises = dir.join(format!("{name}.promises"));
        let inlined = dir.join(format!("{name}.inlined"));
        let taken = dir.join(format!("{name}.taken"));
        let unmade = dir.join(format!("{name}.unmade"));
        let mut cmd = Command::new(&slean_ir);
        let jit = dir.join(format!("{name}.log"));
        let mut log = format!("ir-dump={},jit={}", dump.display(), jit.display());
        log += &format!(",ir-inline={}", inlined.display());
        if path == "exe" {
            log += &format!(",ir-damage={}", damage.display());
            log += &format!(",ir-promises={}", promises.display());
            log += &format!(",ir-take={}", taken.display());
            log += &format!(",ir-unmade={}", unmade.display());
        }
        cmd.args(["lower", path, "Init"])
            .env("LEAN_SYSROOT", stock)
            .env("SLEAN_LOG", log);
        let (code, out) = run_capture(cmd, &dir.join("lower.log"), LIMIT, false)?;
        if code != 0 {
            return Err(format!("{name}: slean-ir lower ended with {code}:\n{out}"));
        }
        if !dump.is_file() {
            return Err(format!("{name}: no IR was written (SLEAN_LOG=ir-dump)"));
        }
        // (no file: nothing to say)
        match refused(path, &std::fs::read_to_string(&jit).unwrap_or_default()) {
            Ok(told) => println!("ir-ownership: {name}: compiled as they were: {told}"),
            Err(e) => red.push(e),
        }
        let said = check(&checker, &dump, &dir)?;
        println!(
            "ir-ownership: {name}: {} functions read, {} refused as expected",
            said.read,
            said.no.len()
        );
        if let Err(e) = as_expected(path, &said) {
            red.push(format!("{name}: {e}"));
        }
        match functions_as_expected(path, tie(&checkers, &dump, &dir)) {
            Ok(told) => println!("ir-ownership: {told}"),
            Err(e) => red.push(e),
        }
        match inlined_as_expected(path, &inlined, tie(&checkers, &inlined, &dir)) {
            Ok(told) => println!("ir-ownership: {told}"),
            Err(e) => red.push(e),
        }
        if path == "exe" {
            let compared = [
                passes_as_expected(&damage, tie(&checkers, &damage, &dir)),
                promises_as_expected(tie(&checkers, &promises, &dir)),
                taken_as_expected(&taken, tie(&checkers, &taken, &dir), TAKEN, &[]),
                unmade_as_expected(&unmade, tie(&checkers, &unmade, &dir)),
            ];
            for c in compared {
                match c {
                    Ok(told) => println!("ir-ownership: {told}"),
                    Err(e) => red.push(e),
                }
            }
        }
    }
    if !red.is_empty() {
        return Err(format!(
            "ir-ownership: FAILED ({} kept): {}",
            dir.display(),
            red.join("; ")
        ));
    }
    let _ = std::fs::remove_dir_all(&dir);
    println!(
        "ir-ownership: OK in {:.0} s (the first checker is not proved: evidence, not a proof)",
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn said(out: &str) -> Result<Said, String> {
        parse(out)
    }

    /// spec 048 FR9: a function refused that wasn't fails, and so does one refused no more until the number says
    /// so; other lines of the log count for nothing.
    #[test]
    fn a_refusal_more_or_less_than_the_number_fails() {
        let log = |n: [usize; 9]| {
            let lines = [
                "as it was (frame): M.f: why\n",
                "as it was: M.f: why\n",
                "counts: M.f refused: why\n",
                "loop: M.f refused: why\nloop: M.g: shapes 1 2 any\n",
                "reuse: M.f refused: why\nreuse: M.g: 2 cells\n",
                "inline: M.f refused: why\n",
                "reads: M.f refused: why\n",
                "take: M.f refused: why\ntake: M.g: 2 fields\n",
                "hands: M.f refused: why\nhands: M.g: 2 counts\n",
            ];
            lines
                .iter()
                .zip(n)
                .map(|(l, n)| l.repeat(n))
                .collect::<String>()
        };
        let (path, now) = REFUSED[1];
        assert!(refused(path, &log(now)).is_ok());
        for k in 0..now.len() {
            let mut more = now;
            more[k] += 1;
            assert!(refused(path, &log(more)).unwrap_err().contains("more than"));
            if now[k] > 0 {
                more[k] -= 2;
                assert!(
                    refused(path, &log(more))
                        .unwrap_err()
                        .contains("fewer than")
                );
            }
        }
        assert!(refused("other", "").is_err());
    }

    /// spec 048 FR3: a run that read nothing, or could not read a line, is an error, not a pass.
    #[test]
    fn a_run_that_checked_nothing_fails() {
        assert!(said("").is_err());
        assert!(said("0 functions read, 0 not; 0 checks\n").is_err());
        assert!(
            said("UNREADABLE line ends early: fn\n3 functions read, 1 not; 3 checks\n").is_err()
        );
        assert!(said("MISREAD f\n3 functions read, 0 not; 3 checks\n").is_err());
    }

    /// spec 048 FR4, FR6: one difference between slean's checks and the proved ones fails, whichever check it
    /// is in, and so does a comparison of nothing, or a pass that stopped applying.
    #[test]
    fn a_difference_from_the_proved_checks_fails() {
        let out = |differ: usize, differ2: usize, differ3: usize| {
            format!(
                "90 functions: 60 yes, 20 no, 10 not in the proof; {differ} differ\n\
                 second check: 90 asked, 16 yes, 15 with a yes of both; {differ2} differ\n\
                 changed code: 80000 asked, 14000 yes, 3 refused by slean alone, 2 earlier; {differ3} differ\n"
            )
        };
        let all = tied(&out(0, 0, 0)).unwrap();
        assert_eq!(
            (all.functions, all.yes, all.asked, all.both),
            (90, 60, 90, 15)
        );
        assert_eq!((all.changes, all.changes_yes), (80000, 14000));
        assert!(tied(&out(1, 0, 0)).unwrap_err().contains("on 1 functions"));
        assert!(tied(&out(0, 2, 0)).unwrap_err().contains("the second on 2"));
        assert!(
            tied(&out(0, 0, 3))
                .unwrap_err()
                .contains("changed code on 3")
        );
        assert!(tied("").is_err());
        let nothing = "0 functions: 0 yes, 0 no, 0 not in the proof; 0 differ\n";
        let parts = |some: &str| compared(vec![tied(nothing).unwrap(), tied(some).unwrap()]);
        assert!(parts(nothing).unwrap_err().contains("nothing was compared"));
        assert_eq!(parts(&out(0, 0, 0)).unwrap(), all);

        let file = std::env::temp_dir().join(format!("slean-iro-damage-{}", std::process::id()));
        let expected = |changed: usize, unpacked: usize, fewer: usize, t: Result<Tied, String>| {
            let text = "was fn f\nfn f\n".repeat(changed)
                + &"was fn g\nshapes 0\nalone\nunseeing\nnew fn g\nsays a loop: yes\n"
                    .repeat(unpacked)
                + &"was fn h\nchange\nalone\nunseeing\nnew fn h\nsays a change: yes\n"
                    .repeat(fewer);
            std::fs::write(&file, text).unwrap();
            passes_as_expected(&file, t)
        };
        let agree = || tied(&out(0, 0, 0));
        assert!(expected(REUSES, LOOPS, COUNTS, agree()).is_ok());
        assert!(expected(REUSES - 1, LOOPS, COUNTS, agree()).is_err());
        assert!(expected(REUSES, LOOPS - 1, COUNTS, agree()).is_err());
        assert!(expected(REUSES, LOOPS, COUNTS - 1, agree()).is_err());
        assert!(expected(REUSES, LOOPS, COUNTS, tied(&out(1, 0, 0))).is_err());
        // a check that accepts everything, or not even what the pass made
        for (both, changes_yes) in [(90, 14000), (3, 14000), (15, 80000), (15, 3)] {
            let accepts = Tied {
                both,
                changes_yes,
                ..agree().unwrap()
            };
            assert!(expected(REUSES, LOOPS, COUNTS, Ok(accepts)).is_err());
        }
        let _ = std::fs::remove_file(&file);

        // calls that change an array which is held once: enough of them
        let once = |calls: usize| {
            let more = format!("second forms: {calls} calls in 7 functions\n");
            functions_as_expected("lib", tied(&(out(0, 0, 0) + &more)))
        };
        assert!(once(ONCE).unwrap().contains(&format!("{ONCE} calls")));
        assert!(once(ONCE - 1).unwrap_err().contains("lib: "));
        assert!(functions_as_expected("lib", tied(&out(0, 0, 0))).is_err());

        // promises put in on purpose: enough right ones and wrong ones, and none that only slean refuses
        let promises = |yes: usize, refused: usize, no: usize| {
            promises_as_expected(tied(&format!(
                "{} functions: {yes} yes, {no} no, 0 not in the proof; 0 differ\n\
                 promises: {refused} refused by both, 1 with another reason\n",
                yes + no
            )))
        };
        let [right, wrong] = PROMISES;
        assert!(promises(right, wrong, wrong).is_ok());
        assert!(promises(right - 1, wrong, wrong).is_err());
        assert!(promises(right, wrong - 1, wrong - 1).is_err());
        assert!(promises(right, wrong, wrong + 1).is_err());
        assert!(promises_as_expected(tied(&out(0, 0, 0))).is_err());
    }

    /// spec 048 FR10: one difference between the two versions of the check of inlining fails, and so do too few functions, too few
    /// damaged copies, a check that accepts them, and one that doesn't accept what the pass made.
    #[test]
    fn a_difference_from_the_proved_check_of_inlining_fails() {
        let file = std::env::temp_dir().join(format!("slean-iro-inlined-{}", std::process::id()));
        let with = |right: usize, asked: usize, yes: usize, differ: usize, kind: &str| {
            let text = "inline nothing: yes\n".repeat(right) + "inline nothing: no why\n";
            let text = text + "inline a call left out: no why\ninline " + kind + ": yes\n";
            std::fs::write(&file, text).unwrap();
            let out = format!(
                "9 functions: 9 yes, 0 no, 0 not in the proof; 0 differ\n\
                 inlining check: {asked} asked, {yes} yes, 3 refused by slean alone; {differ} differ\n"
            );
            inlined_as_expected("exe", &file, tied(&out))
        };
        let expected = |right, asked, yes, differ| with(right, asked, yes, differ, HARMLESS[1]);
        let [n, copies] = INLINED;
        let new = with(n, n + copies, n + 9, 0, "a call left out").unwrap_err();
        assert!(new.contains("a new kind: a call left out"), "{new}");
        assert!(expected(n, n + copies, n + 9, 0).is_ok());
        assert!(
            expected(n, n + copies, n + 9, 1)
                .unwrap_err()
                .contains("that of inlining on 1")
        );
        assert!(expected(n - 2, n - 2 + copies, n + 9, 0).is_err());
        assert!(expected(n, n + copies - 1, n + 9, 0).is_err());
        assert!(expected(n, n + copies, n + copies, 0).is_err());
        assert!(expected(n, n + copies, n - 1, 0).is_err());
        let _ = std::fs::remove_file(&file);
    }

    /// spec 048 FR25: one difference between the two versions of the check of closures that aren't made fails, and so do too few functions, too few damaged copies, one that's accepted, and a
    /// function that the check refuses as the pass made it. Where both codes have the same damage, they may do the same.
    #[test]
    fn a_difference_from_the_proved_check_of_closures_fails() {
        let file = std::env::temp_dir().join(format!("slean-iro-unmade-{}", std::process::id()));
        let with = |right: usize, wrong: usize, asked: usize, differ: usize, kind: &str| {
            let text =
                "unmake nothing: yes\n".repeat(right) + &"unmake nothing: no why\n".repeat(wrong);
            let text = text + "unmake a count one more: no why\nunmake " + kind + ": yes\n";
            std::fs::write(&file, text).unwrap();
            let out = format!(
                "9 functions: 9 yes, 0 no, 0 not in the proof; 0 differ\n\
                 closures not made: {asked} asked, {} yes, 3 refused by slean alone; {differ} differ\n",
                right + 1
            );
            unmade_as_expected(&file, tied(&out))
        };
        let [n, copies] = UNMADE;
        let both = "in both, a count one more";
        assert!(with(n, 0, n + copies, 0, both).is_ok());
        let moved = "in the old code, a closure after what follows it";
        assert!(with(n, 0, n + copies, 0, moved).is_ok());
        let accepted = with(n, 0, n + copies, 0, "a call left out").unwrap_err();
        assert!(
            accepted.contains("accepts damage: a call left out"),
            "{accepted}"
        );
        let differs = with(n, 0, n + copies, 1, both).unwrap_err();
        assert!(
            differs.contains("that of closures that aren't made on 1"),
            "{differs}"
        );
        assert!(with(n, 1, n + 1 + copies, 0, both).is_err());
        assert!(with(n - 1, 0, n - 1 + copies, 0, both).is_err());
        assert!(with(n, 0, n + copies - 1, 0, both).is_err());
        let _ = std::fs::remove_file(&file);
    }

    /// spec 048 FR22: one difference between the two versions of the check of fields taken out fails, and so do too few functions, too few damaged copies, one
    /// that's accepted, and a function that the check refuses as the pass made it. Where both codes have the same damage, they may do the same.
    #[test]
    fn a_difference_from_the_proved_check_of_fields_taken_out_fails() {
        let file = std::env::temp_dir().join(format!("slean-iro-taken-{}", std::process::id()));
        let with = |right: usize, wrong: usize, asked: usize, differ: usize, kind: &str| {
            let text =
                "take nothing: yes\n".repeat(right) + &"take nothing: no why\n".repeat(wrong);
            std::fs::write(
                &file,
                text + "take a count one more: no why\ntake " + kind + ": yes\n",
            )
            .unwrap();
            let out = format!(
                "9 functions: 9 yes, 0 no, 0 not in the proof; 0 differ\n\
                 fields taken out: {asked} asked, {} yes, 3 refused by slean alone; {differ} differ\n",
                right + 1
            );
            taken_as_expected(&file, tied(&out), TAKEN, &["a jump too many"])
        };
        let [n, copies] = TAKEN;
        let both = "in both, a count one more";
        assert!(
            with(n, 0, n + copies, 0, both)
                .unwrap()
                .contains("damaged copies, 1 accepted")
        );
        let differ = with(n, 0, n + copies, 1, both).unwrap_err();
        assert!(differ.contains("that of fields taken out on 1"), "{differ}");
        let damage = with(n, 0, n + copies, 0, "a count left out").unwrap_err();
        assert!(
            damage.contains("accepts damage: take a count left out"),
            "{damage}"
        );
        assert!(with(n, 0, n + copies, 0, "a jump too many").is_ok());
        assert!(with(n - 1, 0, n - 1 + copies, 0, both).is_err());
        assert!(with(n, 0, n + copies - 1, 0, both).is_err());
        assert!(with(n, 1, n + 1 + copies, 0, both).is_err());
        let _ = std::fs::remove_file(&file);
    }

    /// spec 048 FR4: a log is compared whole when it is compared in parts.
    #[test]
    fn a_log_in_parts_is_the_whole_log() {
        for (one, start) in [
            ("fn f of é\nown yes\n", "fn "),
            (
                "was fn f\nchange\nnew fn g\nmeets 0\nsays a change: yes\n",
                "was ",
            ),
            (
                "before fn f\nown yes\nafter fn f\ncert 0 0\ninline nothing: yes\n",
                "before ",
            ),
            (
                "before fn f\nown yes\nafter fn f\ntook 0\ntake nothing: yes\n",
                "before ",
            ),
        ] {
            for n in [1, 5, 1000] {
                let text = one.repeat(n);
                let parts = super::parts(&text);
                assert_eq!(parts.concat(), text);
                assert!(parts.iter().all(|p| p.starts_with(start)));
                assert!(parts.len() <= super::PARTS && (n < 1000 || parts.len() > 6));
            }
        }
    }

    /// spec 048 FR3: the functions refused must be the expected ones: one more fails, and so does
    /// one less, and anything unsupported.
    #[test]
    fn a_new_refusal_and_a_missing_one_both_fail() {
        let no = |names: &[&str]| -> String {
            names
                .iter()
                .map(|n| format!("NO lib {n}: why\n"))
                .collect::<String>()
                + "9 functions read, 0 not; 9 checks\n  lib no: 3 functions, 14 lines of IR\n"
        };
        let run = |path: &str, out: &str| as_expected(path, &said(out).unwrap());
        assert_eq!(run("lib", &no(&EXPECTED)), Ok(()));
        let more: Vec<&str> = EXPECTED.iter().copied().chain(["f"]).collect();
        assert!(run("lib", &no(&more)).unwrap_err().contains("refused: f"));
        assert!(
            run("lib", &no(&EXPECTED[1..]))
                .unwrap_err()
                .contains("no longer refused")
        );
        assert_eq!(run("told", &no(&[])), Ok(()));
        assert!(run("told", &no(&["f"])).is_err());
        // the reason is kept, for the known bugs
        assert_eq!(said(&no(&["g"])).unwrap().no["g"], "why\n");
        let unsupported = no(&EXPECTED) + "  lib unsupported: 2 functions, 7 lines of IR\n";
        assert!(
            run("lib", &unsupported)
                .unwrap_err()
                .contains("2 functions unsupported")
        );
    }
}
