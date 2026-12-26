//! spec 048 FR16: the test of the check of moves, on what the compiler compiles. With `SLEAN_LOG=moves=<file>` each function that a move is
//! left out of is written down, with what became of each move, and copies of that with a fault planted. The second judge is the one of
//! registers' check: it runs what is compiled along paths taken at random, with the function's variables beside the places, and says where an
//! instruction reads another value than it should. `cargo xtask oracle registers` holds the check's answers against the proved one's.
#![forbid(unsafe_code)]

use std::fmt::Write;

use regalloc2::{Output, Shown};
use slean_base::random::Random;

use super::super::registers;
use super::{Code, Fate, Place, Plan, check};

/// How many paths are taken through each copy.
const PATHS: usize = 20;

/// The kinds of faults.
const KINDS: [&str; 4] = ["goes", "stored", "taken", "believed"];

/// `plan` with a fault of the kind `kind`, if there's a place for one.
fn with(kind: &str, code: &Code, plan: &Plan, any: &mut Random) -> Option<Plan> {
    let mut bad = plan.clone();
    let k = any.below(plan.fates.len());
    let (_, to) = code.moves().nth(k)?;
    let fate = &mut bad.fates[k];
    match kind {
        // a move that changes something, to a register or to a slot
        "goes" | "stored" if *fate != Fate::Goes && code.is_reg(to) == (kind == "goes") => {
            *fate = Fate::Goes;
        }
        // what another register has
        "taken" => {
            let r = any.below(code.regs) as Place;
            if *fate == Fate::Takes(r) || *fate == Fate::Goes || !code.is_reg(to) {
                return None;
            }
            *fate = Fate::Takes(r);
        }
        // two registers of which the block's beginning says that they have the same value, and moves between them
        "believed" => {
            let b = code.blocks.partition_point(|e| e.moves <= k);
            let (from, to) = code.moves().nth(k)?;
            if *fate == Fate::Goes || !code.is_reg(to) {
                return None;
            }
            *fate = Fate::Goes;
            let begins = &mut bad.begins[b * code.places..][..code.places];
            begins[usize::from(from)] |= 1 << to;
            if code.is_reg(from) {
                begins[usize::from(to)] |= 1 << from;
            }
        }
        _ => return None,
    }
    Some(bad)
}

/// The function with the allocator's places, what became of its moves, and what is compiled, as numbers for the check in Lean
/// (`proofs/registers/Tie.lean`). `None`: the check of registers can't read it.
fn numbers(shown: &Shown<'_>, code: &Code, plan: &Plan, new: &Output) -> Option<String> {
    let func = |made: &Output| registers::read(shown, made).ok();
    let (old, new) = (func(shown.made)?, func(new)?);
    let mut out = registers::faults::numbers(&old, &[]);
    let mut put = |n: usize| write!(out, " {n}").unwrap_or_default();
    [code.regs, code.places].into_iter().for_each(&mut put);
    // (each of the allocator's moves, also those that the code doesn't have)
    let mut fates = vec![0; shown.made.edits.len()];
    for (&k, fate) in code.edits.iter().zip(&plan.fates) {
        fates[k as usize] = match fate {
            Fate::Stays => 0,
            Fate::Goes => 1,
            Fate::Takes(r) => 2 + usize::from(*r),
        };
    }
    put(fates.len());
    fates.into_iter().for_each(&mut put);
    put(code.blocks.len());
    plan.begins.iter().for_each(|has| put(*has as usize));
    out.push_str(&registers::faults::numbers(&new, &[]));
    Some(out)
}

/// A line for the function as it is compiled, and one for each copy with a fault planted: its kind (`none` for the function itself), whether
/// a path went astray, what the check says, and the numbers.
pub(super) fn lines(shown: &Shown<'_>, code: &Code, plan: &Plan) -> String {
    let (edits, steps) = (shown.made.edits.len(), code.steps.len());
    let mut any = Random::of_case(edits as u64, steps as u64);
    let mut out = String::new();
    let mut line = |kind: &str, plan: &Plan, any: &mut Random| {
        let new = Output {
            edits: code.left(&shown.made.edits, &plan.fates),
            ..shown.made.clone()
        };
        let stray = (0..PATHS).any(|_| registers::faults::strays(shown, &new, any).is_some());
        let judge = if stray { "stray" } else { "right" };
        let says = if check(shown.func, code, plan) {
            "yes"
        } else {
            "no"
        };
        match numbers(shown, code, plan, &new) {
            Some(numbers) => writeln!(out, "{kind} {judge} {says}{numbers}"),
            None => writeln!(out, "{kind} {judge} unread"),
        }
        .unwrap_or_default();
    };
    line("none", plan, &mut any);
    for kind in KINDS {
        if let Some(bad) = (0..20).find_map(|_| with(kind, code, plan, &mut any)) {
            line(kind, &bad, &mut any);
        }
    }
    out
}
