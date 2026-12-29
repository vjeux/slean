//! spec 048 FR24: the test of the check of slots, on what the compiler compiles. With `SLEAN_LOG=frame-slots=<file>` each function whose
//! values are put into other slots is written down, before and after, with what is needed where each block begins and where that is, and
//! copies with a fault planted. The second judge is the one of registers' check: it runs what is compiled along paths taken at random, with
//! the function's variables beside the places, and says where an instruction reads another value than it should. `cargo xtask oracle
//! registers` holds the check's answers against the proved one's.
#![forbid(unsafe_code)]

use std::fmt::Write;

use regalloc2::{Output, Shown};
use slean_base::random::Random;

use super::super::registers::faults::{Tried, both, lines_of_a_change};
use super::{Code, Plan, Sets, Slot, add, check, each, moved};

/// The kinds of faults.
const KINDS: [&str; 4] = ["one", "step", "begins", "believed"];

/// A [`Plan`] in which each step can be told something else.
#[derive(Clone)]
pub(super) struct Told {
    /// The new slot that each step goes to.
    pub(super) to: Vec<Slot>,
    /// For each block the slots that are needed where it begins, each with the new one that its value is in.
    pub(super) begins: Vec<Vec<(Slot, Slot)>>,
    pub(super) slots: usize,
}

impl Told {
    pub(super) fn of(plan: &Plan) -> Told {
        let pair = |p: usize| plan.pairs[p];
        let blocks = plan.begins.bits.chunks(plan.begins.words);
        Told {
            to: plan.of.iter().map(|p| pair(usize::from(*p)).1).collect(),
            begins: blocks.map(|b| each(b).map(pair).collect()).collect(),
            slots: plan.slots,
        }
    }

    pub(super) fn plan(&self, code: &Code) -> Plan {
        let steps = || code.steps.iter().zip(&self.to).map(|(s, to)| (s.slot, *to));
        let mut pairs: Vec<_> = steps()
            .chain(self.begins.iter().flatten().copied())
            .collect();
        pairs.sort_unstable();
        pairs.dedup();
        let number = |x: &(Slot, Slot)| pairs.partition_point(|y| y < x);
        let mut begins = Sets::new(self.begins.len(), pairs.len());
        for (b, its) in self.begins.iter().enumerate() {
            its.iter().for_each(|x| add(begins.of_mut(b), number(x)));
        }
        Plan {
            of: steps().map(|x| number(&x) as Slot).collect(),
            begins,
            slots: self.slots,
            pairs,
        }
    }
}

/// `told` with a fault of the kind `kind`, if there's a place for one.
fn with(kind: &str, code: &Code, told: &Told, any: &mut Random) -> Option<Told> {
    let mut bad = told.clone();
    let k = any.below(code.steps.len());
    // (the new slot of a step, and another one for a value of its size)
    let (was, other) = (told.to[k], told.to[any.below(code.steps.len())]);
    let size = |to: Slot| {
        let its = told.to.iter().position(|t| *t == to)?;
        Some(code.size[usize::from(code.steps[its].slot)])
    };
    if was == other || size(was) != size(other) {
        return None;
    }
    let instead = |to: &mut Slot| {
        if *to == was {
            *to = other;
        }
    };
    let begins = bad.begins.iter_mut();
    match kind {
        // two of the new slots are one, everywhere
        "one" => {
            bad.to.iter_mut().for_each(instead);
            begins.flatten().for_each(|(_, to)| instead(to));
        }
        // a value is read from another slot, or written to one
        "step" => bad.to[k] = other,
        // a block is said to begin with a value in another slot than it's in
        "begins" => {
            let all = told.begins.iter().flatten().count();
            begins.flatten().nth(any.below(all.max(1)))?.1 = other;
        }
        // two of the new slots are one, and nobody is told that what was in the first is needed
        "believed" => {
            bad.to.iter_mut().for_each(instead);
            begins.for_each(|its| its.retain(|x| x.1 != was));
        }
        _ => return None,
    }
    Some(bad)
}

/// The function as the allocator and those before left it, as it's compiled, and for each block what is needed where it begins and where that
/// is, as numbers for the check in Lean (`proofs/registers/Tie.lean`). `None`: the check of registers can't read it.
fn numbers(
    shown: &Shown<'_>,
    made: &Output,
    new: &Output,
    code: &Code,
    told: &Told,
) -> Option<String> {
    let mut out = both(shown, made, new)?.concat();
    let mut put = |n: usize| write!(out, " {n}").unwrap_or_default();
    put(told.begins.len());
    for its in &told.begins {
        put(its.len());
        for (s, to) in its {
            let size = code.size[usize::from(*s)].into();
            let places = [*s, *to].map(|s| [1, s.into(), size]);
            places.into_iter().flatten().for_each(&mut put);
        }
    }
    Some(out)
}

/// A line for the function as it is compiled, and one for each copy with a fault planted: its kind (`none` for the function itself), whether
/// a path went astray, what the check says, and the numbers.
pub(super) fn lines(shown: &Shown<'_>, made: &Output, code: &Code, plan: &Plan) -> String {
    let mut any = Random::of_case(made.edits.len() as u64, code.steps.len() as u64);
    let tried = |told: &Told| {
        let plan = told.plan(code);
        let new = moved(made, code, &plan);
        Tried {
            says: check(shown.func, code, &plan),
            numbers: numbers(shown, made, &new, code, told),
            made: new,
        }
    };
    let told = Told::of(plan);
    let with = |kind: &str, any: &mut Random| with(kind, code, &told, any);
    lines_of_a_change(shown, &told, &KINDS, &mut any, with, tried)
}
