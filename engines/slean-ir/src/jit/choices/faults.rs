//! spec 048 FR14: the test of the check of choices, on what the compiler compiles: faults planted in the function that a choice was written
//! into, and a second judge of each, which knows nothing of the check. It runs both functions with values made up at random and says whether
//! they do the same. With `SLEAN_LOG=choices=<file>` each function with a choice is written down, before and after it, with some such copies,
//! what this judge says of each and what the check does; `cargo xtask oracle registers` holds the check's answers against the proved one's.
#![forbid(unsafe_code)]

use std::fmt::Write;

use cranelift_codegen::entity::EntityRef as _;
use cranelift_codegen::ir::{Block, Value};
use hashbrown::HashMap;
use slean_base::random::Random;

use super::{Body, Edge, Func, Inst, Kind, Last, check};

/// How many blocks a run has at most, and how many runs there are.
const LONG: usize = 120;
const RUNS: u64 = 24;

/// What the values are, and what each instruction does with them, in the run `seed`: made up, but the same for the same instruction.
struct Run {
    seed: u64,
    values: HashMap<Value, u64>,
    /// What the instructions that may do anything have read and done.
    world: u64,
}

/// A number made of all of these, another one for others.
pub(in crate::jit) fn mixed(all: impl IntoIterator<Item = u64>) -> u64 {
    let mix = |h: u64, x: u64| {
        let h = (h ^ x).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        h ^ (h >> 29)
    };
    all.into_iter().fold(0x51_7c_c1_b7, mix)
}

/// A number for what an instruction says.
fn number(i: &Inst) -> u64 {
    let said = format!("{:?}", i.id);
    mixed(said.bytes().map(u64::from))
}

impl Run {
    fn at(&self, v: Value) -> u64 {
        // (a value that nothing has given is made up, too)
        let made_up = || mixed([self.seed, v.index() as u64]);
        self.values.get(&v).copied().unwrap_or_else(made_up)
    }

    fn all(&self, vs: &[Value]) -> Vec<u64> {
        vs.iter().map(|v| self.at(*v)).collect()
    }

    fn step(&mut self, i: &Inst) -> u64 {
        let read = self.all(&i.reads);
        if i.kind == Kind::Other {
            self.world = mixed([self.world, number(i)].into_iter().chain(read.clone()));
        }
        let world = if i.kind == Kind::Other { self.world } else { 0 };
        let made = mixed(
            [self.seed, number(i), world]
                .into_iter()
                .chain(read.clone()),
        );
        for (k, w) in i.writes.iter().enumerate() {
            let v = match (i.kind, &read[..]) {
                (Kind::Choice, [c, a, b]) => [*b, *a][usize::from(is_true(*c))],
                _ => mixed([made, k as u64]),
            };
            self.values.insert(*w, v);
        }
        made
    }

    /// Runs `f` to its end, or so many blocks: where it is left, with what and in which world, and each world at a block on the way.
    fn run(&mut self, f: &Func) -> (Vec<u64>, Option<Vec<u64>>) {
        let (mut at, mut on_the_way) = (f.entry, Vec::new());
        while on_the_way.len() < LONG {
            let Some(b) = f.block(at) else {
                return (on_the_way, None);
            };
            b.insts.iter().for_each(|i| {
                self.step(i);
            });
            on_the_way.push(self.world);
            let e = match &b.last {
                Last::Jump(e) => e,
                Last::Branch(c, yes, no) => [no, yes][usize::from(is_true(self.at(*c)))],
                Last::Ret(vs) => return (on_the_way, Some(self.all(vs))),
                Last::Other(i, next) => {
                    let said = self.step(i);
                    match next.get(said as usize % (next.len() + 1)) {
                        Some(e) => e,
                        None => return (on_the_way, Some(vec![said])),
                    }
                }
            };
            let given = self.all(&e.gives);
            let params = f.block(e.to).map_or(&[][..], |b| &b.params);
            let new: Vec<_> = params.iter().copied().zip(given).collect();
            self.values.extend(new);
            at = e.to;
        }
        (on_the_way, None)
    }
}

/// Half of all words are.
fn is_true(word: u64) -> bool {
    word >> 40 & 1 == 1
}

/// Whether `old` and `new` do the same in the run `seed`: they are left with the same words after the same work, or are not left.
fn alike(old: &Func, new: &Func, seed: u64) -> bool {
    let run = |f| {
        let mut r = Run {
            seed,
            values: HashMap::new(),
            world: 0,
        };
        let (mut worlds, left) = r.run(f);
        // (the new function goes through fewer blocks)
        worlds.dedup();
        (worlds, left)
    };
    let ((a, left), (b, new_left)) = (run(old), run(new));
    match (left, new_left) {
        (Some(x), Some(y)) => a == b && x == y,
        _ => a.iter().zip(&b).all(|(x, y)| x == y),
    }
}

/// The kinds of faults.
const KINDS: [&str; 9] = [
    "swapped",
    "condition",
    "chosen",
    "dropped",
    "read",
    "early",
    "given",
    "elsewhere",
    "written",
];

/// `new` with a fault of the kind `kind` in one of the blocks that a choice was written into, if there's a place for one.
fn with(kind: &str, old: &Func, new: &Func, any: &mut Random) -> Option<Func> {
    let mut bad = new.clone();
    let changed: Vec<usize> = (0..new.blocks.len())
        .filter(|&j| new.blocks[j].is_some() && new.blocks[j] != old.blocks[j])
        .collect();
    let at = *changed.get(any.below(changed.len()))?;
    let from = old.blocks[at].as_ref()?.insts.len();
    let there: Vec<usize> = (0..new.blocks.len())
        .filter(|&j| new.blocks[j].is_some())
        .collect();
    let values: Vec<Value> = {
        let of = |b: &Body| {
            [
                &b.params[..],
                &b.insts
                    .iter()
                    .flat_map(|i| i.writes.clone())
                    .collect::<Vec<_>>()[..],
            ]
            .concat()
        };
        new.blocks.iter().flatten().flat_map(of).collect()
    };
    let another = |v: Value, any: &mut Random| {
        let w = *values.get(any.below(values.len()))?;
        (w != v).then_some(w)
    };
    let b: &mut Body = bad.blocks[at].as_mut()?;
    let n = b.insts.len() - from;
    let one = |is: &dyn Fn(&Inst) -> bool, b: &Body, any: &mut Random| {
        let all: Vec<usize> = (from..b.insts.len()).filter(|&k| is(&b.insts[k])).collect();
        all.get(any.below(all.len())).copied()
    };
    let choice = |b: &Body, any: &mut Random| one(&|i| i.kind == Kind::Choice, b, any);
    match kind {
        "swapped" => {
            let k = choice(b, any)?;
            b.insts[k].reads.swap(1, 2);
        }
        "condition" | "chosen" => {
            let k = choice(b, any)?;
            let r = if kind == "condition" {
                0
            } else {
                1 + any.below(2)
            };
            let v = another(b.insts[k].reads[r], any)?;
            b.insts[k].reads[r] = v;
        }
        "dropped" if n > 0 => {
            b.insts.remove(from + any.below(n));
        }
        "read" => {
            let k = one(&|i| i.kind == Kind::Total && !i.reads.is_empty(), b, any)?;
            let r = any.below(b.insts[k].reads.len());
            let v = another(b.insts[k].reads[r], any)?;
            b.insts[k].reads[r] = v;
        }
        "early" if n > 1 => {
            let k = from + any.below(n - 1);
            b.insts.swap(k, k + 1);
        }
        "written" if n > 0 => {
            let k = from + any.below(n);
            let w = b.insts[k].writes.first().copied()?;
            b.insts[k].writes[0] = another(w, any)?;
        }
        "given" => {
            let gives = match &mut b.last {
                Last::Jump(e) => &mut e.gives,
                Last::Ret(vs) => vs,
                _ => return None,
            };
            let k = any.below(gives.len());
            let v = another(*gives.get(k)?, any)?;
            gives[k] = v;
        }
        "elsewhere" => {
            let Last::Jump(e) = &mut b.last else {
                return None;
            };
            let to = Block::new(there[any.below(there.len())]);
            if to == e.to {
                return None;
            }
            e.to = to;
        }
        _ => return None,
    }
    Some(bad)
}

/// Two functions and the block that the first begins with, as numbers, for a check in Lean: each instruction as `inst` says it.
pub(in crate::jit) fn in_numbers(
    [old, new]: [&Func; 2],
    put: &mut dyn FnMut(u128),
    inst: &mut dyn FnMut(&Inst, &mut dyn FnMut(u128)),
) {
    let edge = |e: &Edge, put: &mut dyn FnMut(u128)| {
        put(e.to.index() as u128);
        list(&e.gives, put);
    };
    put(old.entry.index() as u128);
    for f in [old, new] {
        put(f.blocks.len() as u128);
        for b in &f.blocks {
            let Some(b) = b else {
                put(0);
                continue;
            };
            put(1);
            list(&b.params, put);
            put(b.insts.len() as u128);
            b.insts.iter().for_each(|i| inst(i, put));
            match &b.last {
                Last::Jump(e) => {
                    put(0);
                    edge(e, put);
                }
                Last::Branch(c, yes, no) => {
                    put(1);
                    put(c.index() as u128);
                    edge(yes, put);
                    edge(no, put);
                }
                Last::Ret(vs) => {
                    put(2);
                    list(vs, put);
                }
                Last::Other(i, next) => {
                    put(3);
                    inst(i, put);
                    put(next.len() as u128);
                    next.iter().for_each(|e| edge(e, put));
                }
            }
        }
    }
}

/// How many values these are, and which.
pub(in crate::jit) fn list(vs: &[Value], put: &mut dyn FnMut(u128)) {
    put(vs.len() as u128);
    vs.iter().for_each(|v| put(v.index() as u128));
}

/// `old`, `new` and the block they begin with as numbers, for the check in Lean (`proofs/choices/Tie.lean`).
fn numbers(old: &Func, new: &Func) -> String {
    // (what two instructions say, if it's the same, is one number)
    let mut said = HashMap::new();
    let mut out = String::new();
    let mut put = |n: u128| write!(out, " {n}").unwrap_or_default();
    in_numbers([old, new], &mut put, &mut |i, put| {
        let next = said.len() as u128;
        put(*said.entry(i.id).or_insert(next));
        put(match i.kind {
            Kind::Other => 0,
            Kind::Total => 1,
            Kind::Choice => 2,
        });
        list(&i.reads, put);
        list(&i.writes, put);
    });
    out
}

/// The line for a function whose choices the check can't read: they are refused.
pub(super) fn unread(old: &Func) -> String {
    format!("none right no{}\n", numbers(old, old))
}

/// The lines of the log of a check: one for a function that was made, `new` beside `old`, and one for each copy with a fault of these kinds planted.
/// Each says the fault's kind (`none` for the function itself), whether a run did otherwise than `old`, what the check says, and all of it in numbers.
/// `of` gives these three, of the function itself (`None`) or of a copy with such a fault, if there's a place for one.
pub(in crate::jit) fn judged(
    [old, new]: [&Func; 2],
    kinds: &[&str],
    mut of: impl FnMut(Option<&str>, &mut Random) -> Option<(bool, bool, String)>,
) -> String {
    let insts = |f: &Func| {
        let all = f.blocks.iter().flatten().map(|b| b.insts.len());
        all.sum::<usize>() as u64
    };
    let mut any = Random::of_case(insts(old), insts(new));
    let mut out = String::new();
    for kind in std::iter::once(None).chain(kinds.iter().copied().map(Some)) {
        if let Some((stray, accepted, numbers)) = of(kind, &mut any) {
            let judge = if stray { "stray" } else { "right" };
            let says = if accepted { "yes" } else { "no" };
            let kind = kind.unwrap_or("none");
            writeln!(out, "{kind} {judge} {says}{numbers}").unwrap_or_default();
        }
    }
    out
}

/// [`judged`] of a function with choices, `new`, beside `old`, the function before them.
pub(super) fn lines(old: &Func, new: &Func) -> String {
    judged([old, new], &KINDS, |kind, any| {
        let bad = match kind {
            Some(kind) => with(kind, old, new, any)?,
            None => new.clone(),
        };
        let stray = !(0..RUNS).all(|seed| alike(old, &bad, seed));
        Some((stray, check(old, &bad), numbers(old, &bad)))
    })
}
