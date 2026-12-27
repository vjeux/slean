//! spec 048 FR20: the test of the check of tests that were left out, on what the compiler compiles: faults planted in the function that is made
//! and in what is said of it, and a second judge of each, which knows nothing of the check. It runs both functions with numbers made up at
//! random and says whether they do the same. With `SLEAN_LOG=known=<file>` each function that something was left out of is written down, with
//! some such copies, what this judge says of each and what the check does; `cargo xtask oracle registers` holds the check's answers against
//! the proved one's.

use std::fmt::Write;

use cranelift_codegen::entity::EntityRef as _;
use cranelift_codegen::ir::{Block, InstructionData as I, Opcode as O, Value};
use hashbrown::HashMap;
use slean_base::random::Random;

use super::check::{Check, Op, Stands, bits, op, width};
use super::facts::{Fact, any};
use crate::jit::choices::faults::{in_numbers, judged, list, mixed};
use crate::jit::choices::{Body, Edge, Func, Inst, Kind, Last};

/// How many blocks a run has at most, and how many runs there are.
const LONG: usize = 160;
const RUNS: u64 = 24;

/// In how many blocks a place for a fault is looked for.
const TRIES: usize = 8;

/// A run of one of the functions, with numbers made up: the same for the same instruction that has read the same.
struct Run<'a> {
    of: &'a Check<'a>,
    seed: u64,
    values: HashMap<Value, u64>,
    /// What the instructions that may do anything have read and done.
    world: u64,
}

impl Run<'_> {
    /// A number like those that programs have: mostly a small one with its tag, now and then an address, or a large one.
    fn number(&self, h: u64, w: u32) -> u64 {
        let n = match h % 16 {
            0..10 => 2 * (h >> 4 & 7) + 1,
            10 => u64::MAX - 2 * (h >> 4 & 3),
            11 => h >> 4 & 3,
            12 => (h >> 4) | 1,
            _ => (h >> 8) & !7,
        };
        n & (any(w).hi as u64)
    }

    fn at(&self, v: Value) -> u64 {
        let w = bits(self.of.widths, v);
        // (a value that nothing has given is made up, too)
        let made_up = || self.number(mixed([self.seed, v.index() as u64]), w);
        self.values.get(&v).copied().unwrap_or_else(made_up)
    }

    fn all(&self, vs: &[Value]) -> Vec<u64> {
        vs.iter().map(|v| self.at(*v)).collect()
    }

    /// Runs `i`, and says of an instruction that may do anything a number for the way it goes.
    fn step(&mut self, i: &Inst) -> u64 {
        let t = self.of.widths;
        let (read, w) = (self.all(&i.reads), width(t, &i.reads));
        let most = any(w).hi as u64;
        let word = |b: bool| [u64::from(b), 0];
        let made = match (op(t, &i.id, &i.reads), &read[..]) {
            (Op::Const(k), _) => [k, 0],
            (Op::Add, [a, b]) => [a.wrapping_add(*b) & most, 0],
            (Op::Sub, [a, b]) => [a.wrapping_sub(*b) & most, 0],
            (Op::AddOver, [a, b]) => {
                let sum = u128::from(*a) + u128::from(*b);
                [sum as u64 & most, (sum > u128::from(most)).into()]
            }
            (Op::SubOver, [a, b]) => [a.wrapping_sub(*b) & most, (a < b).into()],
            (Op::And, [a, b]) => [a & b, 0],
            (Op::Or, [a, b]) => [a | b, 0],
            (Op::Shr, [a, b]) => [a >> (b % u64::from(w)), 0],
            (Op::Eq, [a, b]) => word(a == b),
            (Op::Ne, [a, b]) => word(a != b),
            (Op::Lt, [a, b]) => word(a < b),
            (Op::Le, [a, b]) => word(a <= b),
            (Op::Gt, [a, b]) => word(a > b),
            (Op::Ge, [a, b]) => word(a >= b),
            (Op::Extend | Op::Reduce, [a]) => [*a, 0],
            (Op::Select, [c, a, b]) => [if *c != 0 { *a } else { *b }, 0],
            _ => return self.anything(i, read),
        };
        for (v, n) in i.writes.iter().zip(made) {
            let n = n & any(bits(t, *v)).hi as u64;
            self.values.insert(*v, n);
        }
        0
    }

    /// An instruction of which the check knows nothing.
    fn anything(&mut self, i: &Inst, read: Vec<u64>) -> u64 {
        let said = format!("{:?}", i.id);
        let said = mixed(said.bytes().map(u64::from));
        let is_word = matches!(
            i.id.0.opcode(),
            O::Icmp | O::Imul | O::Ishl | O::Sshr | O::Sextend
        );
        // (one that computes words alone gives the same in any world)
        let world = if is_word { 0 } else { self.world };
        let made = mixed([self.seed, said, world].into_iter().chain(read));
        if !is_word {
            self.world = mixed([self.world, made]);
        }
        for (k, v) in i.writes.iter().enumerate() {
            let n = self.number(mixed([made, k as u64]), bits(self.of.widths, *v));
            self.values.insert(*v, n);
        }
        made
    }

    /// Calls `f` with words made up by their places, and runs it to its end, or so many blocks: where it is left, with what and in which world,
    /// and each world at a block on the way.
    fn run(&mut self, f: &Func) -> (Vec<u64>, Option<Vec<u64>>) {
        let (mut at, mut on_the_way) = (f.entry, vec![self.world]);
        for (k, p) in f.block(at).iter().flat_map(|b| &b.params).enumerate() {
            let n = self.number(
                mixed([self.seed, 1 << 40, k as u64]),
                bits(self.of.widths, *p),
            );
            self.values.insert(*p, n);
        }
        for _ in 0..LONG {
            let Some(b) = f.block(at) else {
                return (on_the_way, None);
            };
            for i in &b.insts {
                self.step(i);
                if on_the_way.last() != Some(&self.world) {
                    on_the_way.push(self.world);
                }
            }
            let e = match &b.last {
                Last::Jump(e) => e,
                Last::Branch(c, yes, no) => [no, yes][usize::from(self.at(*c) != 0)],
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

/// Whether both functions do the same in the run `seed`: they are left with the same words after the same work, or are not left.
fn alike(of: &Check, seed: u64) -> bool {
    let run = |f| {
        let mut r = Run {
            of,
            seed,
            values: HashMap::new(),
            world: seed,
        };
        r.run(f)
    };
    let ((a, left), (b, new_left)) = (run(of.old), run(of.new));
    match (left, new_left) {
        (Some(x), Some(y)) => a == b && x == y,
        _ => a.iter().zip(&b).all(|(x, y)| x == y),
    }
}

/// The kinds of faults: in the function, then in what is said of it.
const KINDS: [&str; 15] = [
    "order",
    "narrow",
    "way",
    "read",
    "dropped",
    "written",
    "given",
    "elsewhere",
    "chosen",
    "asked",
    "bound",
    "huge",
    "odd",
    "name",
    "stands",
];

/// The new function and what is said of it, with a fault of the kind `kind`, if there's a place for one.
fn with(kind: &str, of: &Check, any_: &mut Random) -> Option<(Func, Vec<Option<Stands>>)> {
    let (mut new, mut stands) = (of.new.clone(), of.stands.to_vec());
    let there: Vec<usize> = (0..stands.len()).filter(|&j| stands[j].is_some()).collect();
    let at = *there.get(any_.below(there.len()))?;
    let values: Vec<Value> = (new.blocks.iter().flatten())
        .flat_map(|b| {
            b.params
                .iter()
                .chain(b.insts.iter().flat_map(|i| &i.writes))
        })
        .copied()
        .collect();
    let another = |v: Value, any_: &mut Random| {
        let w = *values.get(any_.below(values.len()))?;
        (w != v && bits(of.widths, w) == bits(of.widths, v)).then_some(w)
    };
    // (the first block, not one drawn)
    let at = if kind == "order" {
        new.entry.index()
    } else {
        at
    };
    let widths = of.widths;
    let narrower = |v: Value| {
        values
            .iter()
            .copied()
            .find(|w| bits(widths, *w) < bits(widths, v))
    };
    let b: &mut Body = new.blocks[at].as_mut()?;
    let t: &mut Stands = stands[at].as_mut()?;
    match kind {
        // the words that the function is called with in another order, or one of them less
        "order" => match b.params.len() {
            0 => return None,
            1 => _ = b.params.pop(),
            n => b.params.swap(any_.below(n - 1), n - 1),
        },
        // a word of fewer bits than the block behind says it gets
        "narrow" => {
            let e = match &mut b.last {
                Last::Jump(e) | Last::Branch(_, e, _) => e,
                _ => return None,
            };
            let k = any_.below(e.gives.len());
            let v = e.gives.get_mut(k)?;
            *v = narrower(*v)?;
        }
        // a bound that is so of any word, and past what a sum can be worked out with
        "huge" => {
            let v = b
                .params
                .first()
                .or_else(|| b.insts.first()?.reads.first())?;
            let any_word = Fact {
                hi: u128::MAX,
                ..any(bits(widths, *v))
            };
            t.facts.put(*v, Some(any_word));
        }
        // the other way of a branch, or of one that is a jump now
        "way" => {
            let old = of.old.block(t.old)?;
            match (&mut b.last, &old.last) {
                (Last::Branch(_, yes, no), _) => std::mem::swap(yes, no),
                (Last::Jump(e), Last::Branch(_, yes, no)) => {
                    let goes = of.stands.get(e.to.index())?.as_ref()?.old;
                    let other = if goes == yes.to { no } else { yes };
                    let to = (0..stands.len()).find(|&j| {
                        of.stands[j]
                            .as_ref()
                            .is_some_and(|s| s.old == other.to && !s.asks)
                    })?;
                    *e = Edge {
                        to: Block::new(to),
                        gives: other.gives.clone(),
                    };
                }
                _ => return None,
            }
        }
        "read" => {
            let k = any_.below(b.insts.len());
            let i = b.insts.get_mut(k)?;
            let r = any_.below(i.reads.len());
            i.reads[r] = another(*i.reads.get(r)?, any_)?;
        }
        "dropped" => {
            let k = any_.below(b.insts.len());
            (k < b.insts.len()).then(|| b.insts.remove(k))?;
        }
        "written" => {
            let k = any_.below(b.insts.len());
            let w = b.insts.get_mut(k)?.writes.first_mut()?;
            *w = another(*w, any_)?;
        }
        "given" | "elsewhere" => {
            let e = match &mut b.last {
                Last::Jump(e) | Last::Branch(_, e, _) => e,
                _ => return None,
            };
            if kind == "given" {
                let k = any_.below(e.gives.len());
                let v = e.gives.get_mut(k)?;
                *v = another(*v, any_)?;
            } else {
                let to = Block::new(there[any_.below(there.len())]);
                let params = |b: Block| of.new.block(b).map(|b| b.params.len());
                if to == e.to || params(to) != params(e.to) {
                    return None;
                }
                e.to = to;
            }
        }
        // a choice that isn't decided, or is for the other word
        "chosen" => {
            let old = &of.old.block(t.old)?.insts;
            let chooses = |k: &usize| op(of.widths, &old[*k].id, &old[*k].reads) == Op::Select;
            let all: Vec<usize> = (0..old.len().min(b.insts.len())).filter(chooses).collect();
            let k = *all.get(any_.below(all.len()))?;
            let word = old[k].reads[1 + any_.below(2)];
            let or = I::Binary {
                opcode: O::Bor,
                args: [Value::new(0); 2],
            };
            b.insts[k] = Inst {
                id: (or, old[k].id.1),
                kind: Kind::Total,
                reads: smallvec::smallvec![word, word],
                writes: b.insts[k].writes.clone(),
            };
        }
        // an entrance that asks for one number less
        "asked" => {
            t.asks.then_some(())?;
            let k = b
                .insts
                .iter()
                .position(|i| op(of.widths, &i.id, &i.reads) == Op::And)?;
            let one = *b.insts[k].reads.last()?;
            b.insts[k].reads[0] = one;
        }
        "bound" | "odd" => {
            let all = t.facts.all().to_vec();
            let (v, f) = *all.get(any_.below(all.len()))?;
            let most = any(bits(of.widths, v)).hi;
            let was = f;
            let f = match kind {
                "odd" => Fact {
                    odd: Some(f.odd != Some(true)),
                    ..f
                },
                _ if f.lo < f.hi && any_.below(2) == 0 => Fact { lo: f.hi, ..f },
                _ => Fact {
                    lo: f.lo,
                    hi: f.lo.max(1).min(most),
                    ..f
                },
            };
            // (as much as was said, or less, is no fault)
            if was.says(&f) {
                return None;
            }
            t.facts.put(v, Some(f));
        }
        "name" => {
            let k = any_.below(t.names.len());
            let n = t.names.get_mut(k)?;
            n.1 = another(n.1, any_)?;
        }
        "stands" => {
            let to = there[any_.below(there.len())];
            let old = of.stands[to].as_ref()?.old;
            if old == t.old {
                return None;
            }
            t.old = old;
        }
        _ => return None,
    }
    Some((new, stands))
}

/// Both functions, what is said of the new one, and the block they begin with, as numbers, for the check in Lean (`proofs/known/Tie.lean`).
fn numbers(of: &Check) -> String {
    let mut said = HashMap::new();
    let mut out = String::new();
    let mut put = |n: u128| write!(out, " {n}").unwrap_or_default();
    let t = of.widths;
    in_numbers([of.old, of.new], &mut put, &mut |i, put| {
        let next = said.len() as u128;
        // (what two instructions say, if it's the same and of words as wide, is one number)
        put(*said.entry((i.id, width(t, &i.reads))).or_insert(next));
        let op = op(t, &i.id, &i.reads);
        let kinds = [
            Op::Add,
            Op::Sub,
            Op::SubOver,
            Op::AddOver,
            Op::And,
            Op::Or,
            Op::Shr,
            Op::Eq,
            Op::Ne,
            Op::Lt,
            Op::Le,
            Op::Gt,
            Op::Ge,
            Op::Extend,
            Op::Reduce,
            Op::Select,
            Op::Other,
        ];
        match op {
            Op::Const(k) => {
                put(0);
                put(k.into());
            }
            op => put(1 + kinds.iter().position(|k| *k == op).unwrap_or(16) as u128),
        }
        put(width(t, &i.reads).into());
        put(i.writes.len() as u128);
        i.writes.iter().for_each(|w| put(bits(t, *w).into()));
        list(&i.reads, put);
        list(&i.writes, put);
    });
    put(t.len() as u128);
    t.iter().for_each(|w| put((*w).into()));
    put(of.extra.len() as u128);
    of.extra.iter().for_each(|e| put((*e).into()));
    put(of.stands.len() as u128);
    for s in of.stands {
        let Some(s) = s else {
            put(0);
            continue;
        };
        put(1);
        put(s.old.index() as u128);
        put(s.asks.into());
        put(s.names.len() as u128);
        for (new, old) in &s.names {
            put(new.index() as u128);
            put(old.index() as u128);
        }
        put(s.facts.all().len() as u128);
        for (v, f) in s.facts.all() {
            put(v.index() as u128);
            put(f.lo);
            put(f.hi);
            put(f.odd.map_or(2, u128::from));
        }
    }
    out
}

/// [`judged`] of the function that `of` is about.
pub(super) fn lines(of: &Check) -> String {
    judged([of.old, of.new], &KINDS, |kind, any_| {
        let (new, stands) = match kind {
            // (many a block has no place for it)
            Some(kind) => (0..TRIES).find_map(|_| with(kind, of, any_))?,
            None => (of.new.clone(), of.stands.to_vec()),
        };
        let of = Check {
            new: &new,
            stands: &stands,
            ..*of
        };
        let stray = !(0..RUNS).all(|seed| alike(&of, seed));
        Some((stray, of.right(), numbers(&of)))
    })
}
