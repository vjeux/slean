//! spec 015 FR115: whether `a % d` is `c`, of literals `d` and `c`, without the remainder. `a - c` times the inverse of `d`'s odd part (among
//! the words of the type), with as many of its last bits moved to the top as zeros end `d`, is the quotient where `d` divides `a - c`, and
//! more than any quotient where it doesn't: a multiplication and a comparison. A remainder by a product takes two multiplications and a
//! difference before anything is compared.
#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{self, InstBuilder as _, types};

use super::small::NatDef;
use super::{Translator, ops};
use crate::abi::Runtime::*;
use crate::code::{FxMap, FxSet};
use crate::types::{Arg, FnBody, Instr, Terminal, VarId};

/// What [`Translator::leaves`] computes with, words of the type `ty`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Leaves {
    pub ty: ir::Type,
    pub rest: u64,
    pub inverse: u64,
    pub twos: u64,
    pub most: u64,
}

impl Leaves {
    /// The numbers for `d` and `c`. They are what `proofs/MachineCode.lean` asks of them (`Leaves`), or there are none: for a power of two,
    /// whose remainder is an `and`, for a `c` that nothing leaves, and for numbers that aren't of the type.
    pub fn of(ty: ir::Type, d: u64, c: u64) -> Option<Leaves> {
        let words = u64::MAX >> (64 - ty.bits());
        if c >= d || d > words || d.is_power_of_two() {
            return None;
        }
        let twos = d.trailing_zeros();
        let odd = d >> twos;
        // (`odd` is its own inverse in the last three bits, and each of Newton's steps doubles how many are right)
        let step = |i: u64, _| i.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(i)));
        let inverse = (0..5).fold(odd, step) & words;
        let is_inverse = inverse.wrapping_mul(odd) & words == 1;
        (is_inverse && odd << twos == d && twos < ty.bits()).then_some(Leaves {
            ty,
            rest: c,
            inverse,
            twos: twos.into(),
            most: (words - c) / d,
        })
    }
}

/// The remainders of a function that nobody reads but one comparison with a literal. Where the remainder stands, the code answers that
/// comparison: neither has any code of its own then.
#[derive(Default)]
pub(super) struct Asks {
    of: FxMap<VarId, Asked>,
    answers: FxSet<VarId>,
    /// A remainder that something else read.
    missed: Option<VarId>,
}

/// The variable of the comparison that asks for a remainder, and the numbers for it.
#[derive(Clone, Copy)]
pub(super) struct Asked {
    pub answer: VarId,
    /// Whether it's of two natural numbers, not of two words.
    of_nats: bool,
    leaves: Leaves,
}

impl Asks {
    /// What the remainder `x` is asked for.
    pub fn of(&self, x: VarId) -> Option<Asked> {
        self.of.get(&x).copied()
    }

    /// Whether the comparison `x` is answered where the remainder stands.
    pub fn answers(&self, x: VarId) -> bool {
        self.answers.contains(&x)
    }

    /// Notes that the code reads `x`, which has no value if it's one of the remainders ([`Asks::none_missed`]).
    pub fn is_read(&mut self, x: VarId) {
        if self.of.contains_key(&x) {
            self.missed = Some(x);
        }
    }

    /// An error where something read a remainder that the code doesn't compute.
    pub fn none_missed(&self) -> Result<(), String> {
        match self.missed {
            None => Ok(()),
            Some(x) => Err(format!("x_{x}, a remainder, is read and has no value")),
        }
    }
}

/// Counts how often `b` reads each of `xs`, counts of references aside.
fn reads(b: &FnBody, xs: &mut FxMap<VarId, u32>) {
    let mut read = |a: &Arg| {
        if let Arg::Var(x) = a
            && let Some(n) = xs.get_mut(x)
        {
            *n += 1;
        }
    };
    for i in &b.instrs {
        match i {
            Instr::Inc { .. } | Instr::Dec { .. } | Instr::Jdecl(..) => {}
            i => i.clone().each_use(&mut |a| read(a)),
        }
    }
    match &b.term {
        Terminal::Case { x, .. } => read(&Arg::Var(*x)),
        Terminal::Ret(a) => read(a),
        Terminal::Jmp(_, ys) => ys.iter().for_each(read),
        Terminal::Unreachable => {}
    }
    for i in &b.instrs {
        if let Instr::Jdecl(_, _, b) = i {
            reads(b, xs);
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            reads(a.body(), xs);
        }
    }
}

impl Translator<'_, '_> {
    /// Finds [`Asks`] in the body of a function. (A remainder that's read once more is computed, and then a comparison is the least of it.)
    pub(super) fn ask_what_is_left(&mut self, body: &FnBody) {
        let defs = &self.defs;
        let literal = |x: &VarId| match defs.get(x) {
            Some(&NatDef::Lit(n)) => Some(n),
            _ => None,
        };
        let asked = |(answer, of): (&VarId, &NatDef)| {
            let &NatDef::Eq(x, y) = of else { return None };
            let of = |r: VarId, c: VarId| {
                let Some(&NatDef::Rem(w, d)) = defs.get(&r) else {
                    return None;
                };
                let ty = w.map_or(types::I64, ops::word);
                let leaves = Leaves::of(ty, literal(&d)?, literal(&c)?)?;
                let of_nats = w.is_none();
                let answer = *answer;
                Some((
                    r,
                    Asked {
                        answer,
                        of_nats,
                        leaves,
                    },
                ))
            };
            of(x, y).or_else(|| of(y, x))
        };
        let mut of: FxMap<VarId, Asked> = defs.iter().filter_map(asked).collect();
        if of.is_empty() {
            return;
        }
        let mut read = of.keys().map(|r| (*r, 0)).collect();
        reads(body, &mut read);
        of.retain(|r, _| read[r] == 1);
        let answers = of.values().map(|asked| asked.answer).collect();
        self.asks = Asks {
            of,
            answers,
            missed: None,
        };
    }

    /// What `asked` asks of the remainder of `ys`, a number and a literal: 0 or 1.
    pub(super) fn answer(&mut self, asked: Asked, ys: &[Arg]) -> ir::Value {
        let (a, small) = (self.arg(&ys[0]), self.known(&ys[0]).small);
        match asked.of_nats {
            false => self.leaves(a, asked.leaves),
            true => {
                let d = self.arg(&ys[1]);
                self.nat_leaves(a, d, small, asked.leaves)
            }
        }
    }

    /// Whether the word `a` leaves `of`'s rest.
    pub(super) fn leaves(&mut self, a: ir::Value, of: Leaves) -> ir::Value {
        let [rest, inverse, twos, most] =
            [of.rest, of.inverse, of.twos, of.most].map(|n| self.b.ins().iconst(of.ty, n as i64));
        let above = self.b.ins().isub(a, rest);
        let product = self.b.ins().imul(above, inverse);
        let quotient = self.b.ins().rotr(product, twos);
        let within = IntCC::UnsignedLessThanOrEqual;
        self.b.ins().icmp(within, quotient, most)
    }

    /// Whether the natural number `a` leaves `of`'s rest by `d`, the literal, and `small`: whether it's known to be a small one. The
    /// runtime divides one that isn't, and leaves a small one, as `d` is.
    pub(super) fn nat_leaves(
        &mut self,
        a: ir::Value,
        d: ir::Value,
        small: bool,
        of: Leaves,
    ) -> ir::Value {
        self.where_small(
            &[(a, small)],
            types::I8,
            |t| {
                let n = t.unbox_small(a);
                t.leaves(n, of)
            },
            |t| {
                let two = [types::I64; 2];
                let left = t.call_c(lean_nat_big_mod, &[a, d], &two, types::I64);
                let rest = t.b.ins().iconst(types::I64, of.rest as i64);
                let rest = t.box_usize_small(rest);
                t.b.ins().icmp(IntCC::Equal, left, rest)
            },
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What [`Translator::leaves`]'s instructions make of `a`.
    fn of_these(a: u64, of: Leaves) -> bool {
        let words = u64::MAX >> (64 - of.ty.bits());
        let product = a.wrapping_sub(of.rest).wrapping_mul(of.inverse) & words;
        let up = (of.ty.bits() - of.twos as u32) % 64;
        let quotient = (product >> of.twos | product << up) & words;
        let quotient = if of.twos == 0 { product } else { quotient };
        quotient <= of.most
    }

    /// spec 015 FR115: code that reads a remainder whose value it doesn't compute doesn't come out of the compiler.
    #[test]
    fn a_remainder_without_a_value_is_never_read() {
        let (x, answer) = (3, 4);
        let leaves = Leaves::of(types::I32, 3, 0).unwrap();
        let asked = Asked {
            answer,
            of_nats: false,
            leaves,
        };
        let mut asks = Asks {
            of: [(x, asked)].into_iter().collect(),
            answers: [answer].into_iter().collect(),
            missed: None,
        };
        asks.is_read(answer);
        assert!(asks.none_missed().is_ok() && asks.answers(answer) && !asks.answers(x));
        asks.is_read(x);
        assert!(asks.none_missed().unwrap_err().contains("x_3"));
    }

    /// spec 015 FR115: for every divisor and every number that it may leave, of 8 bits all of them and at the edges of the others: the
    /// answer is the remainder's. No numbers for a power of two, for what no number leaves, and for a divisor that isn't of the type.
    #[test]
    fn a_number_leaves_what_its_remainder_says() {
        for d in 0..=0x1ff_u64 {
            for c in 0..=d + 1 {
                let of = Leaves::of(types::I8, d, c);
                let some = d <= 0xff && !d.is_power_of_two() && d != 0 && c < d;
                assert_eq!(of.is_some(), some, "{d} {c}");
                for a in 0..=0xff {
                    assert!(
                        of.is_none_or(|of| of_these(a, of) == (a % d == c)),
                        "{a} % {d} == {c}"
                    );
                }
            }
        }
        for ty in [types::I16, types::I32, types::I64] {
            let words = u64::MAX >> (64 - ty.bits());
            let edges = (0..ty.bits())
                .flat_map(|k| (0..7).map(move |by| (1u64 << k).wrapping_add(by).wrapping_sub(3)));
            let some = [
                10,
                60,
                100,
                360,
                1000,
                6700417,
                1_000_000_007,
                3_u64.pow(40),
            ];
            let numbers = edges
                .chain(some)
                .chain((0..5).map(|by| words - by))
                .filter(|n| *n <= words);
            let numbers: Vec<u64> = numbers.collect();
            for d in numbers
                .iter()
                .copied()
                .filter(|d| *d > 2 && !d.is_power_of_two())
            {
                for c in [0, 1, d / 2, d - 2, d - 1] {
                    let of = Leaves::of(ty, d, c).unwrap();
                    let near = [0, d, words / d * d]
                        .map(|n| [n.wrapping_add(c), n.wrapping_add(c).wrapping_sub(1)]);
                    for a in numbers.iter().copied().chain(near.into_iter().flatten()) {
                        let a = a & words;
                        assert_eq!(of_these(a, of), a % d == c, "{a} % {d} == {c} ({ty})");
                    }
                }
            }
        }
    }
}
