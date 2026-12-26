//! Natural numbers known to be small, for which compiled code leaves tests and counts out (spec 015 FR46, spec 047 FR3).
//! One is known small where the code has tested that number's own tag on the way there, or the IR defines it as a literal,
//! and by nothing else: not by a type, a function's result, a join point's parameter, or an earlier turn of a loop.

use cranelift_codegen::ir::{self, InstBuilder, types};

use super::{Jit, JpScope, Translator, Work, c_fn, intern, ops};
use crate::abi::LEAN_MAX_SMALL_NAT;
use crate::c_fn::{CFn, NatOp, Word, WordOp};
use crate::name::Name;
use crate::types::{
    Alt, Arg, Callable as _, CaseOf, Expr, FnBody, Instr, IrType, LitVal, Terminal, VarId,
};

/// The most instructions of an alternative that gets two versions, and the most that versions duplicate in one function
/// (spec 015 FR46): a version is the alternative's body again, and versions nest (a parser's bounds checks on one position
/// after another), so a function's code would otherwise double with each check's depth. A loop over an array takes ten; of
/// op-bench's 127 operations none is faster with more than these, and with half as many two are slower. Twice as many of an
/// alternative that ends in one more turn of the function ([`goes_round`]), whose tests every turn would take again: `nqueens`' loop
/// over a row has 38 since a search runs inside it (spec 046 FR15).
const MAX_VERSION: [usize; 2] = [30, 60];
const MAX_VERSIONED: [usize; 2] = [120, 240];

/// A variable's definition, as far as it matters here.
#[derive(Clone, Copy)]
pub(super) enum NatDef {
    /// A literal below 2^62, a natural number or a word.
    Lit(u64),
    /// `Nat.add a b`.
    Add(VarId, VarId),
    /// The remainder by a number: of a word without a sign, of this type, or (`None`) of a natural number.
    Rem(Option<Word>, VarId),
    /// Whether two natural numbers are equal, or two words.
    Eq(VarId, VarId),
}

impl NatDef {
    /// The definition `e`, if it matters.
    pub(super) fn of(jit: &Jit, e: &Expr) -> Option<NatDef> {
        match e {
            Expr::Lit(LitVal::Num(n), _) => n.to_u64().filter(|&k| k < 1 << 62).map(NatDef::Lit),
            Expr::Fap(f, ys) => {
                let &[Arg::Var(a), Arg::Var(b)] = ys.as_slice() else {
                    return None;
                };
                match c_fn(&*jit.env, f)? {
                    CFn::Nat(NatOp::Add) => Some(NatDef::Add(a, b)),
                    CFn::Nat(NatOp::Mod) => Some(NatDef::Rem(None, b)),
                    CFn::Word(w, WordOp::Mod) if !w.is_signed() => Some(NatDef::Rem(Some(w), b)),
                    CFn::Nat(NatOp::DecEq) | CFn::Word(_, WordOp::DecEq) => Some(NatDef::Eq(a, b)),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

/// How a body ends: `c := op x y` compares two natural numbers, counts of the two may follow, and a `case` on `c`.
pub(super) struct Compared<'f> {
    /// The comparison's place in the body.
    pub at: usize,
    c: VarId,
    op: NatOp,
    sides: [VarId; 2],
    counts: &'f [Instr],
}

impl Translator<'_, '_> {
    /// spec 047 FR3: what is known of a natural number argument where the code runs.
    pub(super) fn known(&self, a: &Arg) -> ops::Known {
        let Arg::Var(x) = a else {
            return ops::Known::default();
        };
        let literal = self.literal(*x);
        ops::Known {
            small: literal.is_some() || self.facts.small.contains_key(x),
            literal,
        }
    }

    fn literal(&self, x: VarId) -> Option<u64> {
        match self.defs.get(&x) {
            Some(NatDef::Lit(k)) => Some(*k),
            _ => None,
        }
    }

    /// How much can be added to `x`, a small number, for a small sum, as far as is known.
    fn room(&self, x: VarId) -> u64 {
        let literal = self.literal(x).map(|k| LEAN_MAX_SMALL_NAT as u64 - k);
        literal
            .or_else(|| self.facts.small.get(&x).copied())
            .unwrap_or(0)
    }

    /// `a` and `k` where `x` is `a + k` or `k + a`, `k` a literal.
    fn sum_with_literal(&self, x: VarId) -> Option<(VarId, u64)> {
        let Some(&NatDef::Add(a, b)) = self.defs.get(&x) else {
            return None;
        };
        match (self.literal(a), self.literal(b)) {
            (_, Some(k)) => Some((a, k)),
            (Some(k), None) => Some((b, k)),
            (None, None) => None,
        }
    }

    /// spec 015 FR46: the sum `e` of a small number and a literal that it has room for: one addition of the boxed forms.
    pub(super) fn small_sum(&mut self, x: VarId, e: &Expr) -> Option<ir::Value> {
        if self.facts.small.is_empty() || !matches!(e, Expr::Fap(..)) {
            return None;
        }
        let (a, k) = self.sum_with_literal(x)?;
        let room = self.facts.small.get(&a)?.checked_sub(k)?;
        let v = self.get(a);
        let v = self.sum_in_room(v, k);
        self.facts.small.insert(x, room);
        Some(v)
    }

    /// The box of `k` more than the small number `v`, which has room for it.
    pub(super) fn sum_in_room(&mut self, v: ir::Value, k: u64) -> ir::Value {
        self.b.ins().iadd_imm_s(v, 2 * k as i64)
    }

    /// The variables among `ys` that the machine code for `f ys` tests to be small numbers.
    fn tested(&self, f: &Name, ys: &[Arg]) -> Vec<VarId> {
        let Some(sig) = self.jit.env.signature(f) else {
            return Vec::new();
        };
        let tested = sig.c_fn().map_or(&[][..], ops::tested);
        // (a C function has no parameter for what is erased)
        let given = sig.params().iter().zip(ys);
        let given = given.filter(|(p, _)| !matches!(p.ty, IrType::Void | IrType::Erased));
        let of = given.enumerate().filter_map(|(i, (_, a))| match a {
            Arg::Var(x) if tested.contains(&i) => Some(*x),
            _ => None,
        });
        of.collect()
    }

    /// spec 047 FR17: how many instructions behind the `k`th of `b`, an operation on numbers, count its operands. They
    /// are nothing to its fast path, which has tested that these are small.
    pub(super) fn counts_behind(&self, b: &FnBody, k: usize, e: &Expr) -> usize {
        let behind = &b.instrs[k + 1..];
        match (e, behind.first()) {
            (Expr::Fap(f, ys), Some(Instr::Inc { .. } | Instr::Dec { .. })) => {
                counts_of(&self.tested(f, ys), behind)
            }
            _ => 0,
        }
    }

    /// Whether `b` ends on a comparison ([`Compared`]). (Alternatives with the same code are one, spec 046 FR12, and
    /// what is known goes to neither.)
    pub(super) fn compared<'f>(&self, b: &'f FnBody) -> Option<Compared<'f>> {
        let Terminal::Case {
            x: c,
            x_ty: IrType::UInt8,
            alts,
            ..
        } = &b.term
        else {
            return None;
        };
        let counts = |i: &Instr| matches!(i, Instr::Inc { .. } | Instr::Dec { .. });
        let at = b.instrs.iter().rposition(|i| !counts(i))?;
        let Instr::Vdecl(x, IrType::UInt8, Expr::Fap(f, ys)) = &b.instrs[at] else {
            return None;
        };
        let &[Arg::Var(l), Arg::Var(r)] = ys.as_slice() else {
            return None;
        };
        // (one that the remainder's own code has answered, spec 015 FR115, is a `Bool` like any other)
        if self.asks.answers(*x) {
            return None;
        }
        let op = match c_fn(&*self.jit.env, f).filter(|_| x == c)? {
            CFn::Nat(op @ (NatOp::DecEq | NatOp::DecLt | NatOp::DecLe)) => op,
            _ => return None,
        };
        let (sides, counts) = ([l, r], &b.instrs[at + 1..]);
        let [yes, no] = alts.as_slice() else {
            return None;
        };
        let one = crate::conv::alpha::alpha_eq(yes.body(), no.body());
        (counts_of(&sides, counts) == counts.len() && !one).then_some(Compared {
            at,
            c: *c,
            op,
            sides,
            counts,
        })
    }

    /// spec 015 FR46: a `case` on a comparison of two natural numbers. One test of their tags chooses: both small, it
    /// branches on the comparison itself, and what comes knows them small; else on what the runtime's function answers.
    /// An alternative has one version for each, where it does less for a number known small.
    pub(super) fn compared_case<'f>(
        &mut self,
        c: &Compared<'f>,
        (tid, alts): (&CaseOf, &'f [Alt]),
        scope: &JpScope,
        work: &mut Work<'f>,
    ) {
        let [x, y] = c.sides;
        // Where `x` is `a + k`, a sum that is small says that `a` has room for `k`, if `a` is small itself: an object may
        // hold a small number too (`unsafeCast (5000000000 : Int)`), so `a`'s own tag is tested with the others.
        let sum = self.sum_with_literal(x);
        let numbers: Vec<VarId> = c.sides.into_iter().chain(sum.map(|s| s.0)).collect();
        let known = |t: &Self, v: &VarId| t.known(&Arg::Var(*v)).small;
        let words: Vec<_> = numbers
            .iter()
            .map(|v| (self.get(*v), known(self, v)))
            .collect();
        let new: Vec<VarId> = numbers
            .iter()
            .filter(|v| !known(self, v))
            .copied()
            .collect();
        let (a, b) = (words[0], words[1]);
        let small = self.b.create_block();
        let general = self.scalars(&words).map(|scalar| {
            let general = self.b.create_block();
            self.b.set_cold_block(general);
            self.b.ins().brif(scalar, small, &[], general, &[]);
            general
        });
        if general.is_none() {
            self.b.ins().jump(small, &[]);
        }

        let mut to = |t: &mut Self, holds: bool| -> [ir::Block; 2] {
            let named = |a: &Alt| matches!(a, Alt::Ctor(i, _) if i.cidx == u32::from(holds));
            let alt = alts.iter().find(|a| named(a));
            let alt = alt.or_else(|| alts.iter().find(|a| matches!(a, Alt::Default(_))));
            let Some(alt) = alt.or_else(|| alts.last().filter(|_| tid.last)) else {
                return [t.incomplete_case(); 2];
            };
            let mut known = t.facts.clone();
            let mut rooms = rooms(c.op, holds, [t.room(x), t.room(y)]).to_vec();
            rooms.extend(sum.map(|(_, k)| rooms[0].saturating_add(k)));
            for (&v, room) in numbers.iter().zip(rooms) {
                if t.literal(v).is_none() {
                    let old = known.small.get(&v).copied().unwrap_or(0);
                    known.small.insert(v, room.max(old));
                }
            }
            let block = t.b.create_block();
            if general.is_none() {
                work.push((block, alt.body(), scope.clone(), known));
                return [block; 2];
            }
            // (which limits)
            let of = usize::from(goes_round(alt.body(), t.self_id));
            let left = MAX_VERSION[of].min(MAX_VERSIONED[of].saturating_sub(t.versioned));
            let size = (!t.facts.general).then(|| t.gains(alt.body(), &new, left));
            let Some(size) = size.flatten() else {
                work.push((block, alt.body(), scope.clone(), t.facts.clone()));
                return [block; 2];
            };
            t.versioned += size;
            let other = t.b.create_block();
            t.b.set_cold_block(other);
            let mut facts = t.facts.clone();
            facts.general = true;
            work.push((other, alt.body(), scope.clone(), facts));
            work.push((block, alt.body(), scope.clone(), known));
            [block, other]
        };
        let (no, yes) = (to(self, false), to(self, true));

        let (cc, slow) = ops::nat_comparison(c.op);
        self.b.switch_to_block(small);
        let v = self.cmp_small(cc, a.0, b.0);
        self.set(c.c, v);
        self.b.ins().brif(v, yes[0], &[], no[0], &[]);
        if let Some(general) = general {
            self.b.switch_to_block(general);
            let v = self.cold_code(|t| {
                let v = match sum {
                    // (one of the two is no scalar, which is what the function is for)
                    None => t.call_c(slow, &[a.0, b.0], &[types::I64; 2], types::I8),
                    Some(_) => t.nat_cmp(c.op, a.0, b.0, [a.1, b.1]),
                };
                t.count_all(c.counts);
                v
            });
            self.set(c.c, v);
            self.b.ins().brif(v, yes[1], &[], no[1], &[]);
        }
    }

    /// The size of `b`, no more than `most`, if its code does less for one of the numbers `xs` known small: an operation
    /// that tests it, or a count of it.
    fn gains(&self, b: &FnBody, xs: &[VarId], most: usize) -> Option<usize> {
        let (mut size, mut gains) = (0, false);
        let mut bodies = vec![b];
        while let Some(b) = bodies.pop() {
            size += b.instrs.len() + 1;
            if size > most {
                return None;
            }
            for i in &b.instrs {
                match i {
                    Instr::Jdecl(_, _, b) => bodies.push(b),
                    Instr::Inc { x, .. } | Instr::Dec { x, .. } => gains |= xs.contains(x),
                    Instr::Vdecl(_, _, Expr::Fap(f, ys)) if !gains => {
                        let given = ys
                            .iter()
                            .any(|a| matches!(a, Arg::Var(x) if xs.contains(x)));
                        gains = given && self.tested(f, ys).iter().any(|x| xs.contains(x));
                    }
                    _ => {}
                }
            }
            if let Terminal::Case { alts, .. } = &b.term {
                bodies.extend(alts.iter().map(Alt::body));
            }
        }
        gains.then_some(size)
    }
}

/// Whether `b` ends, on one of its ways, in one more turn of the function `me`: a call of itself, for which it jumps to its beginning.
fn goes_round(b: &FnBody, me: u32) -> bool {
    let turn = match (b.instrs.last(), &b.term) {
        (Some(Instr::Vdecl(x, _, Expr::Fap(f, ys))), Terminal::Ret(Arg::Var(r))) => {
            x == r && !ys.is_empty() && intern(f) == me
        }
        _ => false,
    };
    let inside = |i: &Instr| matches!(i, Instr::Jdecl(_, _, b) if goes_round(b, me));
    let alts = match &b.term {
        Terminal::Case { alts, .. } => &alts[..],
        _ => &[],
    };
    turn || b.instrs.iter().any(inside) || alts.iter().any(|a| goes_round(a.body(), me))
}

/// How many of `instrs`, from the first, count one of `xs`.
fn counts_of(xs: &[VarId], instrs: &[Instr]) -> usize {
    let counts =
        |i: &&Instr| matches!(i, Instr::Inc { x, .. } | Instr::Dec { x, .. } if xs.contains(x));
    instrs.iter().take_while(counts).count()
}

/// The room of two small numbers `x` and `y` where `x op y` `holds`, or doesn't, from what they had: the smaller has the
/// room of the larger, and one more if they aren't equal.
fn rooms(op: NatOp, holds: bool, [x, y]: [u64; 2]) -> [u64; 2] {
    match (op, holds) {
        (NatOp::DecLt, true) => [x.max(y.saturating_add(1)), y],
        (NatOp::DecLt, false) => [x, y.max(x)],
        (NatOp::DecLe, true) => [x.max(y), y],
        (NatOp::DecLe, false) => [x, y.max(x.saturating_add(1))],
        (NatOp::DecEq, true) => [x.max(y); 2],
        _ => [x, y],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::CtorInfo;

    /// spec 015 FR46: what ends in a call of the function itself goes round, in a join point or an alternative as well; what
    /// calls itself before its end doesn't, nor what ends in another function's call.
    #[test]
    fn a_turn_of_a_loop_is_known_by_its_last_call() {
        let me = Name::from_dotted("T.loop");
        let of = |f: &str, ys: Vec<Arg>, r: VarId| FnBody {
            instrs: vec![Instr::Vdecl(
                2,
                IrType::Object,
                Expr::Fap(Name::from_dotted(f), ys),
            )],
            term: Terminal::Ret(Arg::Var(r)),
        };
        let x = || vec![Arg::Var(1)];
        let round = |b: &FnBody| goes_round(b, intern(&me));
        let turn = of("T.loop", x(), 2);
        assert!(round(&turn));
        assert!(!round(&of("T.loop", x(), 1)), "its result is given away");
        assert!(!round(&of("T.other", x(), 2)));
        assert!(!round(&of("T.loop", vec![], 2)), "a constant is no loop");
        let ends = |b: &FnBody| FnBody {
            instrs: vec![Instr::Jdecl(1, vec![], b.clone())],
            term: Terminal::Jmp(1, vec![]),
        };
        assert!(round(&ends(&turn)));
        assert!(!round(&ends(&of("T.other", x(), 2))));
        let ctor = |cidx| CtorInfo {
            name: Name::from_dotted("T.k"),
            cidx,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let case = |b: &FnBody| FnBody {
            instrs: vec![],
            term: Terminal::Case {
                tid: Name::from_dotted("T").into(),
                x: 1,
                x_ty: IrType::UInt8,
                alts: vec![
                    Alt::Ctor(ctor(0), of("T.other", x(), 2)),
                    Alt::Default(b.clone()),
                ],
            },
        };
        assert!(round(&case(&turn)));
        assert!(!round(&case(&of("T.other", x(), 2))));
    }
}
