//! spec 048 FR19: the check of a function with tests of numbers left out, beside the function as it was: `Known.Ctx.check` of
//! `proofs/known/Known.lean`, rule by rule on the same data, which is proved there: the two do the same.

use cranelift_codegen::entity::EntityRef as _;
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstructionData as I, Opcode as O, Type, Value};

use super::facts::{self, Fact, any, exact, parity};
use crate::code::{FxMap, FxSet};
use crate::jit::choices::{Edge, Func, Inst, Last};

/// What an instruction computes, as far as the check goes by it (`Known.Op`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Op {
    Const(u64),
    Add,
    Sub,
    SubOver,
    AddOver,
    And,
    Or,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Extend,
    Reduce,
    Select,
    Other,
}

/// How many bits each value has.
pub(super) type Widths = Vec<u8>;

pub(super) fn bits(t: &Widths, v: Value) -> u32 {
    t[v.index()].into()
}

/// The bits of what an instruction reads: the most that one of `reads` has.
pub(super) fn width(t: &Widths, reads: &[Value]) -> u32 {
    reads.iter().map(|v| bits(t, *v)).max().unwrap_or(0)
}

/// What the instruction `i` computes that reads `reads`, `ty` being its type: of words alone, a vector's sum is none of its bits' numbers. (Nor where one
/// that it only asks about, like a choice's condition, has more than 64: no sum of two bounds goes past 128 bits then.)
pub(super) fn op(t: &Widths, (i, ty): &(I, Type), reads: &[Value]) -> Op {
    if !ty.is_int() || ty.bits() > 64 || width(t, reads) > 64 {
        return Op::Other;
    }
    match *i {
        I::UnaryImm {
            opcode: O::Iconst,
            imm,
        } => Op::Const(imm.bits() as u64),
        I::Binary { opcode, .. } => match opcode {
            O::Iadd => Op::Add,
            O::Isub => Op::Sub,
            O::UsubOverflow => Op::SubOver,
            O::UaddOverflow => Op::AddOver,
            O::Band => Op::And,
            O::Bor => Op::Or,
            // (the count is taken modulo the bits of the word that's shifted)
            O::Ushr if bits(t, reads[0]) == width(t, reads) => Op::Shr,
            _ => Op::Other,
        },
        I::IntCompare { cond, .. } => match cond {
            IntCC::Equal => Op::Eq,
            IntCC::NotEqual => Op::Ne,
            IntCC::UnsignedLessThan => Op::Lt,
            IntCC::UnsignedLessThanOrEqual => Op::Le,
            IntCC::UnsignedGreaterThan => Op::Gt,
            IntCC::UnsignedGreaterThanOrEqual => Op::Ge,
            _ => Op::Other,
        },
        I::Unary { opcode, .. } => match opcode {
            O::Uextend => Op::Extend,
            O::Ireduce => Op::Reduce,
            _ => Op::Other,
        },
        I::Ternary {
            opcode: O::Select, ..
        } => Op::Select,
        _ => Op::Other,
    }
}

fn op_of(t: &Widths, i: &Inst) -> Op {
    op(t, &i.id, &i.reads)
}

/// What is known of values (`Known.Facts`).
#[derive(Clone, PartialEq, Debug, Default)]
pub(super) struct Facts(Vec<(Value, Fact)>);

impl Facts {
    /// `known`: by the values, in their order, each once.
    pub fn new(known: Vec<(Value, Fact)>) -> Facts {
        debug_assert!(known.is_sorted_by(|a, b| a.0 < b.0));
        Facts(known)
    }

    pub fn all(&self) -> &[(Value, Fact)] {
        &self.0
    }

    pub fn get(&self, v: Value) -> Option<Fact> {
        let at = self.0.binary_search_by_key(&v, |k| k.0).ok()?;
        Some(self.0[at].1)
    }

    /// From now on `f` alone is known of `v`. `None`: nothing is.
    pub fn put(&mut self, v: Value, f: Option<Fact>) {
        match (self.0.binary_search_by_key(&v, |k| k.0), f) {
            (Ok(at), Some(f)) => self.0[at].1 = f,
            (Err(at), Some(f)) => self.0.insert(at, (v, f)),
            (Ok(at), None) => _ = self.0.remove(at),
            (Err(_), None) => {}
        }
    }

    pub fn of(&self, w: u32, v: Value) -> Fact {
        self.get(v).unwrap_or(any(w))
    }

    /// What is known of `v` once `v` is as `f` says, too; `None`: no number is.
    fn learn(&mut self, w: u32, v: Value, f: &Fact) -> Option<()> {
        let g = self.of(w, v).both(f);
        if g.none() {
            return None;
        }
        self.put(v, Some(g));
        Some(())
    }

    /// Goes behind `i` (`Known.after`).
    pub fn after(&mut self, t: &Widths, i: &Inst) {
        let known = results(self, t, i);
        for w in i.writes.iter().skip(known.len()) {
            self.put(*w, None);
        }
        for (w, f) in i.writes.iter().zip(known) {
            self.put(*w, f.map(Fact::tidy));
        }
    }

    /// What is known where `v`, which `insts` give, is as `f` says; `None`: it never is. `n`: how far back that goes.
    fn told(&mut self, t: &Widths, insts: &[Inst], n: u32, v: Value, f: &Fact) -> Option<()> {
        self.learn(bits(t, v), v, f)?;
        if n == 0 {
            return Some(());
        }
        let g = self.of(bits(t, v), v);
        let Some(i) = maker(v, insts) else {
            return Some(());
        };
        let w = width(t, &i.reads);
        match (op_of(t, i), &i.reads[..]) {
            (Op::Extend, [a]) => self.told(t, insts, n - 1, *a, &g),
            (Op::And, [a, b]) => match g.odd {
                Some(true) => {
                    self.told(t, insts, n - 1, *a, &parity(w, true))?;
                    self.told(t, insts, n - 1, *b, &parity(w, true))
                }
                Some(false) if self.of(w, *b).odd == Some(true) => {
                    self.told(t, insts, n - 1, *a, &parity(w, false))
                }
                Some(false) if self.of(w, *a).odd == Some(true) => {
                    self.told(t, insts, n - 1, *b, &parity(w, false))
                }
                _ => Some(()),
            },
            (op, [a, b]) => {
                if g.hi != 0 && g.lo == 0 {
                    return Some(());
                }
                let yes = g.hi != 0;
                let (f, g) = (self.of(w, *a), self.of(w, *b));
                let (f, g) = match op {
                    Op::Eq => facts::when_eq(&f, &g, yes),
                    Op::Ne => facts::when_eq(&f, &g, !yes),
                    Op::Lt => facts::when_lt(&f, &g, yes),
                    Op::Ge => facts::when_lt(&f, &g, !yes),
                    Op::Gt | Op::Le => {
                        let (g, f) = facts::when_lt(&g, &f, yes == (op == Op::Gt));
                        self.learn(w, *b, &g)?;
                        return self.learn(w, *a, &f);
                    }
                    _ => return Some(()),
                };
                self.learn(w, *a, &f)?;
                self.learn(w, *b, &g)
            }
            _ => Some(()),
        }
    }

    /// What is known on the way of a branch on `c` that's gone where `c` isn't 0 (`yes`), or where it is; `None`: it's never gone.
    pub fn on(&self, t: &Widths, insts: &[Inst], c: Value, yes: bool) -> Option<Facts> {
        let mut s = self.clone();
        let is = match yes {
            true => Fact {
                lo: 1,
                ..any(bits(t, c))
            },
            false => exact(0),
        };
        s.told(t, insts, 6, c, &is)?;
        Some(s)
    }
}

/// What is known of the results of `i`, each by its number.
fn results(s: &Facts, t: &Widths, i: &Inst) -> [Option<Fact>; 2] {
    let w = width(t, &i.reads);
    let of = |k: usize| s.of(w, i.reads[k]);
    let r = i.writes.first().map_or(0, |v| bits(t, *v));
    let not = |b: Option<bool>| b.map(|b| !b);
    let two = |(f, b)| [Some(f), Some(facts::bit(b))];
    let one = match op_of(t, i) {
        Op::Const(k) => exact(u128::from(k) % (1 << r)),
        Op::Add => facts::sum(w, &of(0), &of(1)).0,
        Op::Sub => facts::less(w, &of(0), &of(1)).0,
        Op::SubOver => return two(facts::less(w, &of(0), &of(1))),
        Op::AddOver => return two(facts::sum(w, &of(0), &of(1))),
        Op::And => facts::and(&of(0), &of(1)),
        Op::Shr => match of(1) {
            by if by.lo == by.hi => facts::shr(&of(0), (by.lo % u128::from(w)) as u32),
            _ => return [None; 2],
        },
        Op::Eq => facts::bit(facts::eq(&of(0), &of(1))),
        Op::Ne => facts::bit(not(facts::eq(&of(0), &of(1)))),
        Op::Lt => facts::bit(facts::lt(&of(0), &of(1))),
        Op::Le => facts::bit(not(facts::lt(&of(1), &of(0)))),
        Op::Gt => facts::bit(facts::lt(&of(1), &of(0))),
        Op::Ge => facts::bit(not(facts::lt(&of(0), &of(1)))),
        Op::Extend => of(0),
        Op::Reduce => facts::reduce(r, &of(0)),
        Op::Select => match of(0) {
            c if c.lo > 0 => of(1),
            c if c.hi == 0 => of(2),
            _ => of(1).either(&of(2)),
        },
        Op::Or | Op::Other => return [None; 2],
    };
    [Some(one), None]
}

/// The instruction that gives `c`, if the block has it, and nothing behind it writes what it reads or gives.
fn maker(c: Value, insts: &[Inst]) -> Option<&Inst> {
    let at = insts.iter().rposition(|i| i.writes.contains(&c))?;
    let (i, behind) = (&insts[at], &insts[at + 1..]);
    let written = |v: &Value| behind.iter().any(|j| j.writes.contains(v));
    (i.writes[..] == [c] && !i.reads.contains(&c) && !i.reads.iter().any(written)).then_some(i)
}

/// What is said of a block of the new function: which one of the old it stands for, whose values its variables have, and what is known of the
/// old one's where it begins. Or it's an entrance (`asks`): it computes words of its own and goes on to a block that stands for `old`.
#[derive(Clone, Debug)]
pub(super) struct Stands {
    pub old: Block,
    pub names: Vec<(Value, Value)>,
    pub facts: Facts,
    pub asks: bool,
}

/// Which variable of the new function has the value of which one of the old.
#[derive(Default)]
struct Names {
    of: FxMap<Value, Value>,
    /// The old ones that have a name, or had one.
    named: FxSet<Value>,
}

impl Names {
    fn new(all: &[(Value, Value)]) -> Names {
        let named = all.iter().map(|n| n.1).collect();
        Names {
            of: all.iter().copied().collect(),
            named,
        }
    }

    /// Both wrote the same words to `new` and to the first ones of `old`.
    fn wrote(&mut self, new: &[Value], old: &[Value]) {
        if old.iter().any(|v| self.named.contains(v)) {
            self.of.retain(|_, v| !old.contains(v));
        }
        for w in new {
            self.of.remove(w);
        }
        for (new, old) in new.iter().zip(old) {
            self.of.insert(*new, *old);
            self.named.insert(*old);
        }
    }
}

/// Both functions, and what is said of the new one (`Known.Ctx`).
pub(super) struct Check<'a> {
    pub old: &'a Func,
    pub new: &'a Func,
    /// Whether a value isn't the same one in both functions.
    pub extra: &'a [bool],
    pub widths: &'a Widths,
    pub stands: &'a [Option<Stands>],
}

/// Whose value `v` gets where the parameters `ps` get those of `gs`.
fn given(ps: &[Value], gs: &[Value], v: Value) -> Value {
    let at = ps.iter().position(|p| *p == v);
    at.and_then(|k| gs.get(k)).copied().unwrap_or(v)
}

impl Check<'_> {
    fn is_extra(&self, v: Value) -> bool {
        self.extra[v.index()]
    }

    fn same(&self, n: &Names, new: Value, old: Value) -> bool {
        (new == old && !self.is_extra(old)) || n.of.get(&new) == Some(&old)
    }

    fn alike(&self, n: &Names, new: &[Value], old: &[Value]) -> bool {
        new.len() == old.len()
            && new
                .iter()
                .zip(old)
                .all(|(new, old)| self.same(n, *new, *old))
    }

    /// Whether these may be written side by side.
    fn pairs(&self, new: &[Value], old: &[Value]) -> bool {
        let pair = |(new, old): (&Value, &Value)| {
            (new == old && !self.is_extra(*old)) || (self.is_extra(*new) && self.is_extra(*old))
        };
        new.len() == old.len() && new.iter().zip(old).all(pair)
    }

    /// Each result of `i` is a variable of its own. (That it reads and writes words of as many bits as its variables have is so by how `width`
    /// and `op` are made.)
    fn fits(&self, i: &Inst) -> bool {
        (i.writes.iter().enumerate()).all(|(k, w)| !i.writes[..k].contains(w))
    }

    /// Whether `new` is `old` with the operands of the new function. (Two that say the same do the same with the same words only if they take
    /// them for as wide: one that extends a sign may read 8 bits or 32. So the width is part of which instruction it is, `Known.Inst.id`.)
    fn twin(&self, n: &Names, old: &Inst, new: &Inst) -> bool {
        let same_width = width(self.widths, &old.reads) == width(self.widths, &new.reads);
        same_width
            && old.id == new.id
            && op_of(self.widths, old) == op_of(self.widths, new)
            && self.alike(n, &new.reads, &old.reads)
            && self.pairs(&new.writes, &old.writes)
    }

    /// Whether `old` is a choice that the facts decide, and `new` gives the word chosen, as `u | u`.
    fn decided(&self, n: &Names, s: &Facts, old: &Inst, new: &Inst) -> bool {
        let t = self.widths;
        let ([c, a, b], [v], [u, u2], [v2]) = (
            &old.reads[..],
            &old.writes[..],
            &new.reads[..],
            &new.writes[..],
        ) else {
            return false;
        };
        if op_of(t, old) != Op::Select || op_of(t, new) != Op::Or || u != u2 {
            return false;
        }
        let of = s.of(width(t, &old.reads), *c);
        self.pairs(&[*v2], &[*v])
            && match of.lo > 0 {
                true => self.same(n, *u, *a),
                false => of.hi == 0 && self.same(n, *u, *b),
            }
    }

    /// Whether `old` is a difference that says whether it's below 0, or a sum that says whether it had room, and `new` the same one that doesn't.
    fn plain(&self, n: &Names, old: &Inst, new: &Inst) -> bool {
        let t = self.widths;
        let ([_, _], [d, o], [_, _], [d2]) = (
            &old.reads[..],
            &old.writes[..],
            &new.reads[..],
            &new.writes[..],
        ) else {
            return false;
        };
        matches!(
            (op_of(t, old), op_of(t, new)),
            (Op::SubOver, Op::Sub) | (Op::AddOver, Op::Add)
        ) && width(t, &old.reads) == width(t, &new.reads)
            && self.alike(n, &new.reads, &old.reads)
            && self.pairs(&[*d2], &[*d])
            && self.is_extra(*o)
    }

    /// Goes behind the instructions of two blocks, if they do the same.
    fn follow(&self, n: &mut Names, s: &mut Facts, old: &[Inst], new: &[Inst]) -> bool {
        old.len() == new.len()
            && old.iter().zip(new).all(|(i, j)| {
                let same = self.fits(i)
                    && self.fits(j)
                    && (self.twin(n, i, j) || self.decided(n, s, i, j) || self.plain(n, i, j));
                n.wrote(&j.writes, &i.writes);
                s.after(self.widths, i);
                same
            })
    }

    fn stand(&self, b: Block) -> Option<&Stands> {
        self.stands.get(b.index())?.as_ref()
    }

    /// Whether the new function, which goes the way `new` where the old one goes `old`, stands where the block it comes to says.
    fn edge(&self, n: &Names, s: &Facts, old: &Edge, new: &Edge) -> bool {
        let Some(t) = self.stand(new.to) else {
            return false;
        };
        let params = |f: &Func, b: Block| f.block(b).map_or(Vec::new(), |b| b.params.clone());
        let (ps, qs) = (params(self.old, old.to), params(self.new, new.to));
        let was = |v: Value| given(&ps, &old.gives, v);
        let is = |v: Value| given(&qs, &new.gives, v);
        let of = |v: Value| bits(self.widths, v);
        t.old == old.to
            && (t.names.iter()).all(|(new, old)| self.same(n, is(*new), was(*old)))
            && (ps.iter().chain(&qs)).all(|v| self.is_extra(*v) || self.same(n, is(*v), was(*v)))
            && (t.facts.all().iter()).all(|(v, f)| s.of(of(was(*v)), was(*v)).says(f))
            && ps.iter().all(|v| of(was(*v)) == of(*v))
            && qs.iter().all(|v| of(is(*v)) == of(*v))
    }

    /// Whether two blocks end alike. A branch that the facts decide is a jump.
    fn ends(&self, n: &mut Names, s: &mut Facts, insts: &[Inst], old: &Last, new: &Last) -> bool {
        let t = self.widths;
        match (old, new) {
            (Last::Jump(e), Last::Jump(g)) => self.edge(n, s, e, g),
            (Last::Ret(vs), Last::Ret(us)) => self.alike(n, us, vs),
            (Last::Other(i, es), Last::Other(j, gs)) => {
                let same = self.fits(i) && self.fits(j) && self.twin(n, i, j);
                n.wrote(&j.writes, &i.writes);
                s.after(t, i);
                same && es.len() == gs.len()
                    && es.iter().zip(gs).all(|(e, g)| self.edge(n, s, e, g))
            }
            (Last::Branch(c, y, z), Last::Branch(d, u, v)) => {
                let way =
                    |yes, e, g| (s.on(t, insts, *c, yes)).is_some_and(|s| self.edge(n, &s, e, g));
                self.same(n, *d, *c) && way(true, y, u) && way(false, z, v)
            }
            (Last::Branch(c, y, z), Last::Jump(g)) => {
                let way = |yes, e| (s.on(t, insts, *c, yes)).is_none_or(|s| self.edge(n, &s, e, g));
                way(true, y) && way(false, z)
            }
            _ => false,
        }
    }

    /// Whether an entrance goes on, by `e`, to a block that stands for `old` like itself. `f`: what is known of the old function's variables;
    /// `s`: of the new one's.
    fn goes_in(&self, old: Block, f: &Facts, n: &Names, s: &Facts, e: &Edge) -> bool {
        let Some(t) = self.stand(e.to) else {
            return false;
        };
        let ps = self.new.block(e.to).map_or(&[][..], |b| &b.params);
        let is = |v: Value| given(ps, &e.gives, v);
        let w = |v: Value| bits(self.widths, v);
        let of = |v: Value, u: Value| f.of(w(v), v).both(&s.of(w(u), u));
        let known = |(v, g): &(Value, Fact)| {
            f.of(w(*v), *v).says(g)
                || (!self.is_extra(*v) && of(*v, *v).says(g))
                || n.of.iter().any(|(u, x)| x == v && of(*v, *u).says(g))
        };
        !t.asks
            && t.old == old
            && ps.iter().all(|v| self.is_extra(*v) && w(is(*v)) == w(*v))
            && t.names
                .iter()
                .all(|(new, old)| self.same(n, is(*new), *old))
            && t.facts.all().iter().all(known)
    }

    /// An entrance: whether it computes words alone, for itself, and goes on to blocks that stand for the same one.
    fn asks(&self, t: &Stands, insts: &[Inst], last: &Last) -> bool {
        let (mut n, mut s) = (Names::new(&t.names), Facts::default());
        for i in insts {
            let alone = i.writes.iter().all(|w| self.is_extra(*w));
            if !self.fits(i) || op_of(self.widths, i) == Op::Other || !alone {
                return false;
            }
            n.wrote(&i.writes, &[]);
            s.after(self.widths, i);
        }
        match last {
            Last::Jump(e) => self.goes_in(t.old, &t.facts, &n, &s, e),
            Last::Branch(c, y, z) => [(true, y), (false, z)].iter().all(|(yes, e)| {
                let s = s.on(self.widths, insts, *c, *yes);
                s.is_some_and(|s| self.goes_in(t.old, &t.facts, &n, &s, e))
            }),
            _ => false,
        }
    }

    fn block(&self, b: Block, t: &Stands) -> bool {
        let Some(new) = self.new.block(b) else {
            return false;
        };
        let within = |(v, f): &(Value, Fact)| f.within(bits(self.widths, *v));
        if !t.facts.all().iter().all(within) {
            return false;
        }
        if t.asks {
            return self.asks(t, &new.insts, &new.last);
        }
        let Some(old) = self.old.block(t.old) else {
            return false;
        };
        let (mut n, mut s) = (Names::new(&t.names), t.facts.clone());
        self.follow(&mut n, &mut s, &old.insts, &new.insts)
            && self.ends(&mut n, &mut s, &old.insts, &old.last, &new.last)
    }

    /// Whether the new function does what the old one does, called with the same words.
    pub fn right(&self) -> bool {
        let entry = self.new.entry;
        let takes = |f: &Func| f.block(entry).map(|b| b.params.clone());
        let begins = |t: &Stands| {
            t.old == entry && t.names.is_empty() && t.facts.all().is_empty() && !t.asks
        };
        entry == self.old.entry
            && takes(self.old) == takes(self.new)
            && self.stand(entry).is_some_and(begins)
            && (self.stands.iter().enumerate())
                .all(|(j, t)| t.as_ref().is_none_or(|t| self.block(Block::new(j), t)))
    }
}
