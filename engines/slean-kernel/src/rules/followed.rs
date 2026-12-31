//! spec 014 FR111, spec 006 FR19: what ties the machine to its proof (`proofs/kernel-decide`). A question, the terms, what the maker saw of the
//! environment, the program and the run are written down, and the proof's own checker (`Tie.lean`) holds each function's code against its term by
//! the kernel's steps and does the run again. Where it comes to `true`, that's a theorem in Lean about this very question.
//!
//! What's said of the environment (whether `Nat`, its operations and `String` are Lean's, the type of a recursor's major premise, what a text is taken
//! for, where a constant stands) is said by the kernel's own functions and not by the machine's.

use super::run::Waits;
use super::*;
use slean_base::sync::OnceLock;
use slean_term::Shape;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use std::io::Write as _;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// What the kernel says of itself, beside what the machine is given.
pub(crate) trait Kernel<'a>: World<'a> {
    fn own_of_the_rules(&mut self) -> Own;
    /// The type of `r`'s major premise.
    fn major_of(&mut self, r: &slean_term::decl::RecursorVal) -> Option<NameId>;
    /// What the text `e` is taken for.
    fn text_as_a_constructor(&mut self, e: ExprId) -> Option<ExprId>;
    /// Where the declaration stands that's being checked, among all of its environment. A constant that it may name stands before it.
    fn place(&self) -> u32;
    /// The place of `c`; `None` where the environment has none (it's a file's own, or has come from a loader).
    fn place_of(&self, c: NameId) -> Option<u32>;
}

/// The environment, with a list of all that was asked, in that order.
struct Listed<'w, W> {
    w: &'w mut W,
    asked: Vec<NameId>,
    seen: HashSet<NameId>,
}

impl<'a, W: World<'a>> World<'a> for Listed<'_, W> {
    type Terms = W::Terms;
    fn st(&self) -> &W::Terms {
        self.w.st()
    }
    fn st_mut(&mut self) -> &mut W::Terms {
        self.w.st_mut()
    }
    fn info(&mut self, c: NameId) -> Option<&'a ConstantInfo> {
        if self.seen.insert(c) {
            self.asked.push(c);
        }
        self.w.info(c)
    }
    fn made(
        &mut self,
        c: NameId,
        make: impl FnOnce(&mut W::Terms) -> Option<ConstantInfo>,
    ) -> Option<&'a ConstantInfo> {
        self.w.made(c, make)
    }
    fn body(&mut self, c: NameId, v: ExprId) -> Option<ExprId> {
        self.w.body(c, v)
    }
    fn at_levels(&mut self, e: ExprId, ps: &[NameId], ls: &[LevelId]) -> Option<(ExprId, u64)> {
        self.w.at_levels(e, ps, ls)
    }
    fn variables(&mut self, e: ExprId) -> Option<(Rc<[u32]>, u64)> {
        self.w.variables(e)
    }
    fn has_room(&self) -> bool {
        self.w.has_room()
    }
}

/// Everything by numbers, in the order in which it's written, and what something is made of before it.
#[derive(Default)]
struct Written {
    out: String,
    names: HashMap<NameId, usize>,
    levels: HashMap<LevelId, usize>,
    lists: HashMap<LevelsId, usize>,
    exprs: HashMap<ExprId, usize>,
    /// Texts and metadata, by what they say.
    others: HashMap<String, usize>,
    consts: Vec<(NameId, LevelsId)>,
    seen: HashSet<(NameId, LevelsId)>,
    infos: HashSet<NameId>,
}

/// The characters of `s`, by their numbers.
fn codes(s: &str) -> String {
    let codes: Vec<String> = s.chars().map(|c| u32::from(c).to_string()).collect();
    codes.join(" ")
}

impl Written {
    fn line(&mut self, l: std::fmt::Arguments<'_>) {
        self.out.write_fmt(l).expect("a string");
        self.out.push('\n');
    }

    /// `n a`, `n s PREFIX CHARACTERS` or `n i PREFIX NUMBER`.
    fn name(&mut self, st: &impl Terms, n: NameId) -> usize {
        use slean_term::{NameNumber::*, NameView as Is};
        if let Some(k) = self.names.get(&n) {
            return *k;
        }
        let is = match st.name_view(n) {
            Is::Anonymous => "a".to_string(),
            Is::Str(p, s) => format!("s {} {}", self.name(st, p), codes(st.str(s))),
            Is::Num(p, Small(i)) => format!("i {} {i}", self.name(st, p)),
            Is::Num(p, Big(i)) => format!("i {} {}", self.name(st, p), st.str(i)),
        };
        let k = self.names.len();
        self.names.insert(n, k);
        self.line(format_args!("n {is}"));
        k
    }

    /// `u Z LEVEL`: `Z` is 2 where the level is 0 as it stands, 1 where it's 0 whatever its parameters are.
    fn level(&mut self, st: &impl Terms, l: LevelId) -> usize {
        use slean_term::LevelView as Is;
        fn zero(st: &impl Terms, l: LevelId) -> bool {
            match st.level_view(l) {
                Is::Zero => true,
                Is::Max(a, b) => zero(st, a) && zero(st, b),
                Is::IMax(_, b) => zero(st, b),
                _ => false,
            }
        }
        if let Some(k) = self.levels.get(&l) {
            return *k;
        }
        let is = match st.level_view(l) {
            Is::Zero => "0".to_string(),
            Is::Succ(l) => format!("s {}", self.level(st, l)),
            Is::Max(a, b) => format!("m {} {}", self.level(st, a), self.level(st, b)),
            Is::IMax(a, b) => format!("i {} {}", self.level(st, a), self.level(st, b)),
            Is::Param(n) => format!("p {}", self.name(st, n)),
            Is::MVar(n) => format!("v {}", self.name(st, n)),
        };
        let k = self.levels.len();
        self.levels.insert(l, k);
        let z = u8::from(zero(st, l)) + u8::from(l == LevelId::ZERO);
        self.line(format_args!("u {z} {is}"));
        k
    }

    /// `U LEVELS`.
    fn list(&mut self, st: &impl Terms, ls: LevelsId) -> usize {
        if let Some(k) = self.lists.get(&ls) {
            return *k;
        }
        let all = st.levels(ls).iter().map(|l| self.level(st, *l) as u32);
        let all: Vec<u32> = all.collect();
        let k = self.lists.len();
        self.lists.insert(ls, k);
        self.line(format_args!("U {}", joined(&all)));
        k
    }

    /// `S K CHARACTERS`.
    fn text(&mut self, s: &str) -> usize {
        let (new, k) = (self.others.len(), self.other(format!("text {s}")));
        if k == new {
            self.line(format_args!("S {k} {}", codes(s)));
        }
        k
    }

    fn other(&mut self, s: String) -> usize {
        let k = self.others.len();
        *self.others.entry(s).or_insert(k)
    }

    fn expr(&mut self, st: &impl Terms, e: ExprId) -> usize {
        let mut all = vec![e];
        while let Some(e) = all.pop() {
            if self.exprs.contains_key(&e) {
                continue;
            }
            let shape = st.expr(e).shape();
            let parts = match shape {
                Shape::App(f, a) => vec![f, a],
                Shape::Lam(t, b) | Shape::Pi(t, b) => vec![t, b],
                Shape::Let(t, v) => vec![t, v, st.let_body(e)],
                Shape::MData(_, b) | Shape::Proj(_, b) => vec![b],
                _ => vec![],
            };
            if parts.iter().any(|p| !self.exprs.contains_key(p)) {
                all.push(e);
                all.extend(parts);
                continue;
            }
            let ps: Vec<usize> = parts.iter().map(|p| self.exprs[p]).collect();
            let is = match shape {
                Shape::BVar(i) => format!("b {i}"),
                Shape::Sort(l) => format!("s {}", self.level(st, l)),
                Shape::Const(n, ls) => {
                    if self.seen.insert((n, ls)) {
                        self.consts.push((n, ls));
                    }
                    format!("c {} {}", self.name(st, n), self.list(st, ls))
                }
                Shape::App(..) => format!("a {} {}", ps[0], ps[1]),
                Shape::Lam(..) => format!("l {} {}", ps[0], ps[1]),
                Shape::Pi(..) => format!("p {} {}", ps[0], ps[1]),
                Shape::Let(..) => format!("z {} {} {}", ps[0], ps[1], ps[2]),
                Shape::NatSmall(n) => format!("n {n}"),
                Shape::NatBig(n) => format!("n {}", st.nat(n)),
                Shape::Str(s) => format!("t {}", self.text(st.str(s))),
                Shape::MData(m, _) => format!("d {} {}", self.other(format!("data {m:?}")), ps[0]),
                Shape::Proj(i, _) => {
                    format!("j {} {i} {}", self.name(st, st.proj_struct(e)), ps[0])
                }
                // (a free variable, a metavariable: a declared type can have one, no term of a program)
                other => format!("s {}", self.other(format!("{other:?}")) + (1 << 30)),
            };
            let k = self.exprs.len();
            self.exprs.insert(e, k);
            self.line(format_args!("e {is}"));
        }
        self.exprs[&e]
    }

    /// The constants that the maker asked for, with what they are at the levels that stand here. None for one that the kernel goes by its name for,
    /// where it isn't Lean's own: what's declared of it isn't what the kernel does with it.
    fn environment<'a, W: Kernel<'a>>(&mut self, m: &Machine, w: &mut W, asked: &[NameId]) {
        let is_asked: HashSet<NameId> = asked.iter().copied().collect();
        let mut named = asked.iter();
        loop {
            let Some((n, ls)) = self.consts.pop() else {
                // (one that's in no term, a type's first constructor for `K`: at all the levels that there are)
                let Some(n) = named.next() else { break };
                if !self.infos.contains(n) {
                    // order: no two have one number
                    let mut lists: Vec<_> = self.lists.iter().map(|(ls, k)| (*k, *ls)).collect();
                    lists.sort_unstable_by_key(|l| l.0);
                    self.consts
                        .extend(lists.into_iter().map(|(_, ls)| (*n, ls)));
                }
                continue;
            };
            if !is_asked.contains(&n) {
                continue;
            }
            let Some(info) = m.info(w, n) else {
                continue;
            };
            let (c, cv) = (self.name(w.st(), n), info.cval());
            if self.infos.insert(n) {
                let ty = self.expr(w.st(), cv.ty);
                let is = match info {
                    ConstantInfo::Induct(i) => {
                        let cs: Vec<String> = i
                            .ctors
                            .iter()
                            .map(|c| self.name(w.st(), *c).to_string())
                            .collect();
                        format!("I {}", cs.join(" "))
                    }
                    ConstantInfo::Ctor(k) => format!(
                        "C {} {} {} {}",
                        self.name(w.st(), k.induct),
                        k.cidx,
                        k.num_params,
                        k.num_fields
                    ),
                    ConstantInfo::Rec(r) => {
                        let of = w.major_of(r);
                        let of = of.map_or(1 << 30, |c| self.name(w.st(), c));
                        let rules: Vec<String> = r
                            .rules
                            .iter()
                            .map(|ru| {
                                format!(
                                    "{} {} {}",
                                    self.name(w.st(), ru.ctor),
                                    ru.nfields,
                                    self.expr(w.st(), ru.rhs)
                                )
                            })
                            .collect();
                        format!(
                            "R {} {} {} {} {} {of} {}",
                            r.num_params,
                            r.num_motives,
                            r.num_minors,
                            r.num_indices,
                            u8::from(r.k),
                            rules.join(" ")
                        )
                    }
                    ConstantInfo::Defn(d) => {
                        let v = w.body(n, d.value).expect("a value");
                        format!(
                            "D {} {}",
                            self.expr(w.st(), v),
                            u8::from(d.hints == slean_term::decl::ReducibilityHints::Abbrev)
                        )
                    }
                    ConstantInfo::Thm(_) => "T".to_string(),
                    ConstantInfo::Axiom(_) => "A".to_string(),
                    ConstantInfo::Quot(_) => "X".to_string(),
                    _ => "O".to_string(),
                };
                self.line(format_args!("i {c} {ty} {is}"));
            }
            let l = self.list(w.st(), ls);
            // (only at as many levels as it takes, and where it has no loose variable, no free one and no metavariable)
            let us = w.st().levels(ls).to_vec();
            let at = |t: &mut Written, w: &mut W, e: ExprId| {
                if us.len() != cv.level_params.len() || !stands_alone(w.st(), e) {
                    return None;
                }
                let e =
                    crate::expr::instantiate_lparams(w.st_mut(), e, &cv.level_params, &us, false);
                Some(t.expr(w.st(), e))
            };
            if let Some(ty) = at(self, w, cv.ty) {
                self.line(format_args!("y {c} {l} {ty}"));
            }
            match info {
                ConstantInfo::Defn(d) => {
                    let v = w.body(n, d.value).expect("a value");
                    if let Some(v) = at(self, w, v) {
                        self.line(format_args!("v {c} {l} {v}"));
                    }
                }
                ConstantInfo::Rec(r) => {
                    for (j, ru) in r.rules.iter().enumerate() {
                        if let Some(v) = at(self, w, ru.rhs) {
                            self.line(format_args!("r {c} {j} {l} {v}"));
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// The place of the declaration that's checked, and of each constant that the maker asked for and got: `P PLACE`, `h NAME PLACE`.
    fn places<'a, W: Kernel<'a>>(&mut self, w: &mut W, asked: &[NameId]) {
        self.line(format_args!("P {}", w.place()));
        for n in asked {
            if w.info(*n).is_some() {
                let c = self.name(w.st(), *n);
                let at = w.place_of(*n).map_or("-".to_string(), |k| k.to_string());
                self.line(format_args!("h {c} {at}"));
            }
        }
    }

    /// The question `e` of this name, what came of it, and the program as it is after the run.
    fn all<'a, W: Kernel<'a>>(
        &mut self,
        m: &Machine,
        w: &mut W,
        asked: &[NameId],
        (question, e): (&str, ExprId),
        own: &Own,
        ended: Option<Ended>,
    ) {
        self.list(w.st(), LevelsId::EMPTY);
        let e = self.expr(w.st(), e);
        let ended = match ended {
            Some(Ended::True) => "true",
            Some(Ended::False) => "false",
            Some(Ended::Left) => "left",
            None => "none",
        };
        self.line(format_args!("Q {e}\nq {ended} {question:?}"));
        let ns = [
            m.n.nat_zero,
            m.n.nat_succ,
            m.n.bool_false,
            m.n.bool_true,
            m.n.string,
            m.n.quot,
        ];
        let ns = ns.map(|n| self.name(w.st(), n).to_string());
        self.line(format_args!("k {}", ns.join(" ")));
        self.line(format_args!("N {}", u8::from(own.nat)));
        self.line(format_args!("G {}", u8::from(m.goes_by_types())));
        // order: by the operations' places
        for (n, o) in nat_ops(&m.n)
            .into_iter()
            .filter_map(|n| own.ops.get(&n).map(|o| (n, o)))
        {
            let n = self.name(w.st(), n);
            self.line(format_args!("o {n} {o:?}"));
        }
        for k in 0..m.terms.len() {
            let e = m.terms[k].0;
            self.expr(w.st(), e);
            if let Shape::Str(s) = w.st().expr(e).shape() {
                let Some(is) = w.text_as_a_constructor(e) else {
                    continue;
                };
                let (e, s) = (self.expr(w.st(), is), self.text(w.st().str(s)));
                self.line(format_args!("T {s} {e}"));
            }
        }
        for k in 0..m.functions.len() {
            let e = match m.functions[k].of {
                Whose::Term(e, _) => e,
                Whose::Const(n, ls) => w.st_mut().mk_const(n, ls),
            };
            self.expr(w.st(), e);
        }
        for c in 0..m.cons.len() {
            let e = w.st_mut().mk_const(m.cons[c].name, LevelsId::EMPTY);
            self.expr(w.st(), e);
        }
        self.environment(m, w, asked);
        self.places(w, asked);
        self.program(m, w);
    }

    fn program<'a, W: Kernel<'a>>(&mut self, m: &Machine, w: &mut W) {
        for c in &m.cons {
            let e = w.st_mut().mk_const(c.name, LevelsId::EMPTY);
            let (n, e) = (self.name(w.st(), c.name), self.expr(w.st(), e));
            self.line(format_args!("K {n} {e}"));
        }
        for (e, look) in &m.terms {
            let look = match look {
                Look::Unknown => "u".to_string(),
                Look::Number(n) => format!("n {n}"),
                Look::Closure(f) => format!("f {f}"),
                Look::Is(f) => format!("i {f}"),
                Look::Con(c, its) => {
                    let its = its.iter().map(|x| {
                        if is_small(*x) {
                            word(*x)
                        } else {
                            format!("t{}", x >> 1)
                        }
                    });
                    format!("c {c} {}", its.collect::<Vec<_>>().join(" "))
                }
            };
            let e = self.exprs[e];
            self.line(format_args!("t {e} {look}"));
        }
        for f in &m.functions {
            let at = f.at.map_or("-".to_string(), |at| at.to_string());
            let is = match f.of {
                Whose::Const(n, ls) => {
                    format!("c {} {} {} {at}", self.names[&n], self.lists[&ls], f.params)
                }
                Whose::Term(e, lams) => {
                    format!("t {} {lams} {at} {}", self.exprs[&e], joined(&f.named))
                }
            };
            self.line(format_args!("f {} {is}", f.vars));
        }
        let vars = |xs: Xs| joined(&m.xs[xs.at as usize..(xs.at + xs.n) as usize]);
        for ins in &m.code {
            let is = match *ins {
                Ins::Word(x, is) => format!("w {x} {}", word(is)),
                Ins::Closed(x, k) => format!("k {x} {k}"),
                Ins::Con(x, c, xs) => format!("c {x} {c} {}", vars(xs)),
                Ins::Closure(x, f, xs) => format!("f {x} {f} {}", vars(xs)),
                Ins::Later(x, f, xs) => format!("l {x} {f} {}", vars(xs)),
                Ins::Call(x, f, xs) => format!("C {x} {f} {}", vars(xs)),
                Ins::Apply(x, f, xs) => format!("A {x} {f} {}", vars(xs)),
                Ins::Op(x, op, y, z) => format!("o {x} {op:?} {y} {z}"),
                Ins::Proj(x, y, i, of) => format!(
                    "p {x} {y} {} {i}",
                    self.names.get(&of).copied().unwrap_or(1 << 30)
                ),
                Ins::Case(x, ways, fields) => {
                    let ws = m.ways[ways.at as usize..(ways.at + ways.n) as usize]
                        .iter()
                        .filter(|w| w.of != NameId::ANONYMOUS);
                    let ws: Vec<String> = ws
                        .map(|w| format!("{} {} {}", self.names[&w.of], w.to, w.fields))
                        .collect();
                    format!("m {x} {fields} {}", ws.join(" "))
                }
                Ins::Nat(x, zero, before) => format!("n {x} {zero} {before}"),
                Ins::Twin(x, y, other) => format!("T {x} {y} {other}"),
                Ins::Same(x, y) => format!("s {x} {y}"),
                Ins::Ret(x) => format!("r {x}"),
                Ins::Goes(f, xs) => format!("g {f} {}", vars(xs)),
                Ins::Gives(f, xs) => format!("G {f} {}", vars(xs)),
                Ins::Leave => "L".to_string(),
            };
            self.line(format_args!("x {is}"));
        }
    }
}

fn joined(xs: &[u32]) -> String {
    let xs: Vec<String> = xs.iter().map(u32::to_string).collect();
    xs.join(" ")
}

fn word(x: Word) -> String {
    match x {
        HOLE => "h".to_string(),
        x if !is_small(x) => format!("r{}", x >> 1),
        x if x >> 1 < CON => format!("n{}", x >> 1),
        x if x >> 1 < IDLE => format!("c{}", (x >> 1) as u32),
        x => format!("i{}", (x >> 1) as u32),
    }
}

/// After so many instructions of a run its state is written, for the checker to compare with.
const EACH: u64 = 64;

/// The machine's run, one instruction at a time, and what it did: `I N` so many instructions, `K` one whose call's result is to be kept, `F W` one whose
/// call was found, `W WORDS` a comparison of values that needed those of these first, `O` two that were one text, `C N` the heap was copied to so many words. And now and then where it is: `S PC BASE HEAP STACK WAITS`.
/// `copy_at`: the heap is copied after so many instructions, too. `None`: it isn't done after `most` steps.
fn run<'a, W: World<'a>>(
    m: &mut Machine,
    w: &mut W,
    copy_at: u64,
    most: u64,
) -> (String, Option<Ended>, u64) {
    let mut out = String::new();
    let (mut n, mut plain, mut steps) = (0u64, 0u64, 0u64);
    let mut say = |plain: &mut u64, l: String| {
        if *plain > 0 {
            writeln!(out, "I {plain}").expect("a string");
            *plain = 0;
        }
        if !l.is_empty() {
            out.push_str(&l);
            out.push('\n');
        }
    };
    loop {
        if steps > most {
            say(&mut plain, "H".into());
            return (out, None, steps);
        }
        n += 1;
        let (pc, base, waits, heap) = (m.pc, m.base, m.waits.len(), m.heap.len());
        let ins = m.code[pc];
        let before = m.steps;
        // (exactly one instruction)
        let ended = m.go(w, before + 1);
        steps += m.steps - before;
        // (only a copy makes the heap smaller; it's the last thing that the instruction does)
        let copied = m.heap.len() < heap;
        let found = match ins {
            Ins::Later(x, ..) if m.heap.len() == heap => Some(x),
            Ins::Call(x, ..) if m.pc == pc + 1 && m.base == base && m.waits.len() == waits => {
                Some(x)
            }
            _ => None,
        };
        // (whoever waits for what's to be kept lies on whoever waits for the value)
        let mut new = m.waits[waits.min(m.waits.len())..].iter();
        if let Some(x) = found {
            say(
                &mut plain,
                format!("F {}", word(m.stack[base + x as usize])),
            );
        } else if matches!(ins, Ins::Call(..)) && new.any(|w| matches!(w, Waits::Kept(..))) {
            say(&mut plain, "K".into());
        } else if matches!(ins, Ins::Twin(..)) && m.pc == pc + 1 {
            say(&mut plain, "O".into());
        } else if matches!(ins, Ins::Same(..)) && !m.pairs.asked.is_empty() {
            let its = std::mem::take(&mut m.pairs.asked).into_iter().map(word);
            let its: Vec<String> = its.collect();
            say(&mut plain, format!("W {}", its.join(" ")));
        } else {
            plain += 1;
        }
        if let Some(ended) = ended {
            say(&mut plain, String::new());
            return (out, Some(ended), steps);
        }
        if copied {
            say(&mut plain, format!("C {}", m.heap.len()));
        }
        if copy_at > 0 && n % copy_at == 0 {
            m.copy();
            say(&mut plain, format!("C {}", m.heap.len()));
        }
        if copied || n % EACH == 0 || n < EACH {
            say(
                &mut plain,
                format!(
                    "S {} {} {} {} {}",
                    m.pc,
                    m.base,
                    m.heap.len(),
                    m.stack.len(),
                    m.waits.len()
                ),
            );
        }
    }
}

/// The question `e`, called `name`, as text: the program, a line `L`, the run, and a line `.`. And how it ended, after how many steps.
pub(crate) fn written<'a, W: Kernel<'a>>(
    w: &mut W,
    (name, e): (&str, ExprId),
    own: &Own,
    copy_at: u64,
    most: u64,
) -> (String, Option<Ended>, u64) {
    assert!(
        stands_alone(w.st(), e),
        "{name}: a question that nobody asks"
    );
    let n = Names::new(w.st_mut());
    let mut l = Listed {
        w,
        asked: Vec::new(),
        seen: HashSet::new(),
    };
    let mut m = Machine::new(&mut l, n, own.clone(), e);
    let (log, ended, steps) = run(&mut m, &mut l, copy_at, most);
    let Listed { w, asked, .. } = l;
    let mut t = Written::default();
    t.all(&m, w, &asked, (name, e), own, ended);
    t.out.push_str("L\n");
    t.out.push_str(&log);
    t.out.push_str(".\n");
    (t.out, ended, steps)
}

// ---- a whole check's questions ----

/// Where a check hands its questions over (`cargo xtask oracle decide-runs`).
pub(crate) struct Over {
    /// The proof's checker, which is asked with `--pipe`.
    pub tie: PathBuf,
    /// The directory for the questions, which official Lean is asked about, a file for each of the check's threads; and for what isn't right.
    pub out: PathBuf,
    /// Whether the check goes by the shapes of `Nat`, its operations and `String`, as the kernel does on `addDecl`: over a prelude that isn't Lean's.
    pub by_shape: bool,
}
pub(crate) static OVER: OnceLock<Over> = OnceLock::new();

/// No run that's followed may have more steps: the longest of Mathlib's has 620,030.
const MOST: u64 = 1 << 24;

/// What came of them.
#[derive(Default)]
pub(crate) struct Came {
    questions: AtomicU64,
    /// How many came to `true`, to `false`, and back to the kernel.
    ended: [AtomicU64; 3],
    steps: AtomicU64,
    longest: AtomicU64,
    /// Those that came to `true` by types: how many are found to rest on what's right, and how many aren't.
    by_types: [AtomicU64; 2],
    wrong: AtomicU64,
}
pub(crate) static CAME: Came = Came {
    questions: AtomicU64::new(0),
    ended: [const { AtomicU64::new(0) }; 3],
    steps: AtomicU64::new(0),
    longest: AtomicU64::new(0),
    by_types: [const { AtomicU64::new(0) }; 2],
    wrong: AtomicU64::new(0),
};

impl Came {
    pub fn wrong(&self, k: u64, why: &str) {
        println!("not right: question {k}: {why}");
        self.wrong.fetch_add(1, Relaxed);
    }

    /// One came to `true` by types: whether all that it rests on is right.
    pub fn by_types(&self, is_right: bool) {
        self.by_types[usize::from(!is_right)].fetch_add(1, Relaxed);
    }

    /// Whether all that was asked is right; `any`: and something was.
    pub fn all_right(&self, any: bool) -> bool {
        self.wrong.load(Relaxed) == 0 && !(any && self.questions.load(Relaxed) == 0)
    }

    pub fn said(&self) -> String {
        let n = |x: &AtomicU64| x.load(Relaxed);
        let [yes, no, left] = self.ended.each_ref().map(n);
        let [right, not] = self.by_types.each_ref().map(n);
        format!(
            "{right} come to `true` by types and rest on what's right, {not} by types alone\n{} questions: {yes} come to `true`, {no} to `false`, {left} back to the kernel; {} steps, {} in the longest; {} not right",
            n(&self.questions),
            n(&self.steps),
            n(&self.longest),
            n(&self.wrong),
        )
    }
}

/// What a thread of the check has: the checker, and the file for its questions.
struct Asked {
    checker: slean_test_env::Tie,
    questions: std::fs::File,
}

impl Asked {
    fn new(over: &Over, k: u64) -> std::io::Result<Asked> {
        Ok(Asked {
            checker: slean_test_env::Tie::start(&over.tie)?,
            questions: std::fs::File::create(over.out.join(format!("{k}.questions")))?,
        })
    }

    /// What the checker says of `text`, a program and its run. The question alone, as the text begins, goes to the file.
    fn says_of(&mut self, text: &str) -> std::io::Result<String> {
        let (question, _) = text
            .split_once("\nk ")
            .expect("a question, then the names in it");
        writeln!(self.questions, "{question}\n.")?;
        self.checker.says_of(text)
    }
}

thread_local! {
    static ASKED: RefCell<Option<Asked>> = const { RefCell::new(None) };
}

/// The question `e` of a check: its run goes to the proof's checker. Gives the question's number, and how that run ended.
pub(crate) fn hand_over<'a, W: Kernel<'a>>(
    w: &mut W,
    e: ExprId,
    over: &Over,
) -> (u64, Option<Ended>) {
    let k = CAME.questions.fetch_add(1, Relaxed);
    let own = w.own_of_the_rules();
    let (text, ended, steps) = written(w, (&k.to_string(), e), &own, 0, MOST);
    CAME.steps.fetch_add(steps, Relaxed);
    CAME.longest.fetch_max(steps, Relaxed);
    match ended {
        Some(at) => CAME.ended[at as usize].fetch_add(1, Relaxed),
        None => {
            CAME.wrong(k, "no end after so many steps that nobody follows it");
            return (k, None);
        }
    };
    let said = ASKED.with_borrow_mut(|a| {
        if a.is_none() {
            *a = Some(Asked::new(over, k)?);
        }
        a.as_mut().expect("just made").says_of(&text)
    });
    let said = said.unwrap_or_else(|e| format!("nobody says anything: {e}"));
    if said != "right" {
        CAME.wrong(k, &said);
        std::fs::write(over.out.join(format!("{k}.wrong")), &text).expect("a file");
        ASKED.set(None);
    }
    (k, ended)
}
