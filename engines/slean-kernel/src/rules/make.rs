//! A function's instructions, from its term alone.
//!
//! What's looked at is a term under an environment, and what becomes of its value: the arguments that it gets, the fields that are taken of it
//! ([`At`], [`Frame`]). Each step of [`Machine::step`] and [`Machine::unfold`] is one of the kernel's own on that. Where none is made any more,
//! the value is an instruction's ([`Machine::value`]), and what becomes of it follows.

use super::*;
use slean_term::decl::{RecursorRule, RecursorVal, ReducibilityHints};
use slean_term::{Shape, StrId};
use std::cell::Cell;

// How large a function gets. Past each of these it makes the call that it would make anyway, or the kernel answers: they say how fast the code is,
// never what it gives. (Dec 28, the theorems of three projects: with twice as much of any of them none takes fewer steps. With half as many choices
// they take 1.5 to 9% more, with half of the others none; with none of the first two 1.5 to 3 times as many.)

/// How many definitions, rules, shared terms and ways of a choice are put into one function.
const UNFOLDS: u32 = 200;

/// How many choices stand in one another.
const CHOICES: u32 = 8;

/// How many parts of terms are looked at for one function. Past that each is a function of its own, which is made if somebody calls it: a term
/// can have far more parts written out than it has in memory.
const PARTS: u32 = 1 << 10;

/// The most constructors of a type whose recursor is known here, and the most fields of one. Each has a way, and each way has all of the recursor's
/// arguments: a million of them with so many.
const WAYS: usize = 1 << 10;

/// The steps that looking at a part of a term counts for: 180 to 200 ns where an instruction takes 20 to 24 (Dec 28, the laws and Mathlib).
const A_PART: u64 = 8;

/// What a term's variable is, by its number in [`Under::slots`].
pub(super) type Slot = u32;

/// An environment, by the number of its last variable in [`Under::envs`]; each has the one before it.
pub(super) type Env = u32;
/// The variables that the function's term names. (Closed terms name none.)
pub(super) const OUTER: Env = u32::MAX;

#[derive(Clone, Copy)]
pub(super) enum Val {
    Var(Var),
    /// A term that nobody has needed yet.
    Term(ExprId, Env),
    /// A term that's the constructor of this name with these fields ([`Under::fields`]), and that nobody has needed as a whole.
    Made(ExprId, Env, NameId, Xs),
}

/// What nobody computes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Idle {
    Type,
    Proof,
}

/// Code under way.
pub(super) struct Under {
    next: Var,
    slots: Vec<Val>,
    /// The term that each of them stands for, which it keeps: a variable that's computed, or whose value is another one's, is still that term where
    /// two are compared ([`Machine::unfold_k`]).
    terms: Vec<Val>,
    fields: Vec<Slot>,
    /// What's known of variables here: which constructor each of these is, with these fields; and that this one is this field, of this structure, of
    /// that one.
    known: Vec<(Var, NameId, Xs)>,
    taken: Vec<(Var, u32, NameId, Var)>,
    /// The outer variables, by their numbers in the function's term: the `k`-th one is slot `k`.
    named: Rc<[u32]>,
    envs: Vec<(Slot, Env)>,
    /// How many environments were gone through for variables.
    gone: Cell<usize>,
    /// Something here has to be the kernel's to answer.
    pub(super) left: bool,
    /// The closed term that the function is. Any other one stays that term here, and is computed once for all who ask.
    whole: Option<ExprId>,
    pub(super) parts: u32,
    unfolds: u32,
    choices: u32,
}

/// What's looked at.
#[derive(Clone, Copy)]
pub(super) enum At {
    Term(ExprId, Env),
    Slot(Slot),
}

/// What becomes of a value.
#[derive(Clone, Copy)]
pub(super) enum Frame {
    Arg(Slot),
    /// The field of this number, of this structure.
    Proj(u32, NameId),
}

impl Under {
    fn slot(&mut self, v: Val) -> Slot {
        self.slots.push(v);
        self.terms.push(v);
        self.slots.len() as Slot - 1
    }

    /// The term that `s` stands for.
    pub(super) fn term(&self, s: Slot) -> Val {
        self.terms[s as usize]
    }

    /// How far it is in counting variables, and how much may still be looked at and put in.
    pub(super) fn counters(&self) -> [u32; 3] {
        [self.next, self.parts, self.unfolds]
    }

    pub(super) fn set_counters(&mut self, to: [u32; 3]) {
        [self.next, self.parts, self.unfolds] = to;
    }

    /// What's known of the slots now ([`Under::back`]).
    pub(super) fn known_now(&self) -> (Vec<Val>, usize, usize) {
        (self.slots.clone(), self.known.len(), self.taken.len())
    }

    /// As it was before a way was taken.
    pub(super) fn back(&mut self, slots: &[Val], known: usize, taken: usize) {
        self.slots.clear();
        self.slots.extend_from_slice(slots);
        self.terms.truncate(slots.len());
        self.known.truncate(known);
        self.taken.truncate(taken);
    }

    /// `env` with one more variable.
    pub(super) fn with(&mut self, env: Env, s: Slot) -> Env {
        self.envs.push((s, env));
        self.envs.len() as Env - 1
    }

    /// The slot of the variable `i` under `env`.
    pub(super) fn of_var(&self, env: Env, i: u32) -> Option<Slot> {
        self.of_vars(env, &[i]).map(|(s, _)| s[0])
    }

    /// The slots of these variables under `env`, which are named from inside out, and how many it went by.
    fn of_vars(&self, mut env: Env, named: &[u32]) -> Option<(Slots, usize)> {
        let mut found = Slots::new();
        let mut left = named.iter().copied();
        let mut next = left.next();
        let mut at = 0;
        while let Some(i) = next {
            if env == OUTER {
                found.push(self.named.binary_search(&(i - at)).ok()? as Slot);
                next = left.next();
                continue;
            }
            let (s, before) = self.envs[env as usize];
            if i == at {
                found.push(s);
                next = left.next();
            }
            (env, at) = (before, at + 1);
        }
        self.gone.set(self.gone.get() + at as usize);
        Some((found, at as usize))
    }

    /// Whether little more goes into this function.
    fn has_little(&self) -> bool {
        self.parts < PARTS / 4 || self.unfolds < UNFOLDS / 4 || self.choices == 0
    }

    pub(super) fn set(&mut self, s: Slot, is: Val) {
        self.slots[s as usize] = is;
    }

    pub(super) fn val(&self, s: Slot) -> Val {
        self.slots[s as usize]
    }

    fn with_fields(&mut self, its: impl IntoIterator<Item = Slot>) -> Xs {
        let at = self.fields.len();
        self.fields.extend(its);
        Xs {
            at: at as u32,
            n: (self.fields.len() - at) as u32,
        }
    }

    fn fields(&self, its: Xs) -> &[Slot] {
        &self.fields[its.at as usize..(its.at + its.n) as usize]
    }
}

/// Some slots, or the variables that have them.
pub(super) type Slots = smallvec::SmallVec<[u32; 8]>;

impl Machine {
    /// The arguments on top of `ctx`, the first one first.
    pub(super) fn args_of(&mut self, ctx: &[Frame]) -> Slots {
        let args = ctx.iter().rev().map_while(|f| match f {
            Frame::Arg(s) => Some(*s),
            Frame::Proj(..) => None,
        });
        let args: Slots = args.collect();
        self.steps += (args.len() / WORDS) as u64;
        args
    }

    // ---- what a closed term is ----

    /// The number of the closed term `e`.
    fn term(&mut self, e: ExprId) -> u32 {
        let next = self.terms.len() as u32;
        let k = *self.term_of.entry(e).or_insert(next);
        if k == next {
            self.terms.push((e, Look::Unknown));
        }
        k
    }

    /// The function of a constant or of a closed term.
    pub(super) fn function(&mut self, of: Whose, params: usize) -> u32 {
        match self.of.get(&of) {
            Some(f) => *f,
            None => self.new_function(of, [].into(), params),
        }
    }

    fn new_function(&mut self, of: Whose, named: Rc<[u32]>, args: usize) -> u32 {
        let f = self.functions.len() as u32;
        self.of.insert(of, f);
        self.lists += named.len();
        self.functions.push(Function {
            of,
            params: (named.len() + args) as u32,
            named,
            vars: 0,
            at: None,
        });
        f
    }

    /// `e`, of a constant with the universe parameters `ps`, at the levels `ls`; `None` if they aren't as many, if it's nested too deep, or if it has
    /// a variable that nothing binds, a free one or a metavariable. An import can have them, and the kernel asks for each in rules of its own.
    pub(super) fn at_levels<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        e: ExprId,
        ps: &[NameId],
        ls: LevelsId,
    ) -> Option<ExprId> {
        let ls = w.st().levels(ls).to_vec();
        if ls.len() != ps.len() || !stands_alone(w.st(), e) {
            return None;
        }
        let (e, parts) = w.at_levels(e, ps, &ls)?;
        self.steps += parts + (ls.len() / WORDS) as u64;
        Some(e)
    }

    /// The operation on numbers that `c` is. (Without levels: the kernel computes no other.)
    fn op_of<'a, W: World<'a>>(&self, w: &W, c: NameId, ls: LevelsId) -> Option<NatOp> {
        let op = self.own.ops.get(&c).copied();
        op.filter(|_| w.st().levels(ls).is_empty())
    }

    /// The number of the constructor `c`.
    fn con<'a, W: World<'a>>(&mut self, w: &mut W, c: NameId) -> Option<u32> {
        if let Some(k) = self.con_of.get(&(c, false)) {
            return Some(*k);
        }
        let ConstantInfo::Ctor(ci) = self.info(w, c)? else {
            return None;
        };
        Some(self.number_of(Con {
            name: c,
            induct: ci.induct,
            index: ci.cidx,
            of_a_text: false,
        }))
    }

    /// The number of `con`. No two have one: whoever goes by the number goes by the constructor's name.
    pub(super) fn number_of(&mut self, con: Con) -> u32 {
        let next = self.cons.len() as u32;
        let key = (con.name, con.of_a_text);
        let k = *self.con_of.entry(key).or_insert(next);
        if k == next {
            self.cons.push(con);
        }
        k
    }

    /// How many arguments `c` needs to do something; `None`: it does nothing here.
    fn arity<'a, W: World<'a>>(&mut self, w: &mut W, c: NameId) -> Option<usize> {
        if self.own.ops.contains_key(&c) {
            return Some(2);
        }
        match self.info(w, c)? {
            ConstantInfo::Defn(d) => {
                let v = w.body(c, d.value)?;
                Some(self.under_funs(w, v).0)
            }
            ConstantInfo::Rec(r) => Some(r.major_idx() + 1),
            ConstantInfo::Ctor(c) => Some(c.arity()),
            _ => None,
        }
    }

    /// How many `fun`s `e` begins with, and what's under them.
    fn under_funs<'a, W: World<'a>>(&mut self, w: &W, mut e: ExprId) -> (usize, ExprId) {
        let (mut n, mut parts) = (0, 0);
        loop {
            match w.st().expr(e).shape() {
                Shape::Lam(_, b) => (n, e) = (n + 1, b),
                Shape::MData(_, b) => e = b,
                _ => break,
            }
            parts += 1;
        }
        self.steps += (parts / WORDS) as u64;
        (n, e)
    }

    /// Whether the inductive type `t` is a proposition whatever its levels are.
    fn is_prop<'a, W: World<'a>>(&mut self, w: &mut W, t: NameId) -> bool {
        let Some(mut e) = self.info(w, t).map(|i| i.cval().ty) else {
            return false;
        };
        let mut n = 0;
        while let Shape::Pi(_, b) = w.st().expr(e).shape() {
            (n, e) = (n + 1, b);
        }
        self.steps += (n / WORDS) as u64;
        matches!(w.st().expr(e).shape(), Shape::Sort(l) if l == LevelId::ZERO)
    }

    /// Whether the kernel answers wherever somebody takes a field of the type `t`: a proposition's, and what's called `Quot` ([`quotient`]).
    fn is_no_structure<'a, W: World<'a>>(&mut self, w: &mut W, t: NameId) -> bool {
        t == self.n.quot || self.is_prop(w, t)
    }

    /// Whether `e` is a type or a proof by its head: nobody computes with it.
    pub(super) fn idle<'a, W: World<'a>>(&mut self, w: &mut W, e: ExprId) -> Option<Idle> {
        let (head, args) = w.st().app_head_and_num_args(e);
        self.steps += (args / WORDS) as u64;
        match w.st().expr(head).shape() {
            Shape::Sort(_) | Shape::Pi(..) => Some(Idle::Type),
            Shape::Const(c, _) => match self.info(w, c)? {
                ConstantInfo::Induct(_) | ConstantInfo::Quot(_) => Some(Idle::Type),
                ConstantInfo::Thm(_) => Some(Idle::Proof),
                ConstantInfo::Axiom(a) => self.is_proved(w, a.cval.ty).then_some(Idle::Proof),
                ConstantInfo::Ctor(c) => self.is_prop(w, c.induct).then_some(Idle::Proof),
                _ => None,
            },
            _ => None,
        }
    }

    /// `e` without the metadata around it.
    pub(super) fn without_metadata<'a, W: World<'a>>(&mut self, w: &W, mut e: ExprId) -> ExprId {
        let mut n = 0;
        while let Shape::MData(_, b) = w.st().expr(e).shape() {
            (n, e) = (n + 1, b);
        }
        self.steps += (n / WORDS) as u64;
        e
    }

    /// The word for the closed term `e` where nobody looks at it, or its number.
    fn at_once<'a, W: World<'a>>(&mut self, w: &mut W, e: ExprId) -> Result<Word, u32> {
        let e = self.without_metadata(w, e);
        if self.idle(w, e).is_some() {
            return Ok(small(IDLE | u64::from(self.term(e))));
        }
        match w.st().expr(e).shape() {
            Shape::NatSmall(n) if self.own.nat && n < CON => return Ok(small(n)),
            Shape::Const(c, ls) if c == self.n.nat_zero && self.is_a_numbers(w, c, ls) => {
                return Ok(small(0));
            }
            Shape::Const(c, ls) => {
                if let Some(x) = self.nothing_in_it(w, c, ls) {
                    return Ok(x);
                }
            }
            _ => {}
        }
        Err(self.term(e))
    }

    /// The word for the constructor `c` that has neither fields nor parameters nor levels. (With any of them it's one term among others.)
    pub(super) fn nothing_in_it<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        c: NameId,
        ls: LevelsId,
    ) -> Option<Word> {
        let ConstantInfo::Ctor(ci) = self.info(w, c)? else {
            return None;
        };
        if ci.arity() > 0 || !w.st().levels(ls).is_empty() {
            return None;
        }
        Some(small(CON | u64::from(self.con(w, c)?)))
    }

    /// What the closed term `k` is.
    pub(super) fn look<'a, W: World<'a>>(&mut self, w: &mut W, k: u32) -> Look {
        let (e, look) = self.terms[k as usize].clone();
        if !matches!(look, Look::Unknown) {
            return look;
        }
        let look = self.first_look(w, e);
        self.terms[k as usize].1 = look.clone();
        look
    }

    fn first_look<'a, W: World<'a>>(&mut self, w: &mut W, e: ExprId) -> Look {
        match w.st().expr(e).shape() {
            Shape::NatSmall(n) if self.own.nat => return Look::Number(n.into()),
            // (a longer one is the kernel's: there's no object for it)
            Shape::NatBig(n) if self.own.nat && w.st().nat(n).limbs().len() < MOST_WORDS => {
                return Look::Number(w.st().nat(n).clone());
            }
            Shape::Str(s) if self.own.strings => {
                let e = self.text(w, s);
                return Look::Is(self.function(Whose::Term(e, 0), 0));
            }
            Shape::Lam(..) => {
                let n = self.under_funs(w, e).0;
                return Look::Closure(self.function(Whose::Term(e, n as u32), n));
            }
            Shape::Const(..) | Shape::App(..) => {
                let mut args = Vec::new();
                let head = w.st().app_spine(e, &mut args);
                self.steps += args.len() as u64;
                if let Shape::Const(c, ls) = w.st().expr(head).shape() {
                    if let Some(ConstantInfo::Ctor(ci)) = self.info(w, c)
                        && args.len() == ci.arity()
                        && !self.is_a_numbers(w, c, ls)
                        && let Some(k) = self.con(w, c)
                    {
                        let its = args[ci.num_params as usize..].iter();
                        let its =
                            its.map(|a| self.at_once(w, *a).unwrap_or_else(|k| Word::from(k) << 1));
                        return Look::Con(k, its.collect());
                    }
                    if args.is_empty()
                        && let Some(n) = self.arity(w, c)
                    {
                        let f = self.function(Whose::Const(c, ls), n);
                        return if n == 0 {
                            Look::Is(f)
                        } else {
                            Look::Closure(f)
                        };
                    }
                }
            }
            _ => {}
        }
        Look::Is(self.function(Whose::Term(e, 0), 0))
    }

    /// What the kernel takes a literal for: `String.ofList` of its characters, each `Char.ofNat` of its number.
    pub(super) fn text<'a, W: World<'a>>(&mut self, w: &mut W, s: StrId) -> ExprId {
        let chars: Vec<u32> = w.st().str(s).chars().map(u32::from).collect();
        self.steps += A_PART * chars.len() as u64;
        let (n, st) = (&self.n, w.st_mut());
        let zero = st.intern_levels(&[LevelId::ZERO]);
        let char = st.mk_const(n.char_, LevelsId::EMPTY);
        let of_nat = st.mk_const(n.char_of_nat, LevelsId::EMPTY);
        let (nil, cons) = (
            st.mk_const(n.list_nil, zero),
            st.mk_const(n.list_cons, zero),
        );
        let nil = st.mk_app(nil, char);
        let all = chars.iter().rev().fold(nil, |all, c| {
            let c = st.mk_nat_small(u64::from(*c));
            let c = st.mk_app(of_nat, c);
            st.mk_apps(cons, &[char, c, all])
        });
        let of_list = st.mk_const(n.string_of_list, LevelsId::EMPTY);
        st.mk_app(of_list, all)
    }

    /// Whether what `c` makes is a number.
    fn is_a_numbers<'a, W: World<'a>>(&self, w: &W, c: NameId, ls: LevelsId) -> bool {
        let is = c == self.n.nat_zero || c == self.n.nat_succ;
        self.own.nat && is && w.st().levels(ls).is_empty()
    }

    // ---- instructions ----

    fn all(&mut self, xs: &[Var]) -> Xs {
        let at = self.xs.len() as u32;
        self.xs.extend(xs);
        Xs {
            at,
            n: xs.len() as u32,
        }
    }

    fn bind(&mut self, c: &mut Under, ins: impl FnOnce(Var) -> Ins) -> Var {
        self.code.push(ins(c.next));
        c.next += 1;
        c.next - 1
    }

    fn word(&mut self, x: Word, c: &mut Under) -> Var {
        self.bind(c, |v| Ins::Word(v, x))
    }

    /// The kernel has to answer whatever comes here.
    pub(super) fn leave(c: &mut Under) -> Var {
        c.left = true;
        0
    }

    /// The code that began at `from` ends with `x`.
    fn ends(&mut self, x: Var, from: usize, c: &mut Under) {
        if std::mem::take(&mut c.left) {
            // (what stands before does nothing that anybody sees)
            self.code.truncate(from);
            return self.code.push(Ins::Leave);
        }
        let last = match self.code[from..].last() {
            Some(Ins::Call(y, f, xs)) if *y == x => Ins::Goes(*f, *xs),
            Some(Ins::Apply(y, f, xs)) if *y == x => Ins::Gives(*f, *xs),
            _ => return self.code.push(Ins::Ret(x)),
        };
        self.code.pop();
        self.code.push(last);
    }

    // ---- variables ----

    fn closed<'a, W: World<'a>>(&mut self, w: &mut W, e: ExprId, c: &mut Under) -> Var {
        match self.at_once(w, e) {
            Ok(x) => self.word(x, c),
            Err(k) => self.bind(c, |v| Ins::Closed(v, k)),
        }
    }

    /// The variable that has the slot `s`, for whoever looks at it.
    pub(super) fn var<'a, W: World<'a>>(&mut self, w: &mut W, s: Slot, c: &mut Under) -> Var {
        let v = match c.val(s) {
            Val::Var(v) => return v,
            Val::Term(e, env) => {
                let v = self.later(w, e, env, c);
                if self.idle(w, e).is_some() {
                    // (it stays the term that it is: somebody can still ask for its type)
                    return v;
                }
                v
            }
            Val::Made(e, _, n, its) => {
                let v = match w.st().expr(e).loose_bvar_range() {
                    0 => self.closed(w, e, c),
                    _ => {
                        let its = Slots::from_slice(c.fields(its));
                        let xs = self.vars(w, &its, c);
                        self.made(w, n, xs, c)
                    }
                };
                c.known.push((v, n, its));
                v
            }
        };
        if !c.left {
            c.slots[s as usize] = Val::Var(v);
        }
        v
    }

    /// The constructor `n` with these fields.
    fn made<'a, W: World<'a>>(&mut self, w: &mut W, n: NameId, xs: Xs, c: &mut Under) -> Var {
        match self.con(w, n) {
            Some(k) => self.bind(c, |v| Ins::Con(v, k, xs)),
            None => Self::leave(c),
        }
    }

    /// The same where it's looked at now.
    fn var_now<'a, W: World<'a>>(&mut self, w: &mut W, s: Slot, c: &mut Under) -> Var {
        let Val::Term(e, env) = c.val(s) else {
            return self.var(w, s, c);
        };
        let v = self.now(w, e, env, c);
        if !c.left {
            c.slots[s as usize] = Val::Var(v);
        }
        v
    }

    pub(super) fn slot_of<'a, W: World<'a>>(w: &W, e: ExprId, env: Env, c: &mut Under) -> Slot {
        let known = match w.st().expr(e).shape() {
            Shape::BVar(i) => c.of_var(env, i),
            _ => None,
        };
        known.unwrap_or_else(|| c.slot(Val::Term(e, env)))
    }

    /// A variable with what `e` is, for whoever looks at it.
    fn later<'a, W: World<'a>>(&mut self, w: &mut W, e: ExprId, env: Env, c: &mut Under) -> Var {
        self.steps += A_PART;
        if c.left || !w.has_room() {
            return Self::leave(c);
        }
        let e = self.without_metadata(w, e);
        if let Shape::BVar(i) = w.st().expr(e).shape() {
            return match c.of_var(env, i) {
                Some(s) => self.var(w, s, c),
                None => Self::leave(c),
            };
        }
        if w.st().expr(e).loose_bvar_range() == 0 {
            return self.closed(w, e, c);
        }
        if self.idle(w, e).is_some() {
            return self.word(HOLE, c);
        }
        // (what makes an object and nothing else isn't put off)
        let (head, args) = w.st().app_head_and_num_args(e);
        let is_an_object = match w.st().expr(head).shape() {
            Shape::Lam(..) => args == 0,
            Shape::Const(n, ls) => {
                self.arity(w, n).is_some_and(|k| args < k)
                    || matches!(self.info(w, n), Some(ConstantInfo::Ctor(_)))
                        && !self.is_a_numbers(w, n, ls)
            }
            _ => false,
        };
        if is_an_object && c.parts > 0 {
            return self.now(w, e, env, c);
        }
        let (f, xs) = self.lift(w, e, 0, env, c);
        self.bind(c, |v| Ins::Later(v, f, xs))
    }

    /// `e`, whose first `lams` binders are arguments, as a function of these and of the variables that it names, and those.
    fn lift<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        e: ExprId,
        lams: usize,
        env: Env,
        c: &mut Under,
    ) -> (u32, Xs) {
        let of = Whose::Term(e, lams as u32);
        let known = self.of.get(&of).copied();
        let new = |m: &mut Self, w: &mut W| {
            let (its, parts) = w.variables(e)?;
            m.steps += parts + u64::from(w.st().expr(e).loose_bvar_range()) / WORDS as u64;
            Some(m.new_function(of, its, lams))
        };
        let Some(f) = known.or_else(|| new(self, w)) else {
            return (0, self.none(c));
        };
        let named = self.functions[f as usize].named.clone();
        let Some((slots, by)) = c.of_vars(env, &named) else {
            return (f, self.none(c));
        };
        self.steps += ((named.len() + by) / WORDS) as u64;
        (f, self.vars(w, &slots, c))
    }

    /// The kernel has to answer whoever would have needed some variables here.
    fn none(&mut self, c: &mut Under) -> Xs {
        Self::leave(c);
        self.all(&[])
    }

    // ---- the kernel's steps ----

    /// One more part of a term is looked at, if there may be one.
    pub(super) fn part(&mut self, c: &mut Under) -> Option<()> {
        c.parts = c.parts.checked_sub(1)?;
        self.steps += A_PART;
        Some(())
    }

    /// A step that every term is looked at through: none makes more than what stands there. Each takes one of the function's [`PARTS`].
    pub(super) fn step<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        at: At,
        ctx: &mut Vec<Frame>,
        c: &mut Under,
    ) -> Option<At> {
        self.part(c)?;
        let At::Term(e, env) = at else {
            return self.step_field(w, at, ctx, c);
        };
        match w.st().expr(e).shape() {
            Shape::MData(_, b) => Some(At::Term(b, env)),
            Shape::App(f, a) => {
                let s = Self::slot_of(w, a, env, c);
                ctx.push(Frame::Arg(s));
                Some(At::Term(f, env))
            }
            Shape::Lam(_, b) => Self::step_beta(b, env, ctx, c),
            Shape::Let(_, v) => {
                let s = Self::slot_of(w, v, env, c);
                let env = c.with(env, s);
                Some(At::Term(w.st().let_body(e), env))
            }
            Shape::BVar(i) => c.of_var(env, i).map(At::Slot),
            Shape::Proj(i, b) => {
                let s = w.st().proj_struct(e);
                if self.is_no_structure(w, s) {
                    return None;
                }
                ctx.push(Frame::Proj(i, s));
                Some(At::Term(b, env))
            }
            Shape::Const(n, ls) => self.step_projection(w, n, ls, ctx),
            _ => None,
        }
    }

    /// `(fun x => b) a` is `b` where `x` is `a`.
    fn step_beta(b: ExprId, env: Env, ctx: &mut Vec<Frame>, c: &mut Under) -> Option<At> {
        let Some(Frame::Arg(s)) = ctx.last().copied() else {
            return None;
        };
        ctx.pop();
        let env = c.with(env, s);
        Some(At::Term(b, env))
    }

    /// The field of a constructor that stands there, or of a variable of which it was taken before.
    fn step_field<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        at: At,
        ctx: &mut Vec<Frame>,
        c: &mut Under,
    ) -> Option<At> {
        let (At::Slot(s), Some(Frame::Proj(i, of))) = (at, ctx.last().copied()) else {
            return None;
        };
        let is = match self.as_con(w, s, c) {
            Some((n, its)) => match self.info(w, n)? {
                ConstantInfo::Ctor(ci) if ci.induct == of => {
                    c.fields(its).get(i as usize).copied()?
                }
                _ => return None,
            },
            None => {
                let Val::Var(x) = c.val(s) else {
                    return None;
                };
                self.steps += (c.taken.len() / WORDS) as u64;
                let mut taken = c.taken.iter();
                let (.., is) = taken.find(|(y, j, s, _)| (*y, *j, *s) == (x, i, of))?;
                let is = Val::Var(*is);
                c.slot(is)
            }
        };
        ctx.pop();
        Some(At::Slot(is))
    }

    /// A definition that is a field of its last argument and nothing else (`fun … x => x.i`), with all of its arguments: that field of it.
    fn step_projection<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        n: NameId,
        ls: LevelsId,
        ctx: &mut Vec<Frame>,
    ) -> Option<At> {
        if self.own.ops.contains_key(&n) {
            return None;
        }
        let (i, of, k) = self.field_of(w, n, ls)?;
        let args = self.args_of(ctx);
        let last = *args.get(k.checked_sub(1)?)?;
        ctx.truncate(ctx.len() - k);
        ctx.push(Frame::Proj(i, of));
        Some(At::Slot(last))
    }

    /// Which field, of which structure, and how many arguments.
    fn field_of<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        n: NameId,
        ls: LevelsId,
    ) -> Option<(u32, NameId, usize)> {
        let Some(ConstantInfo::Defn(d)) = self.info(w, n) else {
            return None;
        };
        if w.st().levels(ls).len() != d.cval.level_params.len() {
            return None;
        }
        let v = w.body(n, d.value)?;
        let (k, e) = self.under_funs(w, v);
        let Shape::Proj(i, x) = w.st().expr(e).shape() else {
            return None;
        };
        let s = w.st().proj_struct(e);
        let is = matches!(w.st().expr(x).shape(), Shape::BVar(0)) && !self.is_no_structure(w, s);
        is.then_some((i, s, k))
    }

    /// The constructor's name and fields if the slot is one.
    fn as_con<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        s: Slot,
        c: &mut Under,
    ) -> Option<(NameId, Xs)> {
        let (e, env) = match c.val(s) {
            Val::Made(_, _, n, its) => return Some((n, its)),
            Val::Var(x) => {
                self.steps += (c.known.len() / WORDS) as u64;
                let (_, n, its) = c.known.iter().find(|(y, ..)| *y == x)?;
                return Some((*n, *its));
            }
            Val::Term(e, env) => (e, env),
        };
        let mut args = Vec::new();
        let head = w.st().app_spine(e, &mut args);
        self.steps += (args.len() / WORDS) as u64;
        let Shape::Const(n, ls) = w.st().expr(head).shape() else {
            return None;
        };
        let Some(ConstantInfo::Ctor(ci)) = self.info(w, n) else {
            return None;
        };
        let whole = args.len() == ci.arity();
        if !whole || self.is_a_numbers(w, n, ls) || self.is_prop(w, ci.induct) {
            return None;
        }
        let its = args[ci.num_params as usize..].iter();
        let its: Slots = its.map(|a| Self::slot_of(w, *a, env, c)).collect();
        let its = c.with_fields(its);
        c.slots[s as usize] = Val::Made(e, env, n, its);
        Some((n, its))
    }

    /// A step that puts something more into the function: each takes one of its [`UNFOLDS`].
    pub(super) fn unfold<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        at: At,
        ctx: &mut Vec<Frame>,
        c: &mut Under,
    ) -> Option<At> {
        if c.unfolds == 0 {
            return None;
        }
        let next = match at {
            At::Slot(s) => self.unfold_shared(w, s, ctx, c),
            At::Term(e, _) => match w.st().expr(e).shape() {
                Shape::Const(n, ls) => match self.info(w, n)? {
                    _ if self.own.ops.contains_key(&n) => None,
                    ConstantInfo::Defn(d)
                        if d.hints == ReducibilityHints::Abbrev || {
                            let args = self.args_of(ctx);
                            self.one_has_a_proof(w, &args, c)
                        } =>
                    {
                        // (one without arguments is computed once for all who ask)
                        self.unfold_definition(w, n, ls, 1, ctx)
                    }
                    ConstantInfo::Rec(r) if r.k => self.unfold_k(w, r, ls, ctx, c),
                    ConstantInfo::Rec(r) => self.unfold_rule(w, r, ls, ctx, c),
                    _ => None,
                },
                _ => None,
            },
        }?;
        c.unfolds -= 1;
        Some(next)
    }

    /// A term that a variable stands for, in the variable's place: a `fun` that gets an argument, which is no work, or one that nobody else is
    /// left to look at.
    fn unfold_shared<'a, W: World<'a>>(
        &mut self,
        w: &W,
        s: Slot,
        ctx: &[Frame],
        c: &Under,
    ) -> Option<At> {
        let Val::Term(e, env) = c.val(s) else {
            return None;
        };
        let e = self.without_metadata(w, e);
        self.steps += (ctx.len() / WORDS) as u64;
        let is_fun = matches!(w.st().expr(e).shape(), Shape::Lam(..))
            && matches!(ctx.last(), Some(Frame::Arg(_)));
        let is_alone = ctx.iter().all(|f| match f {
            Frame::Proj(..) => true,
            Frame::Arg(s) => matches!(c.val(*s), Val::Var(_)),
        });
        (is_fun || is_alone && w.st().expr(e).loose_bvar_range() > 0).then_some(At::Term(e, env))
    }

    /// The value of a definition with all of its arguments, `least` or more.
    pub(super) fn unfold_definition<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        n: NameId,
        ls: LevelsId,
        least: usize,
        ctx: &[Frame],
    ) -> Option<At> {
        let Some(ConstantInfo::Defn(d)) = self.info(w, n) else {
            return None;
        };
        let v = w.body(n, d.value)?;
        let k = self.under_funs(w, v).0;
        (least..=self.args_of(ctx).len())
            .contains(&k)
            .then_some(())?;
        let v = self.at_levels(w, v, &d.cval.level_params, ls)?;
        Some(At::Term(v, OUTER))
    }

    /// A recursor on a constructor that stands there is that constructor's rule, with the parameters, motives, minor premises and fields.
    fn unfold_rule<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        r: &RecursorVal,
        ls: LevelsId,
        ctx: &mut Vec<Frame>,
        c: &mut Under,
    ) -> Option<At> {
        let args = self.args_of(ctx);
        let (first, k) = (r.first_index_idx(), r.major_idx() + 1);
        let major = *args.get(k - 1)?;
        let (n, its) = self.as_con(w, major, c)?;
        self.steps += ((r.rules.len() + its.n as usize) / WORDS) as u64;
        let ru = r.rules.iter().find(|ru| ru.ctor == n)?;
        if its.n != ru.nfields || !self.has_its_type(w, r) {
            return None;
        }
        let rhs = self.at_levels(w, ru.rhs, &r.cval.level_params, ls)?;
        ctx.truncate(ctx.len() - k);
        Self::with_args(ctx, &args[..first], c.fields(its));
        Some(At::Term(rhs, OUTER))
    }

    /// `ctx` below these arguments: `first` and then `its`.
    pub(super) fn with_args(ctx: &mut Vec<Frame>, first: &[Slot], its: &[Slot]) {
        ctx.extend(
            its.iter()
                .rev()
                .chain(first.iter().rev())
                .map(|s| Frame::Arg(*s)),
        );
    }

    // ---- code ----

    /// Makes the function `f`.
    pub(super) fn make_function<'a, W: World<'a>>(&mut self, w: &mut W, f: u32) {
        let (of, params) = (
            self.functions[f as usize].of,
            self.functions[f as usize].params,
        );
        let at = self.code.len();
        let mut c = Under {
            next: params,
            slots: (0..params).map(Val::Var).collect(),
            terms: (0..params).map(Val::Var).collect(),
            fields: Vec::new(),
            known: Vec::new(),
            taken: Vec::new(),
            named: [].into(),
            envs: Vec::new(),
            gone: Cell::new(0),
            left: false,
            whole: match of {
                Whose::Term(e, _) if params == 0 => Some(e),
                _ => None,
            },
            parts: PARTS,
            unfolds: UNFOLDS,
            choices: CHOICES,
        };
        match of {
            Whose::Term(e, lams) => {
                c.named = self.functions[f as usize].named.clone();
                self.body(w, e, lams, params - lams, &mut c);
            }
            Whose::Const(n, ls) => match self.info(w, n) {
                Some(ConstantInfo::Defn(d)) if !self.own.ops.contains_key(&n) => {
                    let v = w
                        .body(n, d.value)
                        .and_then(|v| self.at_levels(w, v, &d.cval.level_params, ls));
                    match v {
                        None => self.code.push(Ins::Leave),
                        // (one that's a constructor or a literal is that closed term)
                        Some(v) if params == 0 => {
                            let x = self.closed(w, v, &mut c);
                            self.ends(x, at, &mut c);
                        }
                        Some(v) => self.body(w, v, params, 0, &mut c),
                    }
                }
                Some(ConstantInfo::Rec(r)) => {
                    let mut ctx = Vec::new();
                    Self::with_args(&mut ctx, &[], &(0..params).collect::<Vec<Slot>>());
                    if !self.choose(w, r, ls, &ctx, &mut c) {
                        self.code.push(Ins::Leave);
                    }
                }
                _ => {
                    let mut ctx = Vec::new();
                    Self::with_args(&mut ctx, &[], &(0..params).collect::<Vec<Slot>>());
                    let e = w.st_mut().mk_const(n, ls);
                    let x = self.value(w, At::Term(e, OUTER), ctx, &mut c);
                    self.ends(x, at, &mut c);
                }
            },
        }
        self.steps += ((params as usize + c.gone.get()) / WORDS) as u64;
        let f = &mut self.functions[f as usize];
        (f.at, f.vars) = (Some(at as u32), c.next);
    }

    /// The code of `e`, whose first `lams` binders are the variables from `first` on.
    fn body<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        mut e: ExprId,
        lams: u32,
        first: Slot,
        c: &mut Under,
    ) {
        let (mut k, mut env) = (0, OUTER);
        while k < lams {
            match w.st().expr(e).shape() {
                Shape::Lam(_, b) => {
                    env = c.with(env, first + k);
                    (e, k) = (b, k + 1);
                }
                Shape::MData(_, b) => e = b,
                _ => unreachable!("so many `fun`s"),
            }
        }
        self.run(w, At::Term(e, env), Vec::new(), c);
    }

    /// The code that gives what's looked at after what becomes of it.
    fn run<'a, W: World<'a>>(&mut self, w: &mut W, mut at: At, mut ctx: Vec<Frame>, c: &mut Under) {
        let from = self.code.len();
        let mut is_new = true;
        loop {
            if !w.has_room() {
                Self::leave(c);
                return self.ends(0, from, c);
            }
            // (what needs a proof in sight is unfolded whole: with little left it's a function of its own)
            let is_an_app =
                matches!(at, At::Term(e, _) if matches!(w.st().expr(e).shape(), Shape::App(..)));
            let begins = std::mem::replace(&mut is_new, !is_an_app) && is_an_app;
            if begins && c.has_little() && self.needs_a_proof(w, at, c) {
                let x = self.value(w, at, ctx, c);
                return self.ends(x, from, c);
            }
            let is_another = matches!(at, At::Term(e, _) if ctx.is_empty() && c.whole != Some(e) && w.st().expr(e).loose_bvar_range() == 0);
            if !is_another {
                if let Some(next) = self.step(w, at, &mut ctx, c) {
                    at = next;
                    continue;
                }
                if let Some(next) = self.unfold(w, at, &mut ctx, c) {
                    at = next;
                    continue;
                }
                // (a proof that isn't taken for the constructor: [`Machine::unfold_k`])
                if c.left {
                    return self.ends(0, from, c);
                }
                if let At::Term(e, _) = at
                    && c.choices > 0
                    && let Shape::Const(n, ls) = w.st().expr(e).shape()
                    && let Some(ConstantInfo::Rec(r)) = self.info(w, n)
                    && let Some(left) = c.unfolds.checked_sub(r.rules.len() as u32)
                {
                    c.unfolds = left;
                    c.choices -= 1;
                    let is = self.choose(w, r, ls, &ctx, c);
                    c.choices += 1;
                    if is {
                        return;
                    }
                }
            }
            let x = self.value(w, at, ctx, c);
            return self.ends(x, from, c);
        }
    }

    /// A variable with what `e` is, computed as far as one instruction after the other does it.
    fn now<'a, W: World<'a>>(&mut self, w: &mut W, e: ExprId, env: Env, c: &mut Under) -> Var {
        if c.left || !w.has_room() {
            return Self::leave(c);
        }
        if w.st().expr(e).loose_bvar_range() == 0 {
            return self.closed(w, e, c);
        }
        let (mut at, mut ctx) = (At::Term(e, env), Vec::new());
        let mut is_new = true;
        loop {
            let is_an_app =
                matches!(at, At::Term(e, _) if matches!(w.st().expr(e).shape(), Shape::App(..)));
            let begins = std::mem::replace(&mut is_new, !is_an_app) && is_an_app;
            if begins && self.needs_a_proof(w, at, c) {
                break;
            }
            match self.step(w, at, &mut ctx, c) {
                Some(next) => at = next,
                None => break,
            }
        }
        self.value(w, at, ctx, c)
    }

    /// The variable with what's looked at after what becomes of it, without another step.
    fn value<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        at: At,
        mut ctx: Vec<Frame>,
        c: &mut Under,
    ) -> Var {
        let mut x = match at {
            At::Slot(s) => self.var_now(w, s, c),
            At::Term(e, env) => match w.st().expr(e).shape() {
                Shape::Const(n, ls) => self.call(w, n, ls, e, &mut ctx, c),
                _ if w.st().expr(e).loose_bvar_range() == 0 && c.whole != Some(e) => {
                    self.closed(w, e, c)
                }
                Shape::Lam(..) => {
                    let n = self.under_funs(w, e).0;
                    let (f, xs) = self.lift(w, e, n, env, c);
                    self.bind(c, |v| Ins::Closure(v, f, xs))
                }
                Shape::Pi(..) => self.word(HOLE, c),
                // (no more parts are looked at here, or it's one to be unfolded whole)
                shape if c.parts == 0 || matches!(shape, Shape::App(..)) => {
                    let (f, xs) = self.lift(w, e, 0, env, c);
                    self.bind(c, |v| Ins::Call(v, f, xs))
                }
                _ => Self::leave(c),
            },
        };
        while let Some(frame) = ctx.last().copied() {
            if c.left {
                return 0;
            }
            x = match frame {
                Frame::Proj(i, of) => {
                    ctx.pop();
                    let v = self.bind(c, |v| Ins::Proj(v, x, i, of));
                    c.taken.push((x, i, of, v));
                    v
                }
                Frame::Arg(_) => {
                    let args = self.args_of(&ctx);
                    ctx.truncate(ctx.len() - args.len());
                    let xs = self.vars(w, &args, c);
                    self.bind(c, |v| Ins::Apply(v, x, xs))
                }
            };
        }
        x
    }

    fn vars<'a, W: World<'a>>(&mut self, w: &mut W, all: &[Slot], c: &mut Under) -> Xs {
        self.steps += (all.len() / WORDS) as u64;
        let xs: Slots = all.iter().map(|s| self.var(w, *s, c)).collect();
        self.all(&xs)
    }

    /// What the constant `e` gives for the arguments that it takes.
    fn call<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        n: NameId,
        ls: LevelsId,
        e: ExprId,
        ctx: &mut Vec<Frame>,
        c: &mut Under,
    ) -> Var {
        if n == self.n.nat_zero && self.is_a_numbers(w, n, ls) {
            return self.word(small(0), c);
        }
        let Some(k) = self.arity(w, n) else {
            return Self::leave(c);
        };
        if k == 0 {
            return self.closed(w, e, c);
        }
        let mut args = self.args_of(ctx);
        args.truncate(k);
        ctx.truncate(ctx.len() - args.len());
        if args.len() < k {
            let xs = self.vars(w, &args, c);
            let f = self.function(Whose::Const(n, ls), k);
            return self.bind(c, |v| Ins::Closure(v, f, xs));
        }
        if self.own.ops.contains_key(&n) {
            let Some(op) = self.op_of(w, n, ls) else {
                return Self::leave(c);
            };
            let (x, y) = (self.var_now(w, args[0], c), self.var_now(w, args[1], c));
            return self.bind(c, |v| Ins::Op(v, op, x, y));
        }
        if let Some(ConstantInfo::Ctor(ci)) = self.info(w, n) {
            if self.is_a_numbers(w, n, ls) {
                let x = self.var_now(w, args[0], c);
                let one = self.word(small(1), c);
                return self.bind(c, |v| Ins::Op(v, NatOp::Add, x, one));
            }
            let xs = self.vars(w, &args[ci.num_params as usize..], c);
            return self.made(w, n, xs, c);
        }
        let xs = self.vars(w, &args, c);
        let f = self.function(Whose::Const(n, ls), k);
        self.bind(c, |v| Ins::Call(v, f, xs))
    }

    /// The last text that's known to be taken apart here, its constructor and its fields.
    fn text_beside<'a, W: World<'a>>(&mut self, w: &mut W, c: &Under) -> Option<(Var, NameId, Xs)> {
        self.steps += (c.known.len() / WORDS) as u64;
        let is_a_text = |n: NameId, w: &mut W| matches!(self.info(w, n), Some(ConstantInfo::Ctor(ci)) if ci.induct == self.n.string);
        let mut known = c.known.iter().rev().copied();
        known.find(|(_, n, _)| self.own.strings && is_a_text(*n, w))
    }

    /// The code of the recursor `r`, whose major premise is looked at as it runs: a way for each constructor, with its rule and what becomes of
    /// that. Says `false`, and has made nothing, where it's none of the recursors that are known here, or lacks arguments.
    fn choose<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        r: &RecursorVal,
        ls: LevelsId,
        ctx: &[Frame],
        c: &mut Under,
    ) -> bool {
        let args = self.args_of(ctx);
        let (first, k) = (r.first_index_idx(), r.major_idx() + 1);
        let Some(major) = args.get(k - 1).copied() else {
            return false;
        };
        self.steps += (r.rules.len() / WORDS) as u64;
        // (one of `K`'s kind asks for its proof's type first, whatever that proof is: [`Machine::unfold_k`])
        let is_large = r.rules.len() > WAYS || r.rules.iter().any(|ru| ru.nfields as usize > WAYS);
        if r.k || r.rules.is_empty() || is_large || !self.has_its_type(w, r) {
            return false;
        }
        let below = &ctx[..ctx.len() - k];
        // the first rule with each constructor's name, in the constructors' order
        let mut ways: Vec<Option<(&RecursorRule, ExprId)>> = vec![None; r.rules.len()];
        for ru in &r.rules {
            self.steps += A_PART;
            let Some(ConstantInfo::Ctor(ci)) = self.info(w, ru.ctor) else {
                return false;
            };
            let Some(way) = ways.get_mut(ci.cidx as usize) else {
                return false;
            };
            if let Some((first, _)) = way {
                if first.ctor == ru.ctor {
                    continue;
                }
                return false;
            }
            match self.at_levels(w, ru.rhs, &r.cval.level_params, ls) {
                Some(rhs) if !self.is_prop(w, ci.induct) => *way = Some((ru, rhs)),
                _ => return false,
            }
        }
        let from = self.code.len();
        let with = |its: &[Slot]| {
            let mut ctx = below.to_vec();
            Self::with_args(&mut ctx, &args[..first], its);
            ctx
        };
        let is = |n: NameId| ways.iter().flatten().any(|(ru, _)| ru.ctor == n);
        let is_nat = self.own.nat && (is(self.n.nat_zero) || is(self.n.nat_succ));
        let numbers = match ways[..] {
            [Some((z, zero)), Some((s, succ))]
                if is_nat
                    && (z.ctor, z.nfields) == (self.n.nat_zero, 0)
                    && (s.ctor, s.nfields) == (self.n.nat_succ, 1) =>
            {
                Some((zero, succ))
            }
            _ if is_nat => return false,
            _ => None,
        };
        let x = self.var_now(w, major, c);
        if c.left {
            self.ends(0, from, c);
            return true;
        }
        self.steps += ((c.slots.len() + ctx.len()) / WORDS) as u64;
        let before = c.slots.clone();
        let (known, taken) = (c.known.len(), c.taken.len());
        // Beside a text that was taken apart: where the two are one literal, the kernel takes both apart into the same terms.
        if let Some((y, n, its)) = self.text_beside(w, c)
            && let Some((_, rhs)) =
                (ways.iter().flatten()).find(|(ru, _)| (ru.ctor, ru.nfields) == (n, its.n))
        {
            let here = self.code.len();
            self.code.push(Ins::Twin(y, x, 0));
            c.known.push((x, n, its));
            let fields = Slots::from_slice(c.fields(its));
            self.run(w, At::Term(*rhs, OUTER), with(&fields), c);
            c.back(&before, known, taken);
            self.code[here] = Ins::Twin(y, x, self.code.len() as u32);
        }
        if let Some((zero, succ)) = numbers {
            let pred = c.next;
            c.next += 1;
            let here = self.code.len();
            self.code.push(Ins::Nat(x, 0, pred));
            let s = c.slot(Val::Var(pred));
            self.run(w, At::Term(succ, OUTER), with(&[s]), c);
            c.back(&before, known, taken);
            self.code[here] = Ins::Nat(x, self.code.len() as u32, pred);
            self.run(w, At::Term(zero, OUTER), with(&[]), c);
            return true;
        }
        let at = self.ways.len();
        self.ways.resize(at + r.rules.len(), NO_WAY);
        let fields = c.next;
        let most = ways.iter().flatten().map(|(ru, _)| ru.nfields).max();
        c.next += most.unwrap_or(0);
        self.code.push(Ins::Case(
            x,
            Xs {
                at: at as u32,
                n: r.rules.len() as u32,
            },
            fields,
        ));
        for (k, way) in ways.into_iter().enumerate() {
            let Some((ru, rhs)) = way else {
                continue;
            };
            self.steps += ((before.len() + ctx.len()) / WORDS) as u64;
            c.back(&before, known, taken);
            self.ways[at + k] = Way {
                of: ru.ctor,
                to: self.code.len() as u32,
                fields: ru.nfields,
            };
            let its = (fields..fields + ru.nfields).map(|x| c.slot(Val::Var(x)));
            let its: Slots = its.collect();
            // (whoever looks at it once more in this way finds this constructor)
            let all = c.with_fields(its.iter().copied());
            c.known.push((x, ru.ctor, all));
            self.run(w, At::Term(rhs, OUTER), with(&its), c);
        }
        true
    }
}
