//! `whnfCore`'s steps on a wide application, whose arguments are made only where a step looks at them.
//!
//! A `match` of 200 alternatives is a `casesOn`, that's a recursor with 200 minor premises, and one of them is taken. Meta fills
//! in all of them, at the match, at the `casesOn` and at the recursor, and drops the others. Here an argument is a part of a term
//! with what its loose variables and universe parameters stand for ([`Scoped`]), and becomes a term when it's the major premise, or
//! in the result. The result is the term that Meta has at that step: nothing is left out but what the next step would have
//! dropped.

use crate::checker::Checker;
use crate::ctx::{Head, ReduceCtx};
use crate::error::R;
use slean_kernel::expr::{fill_loose_bvars, instantiate_lparams, terms_of_values};
use slean_kernel::level::LevelOps as _;
use slean_term::{ExprId, ExprView, LevelId, LevelsId, Local, NameId, Terms as _, TermsMut as _};

/// An application is wide from so many arguments on. A `match` of two alternatives has four of them at each step; below that there's nearly nothing to drop. (With 16, as it was until Jan 1, 2027, a long
/// `by decide` made 592,000 terms in place of 328,000. 400 files of Mathlib, drawn at random, took the same time within 0.3%.)
pub(crate) const WIDE: usize = 4;

/// The most steps at once: so deep can a value be in another one that isn't made either.
const STEPS: usize = 64;

/// Where the steps end.
pub(crate) enum Reached {
    /// The weak head normal form: no step applies to it.
    Whnf(ExprId),
    /// A term that `whnfCore` goes on with.
    Term(ExprId),
}

/// `term`, its loose variables and its universe parameters standing for what `scope` says.
#[derive(Clone, Copy)]
struct Scoped {
    term: ExprId,
    scope: u32,
}

impl Scoped {
    fn closed(term: ExprId) -> Scoped {
        Scoped {
            term,
            scope: CLOSED,
        }
    }
}

/// No scope: a term as it is.
const CLOSED: u32 = u32::MAX;

/// An argument, and the term it is, once made.
struct Value {
    part: Scoped,
    made: Option<ExprId>,
}

/// The values that a run of `fun`s took, the last one's first variable `#0`. The variables past them are of `outer`.
struct Scope {
    values: Vec<u32>,
    outer: u32,
    /// Which of [`Machine::levels`] the universe parameters stand for, if any.
    levels: Option<u32>,
}

#[derive(Default)]
struct Machine {
    values: Vec<Value>,
    scopes: Vec<Scope>,
    levels: Vec<(Vec<NameId>, Vec<LevelId>)>,
    /// The head's arguments, the first one last.
    stack: Vec<u32>,
}

/// A term between two steps: `part` applied to the first `applied` of the stack's.
struct At {
    part: Scoped,
    applied: usize,
}

impl Machine {
    fn value(&mut self, part: Scoped) -> u32 {
        self.values.push(Value { part, made: None });
        self.values.len() as u32 - 1
    }

    fn push_closed(&mut self, args: &[ExprId]) {
        for &a in args.iter().rev() {
            let v = self.value(Scoped::closed(a));
            self.stack.push(v);
        }
    }

    /// `term` with `levels` in the places of `params`.
    fn at_levels(&mut self, term: ExprId, params: Vec<NameId>, levels: Vec<LevelId>) -> Scoped {
        if params.is_empty() {
            return Scoped::closed(term);
        }
        self.levels.push((params, levels));
        self.scopes.push(Scope {
            values: Vec::new(),
            outer: CLOSED,
            levels: Some(self.levels.len() as u32 - 1),
        });
        let scope = self.scopes.len() as u32 - 1;
        Scoped { term, scope }
    }

    /// The value that the variable `i` of `scope` stands for.
    fn lookup(&self, mut scope: u32, i: u32) -> u32 {
        let mut i = i as usize;
        loop {
            let s = &self.scopes[scope as usize];
            match s.values.len().checked_sub(i + 1) {
                Some(at) => return s.values[at],
                None => (i, scope) = (i - s.values.len(), s.outer),
            }
        }
    }

    fn levels_of(&self, scope: u32) -> Option<&(Vec<NameId>, Vec<LevelId>)> {
        let s = self.scopes.get(scope as usize)?;
        Some(&self.levels[s.levels? as usize])
    }

    /// The levels `ls` of a constant in `scope`.
    fn levels<C: ReduceCtx>(&self, st: &mut Local<'_>, scope: u32, ls: LevelsId) -> LevelsId {
        let Some((ps, us)) = self.levels_of(scope) else {
            return ls;
        };
        let ls = st.levels(ls).to_vec();
        let ls: Vec<_> = (ls.into_iter())
            .map(|l| st.instantiate_level(l, ps, us, C::META_LEVELS))
            .collect();
        st.intern_levels(&ls)
    }

    fn make<C: ReduceCtx>(&mut self, st: &mut Local<'_>, v: u32) -> ExprId {
        let Value { part, made } = self.values[v as usize];
        made.unwrap_or_else(|| {
            let e = self.fill::<C>(st, part);
            self.values[v as usize].made = Some(e);
            e
        })
    }

    fn fill<C: ReduceCtx>(&mut self, st: &mut Local<'_>, part: Scoped) -> ExprId {
        let Scoped { mut term, scope } = part;
        if let Some((ps, us)) = self.levels_of(scope) {
            term = instantiate_lparams(st, term, ps, us, C::META_LEVELS);
        }
        if scope == CLOSED || st.expr(term).loose_bvar_range() == 0 {
            return term;
        }
        fill_loose_bvars(st, term, &mut |st, i| {
            let v = self.lookup(scope, i);
            self.make::<C>(st, v)
        })
    }

    /// The `fun`s of `head` take what's on the stack.
    fn take(&mut self, st: &Local<'_>, mut head: Scoped) -> Scoped {
        let mut values = Vec::new();
        while let ExprView::Lam(_, _, b, _) = st.expr_view(head.term)
            && let Some(v) = self.stack.pop()
        {
            values.push(v);
            head.term = b;
        }
        self.scopes.push(Scope {
            values,
            outer: head.scope,
            levels: self.scopes.get(head.scope as usize).and_then(|s| s.levels),
        });
        head.scope = self.scopes.len() as u32 - 1;
        head
    }

    /// The heartbeats of what `Machine::take` gave as `head`: Lean's `betaRev` makes its terms, one for each part with a value in it and
    /// for each argument that's left (spec 001 FR5, [`Checker::beta_body`]).
    fn count<C: ReduceCtx>(&self, chk: &mut Checker<'_, C>, head: Scoped) {
        let taken = self.scopes[head.scope as usize].values.len() as u32;
        let made = terms_of_values(&mut chk.st, head.term, taken);
        chk.ctx.made(u64::from(made) + self.stack.len() as u64);
    }

    fn at(&self, part: Scoped) -> At {
        At {
            part,
            applied: self.stack.len(),
        }
    }

    /// The term `at`. (What went to the stack since is a part of it, and is filled in with it: at once, for what they share.)
    fn term<C: ReduceCtx>(&mut self, st: &mut Local<'_>, at: At) -> ExprId {
        let mut e = self.fill::<C>(st, at.part);
        self.stack.truncate(at.applied);
        while let Some(v) = self.stack.pop() {
            let a = self.make::<C>(st, v);
            e = st.mk_app(e, a);
        }
        e
    }
}

/// What the `fun`s of a term have below them: `head`, a constant, applied to `args` arguments. It's worked out once for a term that's
/// applied again and again, a definition's value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Below {
    /// How many `fun`s, one below the other.
    pub funs: usize,
    args: usize,
    head: NameId,
}

impl Below {
    /// `None`: below the `fun`s of `f` is no constant's application.
    pub fn of(st: &Local<'_>, mut f: ExprId) -> Option<Below> {
        let mut funs = 0;
        while let ExprView::Lam(_, _, b, _) = st.expr_view(f) {
            (f, funs) = (b, funs + 1);
        }
        let (f, args) = st.app_head_and_num_args(f);
        let ExprView::Const(head, _) = st.expr_view(f) else {
            return None;
        };
        Some(Below { funs, args, head })
    }

    /// Whether the term applied to `n` arguments becomes a wide application ([`is_wide`]).
    pub fn is_wide<C: ReduceCtx>(self, chk: &Checker<'_, C>, n: usize) -> bool {
        n >= self.funs
            && n - self.funs + self.args >= WIDE
            && reduces(chk)
            && C::takes_cases(chk, self.head)
    }
}

fn reduces<C: ReduceCtx>(chk: &Checker<'_, C>) -> bool {
    chk.ctx.beta() && chk.ctx.iota()
}

/// Whether `f`, no `fun`, applied to `n` arguments is a wide application of a recursor or an auxiliary definition, which [`reduce`] is
/// for: under `beta` and `iota`.
pub(crate) fn is_wide<C: ReduceCtx>(chk: &Checker<'_, C>, f: ExprId, n: usize) -> bool {
    let (head, more) = chk.st.app_head_and_num_args(f);
    n + more >= WIDE
        && reduces(chk)
        && matches!(chk.st.expr_view(head), ExprView::Const(c, _) if C::takes_cases(chk, c))
}

/// Whether `f` and `args` are terms of `Meta`'s, which have no loose variable.
pub(crate) fn no_loose<C: ReduceCtx>(chk: &Checker<'_, C>, f: ExprId, args: &[ExprId]) -> bool {
    let closed = |&a: &ExprId| chk.st.expr(a).is_closed();
    closed(&f) && args.iter().all(closed)
}

/// Whether `f` applied to `args`, `f`'s `fun`s instantiated, has no free variable and no metavariable: what a `fun` drops doesn't
/// count.
pub(crate) fn closed<C: ReduceCtx>(chk: &Checker<'_, C>, f: ExprId, args: &[ExprId]) -> bool {
    let open = |e: ExprId| {
        let e = chk.st.expr(e);
        e.has_fvar() || e.has_expr_mvar()
    };
    let (mut body, mut n) = (f, 0);
    while n < args.len()
        && let ExprView::Lam(_, _, b, _) = chk.st.expr_view(body)
    {
        (body, n) = (b, n + 1);
    }
    let used = |i: usize| i >= n || chk.has_loose_bvar(body, (n - 1 - i) as u32);
    !open(body) && !(args.iter().enumerate()).any(|(i, &a)| open(a) && used(i))
}

/// `f`, with `levels` in the places of its universe parameters `params`, applied to `args`, a wide application ([`is_wide`]) or one
/// that becomes it, as `whnfCore` reduces it as long as it's wide. `None`: no step was done.
///
/// (`whnfCore` is called twice for a term, for the application and for its head. For the first one the caller has counted that.)
pub(crate) fn reduce<C: ReduceCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    (params, levels): (Vec<NameId>, Vec<LevelId>),
    args: &[ExprId],
) -> R<Option<Reached>> {
    let mut m = Machine::default();
    m.push_closed(args);
    let mut head = m.at_levels(f, params, levels);
    let mut at = m.at(head);
    let mut steps = 0;
    let mut step = |chk: &Checker<'_, C>| {
        if steps > 0 {
            chk.ctx.called(crate::beats::WHNF_CORE_APP);
        }
        steps += 1;
        steps < STEPS
    };
    let mut again = true;
    while again {
        match chk.st.expr_view(head.term) {
            ExprView::App(g, a) => {
                let v = match chk.st.expr_view(a) {
                    ExprView::BVar(i) => m.lookup(head.scope, i),
                    _ => m.value(Scoped { term: a, ..head }),
                };
                m.stack.push(v);
                head.term = g;
            }
            ExprView::BVar(i) => {
                let v = &m.values[m.lookup(head.scope, i) as usize];
                head = v.made.map_or(v.part, Scoped::closed);
            }
            ExprView::Lam(..) if !m.stack.is_empty() => {
                again = step(chk);
                head = m.take(&chk.st, head);
                m.count(chk, head);
                at = m.at(head);
            }
            ExprView::Const(c, ls) if m.stack.len() >= WIDE => {
                let ls = m.levels::<C>(&mut chk.st, head.scope, ls);
                let n = m.stack.len();
                let found = C::head_step(chk, c, ls, n, &mut |chk, i| {
                    let v = m.stack[n - 1 - i];
                    m.make::<C>(&mut chk.st, v)
                })?;
                if let Head::Other = found {
                    break;
                }
                again = step(chk);
                let ls = chk.st.levels(ls).to_vec();
                head = match found {
                    Head::Other | Head::Stuck => {
                        return Ok(Some(Reached::Whnf(m.term::<C>(&mut chk.st, at))));
                    }
                    Head::Unfolds(value, params) => {
                        let value = m.at_levels(value, params, ls);
                        let value = m.take(&chk.st, value);
                        m.count(chk, value);
                        value
                    }
                    Head::Rule(r, params) => {
                        let first = m.stack.split_off(n - r.before);
                        m.stack.truncate(n - r.major - 1);
                        m.push_closed(&r.fields);
                        m.stack.extend(first);
                        m.at_levels(r.rhs, params, ls)
                    }
                };
                at = m.at(head);
            }
            _ => break,
        }
    }
    if steps == 0 {
        return Ok(None);
    }
    Ok(Some(Reached::Term(m.term::<C>(&mut chk.st, at))))
}
