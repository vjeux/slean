//! `instantiateMVars` (Lean v4.36.0's `src/library/instantiate_mvars.cpp` and `src/library/scope_cache.h`;
//! Copyright Lean FRO, LLC, Apache 2.0; author Joachim Breitner) for both forms of a term (spec 027 FR66).
//!
//! It goes over the term twice:
//!
//! 1. [`first`] puts in the values of metavariables and of universe metavariables, and saves the value of each
//!    as it leaves it. A metavariable with a delayed assignment (`?m x₁ … xₙ := ?p`, where `?p` is the goal
//!    that a tactic solves under the variables `xᵢ`) stays; the value of its `?p` is saved in the same way.
//! 2. [`second`], where one of those has a value, puts in the values of the resolvable ones: no metavariable
//!    is left below them. It carries the arguments of all of them along, instead of going over the value again
//!    for each, so that a chain of `n` goals takes `n` steps, not `n²`.

use super::{Form, Handle, LevelView, View, ViewOf, mk_imax, mk_max};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::collections::hash_map::Entry;

/// A form with a metavariable context.
pub trait Assignments: Form {
    /// A metavariable.
    type MVar: Handle;

    /// The metavariable that `e` is.
    fn mvar(&self, e: Self::Expr) -> Self::MVar;
    /// The value of `m`.
    fn value(&mut self, m: Self::MVar) -> Option<Self::Expr>;
    /// Makes `v`, which is its value `was` instantiated, the value of `m`.
    fn save(&mut self, m: Self::MVar, was: Self::Expr, v: Self::Expr);
    /// The delayed assignment of `m`.
    fn delayed(&mut self, m: Self::MVar) -> Option<Delayed<Self>>;
    /// [`Delayed::pending`] of that alone.
    fn pending(&mut self, m: Self::MVar) -> Option<Self::MVar>;
    /// The value of the universe metavariable `l`.
    fn level_value(&mut self, l: Self::Level) -> Option<Self::Level>;
    /// Makes `v`, its value instantiated, the value of `l`.
    fn save_level(&mut self, l: Self::Level, v: Self::Level);

    /// `f.betaRev args (useZeta := true)`: `args` from the last to the first.
    fn beta_rev(&mut self, f: Self::Expr, args: &[Self::Expr]) -> Self::Expr;
    /// `i + n`
    fn raise(&mut self, i: Self::Index, n: u32) -> Self::Index;
    /// `ls` with what `of` makes of each, asked from the last to the first; `None` where none of them changes, which
    /// is what `None` says of one (`map_reuse`).
    fn map_levels(
        &mut self,
        ls: Self::Levels,
        of: fn(&mut Self, Self::Level) -> Option<Self::Level>,
    ) -> Option<Self::Levels>;

    /// Whether the algorithm can meet `e` more than once, so that what it makes of it is worth keeping.
    fn shared(&self, e: Self::Expr) -> bool;
    /// What [`Pass`] made of `e`, where it's kept, and whether that has something for the second in it. Asked
    /// once for each time that the algorithm meets a shared term.
    fn made(&mut self, pass: Pass, e: Self::Expr) -> Option<(Self::Expr, bool)>;
    /// Notes the answer of the next [`Assignments::made`]; `false` where this form doesn't.
    fn note(&mut self, pass: Pass, e: Self::Expr, r: Self::Expr, more: bool) -> bool;
    /// What was made of the level `l`, where it's kept; `None` in it where the level stays.
    fn made_level(&mut self, l: Self::Level) -> Option<Option<Self::Level>>;
    /// Notes the answer of the next [`Assignments::made_level`], where it can come.
    fn note_level(&mut self, l: Self::Level, r: Option<Self::Level>);
}

/// Where a term is met.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pass {
    /// By [`first`].
    First,
    /// By [`second`].
    Second,
    /// By [`second`], in the value of a delayed assignment: what comes of it depends on the arguments.
    Inside,
}

/// The delayed assignment of a metavariable: applied to values for `vars`, it is `pending` with those in their
/// place.
pub struct Delayed<F: Assignments + ?Sized> {
    /// `DelayedMetavarAssignment.fvars`
    pub vars: SmallVec<[F::FVar; 4]>,
    /// `DelayedMetavarAssignment.mvarIdPending`
    pub pending: F::MVar,
}

/// `e` with the values of its metavariables in their places, and whether [`second`] has something to do.
pub fn first<F: Assignments>(f: &mut F, e: F::Expr) -> (F::Expr, bool) {
    let mut p = First {
        f,
        saved: FxHashMap::default(),
        more: false,
    };
    let r = p.visit(e);
    (r, p.more)
}

/// What [`first`] gave, with the values of the delayed assignments that are resolvable in their places.
pub fn second<F: Assignments>(f: &mut F, e: F::Expr) -> F::Expr {
    let mut p = Second {
        f,
        args: FxHashMap::default(),
        depth: 0,
        kept: ScopeCache::new(),
        scope: 0,
        lifted: Lifted::default(),
        saved: FxHashSet::default(),
        resolvable: FxHashMap::default(),
        resolvable_mvars: FxHashMap::default(),
    };
    p.visit(e)
}

/// A walk that makes a new term of a term.
trait Walk {
    type F: Form;

    fn form(&mut self) -> &mut Self::F;
    /// What becomes of a part of the term at hand, `binders` below it.
    fn part(&mut self, e: Of<Self>, binders: u32) -> Of<Self>;

    /// What becomes of `e`, whose node is `v`: `e` itself where none of its parts changes.
    fn parts(&mut self, e: Of<Self>, v: ViewOf<Self::F>) -> Of<Self> {
        let (same, v) = match v {
            View::App(f, a) => return self.app(e, f, a),
            View::Lam(n, t, b, bi) => {
                let (t2, b2) = (self.part(t, 0), self.part(b, 1));
                ((t2, b2) == (t, b), View::Lam(n, t2, b2, bi))
            }
            View::Pi(n, t, b, bi) => {
                let (t2, b2) = (self.part(t, 0), self.part(b, 1));
                ((t2, b2) == (t, b), View::Pi(n, t2, b2, bi))
            }
            View::Let(n, t, v, b, nondep) => {
                let (t2, v2, b2) = (self.part(t, 0), self.part(v, 0), self.part(b, 1));
                ((t2, v2, b2) == (t, v, b), View::Let(n, t2, v2, b2, nondep))
            }
            View::MData(m, x) => {
                let y = self.part(x, 0);
                (y == x, View::MData(m, y))
            }
            View::Proj(s, i, x) => {
                let y = self.part(x, 0);
                (y == x, View::Proj(s, i, y))
            }
            _ => return e,
        };
        if same { e } else { self.form().mk(v) }
    }

    /// [`Walk::parts`] of the application `e` of `f` to `a`: the applications before the first argument that
    /// changes stay as they are, and aren't looked at as terms of their own.
    fn app(&mut self, e: Of<Self>, f: Of<Self>, a: Of<Self>) -> Of<Self> {
        let a2 = self.part(a, 0);
        let f2 = match self.form().app(f) {
            Some((g, b)) => self.app(f, g, b),
            None => self.part(f, 0),
        };
        if (f2, a2) == (f, a) {
            return e;
        }
        self.form().mk(View::App(f2, a2))
    }
}

type Of<W> = <<W as Walk>::F as Form>::Expr;

/// The function of the application `e`, and how many arguments it has.
fn head<F: Form>(f: &F, mut e: F::Expr) -> (F::Expr, usize) {
    let mut n = 0;
    while let Some((g, _)) = f.app(e) {
        (e, n) = (g, n + 1);
    }
    (e, n)
}

/// `instantiateLevelMVars l`
pub fn instantiate_level<F: Assignments>(f: &mut F, l: F::Level) -> F::Level {
    level(f, l).unwrap_or(l)
}

/// What becomes of the level `l` (`instantiate_lmvars_all_fn`); `None` where it stays.
fn level<F: Assignments>(f: &mut F, l: F::Level) -> Option<F::Level> {
    if !f.level_has_mvar(l) {
        return None;
    }
    if let Some(r) = f.made_level(l) {
        return r;
    }
    let r = match f.level_view(l) {
        LevelView::MVar(_) => {
            let v = f.level_value(l)?;
            let Some(w) = level(f, v) else {
                return Some(v);
            };
            f.save_level(l, w);
            return Some(w);
        }
        LevelView::Succ(a) => level(f, a).map(|a| f.mk_level(LevelView::Succ(a))),
        LevelView::Max(a, b) => both(f, a, b).map(|(a, b)| mk_max(f, a, b)),
        LevelView::IMax(a, b) => both(f, a, b).map(|(a, b)| mk_imax(f, a, b)),
        LevelView::Zero | LevelView::Param(_) => None,
    };
    f.note_level(l, r);
    r
}

/// [`level`] of `a` and of `b`, where one of them changes.
fn both<F: Assignments>(f: &mut F, a: F::Level, b: F::Level) -> Option<(F::Level, F::Level)> {
    match (level(f, a), level(f, b)) {
        (None, None) => None,
        (a2, b2) => Some((a2.unwrap_or(a), b2.unwrap_or(b))),
    }
}

/// `instantiate_direct_fn`
struct First<'f, F: Assignments> {
    f: &'f mut F,
    /// The metavariables whose values are instantiated, and what `more` is for those.
    saved: FxHashMap<F::MVar, bool>,
    /// Whether a delayed assignment was met, in the term at hand, whose pending metavariable has a value.
    more: bool,
}

impl<F: Assignments> Walk for First<'_, F> {
    type F = F;

    fn form(&mut self) -> &mut F {
        self.f
    }

    fn part(&mut self, e: F::Expr, _: u32) -> F::Expr {
        self.visit(e)
    }
}

impl<F: Assignments> First<'_, F> {
    /// The value of `m`, instantiated.
    fn value(&mut self, m: F::MVar) -> Option<F::Expr> {
        let v = self.f.value(m)?;
        if !self.f.has_mvar(v) {
            return Some(v);
        }
        match self.saved.entry(m) {
            Entry::Occupied(more) => {
                self.more |= more.get();
                return Some(v);
            }
            Entry::Vacant(at) => at.insert(false),
        };
        let before = std::mem::replace(&mut self.more, false);
        let w = self.visit(v);
        if w != v {
            self.f.save(m, v, w);
        }
        if self.more {
            self.saved.insert(m, true);
        }
        self.more |= before;
        Some(w)
    }

    /// [`Self::value`] of the metavariable at the head of a term. For one with a delayed assignment that of its
    /// pending metavariable is saved: the second pass finds it ready.
    fn head_value(&mut self, m: F::MVar) -> Option<F::Expr> {
        let v = self.value(m);
        if v.is_none()
            && let Some(p) = self.f.pending(m)
        {
            self.more |= self.value(p).is_some();
        }
        v
    }

    fn visit(&mut self, e: F::Expr) -> F::Expr {
        if !self.f.has_mvar(e) {
            return e;
        }
        let shared = self.f.shared(e);
        if shared && let Some((r, more)) = self.f.made(Pass::First, e) {
            self.more |= more;
            return r;
        }
        let before = std::mem::replace(&mut self.more, false);
        let r = match self.f.view(e) {
            View::MVar(_) => self.head_value(self.f.mvar(e)).unwrap_or(e),
            View::Sort(l) => match level(self.f, l) {
                None => e,
                Some(l) => self.f.mk(View::Sort(l)),
            },
            View::Const(c, ls) => match self.f.map_levels(ls, level) {
                None => e,
                Some(ls) => self.f.mk(View::Const(c, ls)),
            },
            View::App(g, a) => {
                let h = head(self.f, g).0;
                let value = match self.f.view(h) {
                    View::MVar(_) => self.head_value(self.f.mvar(h)),
                    _ => None,
                };
                match value {
                    None => self.app(e, g, a),
                    Some(v) => {
                        let args = self.args(e);
                        self.f.beta_rev(v, &args)
                    }
                }
            }
            v => self.parts(e, v),
        };
        if shared {
            self.f.note(Pass::First, e, r, self.more);
        }
        self.more |= before;
        r
    }

    /// The arguments of `e`, instantiated, from the last to the first.
    fn args(&mut self, mut e: F::Expr) -> SmallVec<[F::Expr; 8]> {
        let mut args = SmallVec::new();
        while let Some((f, a)) = self.f.app(e) {
            args.push(self.visit(a));
            e = f;
        }
        args
    }
}

/// `instantiate_delayed_fn`. Outside of the resolvable delayed assignments it works as the first pass does,
/// and saves the values of what isn't resolvable. Inside of one, `args` says what to put for its variables.
struct Second<'f, F: Assignments> {
    f: &'f mut F,
    /// The arguments for the variables of the delayed assignments that it is in.
    args: FxHashMap<F::FVar, Arg<F::Expr>>,
    /// How many binders it is under.
    depth: u32,
    /// What was made of a term under so many binders.
    kept: ScopeCache<(F::Expr, u32), F::Expr>,
    /// The innermost of the delayed assignments whose arguments are in what was made last.
    scope: u32,
    lifted: Lifted<F>,
    /// The metavariables whose values are instantiated.
    saved: FxHashSet<F::MVar>,
    resolvable: FxHashMap<F::Expr, bool>,
    /// Whether the value of a pending metavariable is resolvable; `false` while that is worked out.
    resolvable_mvars: FxHashMap<F::MVar, bool>,
}

/// An argument, which stood under `depth` binders, of the delayed assignment number `scope`.
#[derive(Clone, Copy)]
struct Arg<E> {
    value: E,
    depth: u32,
    scope: u32,
}

impl<F: Assignments> Walk for Second<'_, F> {
    type F = F;

    fn form(&mut self) -> &mut F {
        self.f
    }

    fn part(&mut self, e: F::Expr, binders: u32) -> F::Expr {
        self.depth += binders;
        let r = self.visit(e);
        self.depth -= binders;
        r
    }
}

impl<F: Assignments> Second<'_, F> {
    fn visit(&mut self, e: F::Expr) -> F::Expr {
        let inside = !self.args.is_empty();
        if !self.f.has_expr_mvar(e) && !(inside && self.f.has_fvar(e)) {
            return e;
        }
        let v = self.f.view(e);
        match v {
            View::MVar(_) => return e,
            View::FVar(x) => {
                let Some(&arg) = self.args.get(&x) else {
                    return e;
                };
                self.scope = self.scope.max(arg.scope);
                return self.lifted.lift(self.f, arg.value, self.depth - arg.depth);
            }
            _ => {}
        }
        let (at, pass) = match inside {
            true => ((e, self.depth), Pass::Inside),
            false => ((e, self.depth), Pass::Second),
        };
        let shared = self.f.shared(e);
        if shared {
            if let Some((r, _)) = self.f.made(pass, e) {
                return r;
            }
            if let Some(r) = self.kept.get(&at, &mut self.scope) {
                return r;
            }
        }
        let before = std::mem::replace(&mut self.scope, 0);
        let mut r = match v {
            View::App(f, a) => self.apply(e, f, a),
            v => self.parts(e, v),
        };
        if shared && !self.f.note(pass, e, r, false) {
            r = self.kept.insert(at, r, self.scope);
        }
        self.scope = self.scope.max(before);
        r
    }

    /// What becomes of the application `e` of `f` to `a`.
    fn apply(&mut self, e: F::Expr, f: F::Expr, a: F::Expr) -> F::Expr {
        let (h, n) = head(self.f, e);
        if let View::MVar(_) = self.f.view(h)
            && let Some(d) = self.f.delayed(self.f.mvar(h))
            && d.vars.len() <= n
        {
            if self.is_resolvable_mvar(d.pending) {
                return self.resolve(d, e);
            }
            self.save(d.pending);
        }
        self.app(e, f, a)
    }

    /// Saves the value of the pending metavariable `m` with what can be put in. (Never inside of a resolvable
    /// delayed assignment: those that are met there are resolvable.)
    fn save(&mut self, m: F::MVar) {
        debug_assert!(self.args.is_empty());
        if let Some(v) = self.f.value(m)
            && self.saved.insert(m)
        {
            let w = self.visit(v);
            if w != v {
                self.f.save(m, v, w);
            }
        }
    }

    /// The resolvable delayed assignment `d`, applied to the arguments of `e`.
    fn resolve(&mut self, d: Delayed<F>, mut e: F::Expr) -> F::Expr {
        let mut args: SmallVec<[F::Expr; 8]> = SmallVec::new();
        while let Some((f, a)) = self.f.app(e) {
            args.push(self.visit(a));
            e = f;
        }
        let (more, args) = args.split_at(args.len() - d.vars.len());

        self.kept.push();
        let (depth, scope) = (self.depth, self.kept.depth());
        let arg = |value| Arg {
            value,
            depth,
            scope,
        };
        let args = d.vars.iter().zip(args.iter().rev());
        let before: SmallVec<[_; 8]> = args
            .map(|(&x, &a)| (x, self.args.insert(x, arg(a))))
            .collect();
        let v = self.f.value(d.pending).expect("a resolvable one's value");
        let r = self.visit(v);
        self.kept.pop();
        self.scope = self.scope.min(self.kept.depth());
        for (x, arg) in before {
            match arg {
                Some(arg) => self.args.insert(x, arg),
                None => self.args.remove(&x),
            };
        }
        // (the first pass can have made the value a function that takes the other arguments)
        self.f.beta_rev(r, more)
    }

    /// `is_resolvable_pending`
    fn is_resolvable_mvar(&mut self, m: F::MVar) -> bool {
        if let Some(&r) = self.resolvable_mvars.get(&m) {
            return r;
        }
        self.resolvable_mvars.insert(m, false);
        let r = self.f.value(m).is_some_and(|v| self.is_resolvable(v));
        self.resolvable_mvars.insert(m, r);
        r
    }

    /// `is_resolvable_expr`: whether no metavariable is left in `e` once the values of its delayed assignments
    /// are put in. (An argument of one counts also where the value drops it.)
    fn is_resolvable(&mut self, e: F::Expr) -> bool {
        if !self.f.has_expr_mvar(e) {
            return true;
        }
        let shared = self.f.shared(e);
        if shared && let Some(&r) = self.resolvable.get(&e) {
            return r;
        }
        let r = match self.f.view(e) {
            View::MVar(_) => false,
            View::App(f, a) => {
                let (h, n) = head(self.f, e);
                match self.f.view(h) {
                    View::MVar(_) => {
                        let d = self.f.delayed(self.f.mvar(h));
                        d.is_some_and(|d| d.vars.len() <= n && self.is_resolvable_mvar(d.pending))
                            && self.are_resolvable_args(e)
                    }
                    _ => self.is_resolvable(f) && self.is_resolvable(a),
                }
            }
            View::Lam(_, t, b, _) | View::Pi(_, t, b, _) => {
                self.is_resolvable(t) && self.is_resolvable(b)
            }
            View::Let(_, t, v, b, _) => {
                self.is_resolvable(t) && self.is_resolvable(v) && self.is_resolvable(b)
            }
            View::MData(_, x) | View::Proj(_, _, x) => self.is_resolvable(x),
            _ => true,
        };
        if shared {
            self.resolvable.insert(e, r);
        }
        r
    }

    fn are_resolvable_args(&mut self, mut e: F::Expr) -> bool {
        while let Some((f, a)) = self.f.app(e) {
            if !self.is_resolvable(a) {
                return false;
            }
            e = f;
        }
        true
    }
}

/// The arguments that were put further down than they stood, their loose bound variables raised (`lift_fn`):
/// each is made once, however many places it goes to, and one that was raised before is made from what it was.
struct Lifted<F: Form> {
    /// What a term is under so many of its own binders, raised by so much.
    known: FxHashMap<(F::Expr, u32, u32), F::Expr>,
    /// What a raised argument was, and by how much it was raised.
    origin: FxHashMap<F::Expr, (F::Expr, u32)>,
}

impl<F: Form> Default for Lifted<F> {
    fn default() -> Self {
        Lifted {
            known: FxHashMap::default(),
            origin: FxHashMap::default(),
        }
    }
}

impl<F: Assignments> Lifted<F> {
    /// `e.liftLooseBVars 0 amount`
    fn lift(&mut self, f: &mut F, e: F::Expr, amount: u32) -> F::Expr {
        if amount == 0 {
            return e;
        }
        let mut l = Lift {
            f,
            lifted: self,
            under: 0,
            amount,
        };
        l.visit(e)
    }
}

/// `liftLooseBVars under amount`
struct Lift<'f, F: Assignments> {
    f: &'f mut F,
    lifted: &'f mut Lifted<F>,
    under: u32,
    amount: u32,
}

impl<F: Assignments> Walk for Lift<'_, F> {
    type F = F;

    fn form(&mut self) -> &mut F {
        self.f
    }

    fn part(&mut self, e: F::Expr, binders: u32) -> F::Expr {
        self.under += binders;
        let r = self.visit(e);
        self.under -= binders;
        r
    }

    /// (`f` as a term of its own: applications share their first arguments, and those have been raised before.)
    fn app(&mut self, e: F::Expr, f: F::Expr, a: F::Expr) -> F::Expr {
        let (f2, a2) = (self.visit(f), self.visit(a));
        if (f2, a2) == (f, a) {
            return e;
        }
        self.f.mk(View::App(f2, a2))
    }
}

impl<F: Assignments> Lift<'_, F> {
    fn visit(&mut self, e: F::Expr) -> F::Expr {
        let (under, amount) = (self.under, self.amount);
        if under >= self.f.loose_bvar_range(e) {
            return e;
        }
        let v = self.f.view(e);
        if let View::BVar(i) = v {
            let i = self.f.raise(i, amount);
            return self.f.mk(View::BVar(i));
        }
        let shared = self.f.shared(e);
        // (All loose variables of a term that was raised by `by` are at least `by`: raised again from there,
        // it's the first one raised by both.)
        if shared
            && let Some(&(origin, by)) = self.lifted.origin.get(&e)
            && under <= by
        {
            (self.under, self.amount) = (0, by + amount);
            let r = self.visit(origin);
            (self.under, self.amount) = (under, amount);
            return r;
        }
        // (An argument itself is met once for each place of its variable, whoever else has it.)
        let keep = shared || under == 0;
        let at = (e, under, amount);
        if keep && let Some(&r) = self.lifted.known.get(&at) {
            return r;
        }
        let r = self.parts(e, v);
        if keep {
            self.lifted.known.insert(at, r);
        }
        if under == 0 {
            self.lifted.origin.entry(r).or_insert((e, amount));
        }
        r
    }
}

/// What was made of a term, for as long as it holds (`scope_cache`). Scopes are entered and left; what was made
/// in one can depend on some of those it lies in, and holds until the innermost of those is left. An entry is
/// looked at again only when somebody asks for it: a scope left and one entered in its place have the same
/// number, so an entry says which scope it was made in, and no scope's place in the list is used twice.
struct ScopeCache<K, V> {
    entries: FxHashMap<K, Entries<V>>,
    scopes: Scopes,
}

/// What is known of one term, the innermost scopes' last.
type Entries<V> = SmallVec<[ScopeEntry<V>; 1]>;

struct Scopes {
    /// Each scope that was ever entered: the one it lies in.
    outer: Vec<usize>,
    /// The scope it's in, and how many that one lies in.
    current: usize,
    depth: u32,
}

#[derive(Clone, Copy)]
struct ScopeEntry<V> {
    value: V,
    /// The innermost scope that it holds in, and how many that one lies in.
    made_in: usize,
    depth: u32,
    /// The depth of the innermost scope that it depends on.
    needs: u32,
}

impl Scopes {
    /// Takes the entries of `at` away that hold no more, down to one that holds here or further out (`rewind`).
    fn rewind<V>(&self, at: &mut Entries<V>) {
        while let Some(top) = at.last_mut() {
            if top.needs <= self.depth {
                while top.depth > self.depth {
                    (top.made_in, top.depth) = (self.outer[top.made_in], top.depth - 1);
                }
                let mut here = self.current;
                for _ in top.depth..self.depth {
                    here = self.outer[here];
                }
                while top.made_in != here && top.depth > top.needs {
                    (top.made_in, top.depth) = (self.outer[top.made_in], top.depth - 1);
                    here = self.outer[here];
                }
                if top.made_in == here {
                    return;
                }
            }
            at.pop();
        }
    }
}

impl<K: Handle, V: Copy> ScopeCache<K, V> {
    fn new() -> Self {
        ScopeCache {
            entries: FxHashMap::default(),
            scopes: Scopes {
                outer: vec![0],
                current: 0,
                depth: 0,
            },
        }
    }

    /// How many scopes it's in.
    fn depth(&self) -> u32 {
        self.scopes.depth
    }

    fn push(&mut self) {
        let s = &mut self.scopes;
        s.outer.push(s.current);
        (s.current, s.depth) = (s.outer.len() - 1, s.depth + 1);
    }

    fn pop(&mut self) {
        let s = &mut self.scopes;
        (s.current, s.depth) = (s.outer[s.current], s.depth - 1);
    }

    /// What was made of `k`, where it holds here; `needs` is then at least what it depends on.
    fn get(&mut self, k: &K, needs: &mut u32) -> Option<V> {
        let at = self.entries.get_mut(k)?;
        self.scopes.rewind(at);
        let e = at.last().filter(|e| e.depth == self.scopes.depth)?;
        *needs = (*needs).max(e.needs);
        Some(e.value)
    }

    /// `v` for `k`, which depends on no scope further in than `needs`: or the one that was there and depends on
    /// the same, so that there is one of them.
    fn insert(&mut self, k: K, v: V, needs: u32) -> V {
        let at = self.entries.entry(k).or_default();
        self.scopes.rewind(at);
        let there = at.last().filter(|e| e.needs == needs);
        let value = there.map_or(v, |e| e.value);
        while at.last().is_some_and(|e| e.depth >= needs) {
            at.pop();
        }
        at.push(ScopeEntry {
            value,
            made_in: self.scopes.current,
            depth: self.scopes.depth,
            needs,
        });
        value
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 027 FR66: what was made of a term holds in each scope that has the scopes it depends on, however those
    /// were entered since, and in no other.
    #[test]
    fn an_entry_holds_as_long_as_the_scopes_it_needs() {
        let mut c: ScopeCache<char, u32> = ScopeCache::new();
        let get = |c: &mut ScopeCache<char, u32>, k| {
            let mut needs = 0;
            c.get(&k, &mut needs).map(|v| (v, needs))
        };
        c.push();
        c.push();
        assert_eq!(c.insert('a', 1, 0), 1);
        assert_eq!(c.insert('b', 2, 1), 2);
        assert_eq!(c.insert('c', 3, 2), 3);
        assert_eq!(get(&mut c, 'c'), Some((3, 2)));
        // the inner one left, and another entered in its place
        c.pop();
        c.push();
        assert_eq!(get(&mut c, 'c'), None);
        // (known further out only: whoever is here works it out anew, and gets the same one)
        assert_eq!(get(&mut c, 'b'), None);
        assert_eq!(c.insert('b', 9, 1), 2);
        assert_eq!(get(&mut c, 'b'), Some((2, 1)));
        assert_eq!(c.insert('a', 9, 0), 1);
        c.pop();
        // one that depends on more goes on top of what was known further out
        assert_eq!(c.insert('d', 4, 0), 4);
        c.push();
        assert_eq!(get(&mut c, 'd'), None);
        assert_eq!(c.insert('d', 8, 2), 8);
        assert_eq!(get(&mut c, 'd'), Some((8, 2)));
        c.pop();
        assert_eq!(get(&mut c, 'd'), Some((4, 0)));
        // the outer one as well
        c.pop();
        c.push();
        assert_eq!(get(&mut c, 'b'), None);
        assert_eq!(c.insert('b', 5, 1), 5);
        c.pop();
        assert_eq!(get(&mut c, 'b'), None);
        assert_eq!(get(&mut c, 'a'), Some((1, 0)));
    }
}
