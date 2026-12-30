//! Terms from values, and the kernel's queries on terms (spec 014 FR29): `Kernel.whnf`,
//! `Kernel.check` and `Kernel.isDefEq` answered by the evaluation-based kernel.
//!
//! A value gives back the term it stands for ([`Vk::term_of`]): a closure as its own term, its bound variables
//! the values of its environment read back and its universe substitution applied (its body as
//! written); a neutral application as its head applied to its arguments; a stuck projection, a
//! literal, a constant or a sort as itself; a local of the query's context as that local's term.

use super::Vk;
use super::value::{EnvId, Sub, Tag, V};
use crate::error::{
    Detail, Exception, KernelError, Kind, LocalDecl, R, Rejection, reject, reject_as,
};
use crate::walk::{Walk, has_fvar};
use slean_base::hash::table::FxHashMap;
use slean_term::*;

/// A query (spec 014 FR29).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Query {
    /// `Kernel.whnf`: the weak head normal form of the term.
    Whnf,
    /// `Kernel.check`: the type of the term, checked (universe parameters not declared anywhere
    /// accepted, as `check_ignore_undefined_universes` accepts them).
    Check,
    /// `Kernel.isDefEq`: whether the two terms are definitionally equal.
    IsDefEq,
}

/// What a query's terms name that has no type (spec 014 FR29): Lean's kernel reduces around it, and
/// refuses to infer the type of a term that needs one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stranger {
    /// A free variable the context does not declare.
    FreeVar,
    /// A metavariable.
    MetaVar,
    /// A variable of no binder.
    LooseVar,
}

impl Stranger {
    /// What Lean's `infer_type_core` says of it (type_checker.cpp, v4.36.0).
    pub(super) fn refusal(self) -> &'static str {
        match self {
            Stranger::FreeVar => "unknown free variable",
            Stranger::MetaVar => "kernel type checker does not support meta variables",
            Stranger::LooseVar => LOOSE_BVARS,
        }
    }

    /// Whether it is a free variable to Lean's `has_fvar`: where terms are compared, numbers are computed
    /// around one that is not (type_checker.cpp, v4.36.0, lines 1056 and 1138).
    pub(super) fn is_fvar(self) -> bool {
        self == Stranger::FreeVar
    }
}

/// Lean's `infer_type_core`, of a term that holds a variable of no binder.
pub(crate) const LOOSE_BVARS: &str = "type checker does not support loose bound variables, replace them with free variables before invoking it";

/// The terms of a query, in a worker's overlay: the local context's declarations in order (each
/// a free variable term, its type and, for a `let`, its value, over the declarations before it),
/// what its terms name that has no type, and the query's terms over all of them.
#[derive(Default)]
pub struct QueryTerms {
    /// `(the local's term, its type, its value)`.
    pub locals: Vec<(ExprId, ExprId, Option<ExprId>)>,
    /// The free variable terms that stand for what has no type: free variables of no declaration and
    /// metavariables.
    pub outside: Vec<(ExprId, Stranger)>,
    /// The free variable terms that stand for the variables of no binder, each with its variable's index.
    pub loose: Vec<(ExprId, u32)>,
    /// The terms the query is about.
    pub args: Vec<ExprId>,
}

/// A query's answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QueryAnswer {
    /// A term of the worker's overlay ([`super::Worker::terms`]).
    Term(ExprId),
    /// A `Bool`.
    Bool(bool),
}

/// What reading values back keeps: the terms of the query's locals (by local index), the terms
/// already read back, the `let` variables a check opened that they name, and the variables of
/// the binders a check opened that an exception's terms name.
pub(super) struct ReadBack {
    pub locals: FxHashMap<u32, ExprId>,
    done: FxHashMap<V, ExprId>,
    lets: std::collections::BTreeSet<u32>,
    binders: std::collections::BTreeSet<u32>,
}

impl ReadBack {
    pub(super) fn new(locals: FxHashMap<u32, ExprId>) -> ReadBack {
        ReadBack {
            locals,
            done: FxHashMap::default(),
            lets: Default::default(),
            binders: Default::default(),
        }
    }

    /// Forgets what it read back, at a new session: the terms go by the ids of its values.
    pub(super) fn forget(&mut self) {
        self.done.clear();
        self.lets.clear();
        self.binders.clear();
    }
}

impl<'a, const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    Vk<'a, OVERLAY, FLAT, L>
{
    /// The term value `v` stands for.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn term_of(&mut self, v: V, rb: &mut ReadBack) -> R<ExprId> {
        if let Some(&e) = rb.done.get(&v) {
            return Ok(e);
        }
        self.guard()?;
        let n = self.node(v);
        let e = match n.tag {
            Tag::Sort => self.st.mk_sort(LevelId(n.a)),
            Tag::Nat => self
                .st
                .mk_nat_small(u64::from(n.a) | (u64::from(n.b) << 32)),
            Tag::NatBig => {
                let x = self.big(n.a).clone();
                self.st.mk_nat_lit(&x)
            }
            Tag::Str => {
                let s = self.st.str(StrId(n.a)).to_owned();
                self.st.mk_str_lit(&s)
            }
            Tag::Const => self.st.mk_const(NameId(n.a), LevelsId(n.b)),
            Tag::Unread => return Self::no_term(),
            Tag::FVar => match rb.locals.get(&n.a) {
                Some(&e) => e,
                // The variable of a `let` the check opened: bound around the answer
                // ([`Vk::with_lets`]).
                None if !self.lctx[n.a as usize].val.is_none() => {
                    rb.lets.insert(n.a);
                    self.st.mk_fvar(FVarId(LOCAL_FVAR_BASE + n.a))
                }
                // One of no binder is what the declaration has.
                None if let Some(e) = self.its_term(v) => e,
                // The variable of a binder a check opened, in an exception's terms (its local
                // context holds it, [`Vk::query_reject`]).
                None if self.exceptions => {
                    rb.binders.insert(n.a);
                    self.st.mk_fvar(FVarId(LOCAL_FVAR_BASE + n.a))
                }
                None => return reject("a free variable outside the query's context"),
            },
            Tag::Proj => {
                let x = self.term_of(V::of_field(n.c), rb)?;
                self.st.mk_proj(NameId(n.a), n.b, x)
            }
            Tag::MData => {
                let x = self.term_of(V::of_field(n.c), rb)?;
                self.st.mk_mdata(MDataId(n.a), x)
            }
            Tag::App => {
                let (h, _) = self.head(v);
                let mut f = self.term_of(h, rb)?;
                for a in self.args(v) {
                    let x = self.term_of(a, rb)?;
                    f = self.st.mk_app(f, x);
                }
                f
            }
            Tag::Lam | Tag::Pi | Tag::Let => {
                self.closure_term(ExprId(n.a), EnvId::of_field(n.b), Sub(n.c), rb)?
            }
            Tag::PiTyped => self.lambda_type_term(v, rb, true)?,
            Tag::Expansion => self.lambda_type_term(v, rb, false)?,
            Tag::LetTyped => {
                let x = V::of_field(n.b);
                let i = self.node(x).a;
                let d = self.lctx[i as usize];
                let ty = self.term_of(d.ty, rb)?;
                let val = self.term_of(d.val, rb)?;
                // The variable, whose term nothing else names, bound again.
                let fv = self.st.mk_fvar(FVarId(LOCAL_FVAR_BASE + i));
                rb.locals.insert(i, fv);
                let t = self.term_of(V::of_field(n.c), rb);
                rb.locals.remove(&i);
                let t = crate::expr::abstract_fvars(&mut self.st, t?, &[fv]);
                self.st.mk_let(d.name, ty, val, t, false)
            }
        };
        rb.done.insert(v, e);
        Ok(e)
    }

    /// The term `e` under environment `env` and substitution `sub`: its loose bound variables the
    /// environment's values read back, its universe parameters substituted.
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn closure_term(&mut self, e: ExprId, env: EnvId, sub: Sub, rb: &mut ReadBack) -> R<ExprId> {
        let n = self.ex(e);
        let k = n.loose_bvar_range();
        let read = self.vars_read(e, &n);
        let mut subst: Vec<ExprId> = Vec::with_capacity(k as usize);
        // `instantiate_rev`: bound variable `i` is `subst[k - 1 - i]`.
        for i in (0..k).rev() {
            subst.push(if self.is_read(&read, i) {
                let x = self.env_get(env, i)?;
                self.term_of(x, rb)?
            } else {
                // In the place of a variable `e` does not read: no term, and none is asked for.
                ExprId::NONE
            });
        }
        // The substitution is the body's alone: the environment's terms name universe parameters of
        // their own, which may have the same names.
        let mut body = e;
        if sub != Sub::ID {
            let (ps, vs) = self.sub_args[sub.0 as usize].clone();
            body = crate::expr::instantiate_lparams(&mut self.st, body, &ps, &vs, false);
        }
        Ok(crate::expr::instantiate_rev(&mut self.st, body, &subst))
    }

    /// The type of a lambda ([`Tag::PiTyped`], `pi`), or a function's expansion ([`Tag::Expansion`]):
    /// its binder, then its body under a local
    /// for it, abstracted. The local's term is the same for every local of its index (above any
    /// query local's), so the terms read back under it stay good for the next local of that index.
    /// A chain of them (the type of `fun a b c => …`) is read back under one local per binder and
    /// abstracted once: abstracting each binder's local over all of the type below it was
    /// quadratic in the chain (a fifth of an inductive block's check on Mathlib's first types).
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened; `k <= fvs.len()`
    fn lambda_type_term(&mut self, v: V, rb: &mut ReadBack, pi: bool) -> R<ExprId> {
        // (binder name and info, domain read back, local, its term), outermost first.
        let mut levels: smallvec::SmallVec<[(NameId, BinderInfo, ExprId, V, ExprId); 8]> =
            smallvec::SmallVec::new();
        let mut cur = v;
        let body = loop {
            let n = self.node(cur);
            let (name, bi) = (
                self.st.binder_name(ExprId(n.a)),
                self.st.binder_info(ExprId(n.a)),
            );
            let dom = match self.term_of(V::of_field(n.d), rb) {
                Ok(d) => d,
                Err(err) => break Err(err),
            };
            // The variable the type is bound over, whose term nothing else names; a binder the type
            // does not name has none.
            let i = match V::of_field(n.b) {
                x if x.is_none() => self.lctx.len() as u32,
                x => self.node(x).a,
            };
            let fv = self.st.mk_fvar(FVarId(LOCAL_FVAR_BASE + i));
            if !V::of_field(n.b).is_none() {
                rb.locals.insert(i, fv);
            }
            levels.push((name, bi, dom, V::of_field(n.b), fv));
            let t = V::of_field(n.c);
            if pi && self.tag(t) == Tag::PiTyped && !rb.done.contains_key(&t) {
                cur = t;
                continue;
            }
            break self.term_of(t, rb);
        };
        let fvs: smallvec::SmallVec<[ExprId; 8]> = levels.iter().map(|l| l.4).collect();
        // spec 014 FR29: a `let` variable the type names that reads one of these binders' locals
        // (itself or through another `let`) is bound inside the binders, right after the innermost
        // binder whose local it reads, as Lean's `infer_let` binds it where it was opened:
        // `(a : A) → let x := f a; (b : B x) → T`. Bound around the whole type, its value named a
        // local no binder bound any more, and the answer was no term (`Kernel.check` on
        // `fun p => let q := p + 1; …`). The other `let`s stay for the scope around ([`Vk::with_lets`]).
        // Their types and values are read back with the binders' locals still in scope.
        let inner = match &body {
            Ok(_) => self.lets_reading(&fvs, rb),
            Err(_) => Ok(Vec::new()),
        };
        for &(_, _, _, x, _) in levels.iter().rev() {
            if !x.is_none() {
                rb.locals.remove(&self.node(x).a);
            }
        }
        let body = body?;
        let inner = inner?;
        if inner.is_empty() {
            let mut t = crate::expr::abstract_fvars(&mut self.st, body, &fvs);
            for (k, &(x, bi, dom, _, _)) in levels.iter().enumerate().rev() {
                let dom = crate::expr::abstract_fvars(&mut self.st, dom, &fvs[..k]);
                t = if pi {
                    self.st.mk_pi(x, dom, t, bi)
                } else {
                    self.st.mk_lam(x, dom, t, bi)
                };
            }
            return Ok(t);
        }
        // One binder at a time, innermost first, each `let` bound right after its binder (only here,
        // where some `let` reads a local: abstracting each local over all of the type below it is
        // quadratic in the chain).
        let mut t = body;
        for (k, &(x, bi, dom, _, fv)) in levels.iter().enumerate().rev() {
            for &(i, level) in &inner {
                if level != k {
                    continue;
                }
                let lfv = self.st.mk_fvar(FVarId(LOCAL_FVAR_BASE + i));
                if !has_fvar(&self.st, t, lfv) {
                    continue;
                }
                let d = self.lctx[i as usize];
                let ty = self.term_of(d.ty, rb)?;
                let val = self.term_of(d.val, rb)?;
                let b = crate::expr::abstract_fvars(&mut self.st, t, &[lfv]);
                t = self.st.mk_let(d.name, ty, val, b, false);
                rb.lets.remove(&i);
            }
            let b = crate::expr::abstract_fvars(&mut self.st, t, &[fv]);
            t = if pi {
                self.st.mk_pi(x, dom, b, bi)
            } else {
                self.st.mk_lam(x, dom, b, bi)
            };
        }
        Ok(t)
    }

    /// The `let` variables the read-back names ([`ReadBack`]'s, their types and values read back,
    /// which may name more) that read one of the locals `fvs` (a chain of binders, outermost first),
    /// themselves or through another such `let`, each with the innermost binder whose local it
    /// reads: the last first (a `let` names only `let`s opened before it, of smaller indices, so
    /// binding them in this order nests each inside those it names).
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn lets_reading(&mut self, fvs: &[ExprId], rb: &mut ReadBack) -> R<Vec<(u32, usize)>> {
        let mut level: FxHashMap<u32, usize> = FxHashMap::default();
        if rb.lets.is_empty() {
            return Ok(Vec::new());
        }
        loop {
            let pending: Vec<u32> = rb.lets.iter().copied().collect();
            let mut changed = false;
            for &i in &pending {
                let d = self.lctx[i as usize];
                let ty = self.term_of(d.ty, rb)?;
                let val = self.term_of(d.val, rb)?;
                let mut innermost: Option<usize> = None;
                for e in [ty, val] {
                    let mut walk: Walk = Walk::new(e);
                    while let Some(x) = walk.next(&self.st, |_, n| n.has_fvar()) {
                        let Shape::FVar(id) = self.st.expr(x).shape() else {
                            continue;
                        };
                        let k = fvs.iter().position(|&f| f == x).or_else(|| {
                            let j = id.0.checked_sub(LOCAL_FVAR_BASE)?;
                            level.get(&j).copied()
                        });
                        innermost = innermost.max(k);
                    }
                }
                if let Some(k) = innermost
                    && level.get(&i) != Some(&k)
                {
                    level.insert(i, k);
                    changed = true;
                }
            }
            // A `let` whose value names another read the other back: a round more, for it.
            if !changed && rb.lets.len() == pending.len() {
                break;
            }
        }
        let mut inner: Vec<(u32, usize)> = level.into_iter().collect();
        // order: a map's keys
        inner.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        Ok(inner)
    }

    /// The query's answer ([`super::Worker::query`]), its locals open (`locals[i]` the value of
    /// `terms.locals[i]`, `env` holding them all, the last innermost).
    pub(super) fn answer(
        &mut self,
        q: Query,
        args: &[ExprId],
        env: EnvId,
        locals: FxHashMap<u32, ExprId>,
    ) -> R<QueryAnswer> {
        self.query_rb = Some(ReadBack::new(locals));
        let r = self.answer_in(q, args, env);
        self.query_rb = None;
        r
    }

    fn answer_in(&mut self, q: Query, args: &[ExprId], env: EnvId) -> R<QueryAnswer> {
        // A question's terms, as many as it asks of: any other count is no question the kernel
        // answers (spec 014 FR29), refused, never read past.
        match (q, args) {
            (Query::Whnf, &[a]) => {
                let v = self.eval(a, env, Sub::ID)?;
                let w = self.whnf(v)?;
                // The `let` variables a check opened that the form names, bound around it, as
                // `Kernel.check`'s answer binds them: never a free variable outside the query's
                // context (spec 014 FR29).
                let t = self.with_read_back(|k, rb| {
                    let t = k.term_of(w, rb)?;
                    k.with_lets(t, rb)
                })?;
                Ok(QueryAnswer::Term(t))
            }
            (Query::Check, &[a]) => {
                // spec 014 DEC-21: the term's value is checked.
                let v = self.eval(a, env, Sub::ID)?;
                let t = self.check_v(v)?;
                let t = self.with_read_back(|k, rb| {
                    let t = k.term_of(t, rb)?;
                    k.with_lets(t, rb)
                })?;
                Ok(QueryAnswer::Term(t))
            }
            (Query::IsDefEq, &[a, b]) => {
                let a = self.eval(a, env, Sub::ID)?;
                let b = self.eval(b, env, Sub::ID)?;
                Ok(QueryAnswer::Bool(self.def_eq(a, b)?))
            }
            _ => reject("a kernel question with the wrong number of terms"),
        }
    }

    /// `f` with the query's read-back state ([`Vk::answer`]).
    fn with_read_back<T>(&mut self, f: impl FnOnce(&mut Self, &mut ReadBack) -> R<T>) -> R<T> {
        let Some(mut rb) = self.query_rb.take() else {
            return reject("no query");
        };
        let r = f(self, &mut rb);
        self.query_rb = Some(rb);
        r
    }

    /// Lean's exception of the kind `kind` (spec 014 FR29, FR31): in a query or a declaration's check with
    /// what it holds, which `make` gives with terms read back, in the local context of the binders it
    /// names; else (or where a term cannot be read back) its kind alone.
    #[cold]
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn reject_as<T>(
        &mut self,
        kind: Kind,
        make: impl FnOnce(&mut Self, &mut ReadBack) -> R<Detail>,
    ) -> R<T> {
        let bare = || Err(Box::new(KernelError::Reject(Exception::Bare(kind))));
        if self.query_rb.is_none() {
            return bare();
        }
        let built = self.with_read_back(|k, rb| {
            let detail = make(k, rb)?;
            // Lean's kernel throws its whole local context: every variable the check opened is in
            // it (one its terms do not name still shadows another of its name: `x✝`).
            for &x in k.lctx.opened() {
                let i = k.node(x).a;
                if rb.locals.contains_key(&i) {
                    // A query's own variable: its context holds it already.
                    continue;
                }
                if k.lctx[i as usize].val.is_none() {
                    rb.binders.insert(i);
                } else {
                    rb.lets.insert(i);
                }
            }
            let lctx = k.exception_lctx(rb)?;
            Ok(Rejection {
                lctx,
                ..Rejection::closed(detail)
            })
        });
        match built {
            Ok(rej) => reject_as(rej),
            // Out of its stack, the check is made again on a larger one, and then says what it holds.
            Err(e) if matches!(*e, KernelError::Stopped(_)) => Err(e),
            Err(_) => bare(),
        }
    }

    /// The local context of an exception: the variables of the binders and `let`s its terms name
    /// (and the ones their types and values name), in the order the check opened them.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn exception_lctx(&mut self, rb: &mut ReadBack) -> R<Vec<(u32, LocalDecl)>> {
        let mut decls: std::collections::BTreeMap<u32, LocalDecl> = Default::default();
        loop {
            let next = rb
                .binders
                .iter()
                .chain(rb.lets.iter())
                .copied()
                .find(|i| !decls.contains_key(i));
            let Some(i) = next else {
                break;
            };
            let d = self.lctx[i as usize];
            let ty = self.term_of(d.ty, rb)?;
            let value = if d.val.is_none() {
                None
            } else {
                Some(self.term_of(d.val, rb)?)
            };
            decls.insert(
                i,
                LocalDecl {
                    name: d.name,
                    ty,
                    value,
                    bi: d.bi,
                },
            );
        }
        Ok(decls
            .into_iter()
            .map(|(i, d)| (LOCAL_FVAR_BASE + i, d))
            .collect())
    }

    /// [`Vk::closure_term`] for the exception builders.
    pub(super) fn term_in(
        &mut self,
        e: ExprId,
        env: EnvId,
        sub: Sub,
        rb: &mut ReadBack,
    ) -> R<ExprId> {
        self.closure_term(e, env, sub, rb)
    }
}

impl<'a, const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    Vk<'a, OVERLAY, FLAT, L>
{
    /// The query `q` on `terms`, its locals opened for it.
    pub(super) fn query_terms(&mut self, q: Query, terms: &QueryTerms) -> R<QueryAnswer> {
        let mut opened: Vec<V> = Vec::with_capacity(terms.locals.len());
        let r = self.query_open(q, terms, &mut opened);
        for x in opened.into_iter().rev() {
            self.close(x);
        }
        self.strangers.clear();
        if terms.loose.is_empty() {
            return r;
        }
        // The variables of no binder, back in their places.
        let loose: FxHashMap<ExprId, u32> = terms.loose.iter().copied().collect();
        let index = |x| loose.get(&x).copied();
        let mut back = |e| crate::expr::loose_bvars_of_fvars(&mut self.st, e, index);
        match r {
            Ok(QueryAnswer::Term(e)) => Ok(QueryAnswer::Term(back(e))),
            Err(mut e) => {
                if let Some(rej) = e.held_mut() {
                    rej.map_terms(&mut back);
                }
                Err(e)
            }
            r => r,
        }
    }

    /// [`Vk::query_terms`], the locals it opens in `opened`.
    fn query_open(&mut self, q: Query, terms: &QueryTerms, opened: &mut Vec<V>) -> R<QueryAnswer> {
        let mut env = EnvId::EMPTY;
        // Each variable's place among those opened, the first the outermost.
        let mut places: FxHashMap<ExprId, u32> = FxHashMap::default();
        let mut locals: FxHashMap<u32, ExprId> = FxHashMap::default();
        // What has no type first.
        let loose = terms.loose.iter();
        let loose = loose.map(|&(fv, _)| (fv, Stranger::LooseVar));
        for (fv, kind) in loose.chain(terms.outside.iter().copied()) {
            let x = self.open_variable(V::NONE, V::NONE, kind.is_fvar());
            opened.push(x);
            self.strangers.push((x, kind, fv));
            locals.insert(self.node(x).a, fv);
            env = self.push(env, x)?;
            places.insert(fv, places.len() as u32);
        }
        // A term of the query over the variables opened by then.
        let over = |k: &mut Self, e: ExprId, places: &FxHashMap<ExprId, u32>| {
            let place = |_: &_, x| places.get(&x).copied();
            crate::expr::abstract_fvars_with(&mut k.st, e, places.len() as u32, place)
        };
        for &(fv, ty, val) in &terms.locals {
            let ty = over(self, ty, &places);
            let ty = self.eval(ty, env, Sub::ID)?;
            let val = match val {
                Some(v) => {
                    let v = over(self, v, &places);
                    self.eval(v, env, Sub::ID)?
                }
                None => V::NONE,
            };
            let x = self.open_local(ty, val);
            opened.push(x);
            locals.insert(self.node(x).a, fv);
            env = self.push(env, x)?;
            places.insert(fv, places.len() as u32);
        }
        let args: Vec<ExprId> = terms.args.iter().map(|&a| over(self, a, &places)).collect();
        self.answer(q, &args, env, locals)
    }

    /// The value of `e`, a free variable of no binder or a metavariable (`kind`) in a declaration's own terms.
    ///
    /// Each value is asked for such ones before it's checked ([`Vk::check_closed`]). But the check of an `unsafe` or a `partial` definition can unfold
    /// another one of its block, whose own turn comes later: Lean's kernel reduces around it then, so it's a variable without a type here, as in a
    /// query (spec 014 FR29). No such block gets in: it's refused when that one's turn comes, if not before. Anywhere else it's refused at once: a
    /// constant that got in without a check can have one, and two of them, read apart, may have the same one here for two names.
    #[cold]
    #[inline(never)]
    pub(super) fn of_no_binder(&mut self, e: ExprId, kind: Stranger) -> R<V> {
        if !self.block_has_some() {
            return reject(match kind {
                Stranger::MetaVar => kind.refusal(),
                _ => "unexpected free variable in a declaration",
            });
        }
        if let Some(&(x, ..)) = self.strangers.iter().find(|s| s.2 == e) {
            return Ok(x);
        }
        let x = self.open_variable(V::NONE, V::NONE, kind.is_fvar());
        // (no binder's: an exception's context doesn't have it)
        self.close(x);
        self.strangers.push((x, kind, e));
        Ok(x)
    }

    /// Whether a definition of the block that's checked has such a variable or a metavariable in its value.
    pub(super) fn block_has_some(&self) -> bool {
        self.block_defs.iter().any(|&n| match self.decl_any(n) {
            Some(slean_term::decl::ConstantInfo::Defn(d)) if d.value != ExprId::NONE => {
                let value = self.ex(d.value);
                value.has_fvar() || value.has_mvar()
            }
            _ => false,
        })
    }

    /// `t` with the `let` variables it names bound around it, as Lean's kernel gives back the
    /// type of a `let` (`infer_let`'s `mk_pi(fvars, r, true)`, src/kernel/type_checker.cpp): the
    /// innermost first, each `let` kept only when what it binds names its variable, its type and
    /// value read back (and the `let` variables they name bound in turn).
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn with_lets(&mut self, mut t: ExprId, rb: &mut ReadBack) -> R<ExprId> {
        while let Some(i) = rb.lets.pop_last() {
            let fv = self.st.mk_fvar(FVarId(LOCAL_FVAR_BASE + i));
            if !has_fvar(&self.st, t, fv) {
                continue;
            }
            let d = self.lctx[i as usize];
            let ty = self.term_of(d.ty, rb)?;
            let val = self.term_of(d.val, rb)?;
            let body = crate::expr::abstract_fvars(&mut self.st, t, &[fv]);
            t = self.st.mk_let(d.name, ty, val, body, false);
        }
        Ok(t)
    }
}

/// The free variable indices the terms read back for a lambda's body or a `let` use for its
/// local, above any query's context.
pub(super) const LOCAL_FVAR_BASE: u32 = 1 << 30;

/// The type of an application's function where an argument does not fit it, for its exception:
/// a value, or a `Pi` term in an environment and substitution.
pub(super) enum FnType {
    Value(V),
    Term(ExprId, EnvId, Sub),
}

impl<'a, const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    Vk<'a, OVERLAY, FLAT, L>
{
    /// The name and binder info of the binder `binder` (a `Lam` or `Pi` term) whose variable is the
    /// local `x`, kept in its declaration for the local context of an exception (spec 014 FR31).
    #[inline]
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn note_binder(&mut self, x: V, binder: ExprId) {
        let (name, bi) = (self.st.binder_name(binder), self.st.binder_info(binder));
        let i = self.node(x).a as usize;
        self.lctx.name(i, name, bi);
    }

    /// Lean's `typeExpected` on the term of the value `t`, which is not a type (as Lean's kernel infers or
    /// reduces the term it stands for).
    #[cold]
    #[inline(never)]
    pub(super) fn type_expected<T>(&mut self, t: V) -> R<T> {
        self.reject_as(Kind::TypeExpected, |k, rb| {
            Ok(Detail::TypeExpected(k.term_of(t, rb)?))
        })
    }

    /// Lean's `funExpected` on the term of the application `app`, whose function's type is not a
    /// function's.
    #[cold]
    #[inline(never)]
    pub(super) fn fun_expected<T>(&mut self, app: V) -> R<T> {
        self.reject_as(Kind::FunExpected, |k, rb| {
            Ok(Detail::FunExpected(k.term_of(app, rb)?))
        })
    }
}
