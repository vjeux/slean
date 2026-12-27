//! The type of a lambda or a `let`, as Lean's kernel keeps it: inferred once, under a new free
//! variable for each binder, and bound again (`mk_pi(fvars, r)`, type_checker.cpp, v4.38.0, lines
//! 145 and 233). An argument, or the variable of a comparison, is then put in its place, as Lean's
//! `instantiate` does (spec 014 FR86): the body's type is never inferred again.

use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_term::{BinderInfo, ExprId, LevelId, Shape, Terms};
use smallvec::SmallVec;

#[cfg(doc)]
use super::Stranger;
use super::Vk;
use super::value::*;
use crate::error::{Detail, Kind, R};

/// What each variable of a chain of binders stands for ([`Vk::replace`]).
#[derive(Clone)]
pub(super) struct Bound {
    /// The variables and what replaces them, outermost binder first.
    pairs: SmallVec<[(V, V); 8]>,
    /// The oldest of the variables: a value names only variables made before it.
    first: V,
    /// What the values met so far become under `pairs` (dropped when a pair is added).
    done: FxHashMap<V, V>,
}

impl Default for Bound {
    fn default() -> Self {
        Bound {
            pairs: SmallVec::new(),
            first: V::NONE,
            done: FxHashMap::default(),
        }
    }
}

impl Bound {
    /// `x`, when the type under it names it, stands for `a`.
    pub(super) fn bind(&mut self, x: V, a: V) {
        if !x.is_none() {
            self.pairs.push((x, a));
            self.first = V::of_field(self.first.0.min(x.0));
            self.done.clear();
        }
    }
}

/// The free variables values name ([`Vk::name_vars`]).
struct Named {
    /// Those made from this one on, one by one, and whether an older one is named.
    first: V,
    vars: SmallVec<[V; 8]>,
    older: bool,
    /// Whether those of a query's that are free variables to the checker alone ([`Stranger::is_fvar`]) are
    /// looked for too, in values that are not `open` for them.
    strangers: bool,
    /// The variables bound around what is read now, and the oldest of them and of `first`: a value
    /// made before it names no variable but older ones.
    bound: SmallVec<[V; 8]>,
    low: V,
    seen: FxHashSet<V>,
}

impl Named {
    fn from(first: V) -> Named {
        Named {
            first,
            vars: SmallVec::new(),
            older: false,
            strangers: false,
            bound: SmallVec::new(),
            low: first,
            seen: FxHashSet::default(),
        }
    }
}

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// The type `(x₁ : d₁) → … → (xₙ : dₙ) → t` of a chain of lambdas (their terms `es`, their
    /// binders' variables `xs`, the placeholder for one its body does not read, and domains `ds`),
    /// whose innermost body has type `t` under them.
    pub(super) fn bind_pi(&mut self, chain: &[(ExprId, V, V)], t: V) -> R<V> {
        self.bind_all(Tag::PiTyped, chain, t)
    }

    /// The lambda `fun (x₁ : d₁) … (xₙ : dₙ) => t` of a chain of binders as in [`Vk::bind_pi`].
    pub(super) fn bind_lam(&mut self, chain: &[(ExprId, V, V)], t: V) -> R<V> {
        self.bind_all(Tag::Expansion, chain, t)
    }

    fn bind_all(&mut self, kind: Tag, chain: &[(ExprId, V, V)], t: V) -> R<V> {
        let unread = self.w.unread;
        let first = chain.iter().map(|c| c.1).find(|&x| x != unread);
        let mut named = Named::from(first.unwrap_or(V::NONE));
        self.name_vars(t, &mut named)?;
        let mut ty = t;
        for &(e, x, d) in chain.iter().rev() {
            let used = named.vars.iter().position(|&y| y == x);
            let x = match used {
                Some(i) => {
                    named.vars.swap_remove(i);
                    x
                }
                None => V::NONE,
            };
            self.name_vars(d, &mut named)?;
            let open = named.older || !named.vars.is_empty();
            ty = self.intern(Node::new(kind, open, e.0, x.0, ty.0, d.0));
        }
        Ok(ty)
    }

    /// Adds the free variables `v` names to `named`.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn name_vars(&mut self, v: V, named: &mut Named) -> R<()> {
        let open = self.open(v);
        if !open && !named.strangers {
            return Ok(());
        }
        // A value names only variables made before it.
        if v.0 < named.low.0 {
            named.older |= open;
            return Ok(());
        }
        if !named.seen.insert(v) {
            return Ok(());
        }
        let n = self.node(v);
        match n.tag {
            Tag::FVar => {
                if named.bound.contains(&v) {
                } else if v.0 < named.first.0 {
                    named.older = true;
                } else if !named.vars.contains(&v) {
                    named.vars.push(v);
                }
            }
            Tag::App => {
                self.name_vars(V::of_field(n.a), named)?;
                self.guard()?;
                for a in self.args(v) {
                    self.name_vars(a, named)?;
                }
            }
            Tag::Proj | Tag::MData => {
                self.guard()?;
                self.name_vars(V::of_field(n.c), named)?;
            }
            Tag::Lam | Tag::Pi | Tag::Let => {
                self.guard()?;
                let (e, env) = (ExprId(n.a), EnvId::of_field(n.b));
                let en = self.ex(e);
                // (An environment that isn't trimmed has values that the term doesn't read, too.)
                let read = self.vars_read(e, &en);
                for i in 0..en.loose_bvar_range() {
                    if self.is_read(&read, i) {
                        let x = self.env_get(env, i)?;
                        self.name_vars(x, named)?;
                    }
                }
            }
            Tag::PiTyped | Tag::Expansion => {
                self.guard()?;
                self.name_vars(V::of_field(n.d), named)?;
                self.name_vars_under(V::of_field(n.b), V::of_field(n.c), named)?;
            }
            Tag::LetTyped => {
                self.guard()?;
                let d = self.lctx[self.node(V::of_field(n.b)).a as usize];
                self.name_vars(d.ty, named)?;
                self.name_vars(d.val, named)?;
                self.name_vars_under(V::of_field(n.b), V::of_field(n.c), named)?;
            }
            Tag::Sort | Tag::Nat | Tag::NatBig | Tag::Str | Tag::Bytes | Tag::Const => {}
            Tag::Unread => {}
        }
        Ok(())
    }

    /// [`Vk::name_vars`] of `v` under a binder of the variable `x` (`V::NONE`: one `v` does not name).
    fn name_vars_under(&mut self, x: V, v: V, named: &mut Named) -> R<()> {
        if x.is_none() {
            return self.name_vars(v, named);
        }
        let low = named.low;
        named.bound.push(x);
        named.low = V::of_field(low.0.min(x.0));
        let r = self.name_vars(v, named);
        named.bound.pop();
        named.low = low;
        r
    }

    /// Whether `v` names one of the variables `xs`, the oldest first.
    pub(super) fn names_any(&mut self, v: V, xs: &[V]) -> R<bool> {
        let Some(&first) = xs.first() else {
            return Ok(false);
        };
        let mut named = Named::from(first);
        named.strangers = !self.strangers.is_empty();
        self.name_vars(v, &mut named)?;
        Ok(named.vars.iter().any(|x| xs.contains(x)))
    }

    /// Whether `v` names a free variable other than `x`.
    fn names_other(&mut self, v: V, x: V) -> R<bool> {
        let mut named = Named::from(x);
        self.name_vars(v, &mut named)?;
        Ok(named.older || named.vars.iter().any(|&y| y != x))
    }

    /// What is under a binder whose variable `x` has another type, or value, `d` now, with the
    /// variables of `b` replaced: another variable, and `v` under it.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn replace_under(&mut self, x: V, d: (V, V), v: V, b: &Bound) -> R<(V, V)> {
        let y = self.open_local(d.0, d.1);
        self.close(y);
        let (i, j) = (self.node(x).a as usize, self.node(y).a as usize);
        let old = self.lctx[i];
        self.lctx.name(j, old.name, old.bi);
        let mut inner = Bound {
            done: FxHashMap::default(),
            ..b.clone()
        };
        inner.bind(x, y);
        Ok((y, self.replace(v, &mut inner)?))
    }

    /// `v` with each variable of `b` replaced (Lean's `instantiate` of the term it stands for).
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn replace(&mut self, v: V, b: &mut Bound) -> R<V> {
        if b.pairs.is_empty() || !self.open(v) || v.0 < b.first.0 {
            return Ok(v);
        }
        let n = self.node(v);
        if n.tag == Tag::FVar {
            let a = b.pairs.iter().rev().find(|(x, _)| *x == v);
            return Ok(a.map_or(v, |(_, a)| *a));
        }
        if let Some(&r) = b.done.get(&v) {
            return Ok(r);
        }
        self.guard()?;
        let r = match n.tag {
            Tag::App => {
                let h = self.replace(V::of_field(n.a), b)?;
                let mut args = self.args(v);
                for a in &mut args {
                    *a = self.replace(*a, b)?;
                }
                self.mk_apps(h, &args)
            }
            Tag::Proj => {
                let x = self.replace(V::of_field(n.c), b)?;
                self.mk_proj(slean_term::NameId(n.a), n.b, x)
            }
            Tag::MData => {
                let x = self.replace(V::of_field(n.c), b)?;
                self.mk_mdata(slean_term::MDataId(n.a), x)
            }
            Tag::Lam | Tag::Pi | Tag::Let => {
                let e = ExprId(n.a);
                let (k, env) = (self.ex(e).loose_bvar_range(), EnvId::of_field(n.b));
                // The environment's values, the outermost first.
                let mut vals: SmallVec<[V; 16]> = SmallVec::with_capacity(k as usize);
                let mut same = true;
                for i in (0..k).rev() {
                    let x = self.env_get(env, i)?;
                    let y = self.replace(x, b)?;
                    same &= x == y;
                    vals.push(y);
                }
                if same {
                    v
                } else {
                    let env = self.push_all(EnvId::EMPTY, &vals)?;
                    self.eval(e, env, Sub(n.c))?
                }
            }
            Tag::PiTyped | Tag::Expansion => {
                let (x, d0) = (V::of_field(n.b), V::of_field(n.d));
                let d = self.replace(d0, b)?;
                let (x, t) = if x.is_none() || d == d0 {
                    (x, self.replace(V::of_field(n.c), b)?)
                } else {
                    self.replace_under(x, (d, V::NONE), V::of_field(n.c), b)?
                };
                let open = self.open(d) || self.names_other(t, x)?;
                self.intern(Node::new(n.tag, open, n.a, x.0, t.0, d.0))
            }
            Tag::LetTyped => {
                let x = V::of_field(n.b);
                let d = self.lctx[self.node(x).a as usize];
                let (ty, val) = (self.replace(d.ty, b)?, self.replace(d.val, b)?);
                let (x, t) = if ty == d.ty && val == d.val {
                    (x, self.replace(V::of_field(n.c), b)?)
                } else {
                    self.replace_under(x, (ty, val), V::of_field(n.c), b)?
                };
                let open = self.open(ty) || self.open(val) || self.names_other(t, x)?;
                self.intern(Node::new(Tag::LetTyped, open, n.a, x.0, t.0, 0))
            }
            Tag::FVar | Tag::Sort | Tag::Nat | Tag::NatBig => v,
            Tag::Str | Tag::Bytes | Tag::Const | Tag::Unread => v,
        };
        b.done.insert(v, r);
        Ok(r)
    }

    /// Lean's `cheap_beta_reduce` (instantiate.cpp, v4.38.0, lines 190 to 211): an application of a lambda whose
    /// body, past the binders the arguments fill, is one of their variables or names none of them.
    fn cheap_beta(&mut self, v: V) -> R<V> {
        if self.tag(v) != Tag::App {
            return Ok(v);
        }
        let n = self.node(self.head(v).0);
        if n.tag == Tag::Expansion {
            return self.cheap_beta_expansion(v, V::of_field(n.b), V::of_field(n.c));
        }
        if n.tag != Tag::Lam {
            return Ok(v);
        }
        let args = self.args(v);
        let (mut e, mut i) = (ExprId(n.a), 0usize);
        while i < args.len()
            && let Shape::Lam(_, b) = self.ex(e).shape()
        {
            i += 1;
            e = b;
        }
        let f = match self.ex(e).shape() {
            Shape::BVar(k) if (k as usize) < i => args.get(i - 1 - k as usize).copied(),
            _ => {
                let en = self.ex(e);
                let read = self.vars_read(e, &en);
                if (0..i as u32).any(|j| self.is_read(&read, j)) {
                    return Ok(v);
                }
                let unread: SmallVec<[V; 8]> = SmallVec::from_elem(self.w.unread, i);
                let env = self.push_all(EnvId::of_field(n.b), &unread)?;
                Some(self.eval(e, env, Sub(n.c))?)
            }
        };
        Ok(match f {
            Some(f) => self.mk_apps(f, args.get(i..).unwrap_or_default()),
            None => v,
        })
    }

    /// [`Vk::cheap_beta`] of the application `v` of a [`Tag::Expansion`], whose variable is `x` and `t` under it.
    #[cold]
    fn cheap_beta_expansion(&mut self, v: V, x: V, t: V) -> R<V> {
        let args = self.args(v);
        let mut bound: SmallVec<[V; 8]> = SmallVec::new();
        bound.push(x);
        let mut t = t;
        while bound.len() < args.len() && self.tag(t) == Tag::Expansion {
            let n = self.node(t);
            bound.push(V::of_field(n.b));
            t = V::of_field(n.c);
        }
        let rest = args.get(bound.len()..).unwrap_or_default();
        if let Some(i) = bound.iter().position(|&x| x == t) {
            return Ok(match args.get(i) {
                Some(&a) => self.mk_apps(a, rest),
                None => v,
            });
        }
        let mut named: SmallVec<[V; 8]> = bound.iter().copied().filter(|x| !x.is_none()).collect();
        // (the oldest first)
        // order: two equal ones are one value
        named.sort_unstable_by_key(|x| x.0);
        if self.names_any(t, &named)? {
            return Ok(v);
        }
        Ok(self.mk_apps(t, rest))
    }

    /// The type of a function's expansion `fun x => s x` ([`Tag::Expansion`]), as the lambda it is.
    /// A comparison opens its binder itself and does not ask for this type, but the kernel does not
    /// depend on that to stay whole: another path that reaches the value gets Lean's answer.
    pub(super) fn expansion_type(&mut self, v: V, infer_only: bool) -> R<V> {
        let n = self.node(v);
        let (e, x, body, d) = (
            ExprId(n.a),
            V::of_field(n.b),
            V::of_field(n.c),
            V::of_field(n.d),
        );
        if !infer_only {
            let s = self.check_v(d)?;
            if self.ensure_sort(s)?.is_none() {
                return self.type_expected(d);
            }
        }
        let y = self.open_local(d, V::NONE);
        self.note_binder(y, e);
        let mut b = Bound::default();
        b.bind(x, y);
        let r = self.replace(body, &mut b).and_then(|body| {
            if infer_only {
                self.type_of(body)
            } else {
                self.check_v(body)
            }
        });
        self.close(y);
        let t = self.cheap_beta(r?)?;
        self.bind_pi(&[(e, y, d)], t)
    }

    /// The type of the lambda `v` (Lean's `infer_lambda`): its binders' types checked to be types
    /// unless `infer_only`, its body's type under a new variable for each, bound again.
    pub(super) fn lambda_type(&mut self, v: V, infer_only: bool) -> R<V> {
        let mut chain: SmallVec<[(ExprId, V, V); 8]> = SmallVec::new();
        let r = self.lambda_type_in(v, infer_only, &mut chain);
        let unread = self.w.unread;
        for &(_, x, _) in chain.iter().rev() {
            if x != unread {
                self.close(x);
            }
        }
        let t = self.cheap_beta(r?)?;
        self.bind_pi(&chain, t)
    }

    /// [`Vk::lambda_type`]'s type of the innermost body, the binders' variables open, in `chain`.
    fn lambda_type_in(
        &mut self,
        v: V,
        infer_only: bool,
        chain: &mut SmallVec<[(ExprId, V, V); 8]>,
    ) -> R<V> {
        let n = self.node(v);
        let (mut e, mut env, sub) = (ExprId(n.a), EnvId::of_field(n.b), Sub(n.c));
        while let Shape::Lam(t, b) = self.ex(e).shape() {
            let d = self.eval(t, env, sub)?;
            if !infer_only {
                let s = self.check_v(d)?;
                if self.ensure_sort(s)?.is_none() {
                    return self.type_expected(d);
                }
            }
            let x = self.open_binder_var(e, d);
            chain.push((e, x, d));
            env = self.push(env, x)?;
            e = b;
        }
        let body = self.eval(e, env, sub)?;
        self.one_more()?;
        // (a lambda that the environment has there: Lean's loop goes on, and then makes that call)
        let same = matches!(self.tag(body), Tag::Lam | Tag::Expansion);
        self.in_the_same_call(same, |k| match infer_only {
            true => k.type_of(body),
            false => k.check_v(body),
        })
    }

    /// The type of the Pi value `v` (Lean's `infer_pi`): each domain a type under the variables of the
    /// binders before it, and the body, the first that is no Pi, one under them all. As in Lean, nothing
    /// is looked up or kept for the Pis in between: each is a term under variables of its own, so nothing
    /// was found about it, and finding its key read the rest of the term once for every binder (spec 014
    /// FR87).
    pub(super) fn pi_type(&mut self, v: V, infer_only: bool) -> R<V> {
        let mut vars: SmallVec<[V; 8]> = SmallVec::new();
        let mut sorts: SmallVec<[LevelId; 8]> = SmallVec::new();
        let r = self.pi_type_in(v, infer_only, &mut vars, &mut sorts);
        let unread = self.w.unread;
        for &x in vars.iter().rev() {
            if x != unread {
                self.close(x);
            }
        }
        let mut l = r?;
        for &u in sorts.iter().rev() {
            l = crate::level::LevelOps::mk_imax_simp(&mut self.st, u, l);
        }
        Ok(self.mk_sort(l))
    }

    /// The level of [`Vk::pi_type`]'s body, the binders' variables open, in `vars`, and those of their
    /// domains in `sorts`.
    fn pi_type_in(
        &mut self,
        mut v: V,
        infer_only: bool,
        vars: &mut SmallVec<[V; 8]>,
        sorts: &mut SmallVec<[LevelId; 8]>,
    ) -> R<LevelId> {
        loop {
            let n = self.node(v);
            match n.tag {
                Tag::Pi => {
                    let (mut e, mut env, sub) = (ExprId(n.a), EnvId::of_field(n.b), Sub(n.c));
                    while let Shape::Pi(t, b) = self.ex(e).shape() {
                        self.count_step()?;
                        let d = self.eval(t, env, sub)?;
                        sorts.push(self.level_of(d, infer_only)?);
                        let x = self.open_binder_var(e, d);
                        vars.push(x);
                        env = self.push(env, x)?;
                        e = b;
                    }
                    v = self.eval(e, env, sub)?;
                }
                // The type of a lambda: each binder's variable in the place of the one it has.
                Tag::PiTyped => {
                    let mut b = Bound::default();
                    while self.tag(v) == Tag::PiTyped {
                        self.count_step()?;
                        let n = self.node(v);
                        let d = self.replace(V::of_field(n.d), &mut b)?;
                        sorts.push(self.level_of(d, infer_only)?);
                        let y = V::of_field(n.b);
                        if !y.is_none() || self.holes_off {
                            let x = self.open_binder_var(ExprId(n.a), d);
                            vars.push(x);
                            b.bind(y, x);
                        }
                        v = V::of_field(n.c);
                    }
                    v = self.replace(v, &mut b)?;
                }
                _ => return self.level_of(v, infer_only),
            }
        }
    }

    /// The level of the type `t`, a domain or the body of a Pi: Lean's `ensure_sort` of its type, whose
    /// `typeExpected` names it.
    fn level_of(&mut self, t: V, infer_only: bool) -> R<LevelId> {
        let s = if infer_only {
            self.type_of(t)?
        } else {
            self.check_v(t)?
        };
        match self.ensure_sort(s)? {
            Some(u) => Ok(u),
            None => self.type_expected(t),
        }
    }

    /// The type of the `let` value `v` (Lean's `infer_let`): each `let`'s type a type and its value of
    /// that type, unless `infer_only`; the type of the body under a new variable for each, bound to its
    /// value; that type, with the `let`s it names around it.
    pub(super) fn let_type(&mut self, v: V, infer_only: bool) -> R<V> {
        let mut lets: SmallVec<[(ExprId, V); 4]> = SmallVec::new();
        let r = self.let_type_in(v, infer_only, &mut lets);
        for &(_, x) in lets.iter().rev() {
            self.close(x);
        }
        let t = self.cheap_beta(r?)?;
        self.bind_lets(&lets, t)
    }

    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn let_type_in(
        &mut self,
        v: V,
        infer_only: bool,
        lets: &mut SmallVec<[(ExprId, V); 4]>,
    ) -> R<V> {
        let n = self.node(v);
        let (mut e, mut env, sub) = (ExprId(n.a), EnvId::of_field(n.b), Sub(n.c));
        while let Shape::Let(t, val) = self.ex(e).shape() {
            let name = self.st.binder_name(e);
            let tv = self.eval(t, env, sub)?;
            let vv = self.eval(val, env, sub)?;
            if !infer_only {
                let s = self.check_v(tv)?;
                if self.ensure_sort(s)?.is_none() {
                    return self.type_expected(tv);
                }
                let vt = self.check_v(vv)?;
                if vt != tv && !self.def_eq(vt, tv)? {
                    return self.reject_as(Kind::LetTypeMismatch, |k, rb| {
                        let given = k.term_of(vt, rb)?;
                        let expected = k.term_of(tv, rb)?;
                        Ok(Detail::LetTypeMismatch(name, given, expected))
                    });
                }
            }
            let x = self.open_local(tv, vv);
            let i = self.node(x).a as usize;
            self.lctx.name(i, name, BinderInfo::Default);
            lets.push((e, x));
            env = self.push(env, x)?;
            e = self.st.let_body(e);
        }
        let body = self.eval(e, env, sub)?;
        self.one_more()?;
        let same = matches!(self.tag(body), Tag::Let | Tag::LetTyped);
        self.in_the_same_call(same, |k| match infer_only {
            true => k.type_of(body),
            false => k.check_v(body),
        })
    }

    /// The type of the type of a `let` ([`Tag::LetTyped`]): Lean's `infer_let` again.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn let_typed_type(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        let d = self.lctx[self.node(V::of_field(n.b)).a as usize];
        let (t, x) = self.with_local(d.ty, d.val, |k, x| {
            let i = k.node(x).a as usize;
            k.lctx.name(i, d.name, d.bi);
            let mut b = Bound::default();
            b.bind(V::of_field(n.b), x);
            let t = k.replace(V::of_field(n.c), &mut b)?;
            k.one_more()?;
            let same = matches!(k.tag(t), Tag::Let | Tag::LetTyped);
            let t = k.in_the_same_call(same, |k| k.type_of(t))?;
            Ok::<_, Box<crate::error::KernelError>>((t, x))
        })?;
        let t = self.cheap_beta(t)?;
        self.bind_lets(&[(ExprId(n.a), x)], t)
    }

    /// `let x₁ := v₁; … t` with the `let`s the type `t` names, itself or through another, as Lean's
    /// `mk_pi(fvars, r, remove_dead_let)` binds them (local_ctx.cpp, `mk_binding`).
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn bind_lets(&mut self, lets: &[(ExprId, V)], t: V) -> R<V> {
        let Some(&(_, first)) = lets.first() else {
            return Ok(t);
        };
        let mut named = Named::from(first);
        self.name_vars(t, &mut named)?;
        let mut ty = t;
        for &(e, x) in lets.iter().rev() {
            let Some(i) = named.vars.iter().position(|&y| y == x) else {
                continue;
            };
            named.vars.swap_remove(i);
            let d = self.lctx[self.node(x).a as usize];
            self.name_vars(d.ty, &mut named)?;
            self.name_vars(d.val, &mut named)?;
            let open = named.older || !named.vars.is_empty();
            ty = self.intern(Node::new(Tag::LetTyped, open, e.0, x.0, ty.0, 0));
        }
        Ok(ty)
    }
}
