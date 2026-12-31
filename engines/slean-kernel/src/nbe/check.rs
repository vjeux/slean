//! spec 014 DEC-21: checking and inference on values. A value is its term with the environment's
//! values substituted for its bound variables (no reduction: every argument of every application
//! stays), so checking the value checks the term, and two equal values check alike: a value's
//! check is kept in its memo (`Memo::checked`), for every route of the session that meets it.
//! Follows Lean 4's `infer_type_core` in check mode (lean4 `src/kernel/type_checker.cpp`,
//! v4.36.0).

use slean_term::*;

use super::Vk;
use super::eval::Reads;
use super::terms::FnType;
use super::value::*;
use crate::error::{Detail, Kind, Limit, R, at_limit};
use slean_base::hash::table::FxHashMap;

/// What the applications of a session begin with ([`Vk::ask_beginnings`]).
#[derive(Default)]
pub(super) struct Beginnings {
    /// How many of the session's values were looked at.
    values: u32,
    /// Each beginning, a head and some arguments, by the number of the one without its last part (0: of a head) and that part: its own
    /// number, and how many terms have it.
    all: FxHashMap<(usize, V), (usize, u32)>,
}

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// The type of the lazy value `v`, which is checked: its constants are declared and safe for
    /// the declaration, its levels well-formed, its binders' types are types, and each argument
    /// has its function's domain as its type. A value checked before in the session answers from
    /// its memo when that check holds for the declaration being checked (spec 014 DEC-21,
    /// invariant (b)): its universe parameters, if it used them, are the declaration's.
    pub(super) fn check_v(&mut self, v: V) -> R<V> {
        self.one_more()?;
        self.check_inside(v, 0)
    }

    /// [`Vk::check_v`] of a part of an application that is being checked, inside `more` other calls of Lean's
    /// ([`Vk::check_app_v`]).
    #[inline(always)]
    fn check_inside(&mut self, v: V, more: u32) -> R<V> {
        stat!(self.infers);
        let k = self.key(v)?;
        match self.checked_before(k) {
            Some(t) => Ok(t),
            None => self.inside(more, |me| me.check_v_miss(v, k)),
        }
    }

    /// The type an earlier check found for the term of the key `k`, where that check answers this one.
    #[inline(always)]
    fn checked_before(&mut self, k: V) -> Option<V> {
        let m = *self.memo(k);
        let scoped = m.checked.answers(self.query, self.uparams)?;
        if scoped {
            self.scoped += 1;
        }
        Some(m.checked_ty)
    }

    #[inline(never)]
    fn check_v_miss(&mut self, v: V, k: V) -> R<V> {
        stat!(self.infer_misses);
        debug_assert!(self.question.is_none(), "a comparison checks nothing");
        self.count_step()?;
        self.guard()?;
        self.refuse_loose(v)?;
        let mark = self.scoped;
        let t = self.nested(|k| k.check_node(v))?;
        self.keep_check(k, t, mark);
        Ok(t)
    }

    /// Keeps `t`, the type a check found for the term of the key `k`, begun when [`Vk::scoped`] was `mark`.
    #[inline(always)]
    fn keep_check(&mut self, k: V, t: V, mark: u64) {
        // One that used a constant only the declaration's safety mode or block allows holds for that
        // declaration alone, and so does the session (spec 014 FR85). A query skips universe-parameter
        // scope checks (`check_level` returns early when `self.query` is true): its check is tagged as
        // a query's, which answers later queries (each shared subterm checked once) and never a
        // declaration's check (spec 014 FR15, FR20, FR29, FR79).
        let tag = self.checked_tag(mark);
        let mm = self.memo_mut(k);
        if tag.replaces(mm.checked) {
            (mm.checked_ty, mm.checked) = (t, tag);
        }
    }

    /// The tag of a check that ends now, begun when [`Vk::scoped`] was `mark` (spec 014 FR79).
    fn checked_tag(&self, mark: u64) -> CheckedTag {
        if self.query {
            CheckedTag::of_query()
        } else {
            CheckedTag::of_check(self.scoped != mark, self.uparams)
        }
    }

    /// The variable of the binder term `e` (a `Lam` or `Pi`, its domain `d`), open until the caller,
    /// which has the types of what stands under it by then, closes it ([`Vk::lambda_type`],
    /// [`Vk::pi_type`]: on an error too, spec 014 FR20); or [`Tag::Unread`] (`w.unread`), with nothing to
    /// close, when the body does not read the binder.
    pub(super) fn open_binder_var(&mut self, e: ExprId, d: V) -> V {
        let b = self.ex(e).binder_body();
        let bn = self.ex(b);
        if !self.holes_off && self.reads_binder_quickly(b, &bn) == Reads::No {
            return self.w.unread;
        }
        let x = self.open_local(d, V::NONE);
        self.note_binder(x, e);
        x
    }

    /// [`Vk::check_v`] of `v` by its form, not memoized.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn check_node(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        match n.tag {
            Tag::Sort => {
                self.check_level(LevelId(n.a))?;
                let l1 = self.st.mk_succ(LevelId(n.a));
                Ok(self.mk_sort(l1))
            }
            Tag::Const => {
                let (c, ls) = (NameId(n.a), LevelsId(n.b));
                self.const_use(c, ls, false)?;
                self.const_type(c, ls)
            }
            Tag::Nat => {
                self.check_nat_size(crate::limits::WORD_NAT_BYTES)?;
                self.lit_type(true, false)
            }
            Tag::NatBig => {
                self.check_nat_size(crate::limits::nat_bytes(self.big(n.a)))?;
                self.lit_type(true, false)
            }
            Tag::Str => self.lit_type(false, false),
            Tag::FVar => self.local_type(v),
            Tag::App => self.check_app_v(v),
            Tag::Lam => self.lambda_type(v, false),
            Tag::Pi => self.pi_type(v, false),
            Tag::Let => self.let_type(v, false),
            Tag::Proj => {
                self.ensure_const(NameId(n.a))?;
                let xt = self.check_v(V::of_field(n.c))?;
                self.proj_type(v, xt)
            }
            Tag::MData => self.check_v(V::of_field(n.c)),
            // The types of a lambda and a `let` are made by the checker, never evaluated from a term.
            Tag::PiTyped | Tag::LetTyped => self.in_the_same_call(true, |k| k.type_of(v)),
            Tag::Expansion => self.expansion_type(v, false),
            Tag::Unread => Self::no_term(),
        }
    }

    /// The application value `v`: its head checked, then each argument against the domain of the
    /// head's type, through the chain of Pi terms under a Pi closure: a value is made only for the
    /// type after the last argument.
    ///
    /// Lean checks `f a b` by checking `f a`, whose type it keeps. So an argument is checked inside one call more for each argument
    /// after it, unless an earlier check had it with those before it. That one found all that's asked here, so what has to be found
    /// now is inside all of them ([`Vk::nested`]). The calls for `f a` themselves are [`Vk::ask_beginnings`]'.
    #[allow(clippy::indexing_slicing)] // `i` runs below the spine's length
    fn check_app_v(&mut self, v: V) -> R<V> {
        if self.shown() {
            return self.check_app_shown(v);
        }
        let (h, k) = self.head(v);
        let args = self.args(v);
        let len = k as usize;
        self.ask_beginnings(v, k)?;
        // How many arguments come after argument `i`.
        let after = |i: usize| (len - 1 - i) as u32;
        let mut ft = self.check_inside(h, k - 1)?;
        let mut i = 0;
        while i < len {
            let Some(p) = self.inside(after(i), |me| me.ensure_pi(ft))? else {
                let app = self.mk_apps(h, &args[..=i]);
                return self.fun_expected(app);
            };
            let pn = self.node(p);
            if pn.tag != Tag::Pi {
                (i, ft) = self.check_args_of_lambda(h, &args, i, p)?;
                continue;
            }
            let (mut tenv, s) = (EnvId::of_field(pn.b), Sub(pn.c));
            let mut tn_id = ExprId(pn.a);
            let mut tn = self.ex(tn_id);
            let mut d = V::of_field(pn.d);
            loop {
                let a = args[i];
                if !self.check_arg_v(a, d, after(i))? {
                    let fty = FnType::Term(tn_id, tenv, s);
                    return self.app_mismatch_v(h, &args, i, fty);
                }
                let body = tn.binder_body();
                let bn = self.ex(body);
                let x = match self.reads_binder_quickly(body, &bn) {
                    Reads::No => self.w.unread,
                    Reads::Yes | Reads::Maybe => a,
                };
                tenv = self.push(tenv, x)?;
                i += 1;
                if i < len && bn.kind() == ExprKind::Pi {
                    tn = bn;
                    tn_id = body;
                    d = self.eval(bn.binder_type(), tenv, s)?;
                    continue;
                }
                ft = self.eval_node(body, &bn, tenv, s)?;
                break;
            }
        }
        Ok(ft)
    }

    /// The arguments from `i` on that the type `p` of a lambda takes, each checked and put in its variable's place: how many there are by then, and the type of the application
    /// to them ([`Vk::check_app_v`]).
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // `i` runs below the spine's length
    fn check_args_of_lambda(&mut self, h: V, args: &[V], mut i: usize, mut p: V) -> R<(usize, V)> {
        let mut b = super::bind::Bound::default();
        loop {
            let pn = self.node(p);
            let (a, d) = (args[i], self.replace(V::of_field(pn.d), &mut b)?);
            if !self.check_arg_v(a, d, (args.len() - 1 - i) as u32)? {
                let p = self.replace(p, &mut b)?;
                return self.app_mismatch_v(h, args, i, FnType::Value(p));
            }
            b.bind(V::of_field(pn.b), a);
            i += 1;
            let t = V::of_field(pn.c);
            if i == args.len() || self.tag(t) != Tag::PiTyped {
                return Ok((i, self.replace(t, &mut b)?));
            }
            p = t;
        }
    }

    /// Lean asks for the type of the application `v` of `k` arguments without its last one, and so on, each inside the one before, down
    /// to its head or to one that it has checked, as a part of another application or by itself. It asks for none if it has checked `v`
    /// as a part of a longer one. This kernel keeps types of whole applications alone, so which of them Lean knows is looked for, where
    /// there may be no room for all the calls.
    #[inline(always)]
    fn ask_beginnings(&mut self, v: V, k: u32) -> R<()> {
        if self.deep.saturating_add(k) > self.deepest
            && self.deep.saturating_add(k - self.longest_beginning(v)?) > self.deepest
        {
            return at_limit(Limit::RecDepth);
        }
        Ok(())
    }

    /// How many of the arguments of `v` another application of the session begins with, too: all of them, if that one has more.
    /// (Whether it was checked isn't asked: one that wasn't, or not yet, is no reason to refuse `v`, either.)
    #[cold]
    #[inline(never)]
    fn longest_beginning(&mut self, v: V) -> R<u32> {
        let mut known = std::mem::take(&mut self.beginnings);
        // Those made since it was asked last. (The key of one can be a new one.)
        while (known.values as usize) < self.vals.len() {
            let w = V::of_field(known.values);
            known.values += 1;
            // (one value for each term)
            if self.tag(w) != Tag::App || self.key(w)? != w {
                continue;
            }
            let mut at = 0;
            for x in std::iter::once(self.head(w).0).chain(self.args(w)) {
                let new = known.all.len() + 1;
                let (number, terms) = known.all.entry((at, x)).or_insert((new, 0));
                *terms += 1;
                at = *number;
            }
        }
        let v = self.key(v)?;
        let (mut at, mut parts) = (0, 0u32);
        for x in std::iter::once(self.head(v).0).chain(self.args(v)) {
            // (`v` itself is among them)
            match known.all.get(&(at, x)) {
                Some(&(number, terms)) if terms > 1 => (at, parts) = (number, parts + 1),
                _ => break,
            }
        }
        self.beginnings = known;
        Ok(parts.saturating_sub(1))
    }

    /// [`Vk::check_app_v`] where the terms the check finds are shown: argument by argument, as Lean's
    /// `infer_app`, whose cache keeps the type of each part of an application and gives it to a part that
    /// differs in the names of bound variables alone (spec 014 FR31).
    #[cold]
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // `parts[i]` is the head applied to the arguments before `i`
    fn check_app_shown(&mut self, v: V) -> R<V> {
        let (h, _) = self.head(v);
        let args = self.args(v);
        let mark = self.scoped;
        let mut parts = vec![h];
        for &a in &args {
            let f = self.mk_app(parts[parts.len() - 1], a);
            parts.push(f);
        }
        // The longest part checked before.
        let (mut i, mut ft) = (args.len(), None);
        while i > 1 && ft.is_none() {
            i -= 1;
            let k = self.key(parts[i])?;
            ft = self.checked_before(k);
        }
        let known = if ft.is_some() { i } else { 0 };
        if self.deep.saturating_add((args.len() - known) as u32) > self.deepest {
            return at_limit(Limit::RecDepth);
        }
        let after = |i: usize| (args.len() - 1 - i) as u32;
        let (mut i, mut ft) = match ft {
            Some(t) => (i, t),
            None => (0, self.check_inside(h, after(0))?),
        };
        while i < args.len() {
            let Some(p) = self.inside(after(i), |me| me.ensure_pi(ft))? else {
                return self.fun_expected(parts[i + 1]);
            };
            let d = self.dom(p)?;
            if !self.check_arg_v(args[i], d, after(i))? {
                return self.app_mismatch_v(h, &args, i, FnType::Value(p));
            }
            ft = self.inst(p, args[i])?;
            i += 1;
            if i < args.len() {
                let k = self.key(parts[i])?;
                self.keep_check(k, ft, mark);
            }
        }
        Ok(ft)
    }

    /// Checks the argument value `a`, inside `more` calls: whether its type is the domain `d` of its
    /// function's type.
    #[inline(always)]
    fn check_arg_v(&mut self, a: V, d: V, more: u32) -> R<bool> {
        let at = self.check_inside(a, more)?;
        // Equal values need neither the comparison nor its mode.
        if at == d {
            return Ok(true);
        }
        if !self.is_eager_reduce_v(a) {
            return self.def_eq_inside(at, d, more);
        }
        let saved = std::mem::replace(&mut self.eager, true);
        let r = self.def_eq_inside(at, d, more);
        self.eager = saved;
        r
    }

    /// Lean's `is_eager_reduce`: whether `v`'s term is `eagerReduce _ _`, with no metadata around it
    /// or its constant (spec 014 FR84).
    fn is_eager_reduce_v(&self, v: V) -> bool {
        matches!(self.const_head(v), Some((c, _, 2)) if c == self.names.eager_reduce)
    }

    /// Lean's `appTypeMismatch`, for argument `i` of the application of `h` to `args`, which does not fit
    /// the function's type `fty`: the application to it, the function's type, the argument's.
    #[cold]
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // `i` is an argument of the spine the caller walked
    fn app_mismatch_v<T>(&mut self, h: V, args: &[V], i: usize, fty: FnType) -> R<T> {
        let app = self.mk_apps(h, &args[..=i]);
        let a = args[i];
        self.reject_as(Kind::AppTypeMismatch, |k, rb| {
            let app = k.term_of(app, rb)?;
            let fty = match fty {
                FnType::Value(v) => k.term_of(v, rb)?,
                FnType::Term(t, tenv, s) => k.term_in(t, tenv, s, rb)?,
            };
            let at = k.check_v(a)?;
            let at = k.term_of(at, rb)?;
            Ok(Detail::AppTypeMismatch(app, fty, at))
        })
    }
}
