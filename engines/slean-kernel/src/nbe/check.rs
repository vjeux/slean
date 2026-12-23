//! spec 014 DEC-21: checking and inference on values. A value is its term with the environment's
//! values substituted for its bound variables (no reduction: every argument of every application
//! stays), so checking the value checks the term, and two equal values check alike: a value's
//! check is kept in its memo (`Memo::checked`), for every route of the session that meets it.
//! Follows Lean 4's `infer_type_core` in check mode (lean4 `src/kernel/type_checker.cpp`,
//! v4.36.0).

use slean_term::*;

use super::Vk;
use super::terms::FnType;
use super::value::*;
use crate::error::{R, reject};

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// The type of the lazy value `v`, which is checked: its constants are declared and safe for
    /// the declaration, its levels well-formed, its binders' types are types, and each argument
    /// has its function's domain as its type. A value checked before in the session answers from
    /// its memo when that check holds for the declaration being checked (spec 014 DEC-21,
    /// invariant (b)): its universe parameters, if it used them, are the declaration's.
    pub(super) fn check_v(&mut self, v: V) -> R<V> {
        stat!(self.infers);
        let k = self.key(v)?;
        match self.checked_before(k) {
            Some(t) => Ok(t),
            None => self.check_v_miss(v, k),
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
        self.count_step()?;
        self.guard()?;
        self.refuse_loose(v)?;
        let marks = (self.scoped, self.mode_uses);
        let t = self.check_node(v)?;
        self.keep_check(k, t, marks);
        Ok(t)
    }

    /// Keeps `t`, the type a check found for the term of the key `k`, begun when [`Vk::scoped`] and
    /// [`Vk::mode_uses`] were `mark` and `mode_mark`.
    #[inline(always)]
    fn keep_check(&mut self, k: V, t: V, (mark, mode_mark): (u64, u64)) {
        // A check that used a constant only the declaration's safety mode or block allows holds
        // for that declaration alone. A query skips universe-parameter scope checks (`check_level`
        // returns early when `self.query` is true): its check is tagged as a query's, which
        // answers later queries (each shared subterm checked once) and never a declaration's
        // check (spec 014 FR15, FR20, FR29, FR79).
        if self.mode_uses == mode_mark {
            let tag = self.checked_tag(mark);
            let mm = self.memo_mut(k);
            if tag.replaces(mm.checked) {
                (mm.checked_ty, mm.checked) = (t, tag);
            }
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
        if !self.holes_off && !self.reads_binder(b, &bn) {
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
            Tag::PiTyped | Tag::LetTyped => self.type_of(v),
            Tag::Expansion => self.expansion_type(v, false),
            Tag::Unread => Self::no_term(),
        }
    }

    /// The application value `v`: its head checked, then each argument against the domain of the
    /// head's type, through the chain of Pi terms under a Pi closure: a value is made only for the
    /// type after the last argument.
    #[allow(clippy::indexing_slicing)] // `i` runs below the spine's length
    fn check_app_v(&mut self, v: V) -> R<V> {
        if self.shown() {
            return self.check_app_shown(v);
        }
        let (h, k) = self.head(v);
        let args = self.args(v);
        let len = k as usize;
        let mut ft = self.check_v(h)?;
        let mut i = 0;
        while i < len {
            let p = match self.ensure_pi(ft) {
                Ok(p) => p,
                Err(err) => {
                    let app = self.mk_apps(h, &args[..=i]);
                    return self.fun_expected_value(err, app);
                }
            };
            let pn = self.node(p);
            if pn.tag != Tag::Pi {
                // The type of a lambda: each argument in its variable's place.
                let mut b = super::bind::Bound::default();
                let mut p = p;
                loop {
                    let pn = self.node(p);
                    let (a, d) = (args[i], self.replace(V::of_field(pn.d), &mut b)?);
                    if let Err(err) = self.check_arg_v(a, d) {
                        let p = self.replace(p, &mut b)?;
                        return self.app_mismatch_v(err, h, &args, i, FnType::Value(p));
                    }
                    b.bind(V::of_field(pn.b), a);
                    i += 1;
                    let t = V::of_field(pn.c);
                    if i < len && self.tag(t) == Tag::PiTyped {
                        p = t;
                        continue;
                    }
                    ft = self.replace(t, &mut b)?;
                    break;
                }
                continue;
            }
            let (mut tenv, s) = (EnvId::of_field(pn.b), Sub(pn.c));
            let mut tn_id = ExprId(pn.a);
            let mut tn = self.ex(tn_id);
            let mut d = V::of_field(pn.d);
            loop {
                let a = args[i];
                if let Err(err) = self.check_arg_v(a, d) {
                    let fty = FnType::Term(tn_id, tenv, s);
                    return self.app_mismatch_v(err, h, &args, i, fty);
                }
                let body = tn.binder_body();
                let bn = self.ex(body);
                let x = if self.reads_binder(body, &bn) {
                    a
                } else {
                    self.w.unread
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

    /// [`Vk::check_app_v`] where the terms the check finds are shown: argument by argument, as Lean's
    /// `infer_app`, whose cache keeps the type of each part of an application and gives it to a part that
    /// differs in the names of bound variables alone (spec 014 FR31).
    #[cold]
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // `parts[i]` is the head applied to the arguments before `i`
    fn check_app_shown(&mut self, v: V) -> R<V> {
        let (h, _) = self.head(v);
        let args = self.args(v);
        let marks = (self.scoped, self.mode_uses);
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
        let (mut i, mut ft) = match ft {
            Some(t) => (i, t),
            None => (0, self.check_v(h)?),
        };
        while i < args.len() {
            let p = match self.ensure_pi(ft) {
                Ok(p) => p,
                Err(err) => return self.fun_expected_value(err, parts[i + 1]),
            };
            let d = self.dom(p)?;
            if let Err(err) = self.check_arg_v(args[i], d) {
                return self.app_mismatch_v(err, h, &args, i, FnType::Value(p));
            }
            ft = self.inst(p, args[i])?;
            i += 1;
            if i < args.len() {
                let k = self.key(parts[i])?;
                self.keep_check(k, ft, marks);
            }
        }
        Ok(ft)
    }

    /// Checks the argument value `a` against the domain `d` of its function's type.
    #[inline(always)]
    fn check_arg_v(&mut self, a: V, d: V) -> R<()> {
        let at = self.check_v(a)?;
        // Equal values need neither the comparison nor its mode.
        if at != d {
            if !self.is_eager_reduce_v(a) {
                if !self.def_eq(at, d)? {
                    return reject("application type mismatch");
                }
            } else {
                let saved = std::mem::replace(&mut self.eager, true);
                let r = self.def_eq(at, d);
                self.eager = saved;
                if !r? {
                    return reject("application type mismatch");
                }
            }
        }
        Ok(())
    }

    /// Lean's `is_eager_reduce`: whether `v`'s term is `eagerReduce _ _`, with no metadata around it
    /// or its constant (spec 014 FR84).
    fn is_eager_reduce_v(&self, v: V) -> bool {
        matches!(self.const_head(v), Some((c, _, 2)) if c == self.names.eager_reduce)
    }

    /// `err`, or, for argument `i` of the application of `h` to `args` that does not fit the
    /// function's type `fty`, Lean's `appTypeMismatch`: the application to it, the function's
    /// type, the argument's.
    #[cold]
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // `i` is an argument of the spine the caller walked
    fn app_mismatch_v<T>(
        &mut self,
        err: Box<crate::error::KernelError>,
        h: V,
        args: &[V],
        i: usize,
        fty: FnType,
    ) -> R<T> {
        if !self.plain(&err, "application type mismatch") {
            return Err(err);
        }
        let app = self.mk_apps(h, &args[..=i]);
        let a = args[i];
        self.query_reject("application type mismatch", |k, rb| {
            let app = k.term_of(app, rb)?;
            let fty = match fty {
                FnType::Value(v) => k.term_of(v, rb)?,
                FnType::Term(t, tenv, s) => k.term_in(t, tenv, s, rb)?,
            };
            let at = k.check_v(a)?;
            let at = k.term_of(at, rb)?;
            Ok(crate::error::Detail::AppTypeMismatch(app, fty, at))
        })
    }
}
