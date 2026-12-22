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
        let m = *self.memo(k);
        if let Some(scoped) = m.checked.answers(self.query, self.uparams) {
            if scoped {
                self.scoped += 1;
            }
            return Ok(m.ty);
        }
        self.check_v_miss(v, k)
    }

    #[inline(never)]
    fn check_v_miss(&mut self, v: V, k: V) -> R<V> {
        stat!(self.infer_misses);
        self.count_step()?;
        self.guard()?;
        let (mark, mode_mark) = (self.scoped, self.mode_uses);
        let t = self.check_node(v)?;
        // A check that used a constant only the declaration's safety mode or block allows holds
        // for that declaration alone. A query skips universe-parameter scope checks (`check_level`
        // returns early when `self.query` is true): its check is tagged as a query's, which
        // answers later queries (each shared subterm checked once) and never a declaration's
        // check (spec 014 FR15, FR20, FR29, FR79).
        if self.mode_uses == mode_mark {
            let tag = self.checked_tag(mark);
            let mm = self.memo_mut(k);
            if mm.ty.is_none() {
                mm.ty = t;
            }
            if tag.replaces(mm.checked) {
                mm.checked = tag;
            }
        }
        Ok(t)
    }

    /// The tag of a check that ends now, begun when [`Vk::scoped`] was `mark` (spec 014 FR79).
    fn checked_tag(&self, mark: u64) -> CheckedTag {
        if self.query {
            CheckedTag::of_query()
        } else {
            CheckedTag::of_check(self.scoped != mark, self.uparams)
        }
    }

    /// Runs `f` with a binder variable for binder term `e` (a `Lam` or `Pi`, its domain `d`) open
    /// for the entire duration of `f`, closing it unconditionally when `f` returns (on both `Ok`
    /// and `Err`). When the body does not read the binder, passes the placeholder (`w.dummy`) so
    /// no local is opened or closed.
    ///
    /// Scoped API prevents closing a binder variable before body type inference finishes (spec 014
    /// FR20).
    #[inline(always)]
    pub(super) fn with_binder_var<T>(
        &mut self,
        e: ExprId,
        d: V,
        f: impl FnOnce(&mut Self, V) -> T,
    ) -> T {
        let x = self.open_binder_var(e, d);
        let r = f(self, x);
        if x != self.w.dummy {
            self.close(x);
        }
        r
    }

    /// The variable of [`Vk::with_binder_var`] and of [`Vk::lambda_type`]'s binders.
    pub(super) fn open_binder_var(&mut self, e: ExprId, d: V) -> V {
        let b = self.ex(e).binder_body();
        let bn = self.ex(b);
        if !self.holes_off && !self.reads_binder(b, &bn) {
            self.holed = true;
            return self.w.dummy;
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
            Tag::FVar => {
                let t = self.lctx[n.a as usize].ty;
                if t.is_none() {
                    return reject("unknown free variable");
                }
                Ok(t)
            }
            Tag::App => self.check_app_v(v),
            Tag::Lam => self.lambda_type(v, false),
            Tag::Pi => self.check_pi_v(v),
            Tag::Let => self.let_type(v, false),
            Tag::Proj => {
                let (s, i, x) = (NameId(n.a), n.b, V::of_field(n.c));
                self.ensure_const(s)?;
                let xt = self.check_v(x)?;
                match self.proj_type(s, i, x, xt) {
                    Err(err) if self.plain(&err, "invalid projection") => self
                        .query_reject("invalid projection", |k, rb| {
                            Ok(crate::error::Detail::InvalidProj(k.term_of(v, rb)?))
                        }),
                    r => r,
                }
            }
            // The types of a lambda and a `let` are made by the checker, never evaluated from a term.
            Tag::PiTyped | Tag::LetTyped => self.type_of(v),
        }
    }

    /// The application value `v`: its head checked, then each argument against the domain of the
    /// head's type, through the chain of Pi terms under a Pi closure: a value is made only for the
    /// type after the last argument.
    #[allow(clippy::indexing_slicing)] // `i` runs below the spine's length
    fn check_app_v(&mut self, v: V) -> R<V> {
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
                    self.w.dummy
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
                // The pairs it found equal answer comparisons that failed before.
                self.next_turn();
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
        let (h, k) = self.head(v);
        let n = self.node(h);
        k == 2 && n.tag == Tag::Const && n.a == self.names.eager_reduce.0 && n.c != HIDDEN
    }

    /// The Pi value `v`: its domain a type, its body a type under a local of the domain.
    fn check_pi_v(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        let (e, env, sub, d) = (
            ExprId(n.a),
            EnvId::of_field(n.b),
            Sub(n.c),
            V::of_field(n.d),
        );
        let s = self.check_v(d)?;
        let u = match self.ensure_sort(s) {
            Ok(u) => u,
            Err(err) => return self.type_expected_value(err, d),
        };
        let body = self.ex(e).binder_body();
        let w = self.with_binder_var(e, d, |k, x| {
            let env2 = k.push(env, x)?;
            let bv = k.eval(body, env2, sub)?;
            let s2 = k.check_v(bv)?;
            match k.ensure_sort(s2) {
                Ok(w) => Ok(w),
                Err(err) => k.type_expected_value(err, bv),
            }
        })?;
        let l = crate::level::LevelOps::mk_imax_simp(&mut self.st, u, w);
        Ok(self.mk_sort(l))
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
