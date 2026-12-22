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
        let m = *self.memo(v);
        if let Some(scoped) = m.checked.answers(self.query, self.uparams) {
            if scoped {
                self.scoped += 1;
            }
            if m.ty.is_none() {
                // Checked against a type it fits ([`Vk::check_against_v`]), its own not made then.
                return self.type_of(v);
            }
            return Ok(m.ty);
        }
        self.check_v_miss(v)
    }

    #[inline(never)]
    fn check_v_miss(&mut self, v: V) -> R<V> {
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
            let mm = self.memo_mut(v);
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

    /// Private helper for [`Vk::with_binder_var`] and [`Vk::check_against_in`]'s telescope loop.
    fn open_binder_var(&mut self, e: ExprId, d: V) -> V {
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
            Tag::Lam => self.check_lam_v(v),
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
            // The type of a lambda is made by the checker, never evaluated from a term.
            Tag::PiTyped => self.type_of(v),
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
                // The type of a lambda: its codomain is inferred, one argument at a time.
                let a = args[i];
                if let Err(err) = self.check_arg_v(a, V::of_field(pn.d)) {
                    return self.app_mismatch_v(err, h, &args, i, FnType::Value(p));
                }
                let x = if self.uses_arg(p) { a } else { self.w.dummy };
                ft = self.inst(p, x)?;
                i += 1;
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
                tenv = self.push(tenv, x);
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
        if self.tag(a) == Tag::Lam && self.tag(d) == Tag::Pi {
            if !self.check_against_v(a, d)? {
                return reject("application type mismatch");
            }
            return Ok(());
        }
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
                self.turn += 1;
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

    /// Checks the lambda value `v` against the Pi value `want` (Lean's `check` of a lambda against
    /// its expected type): each binder's type must be a type equal to the expected domain, and the body
    /// is checked against the codomain under the same local. The lambda's own type is kept as its
    /// checked type when it fits, so that the next meeting of the value answers from the memo.
    pub(super) fn check_against_v(&mut self, v: V, want: V) -> R<bool> {
        let m = *self.memo(v);
        if let Some(scoped) = m.checked.answers(self.query, self.uparams) {
            if scoped {
                self.scoped += 1;
            }
            // The lambda's own type fits `want`: so does the lambda. A comparison that does not
            // conclude so proves nothing (definitional equality as the kernel decides it need not
            // be transitive): the lambda is then checked against `want` as if met the first time.
            let ty = if m.ty.is_none() {
                self.type_of(v)?
            } else {
                m.ty
            };
            if ty == want || self.def_eq(ty, want)? {
                return Ok(true);
            }
        }
        self.count_step()?;
        self.guard()?;
        let (mark, mode_mark) = (self.scoped, self.mode_uses);
        let mut opened: smallvec::SmallVec<[V; 8]> = smallvec::SmallVec::new();
        let r = self.check_against_in(v, want, &mut opened);
        for &x in opened.iter().rev() {
            self.close(x);
        }
        let ok = r?;
        if ok && self.mode_uses == mode_mark {
            // The lambda is well-typed. Only a value's own type is kept for it, never a type it was
            // checked against (the context gave that one, its universe parameters and locals, and a
            // later comparison with another context's expected type need not find the two equal);
            // its own type is made when a later meeting asks for it (most lambdas are met once).
            // A query's check answers queries alone (spec 014 FR79).
            let tag = self.checked_tag(mark);
            let mm = self.memo_mut(v);
            if tag.replaces(mm.checked) {
                mm.checked = tag;
            }
        }
        Ok(ok)
    }

    fn check_against_in(
        &mut self,
        mut v: V,
        mut want: V,
        opened: &mut smallvec::SmallVec<[V; 8]>,
    ) -> R<bool> {
        while self.tag(v) == Tag::Lam {
            let wn = self.node(want);
            if wn.tag != Tag::Pi {
                break;
            }
            // Walk the expected type's chain of Pi terms as (term, environment) pairs beside the
            // lambda's binders, making a value only for its domains and for what is left after the
            // last binder.
            let (mut wt, mut wenv, ws) = (ExprId(wn.a), EnvId::of_field(wn.b), Sub(wn.c));
            let mut wd = V::of_field(wn.d);
            loop {
                let n = self.node(v);
                let (e, env, sub) = (ExprId(n.a), EnvId::of_field(n.b), Sub(n.c));
                let Shape::Lam(t, b) = self.ex(e).shape() else {
                    unreachable!("a lambda value holds a lambda term")
                };
                let d = self.eval(t, env, sub)?;
                let s = self.check_v(d)?;
                if let Err(err) = self.ensure_sort(s) {
                    return self.type_expected_value(err, d);
                }
                if d != wd && !self.def_eq(d, wd)? {
                    return Ok(false);
                }
                let wbody = self.ex(wt).binder_body();
                let wbn = self.ex(wbody);
                let w_reads = self.reads_binder(wbody, &wbn);
                // A variable only where the lambda's body or the expected codomain reads it.
                let x = if w_reads {
                    let x = self.open_local(d, V::NONE);
                    self.note_binder(x, e);
                    x
                } else {
                    self.open_binder_var(e, d)
                };
                if x != self.w.dummy {
                    opened.push(x);
                }
                let env2 = self.push(env, x);
                v = self.eval(b, env2, sub)?;
                let wx = if w_reads { x } else { self.w.dummy };
                wenv = self.push(wenv, wx);
                if wbn.kind() == ExprKind::Pi && self.tag(v) == Tag::Lam {
                    wt = wbody;
                    wd = self.eval(wbn.binder_type(), wenv, ws)?;
                    continue;
                }
                want = self.eval_node(wbody, &wbn, wenv, ws)?;
                break;
            }
        }
        let bt = self.check_v(v)?;
        Ok(bt == want || self.def_eq(bt, want)?)
    }

    /// The lambda value `v`: its binder's type a type, its body checked under a local of that
    /// type. Its type is the lambda's type ([`Tag::PiTyped`]).
    fn check_lam_v(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        let (e, env, sub) = (ExprId(n.a), EnvId::of_field(n.b), Sub(n.c));
        let Shape::Lam(t, b) = self.ex(e).shape() else {
            unreachable!("a lambda value holds a lambda term")
        };
        let d = self.eval(t, env, sub)?;
        let s = self.check_v(d)?;
        if let Err(err) = self.ensure_sort(s) {
            return self.type_expected_value(err, d);
        }
        let bt = self.with_binder_var(e, d, |k, x| {
            let env2 = k.push(env, x);
            let body = k.eval(b, env2, sub)?;
            k.check_v(body)
        })?;
        let open = self.open(d) || self.env_open(env);
        let p = self.intern(Node::new(Tag::PiTyped, open, e.0, env.0, sub.0, d.0));
        // A body type with no free variable is the type for every argument (as in `infer`).
        if !self.open(bt) && !self.pi_typed_ty.contains_key(&p.0) {
            self.pi_typed_ty.insert(p.0, bt);
            self.log(super::region::Undo::PiTyped(p.0));
        }
        Ok(p)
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
            let env2 = k.push(env, x);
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

    /// The type of the `let` value `v` (Lean's `infer_let`): its type a type and its value of that type,
    /// unless `infer_only`; its body's type under a new variable bound to the value, which it may name.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn let_type(&mut self, v: V, infer_only: bool) -> R<V> {
        let n = self.node(v);
        let (e, env, sub) = (ExprId(n.a), EnvId::of_field(n.b), Sub(n.c));
        let Shape::Let(t, val) = self.ex(e).shape() else {
            unreachable!("a let value holds a let term")
        };
        let (name, b) = (self.st.binder_name(e), self.st.let_body(e));
        let tv = self.eval(t, env, sub)?;
        let vv = self.eval(val, env, sub)?;
        if !infer_only {
            let s = self.check_v(tv)?;
            if let Err(err) = self.ensure_sort(s) {
                return self.type_expected_value(err, tv);
            }
            let vt = self.check_v(vv)?;
            if vt != tv && !self.def_eq(vt, tv)? {
                let msg = format!("let-declaration type mismatch '{}'", self.name_str(name));
                return self.query_reject(&msg, |k, rb| {
                    let given = k.term_of(vt, rb)?;
                    let expected = k.term_of(tv, rb)?;
                    Ok(crate::error::Detail::LetTypeMismatch(name, given, expected))
                });
            }
        }
        self.with_local(tv, vv, |k, x| {
            let i = k.node(x).a as usize;
            k.lctx[i].name = name;
            k.lctx[i].bi = BinderInfo::Default;
            let env2 = k.push(env, x);
            let bv = k.eval(b, env2, sub)?;
            if infer_only {
                k.type_of(bv)
            } else {
                k.check_v(bv)
            }
        })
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
