//! The structural checker (spec 014 DEC-20): a declaration's terms are checked as structural
//! values, and what a check found out is kept on the value.
//!
//! A structural value is what evaluation makes of a term whose variables are locals, except
//! that it keeps every redex: an application of a lambda, a `let` and a projection of a
//! constructor application stay as they are written ([`Tag::SApp`], [`Tag::SLet`],
//! [`Tag::SProj`]), where evaluation would reduce them. A term without a redex (nearly every
//! term) is the value evaluation makes, hash-consed with it. So two terms with the same
//! structural value are the same term up to the bound variables that stand for the same
//! locals, and a check of one is a check of the other: the type a check of a value found is
//! kept for it (its certificate), whatever binders the term was found under. Lean's
//! typing rules are applied to the structural value as to the term; conversion compares the
//! values evaluation makes ([`Vk::norm`]).

use slean_term::*;
use smallvec::SmallVec;

use super::Vk;
use super::value::*;
use crate::error::{R, reject};

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// Whether `v` keeps a redex: a structural value evaluation would reduce.
    #[inline(always)]
    pub(super) fn is_redex(&self, v: V) -> bool {
        matches!(self.node(v).tag, Tag::SApp | Tag::SLet | Tag::SProj)
    }

    /// The structural value of term `e` in `env` (whose values are locals) with substitution
    /// `sub`.
    pub(super) fn seval(&mut self, e: ExprId, env: EnvId, sub: Sub) -> R<V> {
        let n = self.ex(e);
        match n.shape() {
            Shape::BVar(i) => return self.env_get(env, i),
            // Neither a leaf nor a closure has a redex: the value evaluation makes.
            Shape::Sort(_)
            | Shape::Const(..)
            | Shape::NatSmall(_)
            | Shape::NatBig(_)
            | Shape::Str(_)
            | Shape::Lam(..)
            | Shape::Pi(..) => return self.eval_node(e, &n, env, sub),
            Shape::MData(_, x) => return self.seval(x, env, sub),
            Shape::FVar(_) => return reject("unexpected free variable in a declaration"),
            Shape::MVar(_) => {
                return reject("kernel type checker does not support meta variables");
            }
            Shape::App(..) | Shape::Let(..) | Shape::Proj(..) => {}
        }
        let env = if n.is_closed() { EnvId::EMPTY } else { env };
        let key = (e.0, env.0, sub.0);
        if let Some(&v) = self.seval_memo.get(&key) {
            return Ok(v);
        }
        self.guard()?;
        let v = match n.shape() {
            Shape::App(..) => self.seval_app(e, env, sub)?,
            Shape::Let(..) => {
                let env = self.trim(env, e);
                let open = self.env_open(env);
                self.intern(Node::new(Tag::SLet, open, e.0, env.0, sub.0, 0))
            }
            Shape::Proj(i, x) => {
                let s = self.st.proj_struct(e);
                let xv = self.seval(x, env, sub)?;
                if !self.is_redex(xv) && self.proj_field(s, i, xv).is_none() {
                    // A projection that does not reduce: the value evaluation makes.
                    self.proj(s, i, xv)
                } else {
                    let open = self.open(xv);
                    self.intern(Node::new(Tag::SProj, open, s.0, i, xv.0, 0))
                }
            }
            _ => unreachable!("handled above"),
        };
        if self.regions == 0 {
            self.seval_memo.insert(key, v);
        }
        Ok(v)
    }

    fn seval_app(&mut self, e: ExprId, env: EnvId, sub: Sub) -> R<V> {
        let mut rev: SmallVec<[ExprId; 16]> = SmallVec::new();
        let mut f = e;
        loop {
            let fnode = self.ex(f);
            if fnode.kind() != ExprKind::App {
                break;
            }
            rev.push(fnode.app_arg());
            f = fnode.app_fn();
        }
        let h = self.seval(f, env, sub)?;
        let mut args: SmallVec<[V; 16]> = SmallVec::with_capacity(rev.len());
        let mut redex = false;
        for &a in rev.iter().rev() {
            let v = self.seval(a, env, sub)?;
            redex |= self.is_redex(v);
            args.push(v);
        }
        Ok(self.mk_sapps(h, &args, redex))
    }

    /// `h a₁ … aₙ` as a structural value: the application evaluation makes for a neutral head
    /// and arguments without redexes, else an application that keeps its head and arguments
    /// ([`Tag::SApp`]).
    fn mk_sapps(&mut self, h: V, args: &[V], redex: bool) -> V {
        let hn = self.node(h);
        let neutral = matches!(hn.tag, Tag::Const | Tag::FVar | Tag::Proj | Tag::App);
        if neutral && !redex {
            return self.mk_apps(h, args);
        }
        let (head, mut all): (V, SmallVec<[V; 16]>) = match hn.tag {
            Tag::App | Tag::SApp => (
                V(hn.a),
                SmallVec::from_slice(&self.spine[hn.b as usize..(hn.b + hn.c) as usize]),
            ),
            _ => (h, SmallVec::new()),
        };
        all.extend_from_slice(args);
        self.mk_spine_tagged(Tag::SApp, head, &all)
    }

    /// The value evaluation makes of structural value `v`.
    pub(super) fn norm(&mut self, v: V) -> R<V> {
        if !self.is_redex(v) {
            return Ok(v);
        }
        if let Some(&w) = self.norm_memo.get(&(v.0, 0)) {
            return Ok(w);
        }
        let n = self.node(v);
        let w = match n.tag {
            Tag::SApp => {
                let h = self.norm(V(n.a))?;
                let args: SmallVec<[V; 16]> =
                    SmallVec::from_slice(&self.spine[n.b as usize..(n.b + n.c) as usize]);
                let mut na: SmallVec<[V; 16]> = SmallVec::with_capacity(args.len());
                for a in args {
                    na.push(self.norm(a)?);
                }
                self.apply(h, &na)?
            }
            Tag::SLet => self.eval(ExprId(n.a), EnvId(n.b), Sub(n.c))?,
            Tag::SProj => {
                let x = self.norm(V(n.c))?;
                self.proj(NameId(n.a), n.b, x)
            }
            _ => unreachable!("a redex"),
        };
        if self.regions == 0 {
            self.norm_memo.insert((v.0, 0), w);
        }
        Ok(w)
    }

    /// The type of structural value `v`, checked: Lean's `infer_type_core` in check mode. The
    /// type is kept for the value (its certificate), with the universe parameters it holds
    /// under when the check read them.
    pub(super) fn sinfer(&mut self, v: V) -> R<V> {
        if let Some(&(t, tag)) = self.certs.get(&(v.0, 0))
            && (tag == LevelsId::EMPTY || tag == self.uparams)
        {
            if tag != LevelsId::EMPTY {
                self.scoped += 1;
            }
            return Ok(t);
        }
        self.count_step()?;
        self.guard()?;
        let (mark, mode_mark) = (self.scoped, self.mode_uses);
        let t = self.sinfer_miss(v)?;
        // A check that used a constant only the declaration's safety mode or block allows holds
        // for that declaration alone (spec 014 FR15), and a query's does not check levels.
        if self.regions == 0 && self.mode_uses == mode_mark && !self.query {
            let tag = if self.scoped == mark {
                LevelsId::EMPTY
            } else {
                self.uparams
            };
            self.certs.insert((v.0, 0), (t, tag));
        }
        Ok(t)
    }

    fn sinfer_miss(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        match n.tag {
            Tag::FVar => Ok(self.lctx[n.a as usize].ty),
            Tag::Sort => {
                let l = LevelId(n.a);
                self.check_level(l)?;
                let l1 = self.st.mk_succ(l);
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
            Tag::App | Tag::SApp => self.sinfer_app(v),
            Tag::Lam => self.sinfer_lam(v),
            Tag::Pi => self.sinfer_pi(v),
            Tag::SLet => self.sinfer_let(v),
            Tag::Proj | Tag::SProj => {
                let (s, i, x) = (NameId(n.a), n.b, V(n.c));
                self.ensure_const(s)?;
                let xt = self.sinfer(x)?;
                let xv = self.norm(x)?;
                match self.proj_type(s, i, xv, xt) {
                    Err(err) if self.plain(&err, "invalid projection") => {
                        self.query_reject("invalid projection", |k, rb| {
                            Ok(crate::error::Detail::InvalidProj(k.term_of(v, rb)?))
                        })
                    }
                    r => r,
                }
            }
            Tag::PiTyped => unreachable!("the type of a lambda, never a term's value"),
        }
    }

    fn sinfer_lam(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        let (e, env, sub) = (ExprId(n.a), EnvId(n.b), Sub(n.c));
        let Shape::Lam(t, b) = self.ex(e).shape() else {
            unreachable!("a lambda's closure")
        };
        let tsv = self.seval(t, env, sub)?;
        let s = self.sinfer(tsv)?;
        if let Err(err) = self.ensure_sort(s) {
            return self.type_expected(err, t, env, sub);
        }
        let d = self.norm(tsv)?;
        let x = self.open_local(d, V::NONE);
        self.note_binder(x, e);
        let env2 = self.push(env, x);
        let r = self.seval(b, env2, sub).and_then(|bv| self.sinfer(bv));
        self.close(x);
        let bt = r?;
        let open = self.open(d) || self.env_open(env);
        let p = self.intern(Node::new(Tag::PiTyped, open, e.0, env.0, sub.0, d.0));
        // A body type with no free variable is the type for every argument (as `infer_miss`).
        if !self.open(bt) {
            self.pi_typed_ty.insert(p.0, bt);
            self.log(super::region::Undo::PiTyped(p.0));
        }
        Ok(p)
    }

    fn sinfer_pi(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        let (e, env, sub, d) = (ExprId(n.a), EnvId(n.b), Sub(n.c), V(n.d));
        let Shape::Pi(t, b) = self.ex(e).shape() else {
            unreachable!("a Pi's closure")
        };
        let tsv = self.seval(t, env, sub)?;
        let s = self.sinfer(tsv)?;
        let u = match self.ensure_sort(s) {
            Ok(u) => u,
            Err(err) => return self.type_expected(err, t, env, sub),
        };
        let x = self.open_local(d, V::NONE);
        self.note_binder(x, e);
        let env2 = self.push(env, x);
        let r = self.seval(b, env2, sub).and_then(|bv| self.sinfer(bv));
        self.close(x);
        let s2 = r?;
        let w = match self.ensure_sort(s2) {
            Ok(w) => w,
            Err(err) => return self.type_expected(err, b, env2, sub),
        };
        let l = crate::level::LevelOps::mk_imax_simp(&mut self.st, u, w);
        Ok(self.mk_sort(l))
    }

    fn sinfer_let(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        let (e, env, sub) = (ExprId(n.a), EnvId(n.b), Sub(n.c));
        let Shape::Let(t, val) = self.ex(e).shape() else {
            unreachable!("a let's closure")
        };
        let (name, b) = (self.st.binder_name(e), self.st.let_body(e));
        let tsv = self.seval(t, env, sub)?;
        let s = self.sinfer(tsv)?;
        if let Err(err) = self.ensure_sort(s) {
            return self.type_expected(err, t, env, sub);
        }
        let tv = self.norm(tsv)?;
        let vsv = self.seval(val, env, sub)?;
        let vt = self.sinfer(vsv)?;
        if vt != tv && !self.def_eq(vt, tv)? {
            let msg = format!("let-declaration type mismatch '{}'", self.name_str(name));
            return self.query_reject(&msg, |k, rb| {
                let given = k.term_of(vt, rb)?;
                let expected = k.term_of(tv, rb)?;
                Ok(crate::error::Detail::LetTypeMismatch(name, given, expected))
            });
        }
        // The body is checked with the variable free and bound to its value (as `infer_miss`).
        let vv = self.norm(vsv)?;
        let x = self.open_local(tv, vv);
        let i = self.node(x).a as usize;
        self.lctx[i].name = name;
        self.lctx[i].bi = BinderInfo::Default;
        let env2 = self.push(env, x);
        let r = self.seval(b, env2, sub).and_then(|bv| self.sinfer(bv));
        self.close(x);
        r
    }

    fn sinfer_app(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        let head = V(n.a);
        let args: SmallVec<[V; 16]> =
            SmallVec::from_slice(&self.spine[n.b as usize..(n.b + n.c) as usize]);
        let len = args.len();
        let mut ft = self.sinfer(head)?;
        let mut i = 0;
        while i < len {
            let p = match self.ensure_pi(ft) {
                Ok(p) => p,
                Err(err) => return self.sfun_expected(err, head, &args, i),
            };
            let pn = self.node(p);
            if pn.tag != Tag::Pi {
                // The type of a lambda: its codomain is inferred, one argument at a time.
                let a = args[i];
                if !self.scheck(a, V(pn.d))? {
                    return self.sapp_mismatch(head, &args, i, super::terms::FnType::Value(p));
                }
                let x = if self.uses_arg(p) {
                    self.norm(a)?
                } else {
                    self.w.dummy
                };
                ft = self.inst(p, x)?;
                i += 1;
                continue;
            }
            // A Pi closure: its chain of Pi terms walked as (term, environment) pairs, as
            // `infer_app` does.
            let (mut tenv, s) = (EnvId(pn.b), Sub(pn.c));
            let mut tn_id = ExprId(pn.a);
            let mut tn = self.ex(tn_id);
            let mut d = V(pn.d);
            loop {
                let a = args[i];
                if !self.scheck(a, d)? {
                    let fty = super::terms::FnType::Term(tn_id, tenv, s);
                    return self.sapp_mismatch(head, &args, i, fty);
                }
                let body = tn.binder_body();
                let bn = self.ex(body);
                let x = if self.reads_binder(body, &bn) {
                    self.norm(a)?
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

    /// Whether structural value `a` has type `t` (a value evaluation makes): a lambda is checked
    /// against a Pi binder by binder ([`Vk::scheck_lam`]), anything else by its type.
    pub(super) fn scheck(&mut self, a: V, t: V) -> R<bool> {
        if self.node(a).tag == Tag::Lam && self.node(t).tag == Tag::Pi {
            return self.scheck_lam(a, t);
        }
        let at = self.sinfer(a)?;
        // Equal values need neither the comparison nor its mode.
        if at == t {
            return Ok(true);
        }
        if !self.is_eager_reduce_value(a) {
            return self.def_eq(at, t);
        }
        let saved = std::mem::replace(&mut self.eager, true);
        let r = self.def_eq(at, t);
        self.eager = saved;
        r
    }

    /// Whether structural value `a` is `eagerReduce _ _`.
    fn is_eager_reduce_value(&self, a: V) -> bool {
        let n = self.node(a);
        matches!(n.tag, Tag::App | Tag::SApp) && n.c == 2 && {
            let h = self.node(V(n.a));
            h.tag == Tag::Const && h.a == self.names.eager_reduce.0
        }
    }

    /// Whether the lambda `lam` (a closure) has the Pi type `want`: what inferring its type and
    /// comparing that with `want` decides, without building the lambda's type (as
    /// `check_lam`). A lambda found to have a type keeps it, with the universe parameters it
    /// holds under when the check read them.
    pub(super) fn scheck_lam(&mut self, lam: V, want: V) -> R<bool> {
        if let Some(&tag) = self.lam_certs.get(&(lam.0, want.0))
            && (tag == LevelsId::EMPTY || tag == self.uparams)
        {
            if tag != LevelsId::EMPTY {
                self.scoped += 1;
            }
            return Ok(true);
        }
        let (mark, mode_mark) = (self.scoped, self.mode_uses);
        let mut opened: SmallVec<[V; 8]> = SmallVec::new();
        let r = self.scheck_lam_in(lam, want, &mut opened);
        for &x in opened.iter().rev() {
            self.close(x);
        }
        let ok = r?;
        if ok && self.regions == 0 && self.mode_uses == mode_mark && !self.query {
            let tag = if self.scoped == mark {
                LevelsId::EMPTY
            } else {
                self.uparams
            };
            self.lam_certs.insert((lam.0, want.0), tag);
        }
        Ok(ok)
    }

    fn scheck_lam_in(&mut self, lam: V, mut want: V, opened: &mut SmallVec<[V; 8]>) -> R<bool> {
        let n = self.node(lam);
        let (mut e, mut env, sub) = (ExprId(n.a), EnvId(n.b), Sub(n.c));
        while self.ex(e).kind() == ExprKind::Lam {
            let wn = self.node(want);
            if wn.tag != Tag::Pi {
                break;
            }
            let (mut wt, mut wenv, ws) = (ExprId(wn.a), EnvId(wn.b), Sub(wn.c));
            let mut wd = V(wn.d);
            loop {
                let Shape::Lam(t, b) = self.ex(e).shape() else {
                    unreachable!("a lambda")
                };
                let tsv = self.seval(t, env, sub)?;
                let s = self.sinfer(tsv)?;
                if let Err(err) = self.ensure_sort(s) {
                    return self.type_expected(err, t, env, sub);
                }
                let d = self.norm(tsv)?;
                if d != wd && !self.def_eq(d, wd)? {
                    return Ok(false);
                }
                let x = self.open_local(d, V::NONE);
                self.note_binder(x, e);
                opened.push(x);
                env = self.push(env, x);
                let wbody = self.ex(wt).binder_body();
                let wbn = self.ex(wbody);
                let wx = if self.reads_binder(wbody, &wbn) {
                    x
                } else {
                    self.w.dummy
                };
                wenv = self.push(wenv, wx);
                e = b;
                if wbn.kind() == ExprKind::Pi && self.ex(e).kind() == ExprKind::Lam {
                    wt = wbody;
                    wd = self.eval(wbn.binder_type(), wenv, ws)?;
                    continue;
                }
                want = self.eval_node(wbody, &wbn, wenv, ws)?;
                break;
            }
        }
        let bv = self.seval(e, env, sub)?;
        self.scheck(bv, want)
    }

    /// The term of `head` applied to the first `i + 1` of `args` (structural values).
    fn sapp_prefix_term(
        &mut self,
        head: V,
        args: &[V],
        i: usize,
        rb: &mut super::terms::ReadBack,
    ) -> R<ExprId> {
        let mut f = self.term_of(head, rb)?;
        for &a in &args[..=i] {
            let x = self.term_of(a, rb)?;
            f = self.st.mk_app(f, x);
        }
        Ok(f)
    }

    /// `err`, or, for the application of `head` to the first `i + 1` of `args` whose function's
    /// type is not a function's, Lean's `funExpected`.
    #[cold]
    #[inline(never)]
    fn sfun_expected<T>(
        &mut self,
        err: Box<crate::error::KernelError>,
        head: V,
        args: &[V],
        i: usize,
    ) -> R<T> {
        if !self.plain(&err, "function expected") {
            return Err(err);
        }
        self.query_reject("function expected", |k, rb| {
            Ok(crate::error::Detail::FunExpected(
                k.sapp_prefix_term(head, args, i, rb)?,
            ))
        })
    }

    /// Lean's `appTypeMismatch` for argument `i` of `head` applied to `args`, which does not fit
    /// the function's type `fty`: the application to it, the function's type, the argument's.
    #[cold]
    #[inline(never)]
    fn sapp_mismatch<T>(
        &mut self,
        head: V,
        args: &[V],
        i: usize,
        fty: super::terms::FnType,
    ) -> R<T> {
        self.query_reject("application type mismatch", |k, rb| {
            let app = k.sapp_prefix_term(head, args, i, rb)?;
            let fty = match fty {
                super::terms::FnType::Value(v) => k.term_of(v, rb)?,
                super::terms::FnType::Term(t, tenv, s) => k.term_in(t, tenv, s, rb)?,
            };
            let at = k.sinfer(args[i])?;
            let at = k.term_of(at, rb)?;
            Ok(crate::error::Detail::AppTypeMismatch(app, fty, at))
        })
    }
}
