//! Type inference: the types of terms (in an environment of values) and of values, as
//! values. Follows Lean 4's `infer_type_core` (lean4 `src/kernel/type_checker.cpp`, v4.36.0).

use slean_term::decl::*;
use slean_term::*;

use super::Vk;
use super::terms::FnType;
use super::value::*;
use crate::error::{R, reject};

/// Entries of the direct-mapped cache in front of the memos of inference.
pub(super) const INFER_CACHE: usize = 1 << 13;

/// The steps ([`Vk::steps_taken`]) the inference of an open term must take for its type to go
/// to the memo (spec 014 FR52): a cheaper one is inferred again if the direct-mapped caches lost
/// it, and a dearer one is inferred once however many times its term is met.
const MEMO_OPEN_STEPS: u64 = 64;

/// spec 014 FR79: sealed provenance tag for [`InferEntry`] and [`Vk::infer_memo`].
/// - `InferOnly`: inferred without checking (`infer_only == true` or `mode_uses` changed).
/// - `Query`: checked by a kernel query (`Kernel.check`), which skips universe-parameter scope
///   checks, so it answers later queries and infer-only lookups, NEVER a declaration's check (#28).
/// - `Decl`: checked for a declaration (answers declarations matching `tag`, queries, and infer-only).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum InferTag {
    InferOnly,
    Query,
    Decl,
}

impl InferTag {
    #[inline(always)]
    pub(super) fn of_result(infer_only: bool, query: bool, mode_clean: bool) -> Self {
        if infer_only || !mode_clean {
            Self::InferOnly
        } else if query {
            Self::Query
        } else {
            Self::Decl
        }
    }

    #[inline(always)]
    pub(super) fn answers(self, infer_only: bool, query: bool) -> bool {
        match self {
            Self::Decl => true,
            Self::Query => infer_only || query,
            Self::InferOnly => infer_only,
        }
    }

    #[inline(always)]
    pub(super) fn memo_idx(self) -> usize {
        match self {
            Self::Decl => 0,
            Self::InferOnly => 1,
            Self::Query => 2,
        }
    }
}

/// An entry of the inference cache: term, environment, substitution, type, the
/// universe parameters it is valid under (`LevelsId::EMPTY`: any), and the sealed
/// [`InferTag`] recording which check typed it (spec 014 FR79).
#[derive(Clone, Copy)]
pub(super) struct InferEntry {
    pub e: u32,
    pub env: u32,
    pub sub: u32,
    pub t: V,
    pub tag: LevelsId,
    pub checked: InferTag,
}

impl InferEntry {
    pub(super) const EMPTY: InferEntry = InferEntry {
        e: u32::MAX,
        env: 0,
        sub: 0,
        t: V::of_field(0),
        tag: LevelsId::EMPTY,
        checked: InferTag::InferOnly,
    };
}

#[inline(always)]
fn infer_slot(e: ExprId, env: EnvId, sub: Sub) -> usize {
    let h = mix2(u64::from(e.0) | (u64::from(sub.0) << 32), u64::from(env.0));
    (h as usize) & (INFER_CACHE - 1)
}

/// Entries of the projected inference table ([`Vk::infer_slow`]): open applications by
/// term and substitution, with the environment of their last inference.
pub(super) const INFER_PROJ: usize = 1 << 15;

#[inline(always)]
fn proj_slot(e: ExprId, sub: Sub) -> usize {
    (mix2(u64::from(e.0), u64::from(sub.0)) as usize) & (INFER_PROJ - 1)
}

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// The type of term `e` in `env` with substitution `sub`. In check mode
    /// (`infer_only == false`) the term is also checked. The cache lookup is inlined; a
    /// miss calls [`Vk::infer_slow`].
    #[inline(always)]
    pub(super) fn infer(&mut self, e: ExprId, env: EnvId, sub: Sub, infer_only: bool) -> R<V> {
        let n = self.ex(e);
        self.infer_node(e, &n, env, sub, infer_only)
    }

    /// [`Vk::infer`] of term `e`, whose node `n` the caller has read.
    #[inline(always)]
    pub(super) fn infer_node(
        &mut self,
        e: ExprId,
        n: &ExprNode,
        env: EnvId,
        sub: Sub,
        infer_only: bool,
    ) -> R<V> {
        if n.kind() == ExprKind::BVar {
            let v = self.env_get(env, n.raw_a())?;
            return self.type_of(v);
        }
        let env = if n.is_closed() { EnvId::EMPTY } else { env };
        stat!(self.infers);
        let slot = infer_slot(e, env, sub);
        let c = self.infer_cache[slot];
        if c.e == e.0
            && c.env == env.0
            && c.sub == sub.0
            && c.checked.answers(infer_only, self.query)
            && (c.checked != InferTag::Decl || c.tag == LevelsId::EMPTY || c.tag == self.uparams)
        {
            if c.checked == InferTag::Decl && c.tag != LevelsId::EMPTY {
                self.scoped += 1;
            }
            return Ok(c.t);
        }
        self.infer_slow(e, n, env, sub, infer_only, slot)
    }

    #[inline(never)]
    fn infer_slow(
        &mut self,
        e: ExprId,
        n: &ExprNode,
        env: EnvId,
        sub: Sub,
        infer_only: bool,
        slot: usize,
    ) -> R<V> {
        let key = (e.0, env.0, sub.0);
        if let Some(&(t, tag)) = self.infer_memo[0].get(&key)
            && (tag == LevelsId::EMPTY || tag == self.uparams)
        {
            if tag != LevelsId::EMPTY {
                self.scoped += 1;
            }
            self.infer_cache[slot] = InferEntry {
                e: e.0,
                env: env.0,
                sub: sub.0,
                t,
                tag,
                checked: InferTag::Decl,
            };
            self.dirty[super::D_INFER].mark(slot, INFER_CACHE);
            self.log(super::region::Undo::Infer(slot as u32));
            return Ok(t);
        }
        if (infer_only || self.query)
            && let Some(&(t, _)) = self.infer_memo[2].get(&key)
        {
            self.infer_cache[slot] = InferEntry {
                e: e.0,
                env: env.0,
                sub: sub.0,
                t,
                tag: LevelsId::EMPTY,
                checked: InferTag::Query,
            };
            self.dirty[super::D_INFER].mark(slot, INFER_CACHE);
            self.log(super::region::Undo::Infer(slot as u32));
            return Ok(t);
        }
        if infer_only && let Some(&(t, _)) = self.infer_memo[1].get(&key) {
            return Ok(t);
        }
        // An open application inferred before in an environment that agrees with this one
        // on every variable it reads has the same type (nano-lean's projected inference).
        let proj = env != EnvId::EMPTY && n.kind() != ExprKind::BVar;
        let pslot = proj_slot(e, sub);
        if proj {
            let c = self.infer_proj[pslot];
            if c.e == e.0
                && c.sub == sub.0
                && c.checked.answers(infer_only, self.query)
                && (c.checked != InferTag::Decl
                    || c.tag == LevelsId::EMPTY
                    || c.tag == self.uparams)
                && self.agree(EnvId::of_field(c.env), env, e)
            {
                stat!(self.infer_proj_hits);
                if c.checked == InferTag::Decl && c.tag != LevelsId::EMPTY {
                    self.scoped += 1;
                }
                self.infer_cache[slot] = InferEntry { env: env.0, ..c };
                self.dirty[super::D_INFER].mark(slot, INFER_CACHE);
                self.log(super::region::Undo::Infer(slot as u32));
                return Ok(c.t);
            }
        }
        stat!(self.infer_misses);
        self.count_step()?;
        self.guard()?;
        let (mark, mode_mark) = (self.scoped, self.mode_uses);
        let steps = self.steps_taken();
        let t = self.infer_miss(e, &n, env, sub, infer_only)?;
        // spec 014 FR79: a query skips universe-parameter scope checks (`check_level` returns
        // early when `self.query` is true), so it records `InferTag::Query` (memo[2]), which
        // answers later queries and infer-only lookups, NEVER a declaration's check (#28).
        let checked = InferTag::of_result(infer_only, self.query, self.mode_uses == mode_mark);
        let tag = if checked != InferTag::Decl || self.scoped == mark {
            LevelsId::EMPTY
        } else {
            self.uparams
        };
        // spec 014 FR52: the type of an open term goes to the memo only when it took a few steps
        // to infer: as for values, one that is cheap to infer again is kept by the direct-mapped
        // caches alone (the memo's inserts of every open term's type were 0.5% of a check).
        if env == EnvId::EMPTY || self.steps_taken().saturating_sub(steps) >= MEMO_OPEN_STEPS {
            let idx = checked.memo_idx();
            self.infer_memo[idx].insert(key, (t, tag));
            self.log(super::region::Undo::InferMemo(idx as u8, key));
        }
        let entry = InferEntry {
            e: e.0,
            env: env.0,
            sub: sub.0,
            t,
            tag,
            checked,
        };
        self.infer_cache[slot] = entry;
        self.dirty[super::D_INFER].mark(slot, INFER_CACHE);
        self.log(super::region::Undo::Infer(slot as u32));
        if proj {
            self.infer_proj[pslot] = entry;
            self.dirty[super::D_INFER_PROJ].mark(pslot, INFER_PROJ);
            self.log(super::region::Undo::InferProj(pslot as u32));
        }
        Ok(t)
    }

    /// Whether environments `a` and `b` hold the same values in every slot term `e`
    /// reads.
    fn agree(&mut self, a: EnvId, b: EnvId, e: ExprId) -> bool {
        if a == b {
            return true;
        }
        let mut m = self.support(e);
        if m == u64::MAX {
            return false;
        }
        while m != 0 {
            let i = m.trailing_zeros();
            m &= m - 1;
            match (self.env_get(a, i), self.env_get(b, i)) {
                (Ok(x), Ok(y)) if x == y => {}
                _ => return false,
            }
        }
        true
    }

    /// A use of constant `c` at levels `ls` in a term: declared before the declaration, with
    /// as many levels as universe parameters, and, unless only inferring, safe for the
    /// declaration and with well-formed levels.
    fn const_use(&mut self, c: NameId, ls: LevelsId, infer_only: bool) -> R<()> {
        self.ensure_const(c)?;
        let Some(d) = self.decl(c) else {
            return reject(format!("unknown constant '{}'", self.name_str(c)));
        };
        let nls = self.st.levels(ls).len();
        if d.cval().level_params.len() != nls {
            return reject(format!(
                "incorrect number of universe levels parameters for '{}', #{} expected, #{nls} provided",
                self.name_str(c),
                d.cval().level_params.len(),
            ));
        }
        if !infer_only {
            let partial =
                matches!(d, ConstantInfo::Defn(x) if x.safety == DefinitionSafety::Partial);
            if d.is_unsafe() || partial || !self.block_defs.is_empty() {
                self.restricted_use(c, d.is_unsafe(), partial)?;
            }
            let levels: smallvec::SmallVec<[LevelId; 4]> =
                smallvec::SmallVec::from_slice(self.st.levels(ls));
            for l in levels {
                self.check_level(l)?;
            }
        }
        Ok(())
    }

    /// [`Vk::const_use`] of an unsafe or partial constant `c`, or of any while an unsafe or partial
    /// definition's block is visible. Lean's `infer_constant`: an unsafe constant only in an unsafe
    /// declaration, a partial one in an unsafe or partial one. A use only the declaration's safety
    /// mode or block allows is counted ([`Vk::infer_slow`] keeps what it made for inference alone).
    #[cold]
    #[inline(never)]
    fn restricted_use(&mut self, c: NameId, is_unsafe: bool, partial: bool) -> R<()> {
        if is_unsafe && self.safety != DefinitionSafety::Unsafe {
            return reject(format!(
                "invalid declaration, it uses unsafe declaration '{}'",
                self.name_str(c)
            ));
        }
        if partial && self.safety == DefinitionSafety::Safe {
            return reject(format!(
                "invalid declaration, safe declaration must not contain partial declaration '{}'",
                self.name_str(c)
            ));
        }
        if is_unsafe || partial || self.block_defs.contains(&c) {
            self.mode_uses += 1;
        }
        Ok(())
    }

    /// A literal's type, `Nat` or `String` (spec 014 FR20): a use of that constant as one
    /// written ([`Vk::const_use`]), which must be the built-in.
    fn lit_type(&mut self, nat: bool, infer_only: bool) -> R<V> {
        let c = if nat {
            self.names.nat
        } else {
            self.names.string
        };
        self.const_use(c, LevelsId::EMPTY, infer_only)?;
        let b = self.builtins();
        if !(if nat { b.nat } else { b.string }) {
            return reject(format!(
                "'{}' is not the built-in type a literal needs",
                if nat { "Nat" } else { "String" }
            ));
        }
        Ok(if nat { self.w.nat } else { self.w.string })
    }

    fn infer_miss(
        &mut self,
        e: ExprId,
        n: &ExprNode,
        env: EnvId,
        sub: Sub,
        infer_only: bool,
    ) -> R<V> {
        match n.shape() {
            Shape::BVar(i) => {
                let v = self.env_get(env, i)?;
                self.type_of(v)
            }
            Shape::Sort(l) => {
                if !infer_only {
                    self.check_level(l)?;
                }
                let l = self.subst_level(sub, l);
                let l1 = self.st.mk_succ(l);
                Ok(self.mk_sort(l1))
            }
            Shape::Const(c, ls) => {
                self.const_use(c, ls, infer_only)?;
                let ls = self.subst_levels(sub, ls);
                self.const_type(c, ls)
            }
            Shape::App(..) => self.infer_app(e, n, env, sub, infer_only),
            Shape::Lam(t, b) => {
                let d = self.eval(t, env, sub)?;
                let mut body_ty = None;
                if !infer_only {
                    let s = self.infer(t, env, sub, false)?;
                    if let Err(err) = self.ensure_sort(s) {
                        return self.type_expected(err, t, env, sub);
                    }
                    let x = self.open_local(d, V::NONE);
                    self.note_binder(x, e);
                    let env2 = self.push(env, x);
                    let r = self.infer(b, env2, sub, false);
                    self.close(x);
                    body_ty = Some(r?);
                }
                let env = self.trim(env, e);
                let open = self.open(d) || self.env_open(env);
                let p = self.intern(Node::new(Tag::PiTyped, open, e.0, env.0, sub.0, d.0));
                // A body type with no free variable is the type for every argument: the
                // lambda's type need not infer the body again where it is applied (a ladder of
                // beta redexes was quadratic: arena perf/beta-ladder).
                if let Some(bt) = body_ty
                    && !self.open(bt)
                {
                    self.pi_typed_ty.insert(p.0, bt);
                    self.log(super::region::Undo::PiTyped(p.0));
                }
                Ok(p)
            }
            Shape::Pi(t, b) => {
                let s = self.infer(t, env, sub, infer_only)?;
                let u = match self.ensure_sort(s) {
                    Ok(u) => u,
                    Err(err) => return self.type_expected(err, t, env, sub),
                };
                let d = self.eval(t, env, sub)?;
                let x = self.open_local(d, V::NONE);
                self.note_binder(x, e);
                let env2 = self.push(env, x);
                let r = self.infer(b, env2, sub, infer_only);
                self.close(x);
                let s2 = r?;
                let v = match self.ensure_sort(s2) {
                    Ok(v) => v,
                    Err(err) => return self.type_expected(err, b, env2, sub),
                };
                let l = crate::level::LevelOps::mk_imax_simp(&mut self.st, u, v);
                Ok(self.mk_sort(l))
            }
            Shape::Let(t, val) => {
                let (n, b) = (self.st.binder_name(e), self.st.let_body(e));
                if !infer_only {
                    let s = self.infer(t, env, sub, false)?;
                    if let Err(err) = self.ensure_sort(s) {
                        return self.type_expected(err, t, env, sub);
                    }
                    let tv = self.eval(t, env, sub)?;
                    let vt = self.infer(val, env, sub, false)?;
                    if !self.def_eq(vt, tv)? {
                        let msg = format!("let-declaration type mismatch '{}'", self.name_str(n));
                        return self.query_reject(&msg, |k, rb| {
                            let given = k.term_of(vt, rb)?;
                            let expected = k.term_of(tv, rb)?;
                            Ok(crate::error::Detail::LetTypeMismatch(n, given, expected))
                        });
                    }
                    // The body is checked with the variable free and bound to its value, as
                    // Lean's kernel checks it: a comparison folds `Nat` arithmetic only on terms
                    // without free variables (`lazy_delta`), so one that needs only unfolding
                    // does not evaluate the value (arena perf/let-fold).
                    let v = self.eval(val, env, sub)?;
                    let x = self.open_local(tv, v);
                    let i = self.node(x).a as usize;
                    self.lctx[i].name = n;
                    self.lctx[i].bi = BinderInfo::Default;
                    let env2 = self.push(env, x);
                    let r = self.infer(b, env2, sub, false);
                    self.close(x);
                    // The body's type, which may name the variable: bound to its value in the
                    // local context (closed locals stay there for the session, and one is
                    // reused only for the same type and value), it unfolds where it is read.
                    return r;
                }
                let v = self.eval(val, env, sub)?;
                let env2 = self.push(env, v);
                self.infer(b, env2, sub, infer_only)
            }
            // `infer_lit`: a numeral's size is checked as it enters the kernel, a small one's too.
            Shape::NatSmall(_) => {
                self.check_nat_size(crate::limits::WORD_NAT_BYTES)?;
                self.lit_type(true, infer_only)
            }
            Shape::NatBig(id) => {
                self.check_nat_size(crate::limits::nat_bytes(self.st.nat(id)))?;
                self.lit_type(true, infer_only)
            }
            Shape::Str(_) => self.lit_type(false, infer_only),
            Shape::MData(_, x) => self.infer(x, env, sub, infer_only),
            Shape::Proj(i, x) => {
                let s = self.st.proj_struct(e);
                self.ensure_const(s)?;
                let xt = self.infer(x, env, sub, infer_only)?;
                let xv = self.eval(x, env, sub)?;
                match self.proj_type(s, i, xv, xt) {
                    Err(err) if self.plain(&err, "invalid projection") => {
                        self.query_reject("invalid projection", |k, rb| {
                            Ok(crate::error::Detail::InvalidProj(
                                k.term_in(e, env, sub, rb)?,
                            ))
                        })
                    }
                    r => r,
                }
            }
            Shape::FVar(_) => reject("unexpected free variable in a declaration"),
            Shape::MVar(_) => reject("kernel type checker does not support meta variables"),
        }
    }

    fn infer_app(
        &mut self,
        e: ExprId,
        n: &ExprNode,
        env: EnvId,
        sub: Sub,
        infer_only: bool,
    ) -> R<V> {
        let _ = e;
        // The arguments, last first: up to `SPINE` in a fixed array (no bookkeeping per
        // push), more in a vector. `n` is `e`'s node (an application): the walk reads only
        // the nodes below it.
        const SPINE: usize = 16;
        let mut buf = [ExprId(0); SPINE];
        let mut wide: smallvec::SmallVec<[ExprId; super::eval::WIDE]> = smallvec::SmallVec::new();
        buf[0] = n.app_arg();
        let mut k = 1;
        let mut f = n.app_fn();
        loop {
            let fnode = self.ex(f);
            if fnode.kind() != ExprKind::App {
                break;
            }
            if k < SPINE {
                buf[k] = fnode.app_arg();
            } else {
                if k == SPINE {
                    wide.extend_from_slice(&buf);
                }
                wide.push(fnode.app_arg());
            }
            k += 1;
            f = fnode.app_fn();
        }
        let rev: &[ExprId] = if k > SPINE { &wide } else { &buf[..k] };
        let len = rev.len();
        let mut ft = self.infer(f, env, sub, infer_only)?;
        let mut i = 0;
        while i < len {
            let p = match self.ensure_pi(ft) {
                Ok(p) => p,
                Err(err) => return self.fun_expected(err, f, rev, i, env, sub),
            };
            let pn = self.node(p);
            if pn.tag != Tag::Pi {
                // The type of a lambda: its codomain is inferred, one argument at a time.
                let a = rev[len - 1 - i];
                let an = self.ex(a);
                if !infer_only && let Err(err) = self.check_arg(a, &an, env, sub, V::of_field(pn.d))
                {
                    return self.app_mismatch(err, f, rev, i, env, sub, FnType::Value(p));
                }
                let x = if self.uses_arg(p) {
                    self.eval_node(a, &an, env, sub)?
                } else {
                    self.w.dummy
                };
                ft = self.inst(p, x)?;
                i += 1;
                continue;
            }
            // A Pi closure: walk the chain of Pi terms under it as (term, environment)
            // pairs, evaluating each domain where the argument is checked, and make a value
            // only for the type after the last argument (or where the chain stops being
            // Pi terms). Each closure the walk skips would have been made only to be
            // instantiated at once; the domains and the result are the values the closures
            // would give (the same terms in environments that agree on every variable they
            // read).
            let (mut tenv, s) = (EnvId::of_field(pn.b), Sub(pn.c));
            // The Pi term the walk is at, by its node (read once: it is the previous body).
            let mut tn_id = ExprId(pn.a);
            let mut tn = self.ex(tn_id);
            let mut d = V::of_field(pn.d);
            loop {
                let a = rev[len - 1 - i];
                let an = self.ex(a);
                if !infer_only && let Err(err) = self.check_arg(a, &an, env, sub, d) {
                    let fty = FnType::Term(tn_id, tenv, s);
                    return self.app_mismatch(err, f, rev, i, env, sub, fty);
                }
                let body = tn.binder_body();
                let bn = self.ex(body);
                let x = if self.reads_binder(body, &bn) {
                    self.eval_node(a, &an, env, sub)?
                } else {
                    self.w.dummy
                };
                tenv = self.push(tenv, x);
                i += 1;
                if i < len && bn.kind() == ExprKind::Pi {
                    tn = bn;
                    tn_id = body;
                    // The domain is needed only to check the next argument.
                    if !infer_only {
                        d = self.eval(bn.binder_type(), tenv, s)?;
                    }
                    continue;
                }
                ft = self.eval_node(body, &bn, tenv, s)?;
                break;
            }
        }
        Ok(ft)
    }

    /// Checks argument `a` (node `an`, in `env`) against the domain `d` of the function's
    /// type (`infer_app` in check mode).
    #[inline(always)]
    fn check_arg(&mut self, a: ExprId, an: &ExprNode, env: EnvId, sub: Sub, d: V) -> R<()> {
        if an.kind() == ExprKind::Lam && self.node(d).tag == Tag::Pi {
            if !self.check_lam(a, env, sub, d)? {
                return reject("application type mismatch");
            }
            return Ok(());
        }
        let at = self.infer_node(a, an, env, sub, false)?;
        // Equal values need neither the comparison nor its mode.
        if at != d {
            if !self.is_eager_reduce(an) {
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

    /// Whether `n` is `eagerReduce _ _`.
    fn is_eager_reduce(&self, n: &ExprNode) -> bool {
        if n.kind() != ExprKind::App {
            return false;
        }
        let f = self.ex(n.app_fn());
        f.kind() == ExprKind::App
            && matches!(self.ex(f.app_fn()).shape(), Shape::Const(c, _) if c == self.names.eager_reduce)
    }

    /// Checks the lambda `e` (in `env`) against the Pi value `want`: what inferring its type
    /// and comparing that with `want` decides, without building the lambda's type. Each
    /// binder's type must be a type equal to the expected domain, and the body is checked
    /// against the codomain instantiated with the same local.
    pub(super) fn check_lam(&mut self, e: ExprId, env: EnvId, sub: Sub, want: V) -> R<bool> {
        let mut opened: smallvec::SmallVec<[V; 8]> = smallvec::SmallVec::new();
        let r = self.check_lam_in(e, env, sub, want, &mut opened);
        for &x in opened.iter().rev() {
            self.close(x);
        }
        r
    }

    fn check_lam_in(
        &mut self,
        mut e: ExprId,
        mut env: EnvId,
        sub: Sub,
        mut want: V,
        opened: &mut smallvec::SmallVec<[V; 8]>,
    ) -> R<bool> {
        while self.ex(e).kind() == ExprKind::Lam {
            let wn = self.node(want);
            if wn.tag != Tag::Pi {
                break;
            }
            // Walk the expected type's chain of Pi terms as (term, environment) pairs beside
            // the lambda's binders, as `infer_app` does, making a value only for what is left
            // after the last binder.
            let (mut wt, mut wenv, ws) = (ExprId(wn.a), EnvId::of_field(wn.b), Sub(wn.c));
            let mut wd = V::of_field(wn.d);
            loop {
                let Shape::Lam(t, b) = self.ex(e).shape() else {
                    unreachable!("a lambda")
                };
                let s = self.infer(t, env, sub, false)?;
                if let Err(err) = self.ensure_sort(s) {
                    return self.type_expected(err, t, env, sub);
                }
                let d = self.eval(t, env, sub)?;
                if !self.def_eq(d, wd)? {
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
        let bt = self.infer(e, env, sub, false)?;
        self.def_eq(bt, want)
    }

    /// The type of constant `c` at levels `ls`.
    pub(super) fn const_type(&mut self, c: NameId, ls: LevelsId) -> R<V> {
        if let Some(&t) = self.const_ty.get(&(c, ls)) {
            return Ok(t);
        }
        self.ensure_const(c)?;
        let Some(d) = self.decl(c) else {
            return reject(format!("unknown constant '{}'", self.name_str(c)));
        };
        let sub = self.mk_sub(c, &d.cval().level_params, ls)?;
        let t = self.eval(d.cval().ty, EnvId::EMPTY, sub)?;
        self.const_ty.insert((c, ls), t);
        self.log(super::region::Undo::ConstTy(c, ls));
        Ok(t)
    }

    /// `ensure_sort_core`: the level of a type.
    pub(super) fn ensure_sort(&mut self, t: V) -> R<LevelId> {
        let n = self.node(t);
        if n.tag == Tag::Sort {
            return Ok(LevelId(n.a));
        }
        let w = self.whnf(t)?;
        let n = self.node(w);
        if n.tag == Tag::Sort {
            Ok(LevelId(n.a))
        } else {
            reject("type expected")
        }
    }

    /// `ensure_pi_core`: a `Pi` value.
    pub(super) fn ensure_pi(&mut self, t: V) -> R<V> {
        if matches!(self.tag(t), Tag::Pi | Tag::PiTyped) {
            return Ok(t);
        }
        let w = self.whnf(t)?;
        if matches!(self.tag(w), Tag::Pi | Tag::PiTyped) {
            Ok(w)
        } else {
            reject("function expected")
        }
    }

    /// Whether the type `t` is a proposition. Its type must reduce to a sort (lean4 PR
    /// #14807: a stuck sort is "type expected", not "not a proposition").
    pub(super) fn is_prop(&mut self, t: V) -> R<bool> {
        let s = self.type_of(t)?;
        // `ensure_sort(infer_type(e))`: Lean's `typeExpected` names the inferred type.
        let l = match self.ensure_sort(s) {
            Ok(l) => l,
            Err(err) => return self.type_expected_value(err, s),
        };
        Ok(crate::level::LevelOps::normalizes_to_zero(&self.st, l))
    }

    /// The type of a value.
    pub(super) fn type_of(&mut self, v: V) -> R<V> {
        let m = self.memo(v).ty;
        if !m.is_none() {
            return Ok(m);
        }
        self.guard()?;
        let n = self.node(v);
        let t = match n.tag {
            Tag::Sort => {
                let l = self.st.mk_succ(LevelId(n.a));
                self.mk_sort(l)
            }
            Tag::Nat | Tag::NatBig => self.w.nat,
            Tag::Str => self.w.string,
            Tag::Pi | Tag::PiTyped => {
                let d = V::of_field(n.d);
                let s1 = self.type_of(d)?;
                // `infer_pi`: Lean's `typeExpected` names the domain, then the body.
                let u = match self.ensure_sort(s1) {
                    Ok(u) => u,
                    Err(err) => return self.type_expected_value(err, d),
                };
                let w = self.with_local(d, V::NONE, |k, x| {
                    k.note_binder(x, ExprId(n.a));
                    let b = k.inst(v, x)?;
                    // For a lambda's type, `b` is the type of the body: its sort is the codomain's.
                    let s2 = k.type_of(b)?;
                    match k.ensure_sort(s2) {
                        Ok(w) => Ok(w),
                        Err(err) => k.type_expected_value(err, b),
                    }
                })?;
                let l = crate::level::LevelOps::mk_imax_simp(&mut self.st, u, w);
                self.mk_sort(l)
            }
            Tag::Lam => {
                let d = self.dom(v)?;
                let open = self.open(d) || self.env_open(EnvId::of_field(n.b));
                self.intern(Node::new(Tag::PiTyped, open, n.a, n.b, n.c, d.0))
            }
            Tag::Const => self.const_type(NameId(n.a), LevelsId(n.b))?,
            Tag::FVar => {
                let t = self.lctx[n.a as usize].ty;
                // A query's variable its context does not declare (spec 014 FR29).
                if t.is_none() {
                    return reject("unknown free variable");
                }
                t
            }
            Tag::Proj => {
                let x = V::of_field(n.c);
                let xt = self.type_of(x)?;
                self.proj_type(NameId(n.a), n.b, x, xt)?
            }
            Tag::App => {
                let t = self.type_of(V::of_field(n.a))?;
                let args = self.args(v);
                // `infer_app` (inferring only): Lean's `funExpected` names the application.
                match self.inst_args(t, &args) {
                    Ok(t) => t,
                    Err(err) => return self.fun_expected_value(err, v),
                }
            }
        };
        self.memo_mut(v).ty = t;
        Ok(t)
    }

    /// The function type `ft` instantiated with the values `xs`, one after another (the type
    /// of an application from the type of its head). Pi closures are walked as chains of Pi
    /// terms, as in `infer_app`: only the type after the last argument is made a value, and
    /// no domain is evaluated.
    fn inst_args(&mut self, mut ft: V, xs: &[V]) -> R<V> {
        let mut i = 0;
        while i < xs.len() {
            let p = self.ensure_pi(ft)?;
            let pn = self.node(p);
            if pn.tag != Tag::Pi {
                let x = if self.uses_arg(p) {
                    xs[i]
                } else {
                    self.w.dummy
                };
                ft = self.inst(p, x)?;
                i += 1;
                continue;
            }
            let (mut t, mut tenv, s) = (ExprId(pn.a), EnvId::of_field(pn.b), Sub(pn.c));
            loop {
                let body = self.ex(t).binder_body();
                let bn = self.ex(body);
                let x = if self.reads_binder(body, &bn) {
                    xs[i]
                } else {
                    self.w.dummy
                };
                tenv = self.push(tenv, x);
                i += 1;
                if i < xs.len() && bn.kind() == ExprKind::Pi {
                    t = body;
                    continue;
                }
                ft = self.eval_node(body, &bn, tenv, s)?;
                break;
            }
        }
        Ok(ft)
    }

    /// The type of the projection `s.i x`, where `x` has type `xt` (Lean's `infer_proj`).
    pub(super) fn proj_type(&mut self, s: NameId, idx: u32, x: V, xt: V) -> R<V> {
        let ty = self.whnf(xt)?;
        let Some((i_name, i_levels, nargs)) = self.const_head(ty) else {
            return reject("invalid projection");
        };
        if i_name != s {
            return reject("invalid projection");
        }
        let Some(ConstantInfo::Induct(i_val)) = self.decl(i_name) else {
            return reject("invalid projection");
        };
        if i_val.ctors.len() != 1 || nargs != i_val.num_params + i_val.num_indices {
            return reject("invalid projection");
        }
        let nparams = i_val.num_params as usize;
        let ctor = i_val.ctors[0];
        let args = self.args(ty);
        let mut r = self.const_type(ctor, i_levels)?;
        for &a in args.iter().take(nparams) {
            r = self.whnf(r)?;
            if !matches!(self.tag(r), Tag::Pi | Tag::PiTyped) {
                return reject("invalid projection");
            }
            r = self.inst(r, a)?;
        }
        let is_prop_type = self.is_prop(ty)?;
        for k in 0..idx {
            r = self.whnf(r)?;
            if !matches!(self.tag(r), Tag::Pi | Tag::PiTyped) {
                return reject("invalid projection");
            }
            if self.uses_arg(r) {
                let d = V::of_field(self.node(r).d);
                if is_prop_type && !self.is_prop(d)? {
                    return reject("invalid projection");
                }
                let p = self.proj(i_name, k, x);
                r = self.inst(r, p)?;
            } else {
                r = self.inst(r, self.w.dummy)?;
            }
        }
        r = self.whnf(r)?;
        if !matches!(self.tag(r), Tag::Pi | Tag::PiTyped) {
            return reject("invalid projection");
        }
        let d = V::of_field(self.node(r).d);
        if is_prop_type && !self.is_prop(d)? {
            return reject("invalid projection");
        }
        Ok(d)
    }
}
