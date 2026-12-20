//! Evaluation: terms in an environment of values become values (beta and zeta reduction,
//! universe substitution), and values are applied to values.

use slean_term::decl::*;
use slean_term::*;

use smallvec::SmallVec;

use super::Vk;
use super::value::*;
use crate::error::{R, reject};

/// Entries of the direct-mapped memo of open evaluations. Lossy: a value is recomputed
/// (into the same hash-consed value) when its entry was taken by another.
pub(super) const EVAL_OPEN: usize = 1 << 14;

/// Entries of the direct-mapped cache in front of the memo of closed evaluations (term
/// ids are dense, so their low bits index it).
pub(super) const EVAL_CLOSED: usize = 1 << 15;

/// Entries of the direct-mapped cache of closure instantiations ([`Vk::inst`]).
pub(super) const INST_CACHE: usize = 1 << 13;

/// The arguments of a wide application an evaluation or an inference keeps on the stack
/// (spec 014 FR53).
pub(super) const WIDE: usize = 64;

#[inline(always)]
fn open_slot(e: ExprId, env: EnvId, sub: Sub) -> usize {
    let h = mix2(u64::from(e.0) | (u64::from(sub.0) << 32), u64::from(env.0));
    (h as usize) & (EVAL_OPEN - 1)
}

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// The value of the term `e` in `env`, with universe substitution `sub`. The lookups
    /// are inlined; a miss calls [`Vk::eval_slow`], so the fast paths pay no frame.
    #[inline(always)]
    pub(super) fn eval(&mut self, e: ExprId, env: EnvId, sub: Sub) -> R<V> {
        let n = self.ex(e);
        self.eval_node(e, &n, env, sub)
    }

    /// [`Vk::eval`] of term `e`, whose node `n` the caller has read.
    #[inline(always)]
    pub(super) fn eval_node(&mut self, e: ExprId, n: &ExprNode, env: EnvId, sub: Sub) -> R<V> {
        if n.kind() == ExprKind::BVar {
            return self.env_get(env, n.raw_a());
        }
        let env = if n.is_closed() { EnvId::EMPTY } else { env };
        stat!(self.evals);
        stat!(self.evals_by_kind[(n.kind() as usize).min(15)]);
        let slot = if env == EnvId::EMPTY {
            let slot = (e.0 as usize) & (EVAL_CLOSED - 1);
            let c = self.eval_closed[slot];
            if c.0 == e.0 && c.1 == sub.0 {
                return Ok(V::of_field(c.2));
            }
            slot
        } else {
            let slot = open_slot(e, env, sub);
            let c = self.eval_open[slot];
            if c.0 == e.0 && c.1 == env.0 && c.2 == sub.0 {
                return Ok(V::of_field(c.3));
            }
            slot
        };
        self.eval_slow(e, n, env, sub, slot)
    }

    /// A miss of [`Vk::eval_node`]: `n` is the node of `e`, already read, and `slot` its entry's
    /// in the cache it missed (`eval_closed`'s for a closed term, `eval_open`'s otherwise).
    #[inline(never)]
    fn eval_slow(&mut self, e: ExprId, n: &ExprNode, env: EnvId, sub: Sub, slot: usize) -> R<V> {
        if env == EnvId::EMPTY
            && let Some(&v) = self.eval_memo.get(&(e.0, env.0, sub.0))
        {
            self.eval_closed[slot] = (e.0, sub.0, v.0);
            self.dirty[super::D_EVAL_CLOSED].mark(slot, EVAL_CLOSED);
            self.log(super::region::Undo::EvalClosed(slot as u32));
            return Ok(v);
        }
        stat!(self.eval_misses);
        stat!(self.misses_by_kind[(n.kind() as usize).min(15)]);
        self.guard()?;
        let v = self.eval_miss(e, n, env, sub)?;
        if env == EnvId::EMPTY {
            self.eval_memo.insert((e.0, env.0, sub.0), v);
            self.log(super::region::Undo::EvalMemo((e.0, env.0, sub.0)));
            self.eval_closed[slot] = (e.0, sub.0, v.0);
            self.dirty[super::D_EVAL_CLOSED].mark(slot, EVAL_CLOSED);
            self.log(super::region::Undo::EvalClosed(slot as u32));
        } else {
            self.eval_open[slot] = (e.0, env.0, sub.0, v.0);
            self.dirty[super::D_EVAL_OPEN].mark(slot, EVAL_OPEN);
            self.log(super::region::Undo::EvalOpen(slot as u32));
        }
        Ok(v)
    }

    /// [`Vk::eval_miss`] of an application with more arguments than the fixed spine.
    #[cold]
    #[inline(never)]
    fn eval_app_wide(&mut self, e: ExprId, env: EnvId, sub: Sub) -> R<V> {
        // spec 014 FR53: on the stack up to `WIDE` arguments (a vector grown from empty and one
        // for the values cost five allocations an application).
        let mut args: SmallVec<[ExprId; WIDE]> = SmallVec::new();
        let mut f = e;
        loop {
            let fnode = self.ex(f);
            if fnode.kind() != ExprKind::App {
                break;
            }
            args.push(fnode.app_arg());
            f = fnode.app_fn();
        }
        // spec 014 DEC-21: a lazy value keeps the application; `whnf` makes the jump
        // ([`Vk::cases_unfold`]).
        if !self.lazy
            && let Shape::Const(c, _) = self.ex(f).shape()
            && let Some(v) = self.cases_jump(c, &args, env, sub)?
        {
            return Ok(v);
        }
        let fv = self.eval(f, env, sub)?;
        let mut vs: SmallVec<[V; WIDE]> = SmallVec::with_capacity(args.len());
        for &a in args.iter().rev() {
            vs.push(self.eval(a, env, sub)?);
        }
        self.apply_head(fv, &vs)
    }

    /// spec 014 FR45: `c a₀ …` (`rargs`: the arguments, the last first) for a definition `c` of
    /// the shape of a `casesOn` ([`super::CasesShape`]) whose major premise evaluates to a
    /// constructor application, when that constructor's rule selects its minor premise
    /// ([`Vk::rule_selects`]): that minor premise alone is evaluated, applied to the
    /// constructor's fields and the arguments past `c`'s lambdas, which is what unfolding `c` and
    /// the recursor's rule make of the application. A jump table: the `toCtorIdx` of a type of
    /// 352 constructors evaluated and bound all 352 minor premises at each reduction, twice.
    /// `None`: `c`'s application is evaluated as any other.
    fn cases_jump(&mut self, c: NameId, rargs: &[ExprId], env: EnvId, sub: Sub) -> R<Option<V>> {
        let Some((arity, rec, major_at)) = self.cases_shape(c)? else {
            return Ok(None);
        };
        let n = rargs.len();
        if n < arity as usize {
            return Ok(None);
        }
        let arg = |i: u32| rargs[n - 1 - i as usize];
        let major = self.eval(arg(major_at), env, sub)?;
        let Some((minor_at, params)) = self.cases_minor(c, rec, major) else {
            return Ok(None);
        };
        let minor = self.eval(arg(minor_at), env, sub)?;
        let mut rest: smallvec::SmallVec<[V; 16]> = smallvec::SmallVec::new();
        rest.extend_from_slice(&self.spine_of(major)[params as usize..]);
        for i in arity..n as u32 {
            rest.push(self.eval(arg(i), env, sub)?);
        }
        Ok(Some(self.apply(minor, &rest)?))
    }

    /// spec 014 FR45: for a definition `c` of the shape of a `casesOn` ([`super::CasesShape`])
    /// over the recursor `rec`, and the value `major` of its major premise: the argument of `c`
    /// that is the minor premise of `major`'s constructor and the number of the constructor's
    /// parameters (its fields follow them in `major`), when `major` is a constructor application
    /// of the recursor's type whose rule selects its minor premise ([`Vk::rule_selects`]).
    pub(super) fn cases_minor(&mut self, c: NameId, rec: NameId, major: V) -> Option<(u32, u32)> {
        let (ctor, _, k) = self.const_head(major)?;
        let (Some(ConstantInfo::Ctor(cv)), Some(ConstantInfo::Rec(r))) =
            (self.decl(ctor), self.decl(rec))
        else {
            return None;
        };
        if k != cv.num_params + cv.num_fields || self.major_induct(r) != Some(cv.induct) {
            return None;
        }
        let ri = self.rule_index(r, ctor)?;
        if r.rules[ri].nfields != cv.num_fields || !self.rule_selects(r, ri) {
            return None;
        }
        match self.cases_shapes.get(&c) {
            Some(Some(s)) => Some((s.minors[ri], cv.num_params)),
            _ => None,
        }
    }

    /// The lambdas, recursor and major premise's argument of a definition of the shape of a
    /// `casesOn` ([`super::CasesShape`]), found once a session.
    pub(super) fn cases_shape(&mut self, c: NameId) -> R<Option<(u32, NameId, u32)>> {
        let s = match self.cases_shapes.get(&c) {
            Some(s) => s.as_ref(),
            None => {
                let s = self.cases_shape_of(c)?;
                self.cases_shapes.insert(c, s);
                self.cases_shapes[&c].as_ref()
            }
        };
        Ok(s.map(|s| (s.arity, s.rec, s.major)))
    }

    /// [`Vk::cases_shape`], read from the definition's value.
    fn cases_shape_of(&mut self, c: NameId) -> R<Option<super::CasesShape>> {
        self.ensure_const(c)?;
        let Some(ConstantInfo::Defn(d)) = self.decl(c) else {
            return Ok(None);
        };
        let mut e = if L::LOADS {
            self.def_value(c, d.value)?
        } else {
            d.value
        };
        let mut arity = 0u32;
        while let Shape::Lam(_, b) = self.ex(e).shape() {
            arity += 1;
            e = b;
        }
        let mut args: Vec<ExprId> = Vec::new();
        while let Shape::App(f, a) = self.ex(e).shape() {
            args.push(a);
            e = f;
        }
        args.reverse();
        let Shape::Const(rec, _) = self.ex(e).shape() else {
            return Ok(None);
        };
        self.ensure_const(rec)?;
        let Some(ConstantInfo::Rec(r)) = self.decl(rec) else {
            return Ok(None);
        };
        let before_minors = (r.num_params + r.num_motives) as usize;
        let minors_end = before_minors + r.num_minors as usize;
        if args.len() != minors_end + r.num_indices as usize + 1 {
            return Ok(None);
        }
        // The argument of `c` each of the recursor's arguments is.
        let mut at: Vec<u32> = Vec::with_capacity(args.len());
        for &a in &args {
            match self.ex(a).shape() {
                Shape::BVar(i) if i < arity => at.push(arity - 1 - i),
                _ => return Ok(None),
            }
        }
        Ok(Some(super::CasesShape {
            arity,
            rec,
            major: at[args.len() - 1],
            minors: at[before_minors..minors_end].to_vec(),
        }))
    }

    /// Whether rule `ri` of `r` selects its minor premise: its right-hand side is
    /// `fun params motives minors fields => minor fields`, the minor premise of its constructor
    /// applied to the constructor's fields in order (no induction hypothesis), once a session.
    fn rule_selects(&mut self, r: &RecursorVal, ri: usize) -> bool {
        if let Some(&s) = self.rule_selects.get(&(r.cval.name, ri as u32)) {
            return s;
        }
        let rule = &r.rules[ri];
        let (nmin, nf) = (r.num_minors, rule.nfields);
        let binders = r.num_params + r.num_motives + nmin + nf;
        let mut e = rule.rhs;
        let mut lams = 0;
        while lams < binders
            && let Shape::Lam(_, b) = self.ex(e).shape()
        {
            lams += 1;
            e = b;
        }
        let mut fields: Vec<ExprId> = Vec::new();
        while let Shape::App(f, a) = self.ex(e).shape() {
            fields.push(a);
            e = f;
        }
        fields.reverse();
        let selects = lams == binders
            && (ri as u32) < nmin
            && matches!(self.ex(e).shape(), Shape::BVar(i) if i == nf + nmin - 1 - ri as u32)
            && fields.len() == nf as usize
            && fields.iter().enumerate().all(
                |(j, &x)| matches!(self.ex(x).shape(), Shape::BVar(i) if i == nf - 1 - j as u32),
            );
        self.rule_selects.insert((r.cval.name, ri as u32), selects);
        selects
    }

    fn eval_miss(&mut self, e: ExprId, n: &ExprNode, env: EnvId, sub: Sub) -> R<V> {
        Ok(match n.shape() {
            Shape::BVar(i) => self.env_get(env, i)?,
            Shape::Sort(l) => {
                let l = self.subst_level(sub, l);
                self.mk_sort(l)
            }
            Shape::Const(c, ls) => {
                self.ensure_const(c)?;
                let ls = self.subst_levels(sub, ls);
                self.mk_const(c, ls)
            }
            Shape::App(..) => {
                // Spines up to `SPINE` arguments in fixed arrays (no bookkeeping per push).
                const SPINE: usize = 16;
                let mut args = [ExprId(0); SPINE];
                // `n` is `e`'s node: the walk reads only the nodes below it.
                args[0] = n.app_arg();
                let mut k = 1;
                let mut f = n.app_fn();
                loop {
                    let fnode = self.ex(f);
                    if fnode.kind() != ExprKind::App {
                        break;
                    }
                    if k == SPINE {
                        return self.eval_app_wide(e, env, sub);
                    }
                    args[k] = fnode.app_arg();
                    k += 1;
                    f = fnode.app_fn();
                }
                let fv = self.eval(f, env, sub)?;
                let mut vs = [V::of_field(0); SPINE];
                for i in 0..k {
                    vs[i] = self.eval(args[k - 1 - i], env, sub)?;
                }
                self.apply_head(fv, &vs[..k])?
            }
            Shape::Lam(..) => {
                let env = self.trim_node(env, e, n);
                let open = self.env_open(env);
                self.intern(Node::new(Tag::Lam, open, e.0, env.0, sub.0, 0))
            }
            Shape::Pi(t, _) => {
                let d = self.eval(t, env, sub)?;
                let env = self.trim_node(env, e, n);
                let open = self.open(d) || self.env_open(env);
                self.intern(Node::new(Tag::Pi, open, e.0, env.0, sub.0, d.0))
            }
            Shape::Let(..) if self.lazy => {
                // spec 014 DEC-21: a `let` stays one, reduced in weak head normal form.
                let env = self.trim_node(env, e, n);
                let open = self.env_open(env);
                self.intern(Node::new(Tag::Let, open, e.0, env.0, sub.0, 0))
            }
            Shape::Let(_, val) => {
                let body = self.st.let_body(e);
                let v = self.eval(val, env, sub)?;
                let env2 = self.push(env, v);
                self.eval(body, env2, sub)?
            }
            Shape::NatSmall(v) => self.mk_nat_small(v),
            Shape::NatBig(id) => {
                let v = self.st.nat(id).clone();
                self.mk_nat(&v)
            }
            Shape::Str(s) => {
                // A string of a theorem value decoded into the overlay is already there.
                let s = if s.0 & LOCAL_BIT != 0 {
                    s
                } else {
                    self.st.intern_str(self.base.str(s))
                };
                self.mk_str(s)
            }
            Shape::MData(_, x) => self.eval(x, env, sub)?,
            Shape::Proj(i, x) => {
                let s = self.st.proj_struct(e);
                self.ensure_const(s)?;
                let xv = self.eval(x, env, sub)?;
                if self.lazy {
                    // spec 014 DEC-21: a projection stays one, reduced in weak head normal form.
                    self.mk_proj(s, i, xv)
                } else {
                    self.proj(s, i, xv)
                }
            }
            Shape::FVar(_) => return reject("unexpected free variable in a declaration"),
            Shape::MVar(_) => {
                return reject("kernel type checker does not support meta variables");
            }
        })
    }

    /// [`Vk::apply`] for the value of an application's head: a neutral head (most often a
    /// constant) makes the application at once, without the call.
    #[inline(always)]
    fn apply_head(&mut self, f: V, args: &[V]) -> R<V> {
        match self.node(f).tag {
            Tag::Const | Tag::FVar | Tag::Proj | Tag::App => Ok(self.mk_apps(f, args)),
            // spec 014 DEC-21: a lazy value keeps a redex with all its arguments.
            Tag::Lam | Tag::Let if self.lazy => Ok(self.mk_apps(f, args)),
            _ => self.apply(f, args),
        }
    }

    /// `f a₁ … aₙ`: beta reduction for closures, a longer spine for neutral values.
    pub(super) fn apply(&mut self, mut f: V, args: &[V]) -> R<V> {
        let mut i = 0;
        while i < args.len() {
            let n = self.node(f);
            match n.tag {
                Tag::Lam => {
                    // Bind the lambdas of the closure's term at once and evaluate only the
                    // innermost body.
                    let (sub, env) = (Sub(n.c), EnvId::of_field(n.b));
                    let mut body = ExprId(n.a);
                    let from = i;
                    loop {
                        let b = self.ex(body);
                        if b.kind() != ExprKind::Lam || i >= args.len() {
                            break;
                        }
                        i += 1;
                        body = b.binder_body();
                    }
                    let env = self.push_all(env, &args[from..i]);
                    // Beta reduction is where a runaway evaluation spends itself.
                    self.count_step()?;
                    f = self.eval(body, env, sub)?;
                }
                Tag::Const | Tag::FVar | Tag::Proj | Tag::App => {
                    return Ok(self.mk_apps(f, &args[i..]));
                }
                // spec 014 DEC-21: a `let` at the head reduces in weak head normal form.
                Tag::Let => {
                    f = self.zeta(f)?;
                }
                _ => return reject("function expected"),
            }
        }
        Ok(f)
    }

    /// The closure of a `Lam`, `Pi` or `PiTyped` value applied to `x`: its body's value (for
    /// `PiTyped`, the type of the lambda's body). The cache lookup is inlined; a miss calls
    /// [`Vk::inst_miss`].
    #[inline(always)]
    pub(super) fn inst(&mut self, clo: V, x: V) -> R<V> {
        stat!(self.insts);
        let slot = (mix2(u64::from(clo.0), u64::from(x.0)) as usize) & (INST_CACHE - 1);
        let c = self.inst_cache[slot];
        if c.0 == clo.0 && c.1 == x.0 {
            stat!(self.inst_hits);
            return Ok(V::of_field(c.2));
        }
        self.inst_miss(clo, x, slot)
    }

    #[inline(never)]
    fn inst_miss(&mut self, clo: V, x: V, slot: usize) -> R<V> {
        let n = self.node(clo);
        if n.tag == Tag::PiTyped
            && let Some(&t) = self.pi_typed_ty.get(&clo.0)
        {
            // The lambda's body was checked under a free variable for its binder and its
            // type mentions no free variable: the type for every argument.
            self.inst_cache[slot] = (clo.0, x.0, t.0);
            self.dirty[super::D_INST].mark(slot, INST_CACHE);
            self.log(super::region::Undo::Inst(slot as u32));
            return Ok(t);
        }
        let env = self.push(EnvId::of_field(n.b), x);
        let body = self.ex(ExprId(n.a)).binder_body();
        let r = match n.tag {
            // spec 014 DEC-21: the type of the body's lazy value.
            Tag::PiTyped if self.lazy => {
                let b = self.eval(body, env, Sub(n.c))?;
                self.type_of(b)?
            }
            Tag::PiTyped => self.infer(body, env, Sub(n.c), true)?,
            _ => self.eval(body, env, Sub(n.c))?,
        };
        self.inst_cache[slot] = (clo.0, x.0, r.0);
        self.dirty[super::D_INST].mark(slot, INST_CACHE);
        self.log(super::region::Undo::Inst(slot as u32));
        Ok(r)
    }

    /// The domain of a `Lam`, `Pi` or `PiTyped` value.
    pub(super) fn dom(&mut self, clo: V) -> R<V> {
        let n = self.node(clo);
        match n.tag {
            Tag::Pi | Tag::PiTyped => Ok(V::of_field(n.d)),
            _ => {
                let t = self.ex(ExprId(n.a)).binder_type();
                self.eval(t, EnvId::of_field(n.b), Sub(n.c))
            }
        }
    }

    /// Whether the body of a closure reads its bound variable.
    pub(super) fn uses_arg(&mut self, clo: V) -> bool {
        let n = self.node(clo);
        let body = self.ex(ExprId(n.a)).binder_body();
        let bn = self.ex(body);
        self.reads_binder(body, &bn)
    }

    /// Whether `body` (node `bn`), the body of a binder, reads that binder's variable.
    #[inline]
    pub(super) fn reads_binder(&mut self, body: ExprId, bn: &ExprNode) -> bool {
        if let Some(m) = bn.support_mask() {
            return m & 1 != 0;
        }
        match bn.loose_bvar_range() {
            0 => false,
            1 => true,
            _ => self.support(body) & 1 != 0,
        }
    }

    /// The projection `s.i` of `x`: the field when `x` is a constructor application
    /// (Lean's `reduce_proj_core`).
    pub(super) fn proj(&mut self, s: NameId, i: u32, x: V) -> V {
        if let Some(f) = self.proj_field(s, i, x) {
            return f;
        }
        self.mk_proj(s, i, x)
    }

    /// The projection `s.i` of `x`, unreduced: a lazy value's (spec 014 DEC-21), or one whose
    /// structure is no constructor application.
    pub(super) fn mk_proj(&mut self, s: NameId, i: u32, x: V) -> V {
        let open = self.open(x);
        self.intern(Node::new(Tag::Proj, open, s.0, i, x.0, 0))
    }

    /// spec 014 DEC-21: the body of the `let` value `v` with its variable bound to the value
    /// (zeta reduction).
    pub(super) fn zeta(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        debug_assert_eq!(n.tag, Tag::Let);
        let (e, env, sub) = (ExprId(n.a), EnvId::of_field(n.b), Sub(n.c));
        let Shape::Let(_, val) = self.ex(e).shape() else {
            unreachable!("a let value holds a let term")
        };
        let body = self.st.let_body(e);
        let x = self.eval(val, env, sub)?;
        let env2 = self.push(env, x);
        // Not a step, as an eager evaluation's `let` is none (beta reduction is).
        self.eval(body, env2, sub)
    }

    /// Field `i` of `x` if `x` is an application of a constructor of `s`.
    pub(super) fn proj_field(&self, s: NameId, i: u32, x: V) -> Option<V> {
        if let Some((c, _, k)) = self.const_head(x)
            && let Some(ConstantInfo::Ctor(cv)) = self.decl(c)
            && cv.induct == s
            // In `usize`: an export's projection index can be near `u32::MAX` (spec 014 FR20).
            && (cv.num_params as usize) + (i as usize) < k as usize
        {
            let args = self.args(x);
            return Some(args[cv.num_params as usize + i as usize]);
        }
        None
    }
}
