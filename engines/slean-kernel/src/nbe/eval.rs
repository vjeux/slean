//! Evaluation: terms in an environment of values become values (beta and zeta reduction,
//! universe substitution), and values are applied to values.

use slean_term::decl::*;
use slean_term::*;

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
        let env = if n.loose_bvar_range() == 0 {
            EnvId::EMPTY
        } else {
            env
        };
        stat!(self.evals);
        stat!(self.evals_by_kind[(n.kind() as usize).min(15)]);
        if env == EnvId::EMPTY {
            let slot = (e.0 as usize) & (EVAL_CLOSED - 1);
            let c = self.eval_closed[slot];
            if c.0 == e.0 && c.1 == sub.0 {
                return Ok(V(c.2));
            }
        } else {
            let slot = open_slot(e, env, sub);
            let c = self.eval_open[slot];
            if c.0 == e.0 && c.1 == env.0 && c.2 == sub.0 {
                return Ok(V(c.3));
            }
        }
        self.eval_slow(e, n, env, sub)
    }

    /// A miss of [`Vk::eval_node`]: `n` is the node of `e`, already read.
    #[inline(never)]
    fn eval_slow(&mut self, e: ExprId, n: &ExprNode, env: EnvId, sub: Sub) -> R<V> {
        if env == EnvId::EMPTY
            && let Some(&v) = self.eval_memo.get(&(e.0, env.0, sub.0))
        {
            let slot = (e.0 as usize) & (EVAL_CLOSED - 1);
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
            let slot = (e.0 as usize) & (EVAL_CLOSED - 1);
            self.eval_closed[slot] = (e.0, sub.0, v.0);
            self.dirty[super::D_EVAL_CLOSED].mark(slot, EVAL_CLOSED);
            self.log(super::region::Undo::EvalClosed(slot as u32));
        } else {
            let slot = open_slot(e, env, sub);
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
        let mut args: Vec<ExprId> = Vec::new();
        let mut f = e;
        loop {
            let fnode = self.ex(f);
            if fnode.kind() != ExprKind::App {
                break;
            }
            args.push(fnode.app_arg());
            f = fnode.app_fn();
        }
        let fv = self.eval(f, env, sub)?;
        let mut vs: Vec<V> = Vec::with_capacity(args.len());
        for &a in args.iter().rev() {
            vs.push(self.eval(a, env, sub)?);
        }
        self.apply_head(fv, &vs)
    }

    fn eval_miss(&mut self, e: ExprId, n: &ExprNode, env: EnvId, sub: Sub) -> R<V> {
        Ok(match n.view() {
            ExprView::BVar(i) => self.env_get(env, i)?,
            ExprView::Sort(l) => {
                let l = self.subst_level(sub, l);
                self.mk_sort(l)
            }
            ExprView::Const(c, ls) => {
                self.ensure_const(c)?;
                let ls = self.subst_levels(sub, ls);
                self.mk_const(c, ls)
            }
            ExprView::App(..) => {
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
                let mut vs = [V(0); SPINE];
                for i in 0..k {
                    vs[i] = self.eval(args[k - 1 - i], env, sub)?;
                }
                self.apply_head(fv, &vs[..k])?
            }
            ExprView::Lam(..) => {
                let env = self.trim(env, e);
                let open = self.env_open(env);
                self.intern(Node::new(Tag::Lam, open, e.0, env.0, sub.0, 0))
            }
            ExprView::Pi(_, t, _, _) => {
                let d = self.eval(t, env, sub)?;
                let env = self.trim(env, e);
                let open = self.open(d) || self.env_open(env);
                self.intern(Node::new(Tag::Pi, open, e.0, env.0, sub.0, d.0))
            }
            ExprView::Let(_, _, val, body, _) => {
                let v = self.eval(val, env, sub)?;
                let env2 = self.push(env, v);
                self.eval(body, env2, sub)?
            }
            ExprView::NatSmall(v) => self.mk_nat_small(v),
            ExprView::NatBig(id) => {
                let v = self.st.nat(id).clone();
                self.mk_nat(&v)
            }
            ExprView::Str(s) => {
                // A string of a theorem value decoded into the overlay is already there.
                let s = if s.0 & LOCAL_BIT != 0 {
                    s
                } else {
                    self.st.intern_str(self.base.str(s))
                };
                self.mk_str(s)
            }
            ExprView::ByteArray(b) => {
                let b = if b.0 & LOCAL_BIT != 0 {
                    b
                } else {
                    self.st.intern_bytes(self.base.bytes(b))
                };
                self.mk_bytes(b)
            }
            ExprView::MData(_, x) => self.eval(x, env, sub)?,
            ExprView::Proj(s, i, x) => {
                self.ensure_const(s)?;
                let xv = self.eval(x, env, sub)?;
                self.proj(s, i, xv)
            }
            ExprView::FVar(_) => return reject("unexpected free variable in a declaration"),
            ExprView::MVar(_) => {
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
                    let (sub, mut env) = (Sub(n.c), EnvId(n.b));
                    let mut body = ExprId(n.a);
                    loop {
                        let b = self.ex(body);
                        if b.kind() != ExprKind::Lam || i >= args.len() {
                            break;
                        }
                        env = self.push(env, args[i]);
                        i += 1;
                        body = b.binder_body();
                    }
                    // Beta reduction is where a runaway evaluation spends itself.
                    self.count_step()?;
                    f = self.eval(body, env, sub)?;
                }
                Tag::Const | Tag::FVar | Tag::Proj | Tag::App => {
                    return Ok(self.mk_apps(f, &args[i..]));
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
            return Ok(V(c.2));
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
        let env = self.push(EnvId(n.b), x);
        let body = self.ex(ExprId(n.a)).binder_body();
        let r = match n.tag {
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
            Tag::Pi | Tag::PiTyped => Ok(V(n.d)),
            _ => {
                let t = self.ex(ExprId(n.a)).binder_type();
                self.eval(t, EnvId(n.b), Sub(n.c))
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
        let open = self.open(x);
        self.intern(Node::new(Tag::Proj, open, s.0, i, x.0, 0))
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
