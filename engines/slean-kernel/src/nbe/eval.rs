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
    #[allow(clippy::indexing_slicing)] // slots are hashes masked to the table's size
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
    #[allow(clippy::indexing_slicing)] // slots are hashes masked to the table's size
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
        let fv = self.eval(f, env, sub)?;
        let mut vs: SmallVec<[V; WIDE]> = SmallVec::with_capacity(args.len());
        for &a in args.iter().rev() {
            vs.push(self.eval(a, env, sub)?);
        }
        Ok(self.mk_apps(fv, &vs))
    }

    #[allow(clippy::indexing_slicing)] // at most `SPINE` arguments, counted by the walk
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
                // spec 014 DEC-21: every application is a value, whatever its head: beta and zeta
                // reduction happen in weak head normal form, and a head that is no function is the
                // check's `funExpected`, with the application's term.
                self.mk_apps(fv, &vs[..k])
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
            Shape::Let(..) => {
                // spec 014 DEC-21: a `let` stays one, reduced in weak head normal form.
                let env = self.trim_node(env, e, n);
                let open = self.env_open(env);
                self.intern(Node::new(Tag::Let, open, e.0, env.0, sub.0, 0))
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
            Shape::MData(_, x) => {
                let v = self.eval(x, env, sub)?;
                self.under_metadata(v)
            }
            Shape::Proj(i, x) => {
                let s = self.st.proj_struct(e);
                self.ensure_const(s)?;
                let xv = self.eval(x, env, sub)?;
                // spec 014 DEC-21: a projection stays one, reduced in weak head normal form.
                self.mk_proj(s, i, xv)
            }
            Shape::FVar(_) => return reject("unexpected free variable in a declaration"),
            Shape::MVar(_) => {
                return reject("kernel type checker does not support meta variables");
            }
        })
    }

    /// The value of a term whose value without its metadata is `v`: `v`, but for `eagerReduce`
    /// (spec 014 FR84). Lean's kernel sees `eagerReduce _ _` in an argument as it is written
    /// (`is_eager_reduce`): metadata around it, or around its constant, hides it. Values hold no
    /// metadata, so the constant under metadata is marked, a value of its own that means the same.
    fn under_metadata(&mut self, v: V) -> V {
        match self.const_head(v) {
            Some((c, ls, _)) if c == self.names.eager_reduce => {
                let h = self.intern(Node::new(Tag::Const, false, c.0, ls.0, HIDDEN, 0));
                let args = self.args(v);
                self.mk_apps(h, &args)
            }
            _ => v,
        }
    }

    /// `f a₁ … aₙ`: beta reduction for closures, a longer spine for neutral values.
    #[allow(clippy::indexing_slicing)] // `from <= i <= args.len()`, counted by the walk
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
                Tag::Let | Tag::LetTyped => {
                    f = self.zeta(f)?;
                }
                _ => return reject("function expected"),
            }
        }
        Ok(f)
    }

    /// The closure of a `Lam`, `Pi` or `PiTyped` value applied to `x`: its body's value (for
    /// `PiTyped`, the type under it with `x` in its variable's place). The cache lookup is inlined; a
    /// miss calls [`Vk::inst_miss`].
    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // slots are hashes masked to the table's size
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
    #[allow(clippy::indexing_slicing)] // slots are hashes masked to the table's size
    fn inst_miss(&mut self, clo: V, x: V, slot: usize) -> R<V> {
        let n = self.node(clo);
        let r = if n.tag == Tag::PiTyped {
            let mut b = super::bind::Bound::default();
            b.bind(V::of_field(n.b), x);
            self.replace(V::of_field(n.c), &mut b)?
        } else {
            let env = self.push(EnvId::of_field(n.b), x);
            let body = self.ex(ExprId(n.a)).binder_body();
            self.eval(body, env, Sub(n.c))?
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
        if n.tag == Tag::PiTyped {
            return !V::of_field(n.b).is_none();
        }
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
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn zeta(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        if n.tag == Tag::LetTyped {
            let x = V::of_field(n.b);
            let val = self.lctx[self.node(x).a as usize].val;
            let mut b = super::bind::Bound::default();
            b.bind(x, val);
            return self.replace(V::of_field(n.c), &mut b);
        }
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
            return self
                .args(x)
                .get(cv.num_params as usize + i as usize)
                .copied();
        }
        None
    }
}
