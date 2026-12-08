//! Evaluation: terms in an environment of values become values (beta and zeta reduction,
//! universe substitution), and values are applied to values.

use slean_term::decl::*;
use slean_term::*;

use super::Vk;
use super::value::*;
use crate::tc::{R, reject};

impl Vk<'_> {
    /// The value of the term `e` in `env`, with universe substitution `sub`.
    #[inline]
    pub(super) fn eval(&mut self, e: ExprId, env: EnvId, sub: Sub) -> R<V> {
        let n = self.ex(e);
        if n.kind() == ExprKind::BVar {
            return self.env_get(env, n.raw_a());
        }
        let env = if n.loose_bvar_range() == 0 {
            EnvId::EMPTY
        } else {
            env
        };
        if let Some(&v) = self.eval_memo.get(&(e.0, env.0, sub.0)) {
            self.stats.evals += 1;
            return Ok(v);
        }
        self.stats.evals += 1;
        self.stats.eval_misses += 1;
        self.guard()?;
        let v = self.eval_miss(e, n, env, sub)?;
        self.eval_memo.insert((e.0, env.0, sub.0), v);
        Ok(v)
    }

    fn eval_miss(&mut self, e: ExprId, n: &ExprNode, env: EnvId, sub: Sub) -> R<V> {
        Ok(match n.view() {
            ExprView::BVar(i) => self.env_get(env, i)?,
            ExprView::Sort(l) => {
                let l = self.subst_level(sub, l);
                self.mk_sort(l)
            }
            ExprView::Const(c, ls) => {
                let ls = self.subst_levels(sub, ls);
                self.mk_const(c, ls)
            }
            ExprView::App(..) => {
                let mut args: smallvec::SmallVec<[ExprId; 16]> = smallvec::SmallVec::new();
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
                let mut vs: smallvec::SmallVec<[V; 16]> = smallvec::SmallVec::new();
                for &a in args.iter().rev() {
                    vs.push(self.eval(a, env, sub)?);
                }
                self.apply(fv, &vs)?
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
                let v = self.base.nat(id).clone();
                self.mk_nat(&v)
            }
            ExprView::Str(s) => {
                let s = self.st.intern_str(self.base.str(s));
                self.mk_str(s)
            }
            ExprView::MData(_, x) => self.eval(x, env, sub)?,
            ExprView::Proj(s, i, x) => {
                let xv = self.eval(x, env, sub)?;
                self.proj(s, i, xv)
            }
            ExprView::FVar(_) => return reject("unexpected free variable in a declaration"),
            ExprView::MVar(_) => {
                return reject("kernel type checker does not support meta variables");
            }
        })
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
    /// `PiTyped`, the type of the lambda's body).
    pub(super) fn inst(&mut self, clo: V, x: V) -> R<V> {
        let n = self.node(clo);
        let env = self.push(EnvId(n.b), x);
        let body = self.ex(ExprId(n.a)).binder_body();
        match n.tag {
            Tag::PiTyped => self.infer(body, env, Sub(n.c), true),
            _ => self.eval(body, env, Sub(n.c)),
        }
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
    pub(super) fn uses_arg(&self, clo: V) -> bool {
        let n = self.node(clo);
        let body = self.ex(ExprId(n.a)).binder_body();
        self.ex(body).loose_bvar_range() > 0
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
            && cv.num_params + i < k
        {
            let args = self.args(x);
            return Some(args[(cv.num_params + i) as usize]);
        }
        None
    }
}
