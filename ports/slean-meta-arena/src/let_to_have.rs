//! `letToHave` (Lean v4.36.0's `src/Lean/Meta/LetToHave.lean`, Copyright (c) 2025 Lean FRO, LLC, Apache 2.0): a
//! `let` becomes a `have` where the rest of the term type-checks without the variable's value, for both forms of a
//! term (spec 027 FR66).

use crate::error::Throw;
use crate::form::{MetaForm, Traced, Values};
use crate::typing::is_prop;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_term::BinderInfo;
use slean_term::form::{Form, View};

/// `visit e`: `e` transformed, and how many `let`s became `have`s. The caller has `Meta` note what is zeta-delta
/// reduced (`withTrackingZetaDelta`), at transparency `all`, in `withInferTypeConfig`.
pub fn let_to_have<M: MetaForm>(m: &mut M, e: M::Expr) -> Result<(M::Expr, usize), M::Error> {
    let mut l = LetToHave::<M> {
        count: 0,
        results: FxHashMap::default(),
        lets: Vec::new(),
    };
    let r = l.visit(m, e)?;
    Ok((r.expr, l.count))
}

/// `hasDepLet e`: whether a `let` that isn't a `have` is in `e`.
pub fn has_dep_let<F: Form>(f: &F, e: F::Expr) -> bool {
    let (mut seen, mut todo) = (FxHashSet::default(), vec![e]);
    while let Some(e) = todo.pop() {
        match f.view(e) {
            View::Let(_, _, _, _, false) => return true,
            v if seen.insert(e) => todo.extend(v.subterms().into_iter().flatten()),
            _ => {}
        }
    }
    false
}

/// `canSkip e maxDepth`: nothing to do in `e`, and quick to see.
fn can_skip<F: Form>(f: &F, e: F::Expr, max_depth: u32) -> bool {
    !f.has_fvar(e) && !f.has_expr_mvar(e) && f.depth_at_most(e, max_depth) && !has_dep_let(f, e)
}

/// `Result`: a transformed term, and its type if it has been worked out.
struct Res<M: MetaForm> {
    expr: M::Expr,
    ty: Option<M::Expr>,
}

impl<M: MetaForm> Clone for Res<M> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<M: MetaForm> Copy for Res<M> {}

impl<M: MetaForm> Res<M> {
    fn untyped(expr: M::Expr) -> Self {
        Res { expr, ty: None }
    }
}

type Done<M> = Result<Res<M>, <M as Values>::Error>;

/// A binder of a telescope that's open: its name, its type, a `let`'s or a `have`'s value with whether it is a
/// `have`, its info.
type Binder<M> = (
    <M as Form>::Name,
    <M as Form>::Expr,
    Option<(<M as Form>::Expr, bool)>,
    BinderInfo,
);

struct LetToHave<M: MetaForm> {
    /// `State.count`: the `let`s that became `have`s.
    count: usize,
    /// `State.results`
    results: FxHashMap<M::Structural, Res<M>>,
    /// `Context.letFVars`: the variables of the `let`s around that aren't `have`s.
    lets: Vec<M::FVar>,
}

impl<M: MetaForm> LetToHave<M> {
    /// `Context.check`: whether everything is type-checked, which it is under a `let`.
    fn check(&self) -> bool {
        !self.lets.is_empty()
    }

    /// `r.type`
    fn type_of(&mut self, m: &mut M, r: Res<M>) -> Result<M::Expr, M::Error> {
        if let Some(ty) = r.ty {
            return Ok(ty);
        }
        let ty = m.infer_type(r.expr)?;
        let r = Res { ty: Some(ty), ..r };
        self.results.insert(m.structural(r.expr), r);
        Ok(ty)
    }

    /// `checkCache e f`
    fn cached(
        &mut self,
        m: &mut M,
        e: M::Expr,
        f: impl FnOnce(&mut Self, &mut M) -> Done<M>,
    ) -> Done<M> {
        let key = m.structural(e);
        if let Some(&r) = self.results.get(&key) {
            return Ok(r);
        }
        let r = if can_skip(m, e, 2) {
            Res::untyped(e)
        } else {
            f(self, m)?
        };
        self.results.insert(key, r);
        Ok(r)
    }

    /// `visitDepExpr e`: each `let` variable that `e` can unfold, itself or through the types of its variables, counts
    /// as unfolded.
    fn visit_dep_expr(&mut self, m: &mut M, e: M::Expr) -> Result<(), M::Error> {
        let (mut visited, mut todo) = (FxHashSet::default(), vec![e]);
        while let Some(e) = todo.pop() {
            let e = m.instantiate_mvars(e);
            for x in m.free_vars(e) {
                if visited.insert(x) {
                    if m.is_let_var(x)? {
                        m.add_zeta_delta(x);
                    }
                    let x = m.mk(View::FVar(x));
                    todo.push(m.infer_type(x)?);
                }
            }
        }
        Ok(())
    }

    /// `checkMVar mvar args`: what a delayed assignment gives the `let` variables of its pending metavariable.
    fn check_mvar(&mut self, m: &mut M, mvar: M::Expr, args: &[M::Expr]) -> Result<(), M::Error> {
        let Some((vars, pending)) = m.delayed_assignment(mvar) else {
            return Ok(());
        };
        if vars.len() > args.len() {
            // (Not a valid one: no `let` around becomes a `have`.)
            self.lets.iter().for_each(|&x| m.add_zeta_delta(x));
            return Ok(());
        }
        let lets = m.lets_among(pending, &vars)?;
        for (_, &arg) in lets.into_iter().zip(args).filter(|(is_let, _)| *is_let) {
            self.visit_dep_expr(m, arg)?;
        }
        Ok(())
    }

    /// `visit e`
    fn visit(&mut self, m: &mut M, e: M::Expr) -> Done<M> {
        let check = self.check();
        m.trace_node(Traced::LetToHaveVisit { check, e }, |m| self.node(m, e))
    }

    fn node(&mut self, m: &mut M, e: M::Expr) -> Done<M> {
        match m.view(e) {
            View::Const(..) if !self.check() => Ok(Res::untyped(e)),
            View::MVar(_) => {
                let ty = Some(m.infer_type(e)?);
                if self.check() {
                    self.check_mvar(m, e, &[])?;
                }
                Ok(Res { expr: e, ty })
            }
            // `inferType` gives what Lean's `visit` does, or throws its exception.
            View::BVar(_)
            | View::FVar(_)
            | View::Sort(_)
            | View::Const(..)
            | View::Nat(_)
            | View::Str(_) => {
                let ty = Some(m.infer_type(e)?);
                Ok(Res { expr: e, ty })
            }
            View::App(..) => self.cached(m, e, |l, m| l.visit_app_args(m, e)),
            View::Pi(..) => self.cached(m, e, |l, m| l.visit_forall(m, e)),
            View::Lam(..) | View::Let(..) => self.cached(m, e, |l, m| l.visit_lambda_let(m, e)),
            View::MData(k, x) => {
                let r = self.visit(m, x)?;
                let expr = m.update(e, View::MData(k, r.expr));
                Ok(Res { expr, ..r })
            }
            View::Proj(n, i, x) => self.cached(m, e, |l, m| {
                let x = l.visit(m, x)?;
                l.visit_proj(m, e, n, i, x)
            }),
        }
    }

    /// `ensureType r`
    fn ensure_type(&mut self, m: &mut M, r: Res<M>) -> Done<M> {
        if !self.check() {
            return Ok(r);
        }
        let ty = self.type_of(m, r)?;
        if let View::Sort(_) = m.view(ty) {
            return Ok(Res { ty: Some(ty), ..r });
        }
        let sort = m.whnf(ty)?;
        let View::Sort(_) = m.view(sort) else {
            return Err(m.throw(Throw::TypeExpected(r.expr)));
        };
        let r = Res {
            ty: Some(sort),
            ..r
        };
        self.results.insert(m.structural(r.expr), r);
        Ok(r)
    }

    /// `visitType e`
    fn visit_type(&mut self, m: &mut M, e: M::Expr) -> Done<M> {
        let r = self.visit(m, e)?;
        self.ensure_type(m, r)
    }

    /// `visitApp e f a`
    fn visit_app(&mut self, m: &mut M, e: M::Expr, f: Res<M>, a: Res<M>) -> Done<M> {
        let expr = m.update(e, View::App(f.expr, a.expr));
        if !self.check() {
            return Ok(Res::untyped(expr));
        }
        let mut f_ty = self.type_of(m, f)?;
        if !matches!(m.view(f_ty), View::Pi(..)) {
            f_ty = m.whnf(f_ty)?;
        }
        let View::Pi(_, d, b, _) = m.view(f_ty) else {
            return Err(m.throw(Throw::FunctionExpected(expr)));
        };
        let a_ty = self.type_of(m, a)?;
        if !m.is_def_eq(d, a_ty)? {
            return Err(m.throw(Throw::AppTypeMismatch(f.expr, a.expr)));
        }
        let ty = Some(m.instantiate_rev(b, &[a.expr]));
        Ok(Res { expr, ty })
    }

    /// `visitAppArgs e`
    fn visit_app_args(&mut self, m: &mut M, e: M::Expr) -> Done<M> {
        if self.check() {
            let (f, args) = m.spine(e);
            if let View::MVar(_) = m.view(f) {
                self.check_mvar(m, f, &args)?;
            }
        }
        self.app_prefix(m, e)
    }

    /// `visitAppArgs`' `go`, and `go'` where nothing is type-checked: only `go` keeps what each prefix gives.
    fn app_prefix(&mut self, m: &mut M, e: M::Expr) -> Done<M> {
        let View::App(f, a) = m.view(e) else {
            return self.visit(m, e);
        };
        let f = if self.check() {
            self.cached(m, f, |l, m| l.app_prefix(m, f))?
        } else {
            self.app_prefix(m, f)?
        };
        let a = self.visit(m, a)?;
        self.visit_app(m, e, f, a)
    }

    /// `visitForall e`
    fn visit_forall(&mut self, m: &mut M, e: M::Expr) -> Done<M> {
        if can_skip(m, e, 5) {
            return Ok(Res::untyped(e));
        }
        m.with_instances(None, |m| self.forall_telescope(m, e))
    }

    /// `visitForall`'s `go` and `finalize`
    fn forall_telescope(&mut self, m: &mut M, mut e: M::Expr) -> Done<M> {
        let (mut vars, mut doms) = (Vec::new(), Vec::new());
        let body = loop {
            if !m.has_loose_bvars(e)
                && let Some(&r) = self.results.get(&m.structural(e))
            {
                break r;
            }
            let View::Pi(n, t, b, info) = m.view(e) else {
                let body = m.instantiate_rev(e, &vars);
                break self.visit(m, body)?;
            };
            let t = m.instantiate_rev(t, &vars);
            let t = self.visit_type(m, t)?;
            let x = m.declare(n, t.expr, None, info);
            vars.push(m.mk(View::FVar(x)));
            doms.push((n, t, info));
            e = b;
        };
        let mut expr = m.abstract_vars(body.expr, &vars);
        for (i, &(n, t, info)) in doms.iter().enumerate().rev() {
            let t = m.abstract_vars(t.expr, &vars[..i]);
            expr = m.mk(View::Pi(n, t, expr, info));
        }
        if !self.check() {
            return Ok(Res::untyped(expr));
        }
        let body = self.ensure_type(m, body)?;
        let mut u = self.level_of(m, body)?;
        for &(_, t, _) in doms.iter().rev() {
            let v = self.level_of(m, t)?;
            u = m.mk_level_imax(v, u);
        }
        let ty = Some(m.mk(View::Sort(u)));
        Ok(Res { expr, ty })
    }

    /// `(← r.type).sortLevel!`, of what `ensureType` gave.
    fn level_of(&mut self, m: &mut M, r: Res<M>) -> Result<M::Level, M::Error> {
        let ty = self.type_of(m, r)?;
        match m.view(ty) {
            View::Sort(u) => Ok(u),
            _ => unreachable!("a type's type is a sort"),
        }
    }

    /// `visitLambdaLet e`
    fn visit_lambda_let(&mut self, m: &mut M, e: M::Expr) -> Done<M> {
        if can_skip(m, e, 5) {
            return Ok(Res::untyped(e));
        }
        let (insts, around) = (m.local_instances(), self.lets.len());
        let r = m.with_instances(None, |m| self.lambda_let_telescope(m, e, &insts));
        self.lets.truncate(around);
        r
    }

    /// `visitLambdaLet`'s `go`, `insts` the local instances around it.
    fn lambda_let_telescope(&mut self, m: &mut M, mut e: M::Expr, insts: &M::Instances) -> Done<M> {
        let (mut vars, mut binders) = (Vec::new(), Vec::new());
        loop {
            let (n, t, v, b, info) = match m.view(e) {
                View::Lam(n, t, b, info) => (n, t, None, b, info),
                View::Let(n, t, v, b, have) => (n, t, Some((v, have)), b, BinderInfo::Default),
                _ => break,
            };
            let t = m.instantiate_rev(t, &vars);
            let t = self.visit_type(m, t)?;
            let mut value = None;
            if let Some((v, have)) = v {
                let v = m.instantiate_rev(v, &vars);
                let v = self.visit(m, v)?;
                if self.check() {
                    m.with_instances(Some(insts), |m| self.check_value(m, t.expr, v))?;
                }
                value = Some((v.expr, have));
            }
            let x = m.declare(n, t.expr, value, info);
            if let Some((_, false)) = value {
                self.lets.push(x);
            }
            vars.push(m.mk(View::FVar(x)));
            binders.push((n, t.expr, value, info));
            e = b;
        }
        let body = m.instantiate_rev(e, &vars);
        let body = self.visit(m, body)?;
        self.finalize(m, &vars, &binders, body)
    }

    /// A `let`'s value `v` has the type `t`.
    fn check_value(&mut self, m: &mut M, t: M::Expr, v: Res<M>) -> Result<(), M::Error> {
        let v_ty = self.type_of(m, v)?;
        if m.is_def_eq(t, v_ty)? {
            Ok(())
        } else {
            Err(m.throw(Throw::InvalidLet(v.expr, v_ty, t)))
        }
    }

    /// `visitLambdaLet`'s `finalize`: the telescope put together again, with a `have` for each `let` whose variable
    /// nothing unfolded.
    fn finalize(
        &mut self,
        m: &mut M,
        vars: &[M::Expr],
        binders: &[Binder<M>],
        body: Res<M>,
    ) -> Done<M> {
        m.trace(Traced::LetToHaveFinalize {
            vars,
            body: body.expr,
            ty: body.ty,
        })?;
        let mut expr = m.abstract_vars(body.expr, vars);
        let mut ty = body.ty.map(|ty| m.abstract_vars(ty, vars));
        for (i, &(n, t, value, info)) in binders.iter().enumerate().rev() {
            let t = m.abstract_vars(t, &vars[..i]);
            let Some((v, have)) = value else {
                expr = m.mk(View::Lam(n, t, expr, info));
                ty = ty.map(|ty| m.mk(View::Pi(n, t, ty, info)));
                continue;
            };
            let v = m.abstract_vars(v, &vars[..i]);
            let unfolded = matches!(m.view(vars[i]), View::FVar(x) if m.zeta_delta(x));
            self.count += usize::from(!have && !unfolded);
            let have = have || !unfolded;
            expr = m.mk(View::Let(n, t, v, expr, have));
            ty = ty.map(|ty| {
                if m.has_loose_bvar(ty, 0) {
                    m.mk(View::Let(n, t, v, ty, have))
                } else {
                    m.lower_loose_bvars(ty, 1, 1)
                }
            });
        }
        Ok(Res { expr, ty })
    }

    /// `visitProj e structName idx struct`
    fn visit_proj(
        &mut self,
        m: &mut M,
        e: M::Expr,
        name: M::Name,
        idx: M::Index,
        x: Res<M>,
    ) -> Done<M> {
        let expr = m.update(e, View::Proj(name, idx, x.expr));
        if !self.check() {
            return Ok(Res::untyped(expr));
        }
        let ty = self.type_of(m, x)?;
        let ty = m.whnf(ty)?;
        let prop = is_prop(m, ty)?;
        let Some(field) = field_type(m, name, idx, x.expr, ty, prop)? else {
            return Err(m.throw(Throw::InvalidProjection(expr, ty)));
        };
        let ty = Some(m.cleanup_annotations(field));
        Ok(Res { expr, ty })
    }
}

/// The type of the field `idx` of `x`, whose type `ty` is `name`'s; `None` where there is no such field, or where `x` is
/// a proof (`prop`) and a field up to it isn't one.
fn field_type<M: MetaForm>(
    m: &mut M,
    name: M::Name,
    idx: M::Index,
    x: M::Expr,
    ty: M::Expr,
    prop: bool,
) -> Result<Option<M::Expr>, M::Error> {
    let (f, args) = m.spine(ty);
    let View::Const(c, us) = m.view(f) else {
        return Ok(None);
    };
    let Some(s) = m.structure(c)? else {
        return Ok(None);
    };
    if c != name || s.params + s.indices != args.len() {
        return Ok(None);
    }
    let ctor = m.mk(View::Const(s.ctor, us));
    let ctor = m.mk_apps(ctor, &args[..s.params]);
    let mut ctor_ty = m.infer_type(ctor)?;
    // The fields before the one looked at, and how many of them are in `ctor_ty` already.
    let (mut fields, mut done) = (Vec::new(), 0);
    loop {
        if !matches!(m.view(ctor_ty), View::Pi(..)) {
            ctor_ty = m.instantiate_rev(ctor_ty, &fields[done..]);
            ctor_ty = m.whnf(ctor_ty)?;
            done = fields.len();
        }
        let View::Pi(_, d, b, _) = m.view(ctor_ty) else {
            return Ok(None);
        };
        let d = m.instantiate_rev(d, &fields[done..]);
        if prop && !is_prop(m, d)? {
            return Ok(None);
        }
        let i = m.mk_index(fields.len() as u32);
        if i == idx {
            return Ok(Some(d));
        }
        fields.push(m.mk(View::Proj(name, i, x)));
        ctor_ty = b;
    }
}
