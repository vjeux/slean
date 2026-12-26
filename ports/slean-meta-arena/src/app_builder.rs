//! `Lean/Meta/AppBuilder.lean` (Lean v4.36.0, Copyright (c) 2019 Microsoft Corporation, Apache 2.0): a constant's
//! application with what its type leaves open filled in (`mkAppM`, `mkAppOptM`), and proofs of an equation from others
//! (`mkEqTrans`, `mkCongrArg` and so on). Once, on the engine's terms: what Lean's code calls by these names asks the
//! engine (spec 027 FR66).

use crate::ctor::constructor_app_whnf;
use crate::error::{Throw, panics, throw};
use crate::funinfo::default_whnf;
use crate::infer::infer_type;
use crate::simp_arith::{match_app_meta, match_app_pure};
use crate::terms::{app_args, is_app_of, is_app_of_arity, mk_const, name};
use crate::trace::{self, Class, Piece};
use crate::typing::get_level;
use crate::{ArenaCtx, Checker, MVarKind, R, Transparency, inst};
use slean_base::name;
use slean_base::names::NameLit;
use slean_term::decl::ConstantInfo;
use slean_term::{
    BinderInfo, ExprId, ExprView, LevelId, NameId, Natural, Terms as _, TermsMut as _,
};

/// `e.eq?`
pub(crate) fn eq_q<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> Option<(ExprId, ExprId, ExprId)> {
    let a = app_args(chk, e, name!("Eq"), 3)?;
    Some((a[0], a[1], a[2]))
}

/// `e.arrow?`: a non-dependent function type's domain and codomain.
pub(crate) fn arrow_q<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> Option<(ExprId, ExprId)> {
    match chk.st.expr_view(e) {
        ExprView::Pi(_, d, b, _) if !chk.has_loose_bvar(b, 0) => {
            Some((d, chk.lower_loose_bvars(b, 1, 1)))
        }
        _ => None,
    }
}

/// `infer h`: its type, reduced at default transparency.
pub(crate) fn infer<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId) -> R<ExprId> {
    let ty = infer_type(chk, h)?;
    default_whnf(chk, ty)
}

/// `throwAppBuilderException op`, with what's wrong and with which term, and the term's type (`hasTypeMsg`).
fn refuse<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    op: &'static str,
    wrong: &'static str,
    e: ExprId,
    ty: Option<ExprId>,
) -> R<T> {
    let ty = ty.map(|ty| ("\nhas type", ty));
    throw(chk, Throw::AppBuilder(op, (wrong, e), ty))
}

/// The equation `ty` that `h` proves, for `op`.
fn equation<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    op: &'static str,
    h: ExprId,
    ty: ExprId,
) -> R<(ExprId, ExprId, ExprId)> {
    match eq_q(chk, ty) {
        Some(eq) => Ok(eq),
        None => refuse(chk, op, "equality proof expected", h, Some(ty)),
    }
}

/// The heterogeneous equation `ty` that `h` proves, for `op`: `α`, `a`, `β`, `b`.
fn heterogeneous<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    op: &'static str,
    h: ExprId,
    ty: ExprId,
) -> R<[ExprId; 4]> {
    match app_args(chk, ty, name!("HEq"), 4) {
        Some(a) => Ok([a[0], a[1], a[2], a[3]]),
        None => {
            let wrong = "heterogeneous equality proof expected";
            refuse(chk, op, wrong, h, Some(ty))
        }
    }
}

/// The constant `c` at the universe of the type `ty`, applied.
fn at<C: ArenaCtx>(chk: &mut Checker<'_, C>, c: NameLit, ty: ExprId, args: &[ExprId]) -> R<ExprId> {
    let u = get_level(chk, ty)?;
    let c = mk_const(chk, c, &[u]);
    Ok(chk.st.mk_apps(c, args))
}

/// `mkId e`
pub fn mk_id<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let ty = infer_type(chk, e)?;
    mk_expected_type_hint(chk, e, ty)
}

/// `mkExpectedTypeHint e ty`
pub fn mk_expected_type_hint<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    ty: ExprId,
) -> R<ExprId> {
    at(chk, name!("id"), ty, &[ty, e])
}

/// `mkExpectedPropHint h p`
pub(crate) fn mk_expected_prop_hint<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    h: ExprId,
    p: ExprId,
) -> ExprId {
    let id = mk_const(chk, name!("id"), &[LevelId::ZERO]);
    chk.st.mk_apps(id, &[p, h])
}

/// `mkEq a b`
pub fn mk_eq<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<ExprId> {
    let ty = infer_type(chk, a)?;
    at(chk, name!("Eq"), ty, &[ty, a, b])
}

/// `mkHEq a b`
pub fn mk_heq<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<ExprId> {
    let (alpha, beta) = (infer_type(chk, a)?, infer_type(chk, b)?);
    at(chk, name!("HEq"), alpha, &[alpha, a, beta, b])
}

/// `mkEqHEq a b`
pub fn mk_eq_heq<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<ExprId> {
    let (alpha, beta) = (infer_type(chk, a)?, infer_type(chk, b)?);
    let u = get_level(chk, alpha)?;
    let (c, args) = match crate::defeq::is_def_eq(chk, alpha, beta)? {
        true => (name!("Eq"), vec![alpha, a, b]),
        false => (name!("HEq"), vec![alpha, a, beta, b]),
    };
    let c = mk_const(chk, c, &[u]);
    Ok(chk.st.mk_apps(c, &args))
}

/// `mkEqRefl a`
pub fn mk_eq_refl<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId) -> R<ExprId> {
    let ty = infer_type(chk, a)?;
    at(chk, name!("Eq.refl"), ty, &[ty, a])
}

/// `mkHEqRefl a`
pub fn mk_heq_refl<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId) -> R<ExprId> {
    let ty = infer_type(chk, a)?;
    at(chk, name!("HEq.refl"), ty, &[ty, a])
}

/// `mkAbsurd e hp hnp`
pub fn mk_absurd<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    hp: ExprId,
    hnp: ExprId,
) -> R<ExprId> {
    let p = infer_type(chk, hp)?;
    at(chk, name!("absurd"), e, &[p, e, hp, hnp])
}

/// `mkFalseElim e h`
pub fn mk_false_elim<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, h: ExprId) -> R<ExprId> {
    at(chk, name!("False.elim"), e, &[e, h])
}

/// `mkEqSymm h`
pub fn mk_eq_symm<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId) -> R<ExprId> {
    if is_app_of(chk, h, name!("Eq.refl")) {
        return Ok(h);
    }
    let ty = infer(chk, h)?;
    let (alpha, a, b) = equation(chk, "Eq.symm", h, ty)?;
    at(chk, name!("Eq.symm"), alpha, &[alpha, a, b, h])
}

/// `mkEqTrans h₁ h₂`
pub fn mk_eq_trans<C: ArenaCtx>(chk: &mut Checker<'_, C>, h1: ExprId, h2: ExprId) -> R<ExprId> {
    if is_app_of(chk, h1, name!("Eq.refl")) {
        return Ok(h2);
    }
    if is_app_of(chk, h2, name!("Eq.refl")) {
        return Ok(h1);
    }
    let (t1, t2) = (infer(chk, h1)?, infer(chk, h2)?);
    let (alpha, a, b) = equation(chk, "Eq.trans", h1, t1)?;
    let (_, _, c) = equation(chk, "Eq.trans", h2, t2)?;
    at(chk, name!("Eq.trans"), alpha, &[alpha, a, b, c, h1, h2])
}

/// `mkHEqSymm h`
pub fn mk_heq_symm<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId) -> R<ExprId> {
    if is_app_of(chk, h, name!("HEq.refl")) {
        return Ok(h);
    }
    let ty = infer(chk, h)?;
    let [alpha, a, beta, b] = heterogeneous(chk, "HEq.symm", h, ty)?;
    at(chk, name!("HEq.symm"), alpha, &[alpha, beta, a, b, h])
}

/// `mkHEqTrans h₁ h₂`
pub fn mk_heq_trans<C: ArenaCtx>(chk: &mut Checker<'_, C>, h1: ExprId, h2: ExprId) -> R<ExprId> {
    if is_app_of(chk, h1, name!("HEq.refl")) {
        return Ok(h2);
    }
    if is_app_of(chk, h2, name!("HEq.refl")) {
        return Ok(h1);
    }
    let (t1, t2) = (infer(chk, h1)?, infer(chk, h2)?);
    let [alpha, a, beta, b] = heterogeneous(chk, "HEq.trans", h1, t1)?;
    let [_, _, gamma, c] = heterogeneous(chk, "HEq.trans", h2, t2)?;
    let args = [alpha, beta, gamma, a, b, c, h1, h2];
    at(chk, name!("HEq.trans"), alpha, &args)
}

/// `mkEqOfHEq h check`
pub fn mk_eq_of_heq<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId, check: bool) -> R<ExprId> {
    let ty = infer(chk, h)?;
    let Some(x) = app_args(chk, ty, name!("HEq"), 4) else {
        let wrong = "heterogeneous equality proof expected";
        return refuse(chk, "eq_of_heq", wrong, h, None);
    };
    let (alpha, a, beta, b) = (x[0], x[1], x[2], x[3]);
    if check && !crate::defeq::is_def_eq(chk, alpha, beta)? {
        let types = "heterogeneous equality types are not definitionally equal";
        let other = Some(("\nis not definitionally equal to", beta));
        return throw(chk, Throw::AppBuilder("eq_of_heq", (types, alpha), other));
    }
    at(chk, name!("eq_of_heq"), alpha, &[alpha, a, b, h])
}

/// `mkHEqOfEq h`
pub fn mk_heq_of_eq<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId) -> R<ExprId> {
    let ty = infer(chk, h)?;
    let Some((alpha, a, b)) = eq_q(chk, ty) else {
        return refuse(chk, "heq_of_eq", "equality proof expected", h, None);
    };
    at(chk, name!("heq_of_eq"), alpha, &[alpha, a, b, h])
}

/// `isRefl? e`: `@Eq.refl α a`'s `a`.
pub(crate) fn is_refl_q<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<ExprId> {
    Some(app_args(chk, e, name!("Eq.refl"), 2)?[1])
}

/// `congrArg? e`: `@congrArg α β a b f h`'s `(α, f, h)`, or `congrFun`'s as one.
fn congr_arg_q<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> Option<(ExprId, ExprId, ExprId)> {
    if let Some(a) = app_args(chk, e, name!("congrArg"), 6) {
        return Some((a[0], a[4], a[5]));
    }
    let a = app_args(chk, e, name!("congrFun"), 6)?;
    // `.forallE `x α (β.beta #[.bvar 0]) .default`
    let bv0 = chk.st.mk_bvar(0);
    let body = crate::beta_rev(chk, a[1], &[bv0], false);
    let x = name(chk, name!("x"));
    let alpha = chk.st.mk_pi(x, a[0], body, BinderInfo::Default);
    // `.lam `f α' (.app (.bvar 0) a) .default`
    let app = chk.st.mk_app(bv0, a[5]);
    let f = name(chk, name!("f"));
    let f = chk.st.mk_lam(f, alpha, app, BinderInfo::Default);
    Some((alpha, f, a[4]))
}

/// `mkCongrArg f h`
pub fn mk_congr_arg<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId, h: ExprId) -> R<ExprId> {
    chk.ctx.charge_heartbeats(crate::beats::CONGR);
    if let Some(a) = is_refl_q(chk, h) {
        let fa = chk.st.mk_app(f, a);
        return mk_eq_refl(chk, fa);
    }
    if let Some((alpha, f1, h1)) = congr_arg_q(chk, h) {
        // `.lam `x α (f.beta #[f₁.beta #[.bvar 0]]) .default`
        let bv0 = chk.st.mk_bvar(0);
        let inner = crate::beta_rev(chk, f1, &[bv0], false);
        let body = crate::beta_rev(chk, f, &[inner], false);
        let x = name(chk, name!("x"));
        let f = chk.st.mk_lam(x, alpha, body, BinderInfo::Default);
        return mk_congr_arg(chk, f, h1);
    }
    let (ht, ft) = (infer(chk, h)?, infer(chk, f)?);
    let Some((alpha, beta)) = arrow_q(chk, ft) else {
        return refuse(chk, "congrArg", NOT_A_FUNCTION, f, Some(ft));
    };
    let (_, a, b) = equation(chk, "congrArg", h, ht)?;
    let (u, v) = (get_level(chk, alpha)?, get_level(chk, beta)?);
    let c = mk_const(chk, name!("congrArg"), &[u, v]);
    Ok(chk.st.mk_apps(c, &[alpha, beta, a, b, f, h]))
}

/// What `mkCongrArg` and `mkCongr` say of a term that isn't a function, or a dependent one.
const NOT_A_FUNCTION: &str = "non-dependent function expected";

/// `mkCongrFun h a`
pub fn mk_congr_fun<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId, a: ExprId) -> R<ExprId> {
    chk.ctx.charge_heartbeats(crate::beats::CONGR);
    if let Some(f) = is_refl_q(chk, h) {
        let fa = chk.st.mk_app(f, a);
        return mk_eq_refl(chk, fa);
    }
    if let Some((alpha, f1, h1)) = congr_arg_q(chk, h) {
        // `.lam `x α (f₁.beta #[.bvar 0, a]) .default`
        let bv0 = chk.st.mk_bvar(0);
        let body = crate::beta_rev(chk, f1, &[bv0, a], false);
        let x = name(chk, name!("x"));
        let f = chk.st.mk_lam(x, alpha, body, BinderInfo::Default);
        return mk_congr_arg(chk, f, h1);
    }
    let ht = infer(chk, h)?;
    let (rho, f, g) = equation(chk, "congrFun", h, ht)?;
    let rho = default_whnf(chk, rho)?;
    let ExprView::Pi(n, alpha, b, _) = chk.st.expr_view(rho) else {
        let wrong = "equality proof between functions expected";
        return refuse(chk, "congrFun", wrong, h, Some(ht));
    };
    let beta = chk.st.mk_lam(n, alpha, b, BinderInfo::Default);
    let u = get_level(chk, alpha)?;
    let ba = chk.st.mk_app(beta, a);
    let v = get_level(chk, ba)?;
    let c = mk_const(chk, name!("congrFun"), &[u, v]);
    Ok(chk.st.mk_apps(c, &[alpha, beta, f, g, h, a]))
}

/// `mkCongr h₁ h₂`
pub fn mk_congr<C: ArenaCtx>(chk: &mut Checker<'_, C>, h1: ExprId, h2: ExprId) -> R<ExprId> {
    // `h.isAppOf ``Eq.refl`, then `h.appArg!`
    let refl_arg = |chk: &mut Checker<'_, C>, h| match chk.st.expr_view(h) {
        ExprView::App(_, a) if is_app_of(chk, h, name!("Eq.refl")) => Some(a),
        _ => None,
    };
    if let Some(f) = refl_arg(chk, h1) {
        return mk_congr_arg(chk, f, h2);
    }
    if let Some(a) = refl_arg(chk, h2) {
        return mk_congr_fun(chk, h1, a);
    }
    let (t1, t2) = (infer(chk, h1)?, infer(chk, h2)?);
    let (rho, f, g) = equation(chk, "congr", h1, t1)?;
    let (alpha, a, b) = equation(chk, "congr", h2, t2)?;
    let rho = default_whnf(chk, rho)?;
    let Some((_, beta)) = arrow_q(chk, rho) else {
        return refuse(chk, "congr", NOT_A_FUNCTION, h1, Some(t1));
    };
    let (u, v) = (get_level(chk, alpha)?, get_level(chk, beta)?);
    let c = mk_const(chk, name!("congr"), &[u, v]);
    Ok(chk.st.mk_apps(c, &[alpha, beta, f, g, a, b, h1, h2]))
}

/// `synthInstance ty`: an instance, or its exception, where the search is stuck too.
fn synth_instance<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<ExprId> {
    let found = match C::synth_instance(chk, ty) {
        Err(e) if crate::is_stuck(&e) => None,
        r => r?,
    };
    match found {
        Some(inst) => Ok(inst),
        None => throw(chk, Throw::NoInstance(ty)),
    }
}

/// What `mkAppMArgs` and `mkAppOptMAux` have so far of the application of a function.
struct Applied {
    /// `mkAppM` or `mkAppOptM`, for messages.
    op: &'static str,
    f: ExprId,
    /// The rest of its type, whose loose variables are the arguments from `from` on.
    ty: ExprId,
    from: usize,
    args: Vec<ExprId>,
    /// The arguments that are instances to be found, with their types.
    insts: Vec<(ExprId, ExprId)>,
    /// The least transparency at which an argument's type is compared, if it isn't the caller's.
    least: Option<Transparency>,
}

/// A parameter that [`Applied::parameter`] comes to.
struct Parameter {
    n: NameId,
    /// Its type, with the arguments before it.
    ty: ExprId,
    info: BinderInfo,
}

impl Applied {
    /// The next parameter, the type reduced where it isn't a `∀` as it stands (`whnfD`); none where it's none then
    /// either.
    fn parameter<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>) -> R<Option<Parameter>> {
        loop {
            if let ExprView::Pi(n, d, b, info) = chk.st.expr_view(self.ty) {
                self.ty = b;
                let ty = chk.instantiate_rev(d, &self.args[self.from..]);
                return Ok(Some(Parameter { n, ty, info }));
            }
            let ty = chk.instantiate_rev(self.ty, &self.args[self.from..]);
            let ty = default_whnf(chk, ty)?;
            if !matches!(chk.st.expr_view(ty), ExprView::Pi(..)) {
                return Ok(None);
            }
            (self.ty, self.from) = (ty, self.args.len());
        }
    }

    /// `mkFreshExprMVar`: a new metavariable is the argument for `p`, a synthetic one for an instance.
    fn hole<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, p: Parameter) {
        chk.ctx.charge_heartbeats(crate::beats::APP_HOLE);
        let instance = p.info == BinderInfo::InstImplicit;
        let kind = match instance {
            true => MVarKind::Synthetic,
            false => MVarKind::Natural,
        };
        let lctx = chk.ctx.mctx().current_lctx();
        let mctx = chk.ctx.mctx_mut();
        let m = mctx.mk_fresh_expr_mvar_in(&mut chk.st, p.ty, kind, lctx, Natural::ZERO);
        mctx.name_last_mvar(p.n);
        self.args.push(m);
        if instance {
            self.insts.push((m, p.ty));
        }
    }

    /// `x` is the argument for `p`, if it has its type.
    fn given<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, p: Parameter, x: ExprId) -> R<()> {
        let ty = infer_type(chk, x)?;
        let mut cfg = chk.ctx.config();
        if let Some(least) = self.least {
            cfg.transparency = cfg.transparency.max(least);
        }
        if !C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, p.ty, ty))? {
            let f = chk.st.mk_apps(self.f, &self.args);
            return throw(chk, Throw::AppTypeMismatch(f, x));
        }
        self.args.push(x);
        Ok(())
    }

    /// More arguments `xs` are given than the function takes.
    fn too_many<C: ArenaCtx, T>(&self, chk: &mut Checker<'_, C>, xs: &[ExprId]) -> R<T> {
        let all = chk.st.mk_apps(self.f, xs);
        throw(chk, Throw::TooManyArgs(self.op, all, xs.len()))
    }

    /// `mkAppMFinal`: the instances found, and the application.
    fn finish<C: ArenaCtx>(self, chk: &mut Checker<'_, C>) -> R<ExprId> {
        for (m, ty) in self.insts {
            let inst = synth_instance(chk, ty)?;
            chk.ctx.mctx_mut().assign(m, inst);
        }
        let e = chk.st.mk_apps(self.f, &self.args);
        let e = inst(chk, e);
        if crate::simp::has_assignable_mvar(chk, e) {
            return refuse(chk, self.op, "result contains metavariables", e, None);
        }
        Ok(e)
    }
}

/// What an application is of.
#[derive(Clone, Copy, Debug)]
pub enum Of {
    /// The constant of this name, at new universe metavariables (`mkFun`).
    Const(NameId),
    /// This term (`mkAppM'`, `mkAppOptM'`).
    Term(ExprId),
}

impl Of {
    /// `f`, or if it's `named` the constant that `f` is, whatever its levels.
    pub fn new<C: ArenaCtx>(chk: &Checker<'_, C>, f: ExprId, named: bool) -> Of {
        match chk.st.expr_view(f) {
            ExprView::Const(c, _) if named => Of::Const(c),
            _ => Of::Term(f),
        }
    }

    /// `k` one depth deeper (`withNewMCtxDepth`), given the function and its type; traced with the arguments `xs`
    /// (`withAppBuilderTrace`).
    fn start<C: ArenaCtx>(
        self,
        chk: &mut Checker<'_, C>,
        op: &'static str,
        least: Option<Transparency>,
        xs: impl Iterator<Item = Option<ExprId>>,
        k: impl FnOnce(&mut Checker<'_, C>, Applied) -> R<ExprId>,
    ) -> R<ExprId> {
        let term = match self {
            Of::Term(f) => Some((f, infer_type(chk, f)?)),
            Of::Const(_) => None,
        };
        // `withAppBuilderTrace`
        let xs = C::traces(chk, Class::AppBuilder).then(|| Piece::List(xs.collect()));
        let says = |_: &mut Checker<'_, C>, _: &R<ExprId>| {
            let f = match self {
                Of::Const(c) => Piece::Name(c),
                Of::Term(f) => Piece::Term(f),
            };
            let xs = xs.expect("the arguments of what's traced");
            Ok([Piece::Text("f: "), f, Piece::Text(", xs: "), xs])
        };
        let made = |chk: &mut Checker<'_, C>| {
            let r = crate::with_new_mctx_depth(chk, |chk| {
                let (f, ty) = match (self, term) {
                    (_, Some(term)) => term,
                    (Of::Const(c), None) => new_const(chk, c)?,
                    (Of::Term(_), None) => unreachable!("its type is inferred above"),
                };
                let to = Applied {
                    op,
                    f,
                    ty,
                    from: 0,
                    args: Vec::new(),
                    insts: Vec::new(),
                    least,
                };
                k(chk, to)
            });
            match &r {
                Ok(e) => trace::line(chk, Class::AppBuilderResult, || [Piece::Term(*e)]),
                // (`try … catch ex`)
                Err(stop) if crate::catches(stop) && C::traces(chk, Class::AppBuilderError) => {
                    let says = trace::thrown(chk, stop);
                    trace::line(chk, Class::AppBuilderError, || [says]);
                }
                Err(_) => {}
            }
            r
        };
        trace::node_after(chk, Class::AppBuilder, says, made)
    }
}

/// `mkFun c`: the constant at new universe metavariables, and its type.
fn new_const<C: ArenaCtx>(chk: &mut Checker<'_, C>, c: NameId) -> R<(ExprId, ExprId)> {
    let Some(info) = chk.find_or_load_const(c) else {
        return throw(chk, Throw::UnknownConstant(c));
    };
    let us: Vec<LevelId> = (0..info.cval().level_params.len())
        .map(|_| chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st))
        .collect();
    let us = chk.st.intern_levels(&us);
    let f = chk.st.mk_const(c, us);
    Ok((f, infer_type(chk, f)?))
}

/// `mkAppM c xs` and `mkAppM' f xs`: the explicit arguments given.
pub fn mk_app_m_of<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: Of, xs: &[ExprId]) -> R<ExprId> {
    // `withAtLeastTransparency .default (isDefEq d xType)`
    f.start(
        chk,
        "mkAppM",
        Some(Transparency::Default),
        xs.iter().map(|&x| Some(x)),
        |chk, mut to| {
            for &x in xs {
                loop {
                    let Some(p) = to.parameter(chk)? else {
                        return to.too_many(chk, xs);
                    };
                    if p.info == BinderInfo::Default {
                        to.given(chk, p, x)?;
                        break;
                    }
                    to.hole(chk, p);
                }
            }
            to.finish(chk)
        },
    )
}

/// `mkAppOptM c xs` and `mkAppOptM' f xs`: each argument given, or left open.
pub fn mk_app_opt_m_of<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: Of,
    xs: &[Option<ExprId>],
) -> R<ExprId> {
    f.start(chk, "mkAppOptM", None, xs.iter().copied(), |chk, mut to| {
        for x in xs {
            let Some(p) = to.parameter(chk)? else {
                let given: Vec<ExprId> = xs.iter().copied().flatten().collect();
                return to.too_many(chk, &given);
            };
            match *x {
                Some(x) => to.given(chk, p, x)?,
                None => to.hole(chk, p),
            }
        }
        // (Lean looks for one parameter more before it's done.)
        to.parameter(chk)?;
        to.finish(chk)
    })
}

/// `mkAppM c xs`
pub(crate) fn mk_app_m<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    c: NameLit,
    xs: &[ExprId],
) -> R<ExprId> {
    let c = name(chk, c);
    mk_app_m_of(chk, Of::Const(c), xs)
}

/// `mkEqNDRec motive h₁ h₂`
pub fn mk_eq_nd_rec<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    motive: ExprId,
    h1: ExprId,
    h2: ExprId,
) -> R<ExprId> {
    if is_app_of(chk, h2, name!("Eq.refl")) {
        return Ok(h1);
    }
    let ty = infer(chk, h2)?;
    let eq = equation(chk, "Eq.ndrec", h2, ty)?;
    let c = (name!("Eq.ndrec"), "Eq.ndrec");
    rec_of(chk, c, eq, motive, 1, [h1, h2])
}

/// `mkEqRec motive h₁ h₂`
pub fn mk_eq_rec<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    motive: ExprId,
    h1: ExprId,
    h2: ExprId,
) -> R<ExprId> {
    if is_app_of(chk, h2, name!("Eq.refl")) {
        return Ok(h1);
    }
    let ty = infer(chk, h2)?;
    let Some(eq) = eq_q(chk, ty) else {
        return refuse(chk, "Eq.rec", "equality proof expected", h2, None);
    };
    let c = (name!("Eq.rec"), "Eq.rec");
    rec_of(chk, c, eq, motive, 2, [h1, h2])
}

/// `@c α a motive h₁ b h₂`, the motive a function of `arity` arguments to a sort; `op`, `c` in the exception's words.
fn rec_of<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    (c, op): (NameLit, &'static str),
    (alpha, a, b): (ExprId, ExprId, ExprId),
    motive: ExprId,
    arity: usize,
    [h1, h2]: [ExprId; 2],
) -> R<ExprId> {
    let u2 = get_level(chk, alpha)?;
    let mut to = infer(chk, motive)?;
    for _ in 0..arity {
        if let ExprView::Pi(_, _, b, _) = chk.st.expr_view(to) {
            to = b;
        } else {
            return refuse(chk, op, "invalid motive", motive, None);
        }
    }
    let ExprView::Sort(u1) = chk.st.expr_view(to) else {
        return refuse(chk, op, "invalid motive", motive, None);
    };
    let c = mk_const(chk, c, &[u1, u2]);
    Ok(chk.st.mk_apps(c, &[alpha, a, motive, h1, b, h2]))
}

/// `mkEqMPCore α β h a`
pub fn mk_eq_mp_core<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    alpha: ExprId,
    beta: ExprId,
    h: ExprId,
    a: ExprId,
) -> R<ExprId> {
    at(chk, name!("Eq.mp"), alpha, &[alpha, beta, h, a])
}

/// `mkEqMP h a`
pub fn mk_eq_mp<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId, a: ExprId) -> R<ExprId> {
    let ty = infer(chk, h)?;
    let (_, alpha, beta) = equation(chk, "Eq.mp", h, ty)?;
    mk_eq_mp_core(chk, alpha, beta, h, a)
}

/// `mkNoConfusion target h`, for an equation `h` between two constructors' applications.
pub fn mk_no_confusion<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    target: ExprId,
    h: ExprId,
) -> R<ExprId> {
    let ty = infer_type(chk, h)?;
    let ty = chk.whnf(ty)?;
    let Some((alpha, a, b)) = eq_q(chk, ty) else {
        return refuse(chk, "noConfusion", "equality expected", h, Some(ty));
    };
    let alpha = default_whnf(chk, alpha)?;
    let (head, params) = chk.spine(alpha);
    // `matchConstInduct`
    let induct = |chk: &mut Checker<'_, C>| match chk.st.expr_view(head) {
        ExprView::Const(c, us) => {
            let info = chk.find_or_load_const(c);
            matches!(info.as_deref(), Some(ConstantInfo::Induct(_))).then_some((c, us))
        }
        _ => None,
    };
    let Some((induct, us)) = induct(chk) else {
        return refuse(chk, "noConfusion", "inductive type expected", alpha, None);
    };
    let u = get_level(chk, target)?;
    let sides = match constructor_app_whnf(chk, a)? {
        Some(x) => constructor_app_whnf(chk, b)?.map(|y| (x, y)),
        None => None,
    };
    let Some(((c1, xs), (c2, ys))) = sides else {
        return throw(chk, Throw::NoConstructors(a, b));
    };
    if c1.idx != c2.idx {
        let ctor_idx = chk.st.mk_name_str(induct, "ctorIdx");
        let of_nat = name(chk, name!("noConfusion_of_Nat"));
        if [ctor_idx, of_nat]
            .iter()
            .any(|&c| chk.find_or_load_const(c).is_none())
        {
            return throw(chk, Throw::MissingNoConfusion(ctor_idx, true));
        }
        let ctor_idx = chk.st.mk_const(ctor_idx, us);
        let ctor_idx = chk.st.mk_apps(ctor_idx, &params);
        let v = get_level(chk, alpha)?;
        let of_nat = mk_const(chk, name!("noConfusion_of_Nat"), &[v]);
        let absurd = chk.st.mk_apps(of_nat, &[alpha, ctor_idx, a, b, h]);
        let c = mk_const(chk, name!("False.elim"), &[u]);
        return Ok(chk.st.mk_apps(c, &[target, absurd]));
    }
    if c1.fields == 0 {
        // `fun P => P`
        let p = name(chk, name!("P"));
        let p = crate::fresh_local(chk, p, target, BinderInfo::Default, None);
        return crate::mk_binding::mk_lambda_fvars(chk, &[p], p, false);
    }
    // The constructor's own `noConfusion`.
    let params = &params[..params.len().min(c1.params)];
    let of = chk.st.mk_name_str(c1.name, "noConfusion");
    let Some(info) = chk.find_or_load_const(of) else {
        return throw(chk, Throw::MissingNoConfusion(of, false));
    };
    let us: Vec<LevelId> = std::iter::once(u)
        .chain(chk.st.levels(us).iter().copied())
        .collect();
    let us = chk.st.intern_levels(&us);
    let of = chk.st.mk_const(of, us);
    let fields = |xs: &[ExprId]| xs[c1.params.min(xs.len())..].to_vec();
    let fields = [fields(&xs), fields(&ys)].concat();
    let args = [params, &[target], &fields].concat();
    let mut e = chk.st.mk_apps(of, &args);
    // It wants an equation of each index that the constructor doesn't fix, before `h` and the continuation.
    let (mut arity, mut ty) = (0, info.cval().ty);
    while let ExprView::Pi(_, _, b, _) = chk.st.expr_view(ty) {
        (arity, ty) = (arity + 1, b);
    }
    let Some(indices) = usize::checked_sub(arity, args.len() + 2) else {
        let report = "PANIC at Lean.Meta.mkNoConfusion Lean.Meta.AppBuilder:511:10: assertion violation: arity ≥ xs.size + fields1.size + fields2.size + 3\n          ";
        return panics(chk, report);
    };
    for _ in 0..indices {
        let eq = next_domain(chk, e)?;
        let eq = chk.whnf(eq)?;
        let refl = if let Some(x) = app_args(chk, eq, name!("HEq"), 4) {
            mk_heq_refl(chk, x[1])?
        } else if let Some((_, i, _)) = eq_q(chk, eq) {
            mk_eq_refl(chk, i)?
        } else {
            let ty = infer_type(chk, e)?;
            return throw(chk, Throw::UnexpectedEquality(eq, ty));
        };
        e = chk.st.mk_app(e, refl);
    }
    let eq = next_domain(chk, e)?;
    let h = match is_app_of_arity(chk, eq, name!("HEq"), 4) {
        true => mk_heq_of_eq(chk, h)?,
        false => h,
    };
    Ok(chk.st.mk_app(e, h))
}

/// `(← whnfForall (← inferType e)).bindingDomain!`
fn next_domain<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let ty = infer_type(chk, e)?;
    let ty = chk.whnf(ty)?;
    match chk.st.expr_view(ty) {
        ExprView::Pi(_, d, _, _) => Ok(d),
        _ => crate::decline("mkNoConfusion: a noConfusion with too few arguments"),
    }
}

/// `mkDecide p`
pub fn mk_decide<C: ArenaCtx>(chk: &mut Checker<'_, C>, p: ExprId) -> R<ExprId> {
    let c = name(chk, name!("Decidable.decide"));
    mk_app_opt_m_of(chk, Of::Const(c), &[Some(p), None])
}

/// `mkDecideProof p`
pub fn mk_decide_proof<C: ArenaCtx>(chk: &mut Checker<'_, C>, p: ExprId) -> R<ExprId> {
    let decide = mk_decide(chk, p)?;
    let yes = mk_const(chk, name!("Bool.true"), &[]);
    let eq = mk_eq(chk, decide, yes)?;
    let h = mk_eq_refl(chk, yes)?;
    let h = mk_expected_prop_hint(chk, h, eq);
    mk_app_m(chk, name!("of_decide_eq_true"), &[h])
}

/// `mkOfEqFalse h`
pub fn mk_of_eq_false<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId) -> R<ExprId> {
    match match_app_meta(chk, h, name!("eq_false"), 2) {
        Some(a) => Ok(a[1]),
        None => mk_app_m(chk, name!("of_eq_false"), &[h]),
    }
}

/// `mkOfEqTrue h`
pub fn mk_of_eq_true<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId) -> R<ExprId> {
    match match_app_meta(chk, h, name!("eq_true"), 2) {
        Some(a) => Ok(a[1]),
        None => mk_app_m(chk, name!("of_eq_true"), &[h]),
    }
}

/// `mkEqTrue h`
pub fn mk_eq_true<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId) -> R<ExprId> {
    if let Some(a) = match_app_meta(chk, h, name!("of_eq_true"), 2) {
        return Ok(a[1]);
    }
    let p = infer_type(chk, h)?;
    let c = mk_const(chk, name!("eq_true"), &[]);
    Ok(chk.st.mk_apps(c, &[p, h]))
}

/// `mkEqFalse h`
pub fn mk_eq_false<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId) -> R<ExprId> {
    match match_app_pure(chk, h, name!("of_eq_false"), 2) {
        Some(a) => Ok(a[1]),
        None => mk_app_m(chk, name!("eq_false"), &[h]),
    }
}

/// `mkIffOfEq h`
pub(crate) fn mk_iff_of_eq<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId) -> R<ExprId> {
    match chk.st.expr_view(h) {
        ExprView::App(_, h1) if is_app_of_arity(chk, h, name!("propext"), 3) => Ok(h1),
        _ => mk_app_m(chk, name!("Iff.of_eq"), &[h]),
    }
}

/// `getDecLevel ty`
pub(crate) fn dec_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<LevelId> {
    let u = get_level(chk, ty)?;
    let u = crate::level::normalize_level(chk, u);
    if let Some(u) = crate::level::dec_level(chk, u)? {
        return Ok(u);
    }
    let sort = chk.st.mk_sort(u);
    throw(chk, Throw::LevelNotPositive(sort))
}

/// `mkNumeral ty n`, `n` its literal.
pub fn mk_numeral<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId, n: ExprId) -> R<ExprId> {
    let u = dec_level(chk, ty)?;
    let class = mk_const(chk, name!("OfNat"), &[u]);
    let class = chk.st.mk_apps(class, &[ty, n]);
    let inst = synth_instance(chk, class)?;
    let c = mk_const(chk, name!("OfNat.ofNat"), &[u]);
    Ok(chk.st.mk_apps(c, &[ty, n, inst]))
}

/// `mkBinaryOp class op a b`
fn mk_binary_op<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    class: NameLit,
    op: NameLit,
    a: ExprId,
    b: ExprId,
) -> R<ExprId> {
    let ty = infer_type(chk, a)?;
    let u = dec_level(chk, ty)?;
    let class = mk_const(chk, class, &[u, u, u]);
    let class = chk.st.mk_apps(class, &[ty, ty, ty]);
    let inst = synth_instance(chk, class)?;
    let op = mk_const(chk, op, &[u, u, u]);
    Ok(chk.st.mk_apps(op, &[ty, ty, ty, inst, a, b]))
}

/// `mkAdd a b`
pub fn mk_add<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<ExprId> {
    mk_binary_op(chk, name!("HAdd"), name!("HAdd.hAdd"), a, b)
}

/// `mkSub a b`
pub fn mk_sub<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<ExprId> {
    mk_binary_op(chk, name!("HSub"), name!("HSub.hSub"), a, b)
}

/// `mkMul a b`
pub fn mk_mul<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<ExprId> {
    mk_binary_op(chk, name!("HMul"), name!("HMul.hMul"), a, b)
}

/// `mkBinaryRel class rel a b`
fn mk_binary_rel<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    class: NameLit,
    rel: NameLit,
    a: ExprId,
    b: ExprId,
) -> R<ExprId> {
    let ty = infer_type(chk, a)?;
    let u = dec_level(chk, ty)?;
    let class = mk_const(chk, class, &[u]);
    let class = chk.st.mk_app(class, ty);
    let inst = synth_instance(chk, class)?;
    let rel = mk_const(chk, rel, &[u]);
    Ok(chk.st.mk_apps(rel, &[ty, inst, a, b]))
}

/// `mkLE a b`
pub fn mk_le_rel<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<ExprId> {
    mk_binary_rel(chk, name!("LE"), name!("LE.le"), a, b)
}

/// `mkLT a b`
pub fn mk_lt_rel<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<ExprId> {
    mk_binary_rel(chk, name!("LT"), name!("LT.lt"), a, b)
}

/// `mkAndIntroN hs`, for one at least.
pub fn mk_and_intro_n<C: ArenaCtx>(chk: &mut Checker<'_, C>, hs: &[ExprId]) -> R<ExprId> {
    let (&last, before) = hs.split_last().expect("a proof");
    let (mut h, mut p) = (last, infer_type(chk, last)?);
    for &h1 in before.iter().rev() {
        let p1 = infer_type(chk, h1)?;
        let intro = mk_const(chk, name!("And.intro"), &[]);
        h = chk.st.mk_apps(intro, &[p1, p, h1, h]);
        let and = mk_const(chk, name!("And"), &[]);
        p = chk.st.mk_apps(and, &[p1, p]);
    }
    Ok(h)
}
