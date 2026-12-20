//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Epr.lean` (Copyright (c) 2026 Lean FRO, LLC,
//! Apache 2.0): the `epr` tactic's goal preparation (`Nonempty` instances for the type parameters,
//! NNF, conjunctions split, skolemization by `Classical.epsilon` and prenexing) before `bv_decide`
//! in its EPR configuration.

use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::level::{Level, LevelView};
use lean_types::lean::local_context::LocalDecl;
use lean_types::lean::meta::sym::simp::simp_m::{Config, ConfigApi, Methods, MethodsApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{Target, TargetApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi, HypSource};
use lean_types::lean::meta::tactic::bv_decide::tactic_context::{TacticContext, TacticContextApi};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;

use crate::sym::alpha_share_builder as b;

type Res<T> = Result<T, Exception>;

fn n(s: &str) -> Name {
    crate::sym::names::make(s)
}

/// `g.withContext k` in `SymM`: `k` under the goal's local context and instances.
fn with_goal<R>(
    s: &mut SymM<'_>,
    g: &MVarId,
    k: impl for<'b> FnOnce(&mut SymM<'b>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::basic::ContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl = crate::meta::imports::mvar_id_get_decl(s.inner_mut(), g.clone())?;
    let meta_ctx = crate::core::rt::core_m::copy_of(s.inner().ctx())
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    s.with_inner(|meta| meta.rebind(&meta_ctx), k)
}

/// `Epr.addNonempty g`: a `Nonempty` instance registered for each type parameter that has an
/// element in the local context (useful for skolemization).
fn add_nonempty(s: &mut SymM<'_>, g: &MVarId) -> Res<()> {
    with_goal(s, g, |s| {
        use crate::data::vocab::local_context as lc;
        use lean_types::lean::meta::basic::ContextApi;
        let lctx = s.inner().ctx().lctx().clone();
        let mut todo: Vec<FVarId> = Vec::new();
        for decl in crate::meta::meta_tactic::calls::lctx_decls(&lctx) {
            if lc::is_implementation_detail(&decl) || lc::is_let(&decl, false) {
                continue;
            }
            let ty = crate::sym::instantiate_mvars_s::instantiate_mvars_s(s, lc::ty(&decl))?;
            match ty.view() {
                ExprView::Sort { u } if matches!(u.view(), LevelView::Succ { .. }) => {
                    let u = u.clone();
                    let c = b::mk_const_s(s, n("Nonempty"), lean_types::List::from_vec(vec![u]))?;
                    let x = crate::sym::sym_m::share(s, lc::to_expr(decl.clone()))?;
                    let query = b::mk_app_s(s, c, x)?;
                    if crate::sym::synth_instance::synth_instance_q(s, query)?
                        .get()
                        .is_none()
                    {
                        todo.push(lc::fvar_id(&decl));
                    }
                }
                ExprView::Fvar { fvar_id } => {
                    let type_id = fvar_id.clone();
                    let Some(pos) = todo.iter().position(|t| *t == type_id) else {
                        continue;
                    };
                    let tyx = b::mk_fvar_s(s, type_id)?;
                    let lvl = crate::sym::infer_type::get_level(s, tyx.clone())?;
                    let nonempty = b::mk_const_s(
                        s,
                        n("Nonempty"),
                        lean_types::List::from_vec(vec![lvl.clone()]),
                    )?;
                    let inst_type = b::mk_app_s(s, nonempty, tyx.clone())?;
                    let intro = b::mk_const_s(
                        s,
                        n("Nonempty.intro"),
                        lean_types::List::from_vec(vec![lvl]),
                    )?;
                    let x = crate::sym::sym_m::share(s, lc::to_expr(decl.clone()))?;
                    let inst = b::mk_apps_s(s, intro, &[tyx, x])?;
                    crate::sym::synth_instance::register_instance(s, inst_type, inst)?;
                    todo.remove(pos);
                }
                _ => {}
            }
        }
        Ok(())
    })
}

/// The simplifier's configuration of the `epr` passes (`{ maxSteps := cfg.config.maxSteps }`).
fn simp_config(cfg: &TacticContext) -> Config {
    Config::mk(cfg.config().max_steps().clone(), Nat::small(2))
}

/// `{ pre := proc }`.
fn methods_pre(pre: lean_obj::closure::Closure) -> Methods {
    Methods::mk(
        pre.into_obj(),
        crate::sym::simp::debug::rfl_simproc_pap().into_obj(),
    )
}

lean_obj::import! {
    /// `Sym.Simp.nnf` as a `Simproc` (`_boxed`: the expression, Simp's, Sym's, Meta's and Core's
    /// context and state, the world).
    pap fn nnf_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_nnf___boxed" / 11;
    /// `Sym.Simp.minscope`.
    pap fn minscope_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_minscope___boxed" / 11;
    /// `Sym.Simp.pullExists`.
    pap fn pull_exists_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Simp_pullExists___boxed" / 11;
    /// `Sym.Simp.pullForall`.
    pap fn pull_forall_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Simp_pullForall___boxed" / 11;
}

/// `Epr.nnf hyps cfg`: each hypothesis in negation normal form (one simplifier run).
fn nnf_hyps(s: &mut SymM<'_>, hyps: Vec<Hyp>, cfg: &TacticContext) -> Res<Vec<Hyp>> {
    let methods = methods_pre(nnf_pap());
    crate::sym::simp::simp_m::simp_m_run_prime(s, &methods, simp_config(cfg), move |d| {
        let mut out = Vec::with_capacity(hyps.len());
        for hyp in hyps {
            let res = crate::sym::simp::simp_m::simp(d, hyp.r#type().clone())?;
            out.push(
                crate::sym::bv_decide::normalize::basic::hyp_apply_simp_result(
                    crate::sym::simp::simp_m::sym(d),
                    &hyp,
                    &res,
                )?,
            );
        }
        Ok(out)
    })
}

/// `Epr.andFlatten hyps`: top level conjunctions split into separate hypotheses.
fn and_flatten(s: &mut SymM<'_>, hyps: Vec<Hyp>) -> Res<Vec<Hyp>> {
    let mut out = Vec::new();
    for hyp in hyps {
        // `flattenOne [hyp]`
        let mut worklist: std::collections::VecDeque<Hyp> =
            std::collections::VecDeque::from(vec![hyp]);
        while let Some(h) = worklist.pop_front() {
            let m = s.inner_mut();
            if let Some(a) = crate::meta::expr_match::safe::app_args_m(m, h.r#type(), &n("And"), 2)
            {
                let (lhs, rhs) = (a[0].clone(), a[1].clone());
                let src = HypSource::and_flattened(h.source().clone());
                let left = Hyp::mk(
                    h.name().clone(),
                    lhs.clone(),
                    crate::data::vocab::expr::mk_app3(
                        Expr::r#const(n("And.left"), lean_types::List::nil()),
                        lhs.clone(),
                        rhs.clone(),
                        h.value().clone(),
                    ),
                    src.clone(),
                );
                let right = Hyp::mk(
                    h.name().clone(),
                    rhs.clone(),
                    crate::data::vocab::expr::mk_app3(
                        Expr::r#const(n("And.right"), lean_types::List::nil()),
                        lhs,
                        rhs,
                        h.value().clone(),
                    ),
                    src,
                );
                worklist.push_front(right);
                worklist.push_front(left);
            } else {
                out.push(h);
            }
        }
    }
    Ok(out)
}

/// `hyp.applySimpResult (← Sym.simp (methods := { pre := proc }) (config := cfg) hyp.type)`.
fn simp_with(
    s: &mut SymM<'_>,
    hyp: Hyp,
    proc_: lean_obj::closure::Closure,
    cfg: &TacticContext,
) -> Res<Hyp> {
    let methods = methods_pre(proc_);
    let r =
        crate::sym::simp::simp_m::sym_simp(s, hyp.r#type().clone(), &methods, simp_config(cfg))?;
    crate::sym::bv_decide::normalize::basic::hyp_apply_simp_result(s, &hyp, &r)
}

/// `Epr.prenexForall hyp cfg`: a formula whose universal quantifiers are all in positive
/// polarity prenexed (the universals pulled out).
fn prenex_forall(s: &mut SymM<'_>, hyp: Hyp, cfg: &TacticContext) -> Res<Hyp> {
    simp_with(s, hyp, pull_forall_pap(), cfg)
}

/// `SkolemCtx`: the universally bound variables in scope, each with its quantifier depth.
#[derive(Clone, Default)]
struct SkolemCtx {
    universal_fvars: Vec<(FVarId, usize)>,
    depth: usize,
}

impl SkolemCtx {
    fn depth_of(&self, f: &FVarId) -> Option<usize> {
        self.universal_fvars
            .iter()
            .find(|(g, _)| g == f)
            .map(|(_, d)| *d)
    }

    /// `withUniversalBinders es`: `es` bound universally, one depth each.
    fn with_universal_binders(&self, es: &[Expr]) -> SkolemCtx {
        let mut ctx = self.clone();
        for e in es {
            let ExprView::Fvar { fvar_id } = e.view() else {
                unreachable!("a bound variable")
            };
            match ctx.universal_fvars.iter_mut().find(|(g, _)| g == fvar_id) {
                Some(entry) => entry.1 = ctx.depth,
                None => ctx.universal_fvars.push((fvar_id.clone(), ctx.depth)),
            }
            ctx.depth += 1;
        }
        ctx
    }
}

/// `SkolemState`: the skolem functions (declarations and values) and their defining equations
/// (declarations and proofs), in the order they were found.
#[derive(Default)]
struct SkolemState {
    sk_fn_decls: Vec<LocalDecl>,
    sk_fn_values: Vec<Expr>,
    sk_hyp_decls: Vec<LocalDecl>,
    sk_hyp_proofs: Vec<Expr>,
}

fn mk_lambda(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> Res<Expr> {
    crate::meta::binding::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

fn mk_forall(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> Res<Expr> {
    crate::meta::binding::mk_forall_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        false,
        true,
        false,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

fn level_one() -> Level {
    Level::succ(Level::zero())
}

fn c(name: &str, us: Vec<Level>) -> Expr {
    Expr::r#const(n(name), lean_types::List::from_vec(us))
}

fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

/// `extractSkolemFns.registerSkolemFn lvl exType binderName? eps`: a skolem function standing for
/// `eps` over the universal variables it mentions (by depth), and its defining equation; the
/// skolem function's application and the equation's proof `eps = skolemApp`.
fn register_skolem_fn(
    s: &mut SymM<'_>,
    ctx: &SkolemCtx,
    st: &mut SkolemState,
    lvl: &Level,
    ex_type: &Expr,
    binder_name: Option<Name>,
    eps: &Expr,
) -> Res<(Expr, Expr)> {
    use crate::meta::basic::MetaOps;
    // `eps.collectFVars |>.run {}`
    let eps_inst = s.inner_mut().instantiate_mvars(eps.clone());
    let collected = crate::data::util::collect_fvars::collect_fvars(
        crate::data::util::collect_fvars::inst_empty_collection_state(),
        eps_inst,
    );
    let mut eps_fvars: Vec<FVarId> = collected
        .fvar_ids()
        .iter()
        .filter(|f| ctx.depth_of(f).is_some())
        .cloned()
        .collect();
    // By quantifier depth, so each skolem argument's type only mentions earlier ones.
    crate::sym::bv_decide::normalize::rewrite::qsort(&mut eps_fvars, &|l, r| {
        ctx.depth_of(l).unwrap_or(0) < ctx.depth_of(r).unwrap_or(0)
    });
    let eps_fvars: Vec<Expr> = eps_fvars.into_iter().map(Expr::fvar).collect();
    let m = s.inner_mut();
    let skolem_fn = mk_lambda(m, &eps_fvars, eps.clone())?;
    let skolem_type = mk_forall(m, &eps_fvars, ex_type.clone())?;
    let skolem_fvar = m.mk_fresh_fvar_id();
    // The index is rewritten by `withExistingLocalDecls`.
    let skolem_decl = LocalDecl::cdecl(
        Nat::small(0),
        skolem_fvar.clone(),
        binder_name.unwrap_or_else(|| n("sk")),
        skolem_type,
        lean_types::lean::expr::BinderInfo::Default,
        lean_types::lean::local_context::LocalDeclKind::Default,
    );
    let skolem_app = eps_fvars
        .iter()
        .fold(Expr::fvar(skolem_fvar), |f, x| Expr::app(f, x.clone()));
    let skolem_hyp_fvar = m.mk_fresh_fvar_id();
    let eq = app(c("Eq", vec![lvl.clone()]), &[ex_type, eps, &skolem_app]);
    let skolem_hyp_type = mk_forall(m, &eps_fvars, eq)?;
    let skolem_hyp_decl = LocalDecl::cdecl(
        Nat::small(1),
        skolem_hyp_fvar.clone(),
        Name::anonymous(),
        skolem_hyp_type,
        lean_types::lean::expr::BinderInfo::Default,
        lean_types::lean::local_context::LocalDeclKind::Default,
    );
    let refl = app(c("Eq.refl", vec![lvl.clone()]), &[ex_type, eps]);
    let skolem_hyp_proof = mk_lambda(m, &eps_fvars, refl)?;
    st.sk_fn_values.push(skolem_fn);
    st.sk_fn_decls.push(skolem_decl);
    st.sk_hyp_decls.push(skolem_hyp_decl);
    st.sk_hyp_proofs.push(skolem_hyp_proof);
    let proof = eps_fvars
        .iter()
        .fold(Expr::fvar(skolem_hyp_fvar), |f, x| Expr::app(f, x.clone()));
    Ok((skolem_app, proof))
}

/// `extractSkolemFns.mkPropCongr₂ op lhs lhs' rhs rhs' lhsEq? rhsEq?`: `op lhs rhs = op lhs'
/// rhs'` from the sides' equations (none when both sides are unchanged).
#[allow(clippy::too_many_arguments)]
fn mk_prop_congr2(
    op: &Expr,
    lhs: &Expr,
    lhs2: &Expr,
    rhs: &Expr,
    rhs2: &Expr,
    lhs_eq: Option<Expr>,
    rhs_eq: Option<Expr>,
) -> Option<Expr> {
    let prop = Expr::sort(Level::zero());
    let prop_to_prop = Expr::forall_e(
        n("a"),
        prop.clone(),
        prop.clone(),
        lean_types::lean::expr::BinderInfo::Default,
    );
    let congr_op = |lhs_eq: &Expr| {
        app(
            c("congrArg", vec![level_one(), level_one()]),
            &[&prop, &prop_to_prop, lhs, lhs2, op, lhs_eq],
        )
    };
    match (lhs_eq, rhs_eq) {
        (None, None) => None,
        (Some(lhs_eq), None) => Some(app(
            c("congrFun'", vec![level_one(), level_one()]),
            &[
                &prop,
                &prop,
                &Expr::app(op.clone(), lhs.clone()),
                &Expr::app(op.clone(), lhs2.clone()),
                &congr_op(&lhs_eq),
                rhs,
            ],
        )),
        (None, Some(rhs_eq)) => Some(app(
            c("congrArg", vec![level_one(), level_one()]),
            &[
                &prop,
                &prop,
                rhs,
                rhs2,
                &Expr::app(op.clone(), lhs.clone()),
                &rhs_eq,
            ],
        )),
        (Some(lhs_eq), Some(rhs_eq)) => Some(app(
            c("congr", vec![level_one(), level_one()]),
            &[
                &prop,
                &prop,
                &Expr::app(op.clone(), lhs.clone()),
                &Expr::app(op.clone(), lhs2.clone()),
                rhs,
                rhs2,
                &congr_op(&lhs_eq),
                &rhs_eq,
            ],
        )),
    }
}

/// `extractSkolemFns.goBinary e op lhs rhs`.
fn skolem_go_binary(
    s: &mut SymM<'_>,
    ctx: &SkolemCtx,
    st: &mut SkolemState,
    e: &Expr,
    op: Expr,
    lhs: &Expr,
    rhs: &Expr,
) -> Res<(Expr, Option<Expr>)> {
    let (lhs2, lhs_eq) = skolem_go(s, ctx, st, lhs)?;
    let (rhs2, rhs_eq) = skolem_go(s, ctx, st, rhs)?;
    if lhs_eq.is_none() && rhs_eq.is_none() {
        return Ok((e.clone(), None));
    }
    let res = app(op.clone(), &[&lhs2, &rhs2]);
    Ok((
        res,
        mk_prop_congr2(&op, lhs, &lhs2, rhs, &rhs2, lhs_eq, rhs_eq),
    ))
}

/// `extractSkolemFns.go e`: `e` skolemized (each existential replaced by a skolem function of the
/// universal variables it mentions, `Classical.epsilon` its value) with a proof of `e = e'`
/// (`none` when `e' = e`), built without type inference: the terms mention skolem functions not
/// in the local context yet.
fn skolem_go(
    s: &mut SymM<'_>,
    ctx: &SkolemCtx,
    st: &mut SkolemState,
    e: &Expr,
) -> Res<(Expr, Option<Expr>)> {
    if let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    {
        let (bn, d, b, bi) = (
            binder_name.clone(),
            binder_type.clone(),
            body.clone(),
            binder_info.clone(),
        );
        return super::basic::sym_with_local_decl(s, bn.clone(), bi, d.clone(), |s, x| {
            let inner_ctx = ctx.with_universal_binders(std::slice::from_ref(&x));
            let body_inst = crate::meta::meta_tactic::calls::instantiate1(&b, &x);
            let (body2, h) = skolem_go(s, &inner_ctx, st, &body_inst)?;
            let Some(h) = h else {
                return Ok((e.clone(), None));
            };
            let m = s.inner_mut();
            let u = crate::meta::infer_type::get_level(m, &d)?;
            let q = mk_lambda(m, std::slice::from_ref(&x), body2.clone())?;
            let h_fn = mk_lambda(m, std::slice::from_ref(&x), h)?;
            let proof = app(
                c("forall_congr", vec![u]),
                &[&d, &Expr::lam(bn, d.clone(), b.clone(), bi), &q, &h_fn],
            );
            Ok((mk_forall(m, std::slice::from_ref(&x), body2)?, Some(proof)))
        });
    }
    let m = s.inner_mut();
    if let Some(a) = crate::meta::expr_match::safe::app_args_m(m, e, &n("And"), 2) {
        return skolem_go_binary(s, ctx, st, e, c("And", vec![]), &a[0], &a[1]);
    }
    let m = s.inner_mut();
    if let Some(a) = crate::meta::expr_match::safe::app_args_m(m, e, &n("Or"), 2) {
        return skolem_go_binary(s, ctx, st, e, c("Or", vec![]), &a[0], &a[1]);
    }
    let m = s.inner_mut();
    if let Some(a) = crate::meta::expr_match::safe::app_args_m(m, e, &n("Exists"), 2) {
        let (alpha, p) = (a[0].clone(), a[1].clone());
        let lvl = crate::meta::infer_type::get_level(s.inner_mut(), &alpha)?;
        let nonempty = b::mk_const_s(
            s,
            n("Nonempty"),
            lean_types::List::from_vec(vec![lvl.clone()]),
        )?;
        let query = b::mk_app_s(s, nonempty, alpha.clone())?;
        let Some(inst) = crate::sym::synth_instance::synth_instance_q(s, query)?
            .get()
            .cloned()
        else {
            let msg = crate::m!(
                "Failed to skolemize at ",
                e.clone(),
                ", ",
                alpha.clone(),
                " is not `Nonempty`"
            );
            return crate::meta::imports::throw_error_meta(s.inner_mut(), msg);
        };
        let eps = app(
            c("Classical.epsilon", vec![lvl.clone()]),
            &[&alpha, &inst, &p],
        );
        let exists_eq_eps = app(
            c("Lean.Sym.exists_eq_epsilon", vec![lvl.clone()]),
            &[&alpha, &inst, &p],
        );
        let binder_name = match p.view() {
            ExprView::Lam { binder_name, .. } => Some(binder_name.clone()),
            _ => None,
        };
        let (skolem_app, eps_eq_skolem) =
            register_skolem_fn(s, ctx, st, &lvl, &alpha, binder_name, &eps)?;
        let prop = Expr::sort(Level::zero());
        let p_eps = Expr::app(p.clone(), eps.clone());
        let p_skolem = Expr::app(p.clone(), skolem_app.clone());
        let p_eps_eq_p_skolem = app(
            c("congrArg", vec![lvl.clone(), level_one()]),
            &[&alpha, &prop, &eps, &skolem_app, &p, &eps_eq_skolem],
        );
        let e_eq_p_skolem = app(
            c("Eq.trans", vec![level_one()]),
            &[
                &prop,
                e,
                &p_eps,
                &p_skolem,
                &exists_eq_eps,
                &p_eps_eq_p_skolem,
            ],
        );
        let body = crate::data::vocab::expr2::beta(p.clone(), LArray::from_vec(vec![skolem_app]));
        let (p2, p_eq) = skolem_go(s, ctx, st, &body)?;
        let Some(p_eq) = p_eq else {
            return Ok((p2, Some(e_eq_p_skolem)));
        };
        let proof = app(
            c("Eq.trans", vec![level_one()]),
            &[&prop, e, &p_skolem, &p2, &e_eq_p_skolem, &p_eq],
        );
        return Ok((p2, Some(proof)));
    }
    Ok((e.clone(), None))
}

/// `Epr.extractSkolemFns e`: `e` skolemized, the proof of the equation (`none`: unchanged), and
/// the skolem functions found. The result is unshared and mentions variables not in the local
/// context.
fn extract_skolem_fns(s: &mut SymM<'_>, e: &Expr) -> Res<(Expr, Option<Expr>, SkolemState)> {
    let mut st = SkolemState::default();
    let (e2, heq) = skolem_go(s, &SkolemCtx::default(), &mut st, e)?;
    Ok((e2, heq, st))
}

/// `Epr.skolemize g hyp cfg`: `hyp` minscoped and its existentials pulled out
/// (`prepareSkolemize`), then skolemized: the goal replaced by one with the skolem functions and
/// their defining equations in its context (preprocessed), and `hyp` rewritten onto them.
fn skolemize(s: &mut SymM<'_>, g: MVarId, hyp: Hyp, cfg: &TacticContext) -> Res<(MVarId, Hyp)> {
    // `prepareSkolemize`: minscoping removes universals where it can, pulling the existentials
    // out reuses skolem functions where it can.
    let hyp = simp_with(s, hyp, minscope_pap(), cfg)?;
    let hyp = simp_with(s, hyp, pull_exists_pap(), cfg)?;
    let (new_hyp_type, hyp_eq, sk) = extract_skolem_fns(s, hyp.r#type())?;
    let all_decls: Vec<LocalDecl> = sk
        .sk_fn_decls
        .iter()
        .chain(sk.sk_hyp_decls.iter())
        .cloned()
        .collect();
    with_goal(s, &g.clone(), |s| {
        super::basic::sym_with_existing_local_decls(s, &all_decls, |s| {
            let m = s.inner_mut();
            let ty = {
                use lean_types::lean::metavar_context::MetavarDeclApi;
                crate::meta::imports::mvar_id_get_decl(m, g.clone())?
                    .r#type()
                    .clone()
            };
            let tag = crate::meta::tactic_util::get_tag(m, &g)?;
            let new_goal =
                crate::meta::tactic_util::mk_fresh_expr_synthetic_opaque_mvar(m, ty, tag)?;
            let mut g_proof = new_goal.clone();
            for i in (0..sk.sk_fn_decls.len()).rev() {
                let binders = [
                    crate::data::vocab::local_context::to_expr(sk.sk_fn_decls[i].clone()),
                    crate::data::vocab::local_context::to_expr(sk.sk_hyp_decls[i].clone()),
                ];
                let lam = mk_lambda(m, &binders, g_proof)?;
                g_proof = app(lam, &[&sk.sk_fn_values[i], &sk.sk_hyp_proofs[i]]);
            }
            crate::meta::imports::mvar_id_assign(m, g.clone(), g_proof)?;
            let ExprView::Mvar { mvar_id } = new_goal.view() else {
                unreachable!("a fresh metavariable")
            };
            let new_goal = crate::sym::util::preprocess_mvar(s, mvar_id.clone())?;
            let ng = new_goal.clone();
            with_goal(s, &ng, |s| {
                // The skolemized type mentions the skolem functions, in the context only now.
                let new_hyp_type = crate::sym::sym_m::share_common(s, new_hyp_type)?;
                let proof = match hyp_eq {
                    None => hyp.value().clone(),
                    Some(hyp_eq) => app(
                        c("Eq.mp", vec![Level::zero()]),
                        &[hyp.r#type(), &new_hyp_type, &hyp_eq, hyp.value()],
                    ),
                };
                let hyp = hyp.clone().with_type(new_hyp_type).with_value(proof);
                Ok((new_goal, hyp))
            })
        })
    })
}

/// Whether `e` mentions `Exists` (`e.find? (·.isConstOf ``Exists) |>.isSome`).
fn mentions_exists(e: &Expr) -> bool {
    let mut found = false;
    let exists = n("Exists");
    let r: Result<(), std::convert::Infallible> =
        crate::data::util::for_each_expr_where::for_each_where(
            e,
            |x| matches!(x.view(), ExprView::Const { decl_name, .. } if *decl_name == exists),
            |_| {
                found = true;
                Ok(())
            },
            true,
        );
    let Ok(()) = r;
    found
}

/// `epr g cfg`: the goal's hypotheses prepared (`Nonempty` instances, NNF, conjunctions split,
/// prenexed and skolemized) and closed by `bv_decide`.
pub fn epr(m: &mut MetaM<'_>, g: MVarId, cfg: TacticContext) -> Res<()> {
    use crate::meta::basic::MetaOps;
    let gc = g.clone();
    m.with_mvar_context(&gc, move |m| epr_body(m, g, cfg))
}

fn epr_body(m: &mut MetaM<'_>, g: MVarId, cfg: TacticContext) -> Res<()> {
    let params = crate::grind::main_driver::mk_default_params(
        m,
        &crate::tactic::elab::tactic::bv_decide::default_grind_config(),
    )?;
    crate::grind::main_run::grind_m_run(m, &params, &lean_types::Option::none(), move |gm| {
        let s = gm.inner_mut().inner_mut();
        let (hyps, g) = crate::sym::bv_decide::normalize::collect_hyps::collect_mvar_hyps(s, g)?;
        add_nonempty(s, &g)?;
        let (g, final_hyps) = with_goal(s, &g.clone(), |s| {
            let hyps = nnf_hyps(s, hyps, &cfg)?;
            let hyps = and_flatten(s, hyps)?;
            let mut final_hyps = Vec::with_capacity(hyps.len());
            let mut g = g.clone();
            for hyp in hyps {
                let mut hyp = hyp;
                if mentions_exists(hyp.r#type()) {
                    let gc = g.clone();
                    let (g2, h2) = with_goal(s, &gc, |s| skolemize(s, gc.clone(), hyp, &cfg))?;
                    g = g2;
                    hyp = h2;
                }
                let gc = g.clone();
                let hyp = with_goal(s, &gc, |s| prenex_forall(s, hyp, &cfg))?;
                final_hyps.push(hyp);
            }
            Ok((g, final_hyps))
        })?;
        let target = Target::hyp_target(g, LArray::from_vec(final_hyps));
        crate::sym::bv_decide::main::bv_decide(gm, target, &cfg)?;
        Ok(())
    })
}

/// `Meta.Tactic.epr g cfg`.
#[lean_obj::lean_export("Lean.Meta.Tactic.epr", boxed)]
pub fn entry_epr(m: &mut MetaM<'_>, g: MVarId, cfg: TacticContext) -> Res<()> {
    epr(m, g, cfg)
}

// ----- C entries of the private helpers (v4.37's argument forms)

/// `addNonempty g`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Epr.0.Lean.Meta.Tactic.Epr.addNonempty",
    boxed
)]
pub fn entry_add_nonempty(s: &mut SymM<'_>, g: MVarId) -> Res<()> {
    add_nonempty(s, &g)
}

/// `nnf hyps cfg`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Epr.0.Lean.Meta.Tactic.Epr.nnf", boxed)]
pub fn entry_nnf(s: &mut SymM<'_>, hyps: LArray<Hyp>, cfg: &TacticContext) -> Res<LArray<Hyp>> {
    Ok(LArray::from_vec(nnf_hyps(
        s,
        hyps.iter().cloned().collect(),
        cfg,
    )?))
}

/// `andFlatten hyps`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Epr.0.Lean.Meta.Tactic.Epr.andFlatten",
    boxed
)]
pub fn entry_and_flatten(s: &mut SymM<'_>, hyps: &LArray<Hyp>) -> Res<LArray<Hyp>> {
    Ok(LArray::from_vec(and_flatten(
        s,
        hyps.iter().cloned().collect(),
    )?))
}

/// `andFlatten.flattenOne worklist acc`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Epr.0.Lean.Meta.Tactic.Epr.andFlatten.flattenOne",
    boxed
)]
pub fn entry_flatten_one(
    s: &mut SymM<'_>,
    worklist: lean_types::List<Hyp>,
    acc: LArray<Hyp>,
) -> Res<LArray<Hyp>> {
    let mut out: Vec<Hyp> = acc.iter().cloned().collect();
    out.extend(and_flatten(s, worklist.iter().cloned().collect())?);
    Ok(LArray::from_vec(out))
}

/// `prenexForall hyp cfg`.
pub fn entry_prenex_forall(s: &mut SymM<'_>, hyp: Hyp, cfg: &TacticContext) -> Res<Hyp> {
    prenex_forall(s, hyp, cfg)
}

/// `skolemize g hyp cfg`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Epr.0.Lean.Meta.Tactic.Epr.skolemize",
    boxed
)]
pub fn entry_skolemize(
    s: &mut SymM<'_>,
    g: MVarId,
    hyp: Hyp,
    cfg: &TacticContext,
) -> Res<lean_types::Prod<MVarId, Hyp>> {
    let (g, hyp) = skolemize(s, g, hyp, cfg)?;
    Ok(lean_types::Prod::new(g, hyp))
}
