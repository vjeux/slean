//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Epr.lean` (Copyright (c) 2026 Lean FRO, LLC,
//! Apache 2.0, new in 4.37): the `epr` tactic's goal preparation (`Nonempty` instances for the
//! type parameters, NNF, conjunctions split, prenexing and skolemization) before `bv_decide` in its
//! EPR configuration.

use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::level::LevelView;
use lean_types::lean::meta::sym::simp::simp_m::{Config, ConfigApi, Methods, MethodsApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{Target, TargetApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi, HypSource};
use lean_types::lean::meta::tactic::bv_decide::tactic_context::{TacticContext, TacticContextApi};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;

use crate::sym::alpha_share_builder as b;
use slean_base::names::NameLit;

type Res<T> = Result<T, Exception>;

fn n(s: NameLit) -> Name {
    crate::data::names::of(s)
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
        for decl in crate::tactic::calls::lctx_decls(&lctx) {
            if lc::is_implementation_detail(&decl) || lc::is_let(&decl, false) {
                continue;
            }
            let ty = crate::sym::instantiate_mvars_s::instantiate_mvars_s(s, lc::ty(&decl))?;
            match ty.view() {
                ExprView::Sort { u } if matches!(u.view(), LevelView::Succ { .. }) => {
                    let u = u.clone();
                    let c = b::mk_const_s(
                        s,
                        n(name!("Nonempty")),
                        lean_types::List::from_vec(vec![u]),
                    )?;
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
                        n(name!("Nonempty")),
                        lean_types::List::from_vec(vec![lvl.clone()]),
                    )?;
                    let inst_type = b::mk_app_s(s, nonempty, tyx.clone())?;
                    let intro = b::mk_const_s(
                        s,
                        n(name!("Nonempty.intro")),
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
            if let Some(a) =
                crate::meta::expr_match::safe::app_args_m(m, h.r#type(), &n(name!("And")), 2)
            {
                let (lhs, rhs) = (a[0].clone(), a[1].clone());
                let src = HypSource::and_flattened(h.source().clone());
                let left = Hyp::mk(
                    h.name().clone(),
                    lhs.clone(),
                    crate::data::vocab::expr::mk_app3(
                        Expr::r#const(n(name!("And.left")), lean_types::List::nil()),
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
                        Expr::r#const(n(name!("And.right")), lean_types::List::nil()),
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

/// `Epr.prenexWithExists hyp cfg`: minscoping, then the existentials, then the universals pulled
/// out.
fn prenex_with_exists(s: &mut SymM<'_>, hyp: Hyp, cfg: &TacticContext) -> Res<Hyp> {
    let hyp = simp_with(s, hyp, minscope_pap(), cfg)?;
    let hyp = simp_with(s, hyp, pull_exists_pap(), cfg)?;
    simp_with(s, hyp, pull_forall_pap(), cfg)
}

/// `Epr.prenexWithoutExists hyp cfg`: the universals pulled out.
fn prenex_without_exists(s: &mut SymM<'_>, hyp: Hyp, cfg: &TacticContext) -> Res<Hyp> {
    simp_with(s, hyp, pull_forall_pap(), cfg)
}

/// `Epr.skolemize.skolemStep g hyp`: `∃ x, p x` eliminated into a new goal with the witness and
/// `p x` introduced.
fn skolem_step(s: &mut SymM<'_>, g: &MVarId, hyp: &Hyp) -> Res<Option<(MVarId, Hyp)>> {
    with_goal(s, g, |s| {
        let m = s.inner_mut();
        let Some(a) =
            crate::meta::expr_match::safe::app_args_m(m, hyp.r#type(), &n(name!("Exists")), 2)
        else {
            return Ok(None);
        };
        let (alpha, q) = (a[0].clone(), a[1].clone());
        let lvl = crate::sym::infer_type::get_level(s, alpha.clone())?;
        let elim = crate::data::vocab::expr::mk_app4(
            Expr::r#const(
                n(name!("Exists.elim")),
                lean_types::List::from_vec(vec![lvl]),
            ),
            alpha,
            q,
            Expr::r#const(n(name!("False")), lean_types::List::nil()),
            hyp.value().clone(),
        );
        let rule = crate::sym::apply::mk_backward_rule_from_expr(
            s.inner_mut(),
            elim,
            lean_types::List::nil(),
            &lean_types::Option::none(),
        )?;
        let goals: Vec<MVarId> = crate::sym::apply::backward_rule_apply_prime(s, g, &rule)?
            .iter()
            .cloned()
            .collect();
        let [g2] = goals.as_slice() else {
            crate::sym::sym_m::lean_panic(
                "PANIC at _private.Lean.Meta.Tactic.Epr.0.Lean.Meta.Tactic.Epr.skolemize.skolemStep Lean.Meta.Tactic.Epr:126:30: unreachable code has been reached",
            );
            return Err(crate::core::rt::monad_env::default_exception());
        };
        let r = crate::sym::intro::intro_n(s, g2.clone(), 2, true)?;
        use lean_types::lean::meta::sym::intro::IntrosResultView;
        let (new_hyp, g3) = match r.view() {
            IntrosResultView::Goal { new_decls, mvar_id } if new_decls.len() == 2 => {
                (new_decls.get(1).cloned().expect("two"), mvar_id.clone())
            }
            _ => {
                crate::sym::sym_m::lean_panic(
                    "PANIC at _private.Lean.Meta.Tactic.Epr.0.Lean.Meta.Tactic.Epr.skolemize.skolemStep Lean.Meta.Tactic.Epr:127:54: unreachable code has been reached",
                );
                return Err(crate::core::rt::monad_env::default_exception());
            }
        };
        let g3c = g3.clone();
        let name = hyp.name().clone();
        let source = hyp.source().clone();
        let new = with_goal(s, &g3c, move |s| {
            let ty =
                crate::meta::meta_basic::exports::fvar_id_get_type(s.inner_mut(), new_hyp.clone())?;
            Ok(Hyp::mk(name, ty, Expr::fvar(new_hyp), source))
        })?;
        Ok(Some((g3, new)))
    })
}

/// `Epr.skolemize g hyp`: the leading existentials of `hyp` eliminated.
fn skolemize(s: &mut SymM<'_>, g: MVarId, hyp: Hyp) -> Res<(MVarId, Hyp)> {
    let (mut g, mut hyp) = (g, hyp);
    while let Some((g2, h2)) = skolem_step(s, &g, &hyp)? {
        g = g2;
        hyp = h2;
    }
    Ok((g, hyp))
}

/// Whether `e` mentions `Exists` (`e.find? (·.isConstOf ``Exists) |>.isSome`).
fn mentions_exists(e: &Expr) -> bool {
    let mut found = false;
    let exists = n(name!("Exists"));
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
                if mentions_exists(hyp.r#type()) {
                    let gc = g.clone();
                    let (g2, h2) = with_goal(s, &gc, |s| {
                        let hyp = prenex_with_exists(s, hyp, &cfg)?;
                        skolemize(s, gc.clone(), hyp)
                    })?;
                    g = g2;
                    final_hyps.push(h2);
                } else {
                    let gc = g.clone();
                    let h2 = with_goal(s, &gc, |s| prenex_without_exists(s, hyp, &cfg))?;
                    final_hyps.push(h2);
                }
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

/// `prenexWithExists hyp cfg`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Epr.0.Lean.Meta.Tactic.Epr.prenexWithExists",
    boxed
)]
pub fn entry_prenex_with_exists(s: &mut SymM<'_>, hyp: Hyp, cfg: &TacticContext) -> Res<Hyp> {
    prenex_with_exists(s, hyp, cfg)
}

/// `prenexWithoutExists hyp cfg`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Epr.0.Lean.Meta.Tactic.Epr.prenexWithoutExists",
    boxed
)]
pub fn entry_prenex_without_exists(s: &mut SymM<'_>, hyp: Hyp, cfg: &TacticContext) -> Res<Hyp> {
    prenex_without_exists(s, hyp, cfg)
}

/// `skolemize g hyp`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Epr.0.Lean.Meta.Tactic.Epr.skolemize",
    boxed
)]
pub fn entry_skolemize(
    s: &mut SymM<'_>,
    g: MVarId,
    hyp: Hyp,
) -> Res<lean_types::Prod<MVarId, Hyp>> {
    let (g, hyp) = skolemize(s, g, hyp)?;
    Ok(lean_types::Prod::new(g, hyp))
}

/// `skolemize.skolemStep g hyp`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Epr.0.Lean.Meta.Tactic.Epr.skolemize.skolemStep",
    boxed
)]
pub fn entry_skolem_step(
    s: &mut SymM<'_>,
    g: MVarId,
    hyp: Hyp,
) -> Res<lean_types::Option<lean_types::Prod<MVarId, Hyp>>> {
    Ok(lean_types::Option::from_option(
        skolem_step(s, &g, &hyp)?.map(|(g, h)| lean_types::Prod::new(g, h)),
    ))
}
