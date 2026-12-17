//! Port of Lean v4.36.0's `src/Lean/Meta/Injective.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the injectivity theorems of an inductive type's
//! constructors (`C.inj`, the `simp` lemma `C.injEq`) and the heterogeneous ones (`C.hinj`,
//! generated on demand by the reserved-name action). The tactics the proofs run (`injection`,
//! `splitAnd`, `apply`, `introSubstEq`, `refl`, `intros`) are Lean's compiled ones.

#![forbid(unsafe_code)]

use crate::core::rt::message::MessageData;
use crate::core::rt::trace::{
    add_trace, default_trace_result, is_tracing_enabled_for, with_trace_node,
};
use crate::core::rt::views::*;
use crate::m;
use crate::meta::app_builder::{mk_eq, mk_eq_heq};
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};
use lean_types::init::meta::defs::{ApplyConfig, ApplyConfigApi as _, ApplyNewGoals};
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantVal, ConstantValApi as _, ConstructorVal, ConstructorValApi as _,
    Declaration, DeclarationApi as _, InductiveValApi as _, TheoremVal, TheoremValApi as _,
};
use lean_types::lean::meta::tactic::injection::InjectionResultView;
use lean_types::lean::metavar_context::MetavarKind;

type R<T> = MetaResult<T>;

crate::static_name! {
    C_META_INJECTIVE = "Meta.injective";
    N_AND = "And";
    N_OPT_PARAM = "optParam";
    N_EQ = "Eq";
    N_HEQ = "HEq";
    N_EQ_PROP_INTRO = "Eq.propIntro";
    N_INJ_EQ_HELPER = "Lean.injEq_helper";
}

fn konst(n: &Name, us: List<Level>) -> Expr {
    Expr::r#const(n.clone(), us)
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn throw<T>(m: &mut MetaM<'_>, msg: MessageData) -> R<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

fn name_msg(n: &Name) -> MessageData {
    crate::core::rt::message::of_name(n)
}

fn level_params(ctor: &ConstructorVal) -> List<Name> {
    ctor.to_constant_val().level_params().clone()
}

fn us_of(ctor: &ConstructorVal) -> List<Level> {
    let ps: Vec<Name> = level_params(ctor).iter().cloned().collect();
    ps.into_iter()
        .rev()
        .fold(List::nil(), |l, p| List::cons(Level::param(p), l))
}

fn ctor_name(ctor: &ConstructorVal) -> Name {
    ctor.to_constant_val().name().clone()
}

fn usize_of(n: &Nat) -> usize {
    n.to_u64().unwrap_or(u64::MAX) as usize
}

fn forall_fvars(m: &mut MetaM<'_>, xs: &[Expr], b: Expr) -> R<Expr> {
    if xs.is_empty() {
        return Ok(b);
    }
    crate::meta::imports::mk_forall_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        b,
        false,
        true,
        true,
        BinderInfo::Implicit,
    )
}

fn lambda_fvars(m: &mut MetaM<'_>, xs: &[Expr], b: Expr) -> R<Expr> {
    if xs.is_empty() {
        return Ok(b);
    }
    crate::meta::imports::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        b,
        false,
        true,
        false,
        true,
        BinderInfo::Implicit,
    )
}

fn mk_arrow(m: &mut MetaM<'_>, d: Expr, b: Expr) -> R<Expr> {
    crate::env::core_m_ops::mk_arrow(m.core_mut(), d, b)
}

/// `getConstInfoCtor n`.
fn get_const_info_ctor(m: &mut MetaM<'_>, n: &Name) -> R<ConstructorVal> {
    match crate::meta::imports::environment_find_q(&m.env(), n)
        .as_ref()
        .map(|c| c.view())
    {
        Some(ConstantInfoView::CtorInfo { val }) => Ok(val.clone()),
        _ => throw(
            m,
            m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                "` is not a constructor"
            ),
        ),
    }
}

/// `withImplicitBinderInfos xs k`.
fn with_implicit_binder_infos<T>(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let mut lctx = m.lctx().clone();
    for x in xs {
        if let ExprView::Fvar { fvar_id } = x.view() {
            lctx = crate::data::vocab::local_context::lctx_set_binder_info(
                lctx,
                fvar_id.clone(),
                BinderInfo::Implicit,
            );
        }
    }
    m.with_lctx(lctx, k)
}

/// `mkFreshExprSyntheticOpaqueMVar type`.
fn mk_synthetic_opaque(m: &mut MetaM<'_>, ty: Expr) -> R<Expr> {
    crate::meta::imports::mk_fresh_expr_mvar(
        m,
        Some(ty),
        MetavarKind::SyntheticOpaque,
        Name::anonymous(),
    )
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a fresh metavariable"),
    }
}

/// `mkAnd? args`.
fn mk_and_q(args: &[Expr]) -> Option<Expr> {
    let (last, rest) = args.split_last()?;
    let mut result = last.clone();
    for arg in rest.iter().rev() {
        result = app_n(konst(N_AND.get(), List::nil()), &[arg.clone(), result]);
    }
    Some(result)
}

/// `elimOptParam type`.
pub fn elim_opt_param(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    ty: &Expr,
) -> crate::core::rt::core_m::CoreResult<Expr> {
    use crate::meta::transform::Step;
    let mut pre = |_: &mut crate::core::rt::core_m::CoreM<'_>, e: &Expr| {
        if crate::data::vocab::expr::is_app_of_arity(e, N_OPT_PARAM.get(), Nat::small(2)) {
            Ok(Step::Visit(e.get_app_args()[0].clone()))
        } else {
            Ok(Step::Continue(None))
        }
    };
    let mut post = |_: &mut crate::core::rt::core_m::CoreM<'_>, e: &Expr| Ok(Step::Done(e.clone()));
    crate::meta::transform::core_transform(m, ty, &mut pre, &mut post)
}

/// `mkEqs args1 args2 skipIfPropOrEq`.
fn mk_eqs(
    m: &mut MetaM<'_>,
    args1: &[Expr],
    args2: &[Expr],
    skip_if_prop_or_eq: bool,
) -> R<Vec<Expr>> {
    let mut eqs = Vec::new();
    for (a1, a2) in args1.iter().zip(args2) {
        let a1_type = m.infer_type(a1.clone())?;
        if !skip_if_prop_or_eq {
            eqs.push(mk_eq_heq(m, a1.clone(), a2.clone())?);
        } else if !crate::meta::infer_type::is_prop(m, &a1_type)? && a1 != a2 {
            eqs.push(mk_eq_heq(m, a1.clone(), a2.clone())?);
        }
    }
    Ok(eqs)
}

/// `mkInjectiveTheoremTypeCore? ctorVal useEq`.
fn mk_injective_theorem_type_core_q(
    m: &mut MetaM<'_>,
    ctor: &ConstructorVal,
    use_eq: bool,
) -> R<Option<Expr>> {
    let us = us_of(ctor);
    let cname = ctor_name(ctor);
    let ty0 = ctor.to_constant_val().r#type().clone();
    let ty = elim_opt_param(m.core_mut(), &ty0)?;
    let num_params = usize_of(ctor.num_params());
    m.forall_telescope_reducing_aux(ty, Some(num_params), false, false, |m, params, ty| {
        let params = params.to_vec();
        m.forall_telescope(ty.clone(), false, |m, args1, result_type| {
            let args1 = args1.to_vec();
            let k = |m: &mut MetaM<'_>, args2: &[Expr], args2_new: &[Expr]| -> R<Option<Expr>> {
                let lhs = app_n(app_n(konst(&cname, us.clone()), &params), &args1);
                let rhs = app_n(app_n(konst(&cname, us.clone()), &params), args2);
                let eq = mk_eq(m, lhs, rhs)?;
                let eqs = mk_eqs(m, &args1, args2, true)?;
                let Some(and_eqs) = mk_and_q(&eqs) else {
                    return Ok(None);
                };
                let result = if use_eq {
                    mk_eq(m, eq, and_eqs)?
                } else {
                    mk_arrow(m, eq, and_eqs)?
                };
                let r = forall_fvars(m, args2_new, result)?;
                let r = forall_fvars(m, &args1, r)?;
                Ok(Some(forall_fvars(m, &params, r)?))
            };
            #[allow(clippy::too_many_arguments)]
            fn mk_args2(
                m: &mut MetaM<'_>,
                cname: &Name,
                use_eq: bool,
                args1: &[Expr],
                result_type: &Expr,
                i: usize,
                ty: Expr,
                args2: Vec<Expr>,
                args2_new: Vec<Expr>,
                k: &dyn Fn(&mut MetaM<'_>, &[Expr], &[Expr]) -> R<Option<Expr>>,
            ) -> R<Option<Expr>> {
                if i >= args1.len() {
                    return k(m, &args2, &args2_new);
                }
                let t = m.whnf(ty)?;
                let ExprView::ForallE {
                    binder_name: n,
                    binder_type: d,
                    body: b,
                    ..
                } = t.view()
                else {
                    return throw(
                        m,
                        m!("unexpected constructor type for `", name_msg(cname), "`"),
                    );
                };
                let (n, d, b) = (n.clone(), d.clone(), b.clone());
                let arg1 = args1[i].clone();
                let lctx = m.lctx().clone();
                if crate::meta::small_utils::occurs_or_in_type(&lctx, &arg1, result_type) {
                    let mut a2 = args2;
                    a2.push(arg1.clone());
                    return mk_args2(
                        m,
                        cname,
                        use_eq,
                        args1,
                        result_type,
                        i + 1,
                        slean_leanobj::instantiate::instantiate1(&b, &arg1),
                        a2,
                        args2_new,
                        k,
                    );
                }
                let bi = if use_eq {
                    BinderInfo::Default
                } else {
                    BinderInfo::Implicit
                };
                m.with_local_decl(n, bi, d, |m, arg2| {
                    let mut a2 = args2.clone();
                    a2.push(arg2.clone());
                    let mut a2n = args2_new.clone();
                    a2n.push(arg2.clone());
                    mk_args2(
                        m,
                        cname,
                        use_eq,
                        args1,
                        result_type,
                        i + 1,
                        slean_leanobj::instantiate::instantiate1(&b, &arg2),
                        a2,
                        a2n,
                        k,
                    )
                })
            }
            if use_eq {
                mk_args2(
                    m,
                    &cname,
                    use_eq,
                    &args1,
                    &result_type,
                    0,
                    ty.clone(),
                    Vec::new(),
                    Vec::new(),
                    &k,
                )
            } else {
                let mut all = params.clone();
                all.extend(args1.iter().cloned());
                with_implicit_binder_infos(m, &all, |m| {
                    mk_args2(
                        m,
                        &cname,
                        use_eq,
                        &args1,
                        &result_type,
                        0,
                        ty.clone(),
                        Vec::new(),
                        Vec::new(),
                        &k,
                    )
                })
            }
        })
    })
}

/// `injTheoremFailureHeader ctorName`.
fn inj_theorem_failure_header(ctor: &Name) -> MessageData {
    m!(
        "failed to prove injectivity theorem for constructor `",
        name_msg(ctor),
        "`, use 'set_option genInjectivity false' to disable the generation"
    )
}

/// `splitAndAssumption mvarId ctorName`.
fn split_and_assumption(m: &mut MetaM<'_>, mvar_id: MVarId, ctor: &Name) -> R<()> {
    let goals = crate::meta::meta_tactic::apply::exports::split_and(m, mvar_id)?;
    for g in goals.iter() {
        if !crate::meta::meta_tactic::assumption::exports::assumption_core(m, g.clone())? {
            let msg = m!(
                inj_theorem_failure_header(ctor),
                crate::core::rt::message::indent_d(MessageData::of_goal(g.clone()))
            );
            return throw(m, msg);
        }
    }
    Ok(())
}

/// `solveEqOfCtorEq ctorName mvarId h`.
fn solve_eq_of_ctor_eq(m: &mut MetaM<'_>, ctor: &Name, mvar_id: MVarId, h: FVarId) -> R<()> {
    if is_tracing_enabled_for(m.inner(), C_META_INJECTIVE.get()) {
        let msg = m!(
            "solving injectivity goal for ",
            name_msg(ctor),
            " with hypothesis ",
            Expr::fvar(h.clone()),
            " at\n",
            MessageData::of_goal(mvar_id.clone())
        );
        add_trace(m, C_META_INJECTIVE.get(), msg)?;
    }
    let r = crate::meta::meta_tactic::injection::exports::injection(m, mvar_id, h, List::nil())?;
    match r.view() {
        InjectionResultView::Subgoal { mvar_id, .. } => {
            split_and_assumption(m, mvar_id.clone(), ctor)
        }
        _ => crate::meta::imports::panic_meta(
            m,
            "_private.Lean.Meta.Injective.0.Lean.Meta.solveEqOfCtorEq",
            "Lean.Meta.Injective",
            96,
            30,
            "unreachable code has been reached",
        ),
    }
}

/// `mkInjectiveTheoremValue ctorName targetType`.
fn mk_injective_theorem_value(m: &mut MetaM<'_>, ctor: &Name, target_type: Expr) -> R<Expr> {
    m.forall_telescope_reducing(target_type, false, false, |m, xs, ty| {
        let mvar = mk_synthetic_opaque(m, ty)?;
        let h = match xs.last().map(|x| x.view()) {
            Some(ExprView::Fvar { fvar_id }) => fvar_id.clone(),
            _ => unreachable!("forallTelescopeReducing binds free variables"),
        };
        solve_eq_of_ctor_eq(m, ctor, mvar_id_of(&mvar), h)?;
        lambda_fvars(m, xs, mvar)
    })
}

fn thm_decl(name: Name, lps: List<Name>, ty: Expr, value: Expr) -> Declaration {
    let all = List::cons(name.clone(), List::nil());
    Declaration::thm_decl(TheoremVal::mk(ConstantVal::mk(name, lps, ty), value, all))
}

fn add_decl(m: &mut MetaM<'_>, d: Declaration) -> R<()> {
    crate::env::add_decl::add_decl(m.core_mut(), d, false)?;
    Ok(())
}

/// `withTraceNode `Meta.injective (fun _ => return msg) k`.
fn trace_node<T>(
    m: &mut MetaM<'_>,
    msg: MessageData,
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    with_trace_node(
        m,
        C_META_INJECTIVE.get(),
        default_trace_result,
        move |_, _| Ok(msg),
        k,
        true,
        "",
    )
}

fn trace_type(m: &mut MetaM<'_>, ty: &Expr) -> R<()> {
    if is_tracing_enabled_for(m.inner(), C_META_INJECTIVE.get()) {
        add_trace(m, C_META_INJECTIVE.get(), m!("type: ", ty.clone()))?;
    }
    Ok(())
}

/// `mkInjectiveTheorem ctorVal`.
fn mk_injective_theorem(m: &mut MetaM<'_>, ctor: &ConstructorVal) -> R<()> {
    let cname = ctor_name(ctor);
    let name = crate::meta::injective::exports::mk_injective_theorem_name_for(cname.clone());
    let msg = m!("generating `", name_msg(&name), "`");
    trace_node(m, msg, |m| {
        let Some(ty) = mk_injective_theorem_type_core_q(m, ctor, false)? else {
            return Ok(());
        };
        trace_type(m, &ty)?;
        let value = mk_injective_theorem_value(m, &cname, ty.clone())?;
        let ty = m.instantiate_mvars(ty);
        let value = m.instantiate_mvars(value);
        add_decl(m, thm_decl(name.clone(), level_params(ctor), ty, value))
    })
}

/// `mkInjectiveEqTheoremValue ctorVal targetType`.
fn mk_injective_eq_theorem_value(
    m: &mut MetaM<'_>,
    ctor: &ConstructorVal,
    target_type: Expr,
) -> R<Expr> {
    let cname = ctor_name(ctor);
    m.forall_telescope_reducing(target_type, false, false, |m, xs, ty| {
        let mvar = mk_synthetic_opaque(m, ty)?;
        let cfg = ApplyConfig::mk(ApplyNewGoals::NonDependentFirst, true, false, true);
        let goals = crate::meta::meta_tactic::apply::exports::apply(
            m,
            mvar_id_of(&mvar),
            konst(N_EQ_PROP_INTRO.get(), List::nil()),
            cfg,
            lean_types::Option::none(),
        )?;
        let goals: Vec<MVarId> = goals.iter().cloned().collect();
        let [g1, g2] = goals.as_slice() else {
            return throw(m, m!(
                "unexpected number of subgoals when proving injective theorem for constructor `",
                name_msg(&cname),
                "`"
            ));
        };
        let inj_name = crate::meta::injective::exports::mk_injective_theorem_name_for(cname.clone());
        let inj_prf = app_n(konst(&inj_name, us_of(ctor)), xs);
        crate::meta::imports::mvar_id_assign(m, g1.clone(), inj_prf)?;
        let mut g2 = g2.clone();
        loop {
            let t = m.get_mvar_decl(&g2)?.r#type().clone();
            // `t.arrow?`.
            let arrow = match t.view() {
                ExprView::ForallE { binder_type, body, .. } if !crate::data::vocab::expr::has_loose_bvars(body) => {
                    Some((binder_type.clone(), body.clone()))
                }
                _ => None,
            };
            let Some((conj, body)) = arrow else { break };
            if let Some(a) = crate::meta::expr_match::safe::app_args_m(m, &conj, N_AND.get(), 2) {
                let helper = app_n(konst(N_INJ_EQ_HELPER.get(), List::nil()), &[a[0].clone(), a[1].clone(), body]);
                let gs = crate::meta::meta_tactic::apply::exports::apply_n(m, g2.clone(), helper, Nat::small(1), true)?;
                let gs: Vec<MVarId> = gs.iter().cloned().collect();
                let [g] = gs.as_slice() else {
                    return throw(m, m!("unexpected number of goals after applying `Lean.and_imp`"));
                };
                g2 = g.clone();
            }
            let r = crate::meta::meta_tactic::subst::exports::intro_subst_eq(m, g2.clone(), false)?;
            g2 = r.snd().clone();
        }
        let saved = g2.clone();
        match crate::meta::meta_tactic::refl::exports::refl(m, saved, true) {
            Ok(_) => {}
            Err(ex) => {
                if !crate::meta::meta_basic::caught(&ex) {
                    return Err(ex);
                }
                return throw(m, inj_theorem_failure_header(&cname));
            }
        }
        lambda_fvars(m, xs, mvar)
    })
}

/// `mkInjectiveEqTheorem ctorVal`.
fn mk_injective_eq_theorem(m: &mut MetaM<'_>, ctor: &ConstructorVal) -> R<()> {
    let cname = ctor_name(ctor);
    let name = crate::meta::injective::exports::mk_injective_eq_theorem_name_for(cname.clone());
    let msg = m!("generating `", name_msg(&name), "`");
    trace_node(m, msg, |m| {
        let Some(ty) = mk_injective_theorem_type_core_q(m, ctor, true)? else {
            return Ok(());
        };
        trace_type(m, &ty)?;
        let value = mk_injective_eq_theorem_value(m, ctor, ty.clone())?;
        let ty = m.instantiate_mvars(ty);
        let value = m.instantiate_mvars(value);
        add_decl(m, thm_decl(name.clone(), level_params(ctor), ty, value))?;
        crate::simp::simp_theorems::exports::meta_add_simp_theorem(
            m,
            crate::lean_globals::lean::meta::tactic::simp::attr::SIMP_EXTENSION
                .get()
                .clone(),
            name.clone(),
            true,
            false,
            lean_types::lean::attributes::AttributeKind::from_repr(0),
            Nat::small(1000),
        )?;
        Ok(())
    })
}

/// `withExporting (isExporting := e) k`.
fn with_exporting<T>(
    m: &mut MetaM<'_>,
    is_exporting: bool,
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    crate::meta::imports::with_exporting(m, is_exporting, k)
}

/// `mkInjectiveTheorems declName`.
pub fn mk_injective_theorems(m: &mut MetaM<'_>, decl_name: &Name) -> R<()> {
    // The `(← isInductivePredicate declName)` in the condition runs first.
    let is_ind_pred =
        crate::meta::basic_misc::exports::is_inductive_predicate(m, decl_name.clone())?;
    let has_prop_intro =
        crate::env::environment::contains(m.env(), N_EQ_PROP_INTRO.get().clone(), true);
    let (gen_name, gen_default) = crate::core::rt::imports::bool_option(
        crate::lean_globals::lean::meta::injective::GEN_INJECTIVITY.get(),
    );
    let gen_inj = crate::data::data::options::get_bool(m.options(), &gen_name, gen_default);
    if !(has_prop_intro && gen_inj && !is_ind_pred) {
        return Ok(());
    }
    trace_node(m, name_msg(decl_name), |m| {
        let info = match crate::meta::imports::environment_find_q(&m.env(), decl_name)
            .as_ref()
            .map(|c| c.view())
        {
            Some(ConstantInfoView::InductInfo { val }) => val.clone(),
            _ => {
                return throw(
                    m,
                    m!(
                        "`",
                        crate::data::vocab::message_format::of_const_name_port(
                            decl_name.clone(),
                            false
                        ),
                        "` is not an inductive type"
                    ),
                );
            }
        };
        if info.is_unsafe() {
            return Ok(());
        }
        let ctors: Vec<Name> = info.ctors().iter().cloned().collect();
        m.with_local_context(
            crate::core::rt::imports::local_context_empty(),
            LArray::new(),
            |m| {
                for ctor in &ctors {
                    with_exporting(m, !crate::core::private_name::is_private_name(ctor), |m| {
                        let ctor_val = get_const_info_ctor(m, ctor)?;
                        if usize_of(ctor_val.num_fields()) > 0 {
                            mk_injective_theorem(m, &ctor_val)?;
                            mk_injective_eq_theorem(m, &ctor_val)?;
                        }
                        Ok(())
                    })?;
                }
                Ok(())
            },
        )
    })
}

/// `getCtorAppIndices? ctorApp`.
pub fn get_ctor_app_indices_q(m: &mut MetaM<'_>, ctor_app: &Expr) -> R<Option<Vec<Expr>>> {
    let t = m.infer_type(ctor_app.clone())?;
    let ty = crate::meta::imports::whnf_d(m, t)?;
    let ExprView::Const { decl_name, .. } = ty.get_app_fn().view() else {
        return Ok(None);
    };
    let decl_name = decl_name.clone();
    let Some(cinfo) = crate::meta::imports::environment_find_q(&m.env(), &decl_name) else {
        return crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(m, decl_name)
            .map(|_| unreachable!("a throw returned"));
    };
    let ConstantInfoView::InductInfo { val } = cinfo.view() else {
        return Ok(None);
    };
    if usize_of(val.num_indices()) == 0 {
        return Ok(Some(Vec::new()));
    }
    let args = ty.get_app_args();
    Ok(Some(
        args.iter()
            .skip(usize_of(val.num_params()))
            .cloned()
            .collect(),
    ))
}

struct HInjType {
    thm_type: Expr,
    us: List<Level>,
    num_indices: usize,
}

/// `mkHInjType? ctorVal`.
fn mk_hinj_type_q(m: &mut MetaM<'_>, ctor: &ConstructorVal) -> R<Option<HInjType>> {
    let us = us_of(ctor);
    let cname = ctor_name(ctor);
    let num_params = usize_of(ctor.num_params());
    let ty0 = ctor.to_constant_val().r#type().clone();
    let ty = elim_opt_param(m.core_mut(), &ty0)?;
    m.forall_telescope(ty.clone(), false, |m, args1, _| {
        let args1 = args1.to_vec();
        with_implicit_binder_infos(m, &args1.clone(), |m| {
            let params1: Vec<Expr> = args1.iter().take(num_params).cloned().collect();
            let k = |m: &mut MetaM<'_>, args2: &[Expr]| -> R<Option<HInjType>> {
                let params2: Vec<Expr> = args2.iter().take(num_params).cloned().collect();
                let lhs = app_n(konst(&cname, us.clone()), &args1);
                let rhs = app_n(konst(&cname, us.clone()), args2);
                let eq = mk_eq_heq(m, lhs.clone(), rhs.clone())?;
                let eqs = mk_eqs(m, &args1, args2, true)?;
                let Some(and_eqs) = mk_and_q(&eqs) else {
                    return Ok(None);
                };
                let result = mk_arrow(m, eq, and_eqs)?;
                let Some(idxs1) = get_ctor_app_indices_q(m, &lhs)? else {
                    return Ok(None);
                };
                let Some(idxs2) = get_ctor_app_indices_q(m, &rhs)? else {
                    return Ok(None);
                };
                let mut l1 = params1.clone();
                l1.extend(idxs1.iter().cloned());
                let mut l2 = params2;
                l2.extend(idxs2.iter().cloned());
                let idx_eqs = mk_eqs(m, &l1, &l2, false)?;
                let result = crate::env::core_m_ops::mk_arrow_n(
                    m.core_mut(),
                    &LArray::from_vec(idx_eqs),
                    result,
                )?;
                let r = forall_fvars(m, args2, result)?;
                let thm_type = forall_fvars(m, &args1, r)?;
                Ok(Some(HInjType {
                    thm_type,
                    us: us.clone(),
                    num_indices: idxs1.len(),
                }))
            };
            fn mk_args2(
                m: &mut MetaM<'_>,
                cname: &Name,
                args1: &[Expr],
                i: usize,
                ty: Expr,
                args2: Vec<Expr>,
                k: &dyn Fn(&mut MetaM<'_>, &[Expr]) -> R<Option<HInjType>>,
            ) -> R<Option<HInjType>> {
                if i >= args1.len() {
                    return k(m, &args2);
                }
                let t = m.whnf(ty)?;
                let ExprView::ForallE {
                    binder_name: n,
                    binder_type: d,
                    body: b,
                    ..
                } = t.view()
                else {
                    return throw(
                        m,
                        m!("unexpected constructor type for `", name_msg(cname), "`"),
                    );
                };
                let (n, d, b) = (n.clone(), d.clone(), b.clone());
                m.with_local_decl(n, BinderInfo::Implicit, d, |m, arg2| {
                    let mut a2 = args2.clone();
                    a2.push(arg2.clone());
                    mk_args2(
                        m,
                        cname,
                        args1,
                        i + 1,
                        slean_leanobj::instantiate::instantiate1(&b, &arg2),
                        a2,
                        k,
                    )
                })
            }
            mk_args2(m, &cname, &args1, 0, ty.clone(), Vec::new(), &k)
        })
    })
}

/// `failedToGenHInj ctorVal`.
fn failed_to_gen_hinj<T>(m: &mut MetaM<'_>, ctor: &ConstructorVal) -> R<T> {
    throw(
        m,
        m!(
            "failed to generate heterogeneous injectivity theorem for `",
            name_msg(&ctor_name(ctor)),
            "`"
        ),
    )
}

/// `mkHInjectiveTheoremValue? ctorVal typeInfo`.
fn mk_hinjective_theorem_value_q(
    m: &mut MetaM<'_>,
    ctor: &ConstructorVal,
    info: &HInjType,
) -> R<Option<Expr>> {
    let induct = ctor.induct().clone();
    let num_params = usize_of(ctor.num_params());
    m.forall_telescope_reducing(info.thm_type.clone(), false, false, |m, xs, ty| {
        let no_confusion_name = Name::str(induct.clone(), lean_obj::LString::new("noConfusion"));
        let no_confusion = konst(
            &no_confusion_name,
            List::cons(Level::zero(), info.us.clone()),
        );
        let no_confusion = Expr::app(no_confusion, ty);
        let n = xs
            .len()
            .saturating_sub(num_params)
            .saturating_sub(info.num_indices)
            .saturating_sub(1);
        let eqs: Vec<Expr> = xs.iter().skip(n).cloned().collect();
        let mut args1 = Vec::with_capacity(eqs.len());
        let mut args2 = Vec::with_capacity(eqs.len());
        for x in &eqs {
            let t = m.infer_type(x.clone())?;
            if let Some(a) = crate::meta::expr_match::safe::app_args_m(m, &t, N_EQ.get(), 3) {
                args1.push(a[1].clone());
                args2.push(a[2].clone());
            } else if let Some(a) = crate::meta::expr_match::safe::app_args_m(m, &t, N_HEQ.get(), 4)
            {
                args1.push(a[1].clone());
                args2.push(a[3].clone());
            } else {
                return failed_to_gen_hinj(m, ctor);
            }
        }
        let no_confusion = app_n(app_n(app_n(no_confusion, &args1), &args2), &eqs);
        let nt = m.infer_type(no_confusion.clone())?;
        let nt = m.whnf(nt)?;
        let ExprView::ForallE { binder_type: d, .. } = nt.view() else {
            return failed_to_gen_hinj(m, ctor);
        };
        let mvar = mk_synthetic_opaque(m, d.clone())?;
        let no_confusion = Expr::app(no_confusion, mvar.clone());
        let r = crate::meta::meta_tactic::intro::exports::intros(m, mvar_id_of(&mvar))?;
        split_and_assumption(m, r.snd().clone(), &ctor_name(ctor))?;
        let result = m.instantiate_mvars(no_confusion);
        Ok(Some(lambda_fvars(m, xs, result)?))
    })
}

/// `mkHInjectiveTheorem? thmName ctorVal`.
pub fn mk_hinjective_theorem_q(
    m: &mut MetaM<'_>,
    thm_name: &Name,
    ctor: &ConstructorVal,
) -> R<Option<TheoremVal>> {
    let Some(info) = mk_hinj_type_q(m, ctor)? else {
        return Ok(None);
    };
    let Some(value) = mk_hinjective_theorem_value_q(m, ctor, &info)? else {
        return Ok(None);
    };
    Ok(Some(TheoremVal::mk(
        ConstantVal::mk(thm_name.clone(), level_params(ctor), info.thm_type.clone()),
        value,
        List::cons(thm_name.clone(), List::nil()),
    )))
}

crate::static_name! {
    N_INJ_SUFFIX = "inj";
    N_INJ_EQ_SUFFIX = "injEq";
}

/// `mkHInjectiveTheoremNameFor ctorName`: `ctorName.str "hinj"` (`Name.str`, not `++`).
pub fn mk_h_injective_theorem_name_for(ctor_name: Name) -> Name {
    Name::str(ctor_name, lean_obj::LString::new("hinj"))
}

/// `mkInjectiveTheoremNameFor ctorName`: `ctorName ++ `inj`.
pub fn mk_injective_theorem_name_for(ctor_name: Name) -> Name {
    slean_init::core_data::init::prelude::name_append(ctor_name, N_INJ_SUFFIX.get().clone())
}

/// `mkInjectiveEqTheoremNameFor ctorName`: `ctorName ++ `injEq`.
pub fn mk_injective_eq_theorem_name_for(ctor_name: Name) -> Name {
    slean_init::core_data::init::prelude::name_append(ctor_name, N_INJ_EQ_SUFFIX.get().clone())
}

/// The compiled entries.
pub mod exports {

    #[lean_obj::lean_export("Lean.Meta.mkHInjectiveTheoremNameFor")]
    pub fn mk_h_injective_theorem_name_for(ctor_name: Name) -> Name {
        super::mk_h_injective_theorem_name_for(ctor_name)
    }

    #[lean_obj::lean_export("Lean.Meta.mkInjectiveTheoremNameFor")]
    pub fn mk_injective_theorem_name_for(ctor_name: Name) -> Name {
        super::mk_injective_theorem_name_for(ctor_name)
    }
    #[lean_obj::lean_export("Lean.Meta.mkInjectiveEqTheoremNameFor")]
    pub fn mk_injective_eq_theorem_name_for(ctor_name: Name) -> Name {
        super::mk_injective_eq_theorem_name_for(ctor_name)
    }
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.elimOptParam", boxed)]
    pub fn elim_opt_param(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        ty: Expr,
    ) -> crate::core::rt::core_m::CoreResult<Expr> {
        super::elim_opt_param(m, &ty)
    }
    #[lean_obj::lean_export("Lean.Meta.mkInjectiveTheorems", boxed)]
    pub fn mk_injective_theorems(m: &mut MetaM<'_>, decl_name: Name) -> R<()> {
        super::mk_injective_theorems(m, &decl_name)
    }
    #[lean_obj::lean_export("Lean.Meta.getCtorAppIndices?", boxed)]
    pub fn get_ctor_app_indices_q(
        m: &mut MetaM<'_>,
        ctor_app: Expr,
    ) -> R<lean_types::Option<LArray<Expr>>> {
        Ok(lean_types::Option::from_option(
            super::get_ctor_app_indices_q(m, &ctor_app)?.map(LArray::from_vec),
        ))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Injective.0.Lean.Meta.mkHInjectiveTheorem?", boxed)]
    pub fn mk_hinjective_theorem_q(
        m: &mut MetaM<'_>,
        thm_name: Name,
        ctor: ConstructorVal,
    ) -> R<lean_types::Option<TheoremVal>> {
        Ok(lean_types::Option::from_option(
            super::mk_hinjective_theorem_q(m, &thm_name, &ctor)?,
        ))
    }
}
