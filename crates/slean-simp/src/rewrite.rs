//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Rewrite.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: rewriting with simp theorems (`rewrite?`,
//! `tryTheorem?`, `tryTheoremCore`) and discharging their hypotheses (`synthesizeArgs`,
//! `discharge?'`).

use crate::main::{with_simp_index_config, with_simp_meta_config};
use crate::runtime::*;
use crate::simp_theorems::{pp_origin, pp_simp_theorem};
use crate::types::{self as st, R, mk_result};
use lean_calls::lean as lc;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, SimpTheorem, SimpTheoremApi};
use slean_core::m;
use slean_core::rt::message::{indent_d, indent_expr, of_text_string};
use slean_core::rt::trace::{
    add_trace, default_trace_result, is_tracing_enabled_for, with_trace_node,
};
use slean_core::rt::views::*;

slean_core::static_name! {
    C_DISCHARGE = "Meta.Tactic.simp.discharge";
    C_DEBUG_SIMP = "Debug.Meta.Tactic.simp";
    C_REWRITE = "Meta.Tactic.simp.rewrite";
    C_UNIFY = "Meta.Tactic.simp.unify";
    C_BACKWARD_DEFEQ = "Meta.Tactic.simp.backwardDefEq";
}

/// `Simp.State.cache`'s index, and `SMap`'s fields (`map₁`, `map₂`, the byte `stage₁`).
const STATE_CACHE: usize = 0;

fn tracing(m: &mut SimpM<'_>, cls: &Name) -> bool {
    is_tracing_enabled_for(m.meta_m().inner(), cls)
}

fn trace(m: &mut SimpM<'_>, cls: &Name, msg: impl FnOnce(&mut SimpM<'_>) -> MessageData) -> R<()> {
    if tracing(m, cls) {
        let msg = msg(m);
        add_trace(m.meta_m(), cls, msg)?;
    }
    Ok(())
}

/// `opt.get (← getOptions)` for a `Bool` option.
fn option_bool(
    m: &mut SimpM<'_>,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
) -> bool {
    use lean_types::lean::data::options::OptionApi as _;
    let opts = m.meta_m().options().clone();
    slean_core::rt::imports::options_get_bool(&opts, opt.name(), opt.def_value().get())
}

/// `DischargeResult`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum DischargeResult {
    Proved,
    NotProved,
    MaxDepth,
    FailedAssign,
}

/// `withPreservedCache x`: the cache switched to stage 2 while `x` runs, its `map₂` and `stage₁`
/// put back afterwards (whatever happens).
fn with_preserved_cache<T>(m: &mut SimpM<'_>, f: impl FnOnce(&mut SimpM<'_>) -> R<T>) -> R<T> {
    let (saved_map2, saved_stage1) = m.with_simp_state(|s| {
        let c = s.cache().ctor().expect("SMap: a constructor");
        (c.field(1).clone(), c.u8(0))
    });
    m.modify_simp_state(|s| {
        set_cache(s, |c| {
            let cc = c.ctor().expect("SMap: a constructor");
            Obj::new_ctor(0, [cc.field(0).clone(), cc.field(1).clone()], 1)
                .u8(0, 0)
                .finish()
        })
    });
    let r = f(m);
    m.modify_simp_state(|s| {
        set_cache(s, |c| {
            let cc = c.ctor().expect("SMap: a constructor");
            Obj::new_ctor(0, [cc.field(0).clone(), saved_map2], 1)
                .u8(0, saved_stage1)
                .finish()
        })
    });
    r
}

fn set_cache(s: State, f: impl FnOnce(&Obj) -> Obj) -> State {
    let mut o = s.into_obj();
    {
        let mut sm = o.make_mut().expect("Simp.State: a constructor");
        let c = sm.take(STATE_CACHE);
        sm.set(STATE_CACHE, f(&c));
    }
    State::from_obj(o)
}

/// `(← getMethods).discharge? e`.
fn call_discharge(m: &mut SimpM<'_>, e: Expr) -> R<Option<Expr>> {
    let methods = m.methods().clone();
    let f = lean_obj::closure::Closure::cast_ref(methods.discharge_q()).clone();
    let r = f.call(m, vec![e.into_obj()]).map_err(Exception::from_obj)?;
    Ok(lean_types::Option::<Expr>::from_obj(r).get().cloned())
}

/// `discharge?' thmId x type`.
pub fn discharge_q_prime(m: &mut SimpM<'_>, thm_id: Origin, x: Expr, ty: Expr) -> R<bool> {
    let ty2 = ty.clone();
    let mut t = SimpTrace(m);
    let r = with_trace_node(
        &mut t,
        C_DISCHARGE.get(),
        default_trace_result,
        |_, r: &R<DischargeResult>| {
            let o = pp_origin(&thm_id);
            let check = of_text_string(lc::util::trace::CHECK_EMOJI.get().clone());
            let cross = of_text_string(lc::util::trace::CROSS_EMOJI.get().clone());
            Ok(match r {
                Ok(DischargeResult::Proved) => m!(o, " discharge ", check, indent_expr(&ty2)),
                Ok(DischargeResult::NotProved) => m!(o, " discharge ", cross, indent_expr(&ty2)),
                Ok(DischargeResult::MaxDepth) => {
                    m!(o, " discharge ", cross, " max depth", indent_expr(&ty2))
                }
                Ok(DischargeResult::FailedAssign) => {
                    m!(
                        o,
                        " discharge ",
                        cross,
                        " failed to assign proof",
                        indent_expr(&ty2)
                    )
                }
                Err(err) => m!(
                    o,
                    " discharge ",
                    cross,
                    indent_expr(&ty2),
                    indent_d(slean_core::rt::imports::exception_to_message_data(
                        err.clone()
                    ))
                ),
            })
        },
        |t| discharge_body(t.0, x, ty),
        true,
        "",
    )?;
    Ok(r == DischargeResult::Proved)
}

fn discharge_body(m: &mut SimpM<'_>, x: Expr, ty: Expr) -> R<DischargeResult> {
    let ctx = m.simp_ctx().clone();
    if ctx.discharge_depth() >= ctx.max_discharge_depth() {
        return Ok(DischargeResult::MaxDepth);
    }
    // `withIncDischargeDepth`.
    let ctx2 = ctx
        .clone()
        .with_discharge_depth(ctx.discharge_depth().wrapping_add(1));
    m.with_simp_ctx(&ctx2, |m| {
        let used = m.with_simp_state(|s| s.used_theorems().clone());
        match with_preserved_cache(m, |m| call_discharge(m, ty))? {
            Some(proof) => {
                if !m.meta_m().is_def_eq(x, proof)? {
                    m.modify_simp_state(|s| s.with_used_theorems(used));
                    return Ok(DischargeResult::FailedAssign);
                }
                Ok(DischargeResult::Proved)
            }
            None => {
                m.modify_simp_state(|s| s.with_used_theorems(used));
                Ok(DischargeResult::NotProved)
            }
        }
    })
}

/// `synthesizeArgs thmId bis xs`.
pub fn synthesize_args(
    m: &mut SimpM<'_>,
    thm_id: &Origin,
    bis: &[BinderInfo],
    xs: &[Expr],
) -> R<bool> {
    let skip_assigned_instances =
        option_bool(m, lc::meta::tactic::util::SKIP_ASSIGNED_INSTANCES.get());
    for (x, bi) in xs.iter().zip(bis.iter()) {
        let ty = m.meta_m().infer_type(x.clone())?;
        if !skip_assigned_instances
            && *bi == BinderInfo::InstImplicit
            && !synthesize_instance(m, thm_id, x, &ty)?
        {
            return Ok(false);
        }
        if m.meta_m().instantiate_mvars(x.clone()).is_mvar() {
            if lc::meta::basic::is_class_q(m.meta_m(), ty.clone())?
                .get()
                .is_some()
                && synthesize_instance(m, thm_id, x, &ty)?
            {
                continue;
            }
            if slean_meta::infer_type::is_prop(m.meta_m(), &ty)?
                && !discharge_q_prime(m, thm_id.clone(), x.clone(), ty.clone())?
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// `synthesizeArgs.synthesizeInstance x type`.
fn synthesize_instance(m: &mut SimpM<'_>, thm_id: &Origin, x: &Expr, ty: &Expr) -> R<bool> {
    use lean_types::lean::data::l_option::LOptionView;
    let r = lc::meta::synth_instance::try_synth_instance(
        m.meta_m(),
        ty.clone(),
        lean_types::Option::from_option(None),
    )?;
    match r.view() {
        LOptionView::Some { a0: val } => {
            let val = val.clone();
            let ok = m
                .meta_m()
                .with_transparency(slean_meta::basic::TransparencyMode::Instances, |m| {
                    m.is_def_eq(x.clone(), val.clone())
                })?;
            if ok {
                Ok(true)
            } else {
                trace(m, C_DISCHARGE.get(), |_| {
                    m!(
                        pp_origin(thm_id),
                        ", failed to assign instance",
                        indent_expr(ty),
                        "\nsynthesized value",
                        indent_expr(&val),
                        "\nis not definitionally equal to",
                        indent_expr(x)
                    )
                })?;
                Ok(false)
            }
        }
        _ => {
            trace(m, C_DISCHARGE.get(), |_| {
                m!(
                    pp_origin(thm_id),
                    ", failed to synthesize instance",
                    indent_expr(ty)
                )
            })?;
            Ok(false)
        }
    }
}

/// `useImplicitDefEqProof thm`.
fn use_implicit_def_eq_proof(m: &mut SimpM<'_>, thm: &SimpTheorem) -> bool {
    if thm.rfl() || (thm.backward_rfl() && option_bool(m, lc::def_eq_attrib::USE_BACKWARD.get())) {
        m.simp_ctx().config().implicit_def_eq_proofs()
    } else {
        false
    }
}

fn app_n(f: &Expr, xs: &[Expr]) -> Expr {
    xs.iter().fold(f.clone(), |f, x| Expr::app(f, x.clone()))
}

/// `tryTheoremCore lhs xs bis val type e thm numExtraArgs`.
#[allow(clippy::too_many_arguments)]
fn try_theorem_core(
    m: &mut SimpM<'_>,
    lhs: &Expr,
    xs: &[Expr],
    bis: &[BinderInfo],
    val: &Expr,
    ty: &Expr,
    e: &Expr,
    thm: &SimpTheorem,
    num_extra_args: usize,
) -> R<Option<SimpResult>> {
    st::record_tried_simp_theorem(m, thm.origin().clone())?;
    let mut extra_args = Vec::with_capacity(num_extra_args);
    let mut e = e.clone();
    for _ in 0..num_extra_args {
        extra_args.push(lc::expr::app_arg_bang(&e));
        e = lc::expr::app_fn_bang(&e);
    }
    extra_args.reverse();
    match try_theorem_core_go(m, lhs, xs, bis, val, ty, &e, thm)? {
        None => Ok(None),
        Some(r) => {
            if lc::meta::has_assignable_m_var::has_assignable_m_var(m.meta_m(), r.expr().clone())? {
                trace(m, C_REWRITE.get(), |_| {
                    m!(
                        pp_simp_theorem(thm),
                        ", resulting expression has unassigned metavariables"
                    )
                })?;
                return Ok(None);
            }
            Ok(Some(st::result_add_extra_args(
                m.meta_m(),
                &r,
                &extra_args,
            )?))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn try_theorem_core_go(
    m: &mut SimpM<'_>,
    lhs: &Expr,
    xs: &[Expr],
    bis: &[BinderInfo],
    val: &Expr,
    ty: &Expr,
    e: &Expr,
    thm: &SimpTheorem,
) -> R<Option<SimpResult>> {
    trace(m, C_DEBUG_SIMP.get(), |_| {
        m!(
            "trying ",
            pp_simp_theorem(thm),
            " to rewrite",
            indent_expr(e)
        )
    })?;
    if with_simp_meta_config(m, |m| m.meta_m().is_def_eq(lhs.clone(), e.clone()))? {
        if !synthesize_args(m, thm.origin(), bis, xs)? {
            return Ok(None);
        }
        let proof = if use_implicit_def_eq_proof(m, thm) {
            None
        } else {
            let proof = m.meta_m().instantiate_mvars(app_n(val, xs));
            if lc::meta::has_assignable_m_var::has_assignable_m_var(m.meta_m(), proof.clone())? {
                trace(m, C_REWRITE.get(), |_| {
                    m!(
                        pp_simp_theorem(thm),
                        ", has unassigned metavariables after unification"
                    )
                })?;
                return Ok(None);
            }
            Some(proof)
        };
        let rhs = lc::expr::app_arg_bang(&m.meta_m().instantiate_mvars(ty.clone()));
        if m.meta_m().instantiate_mvars(e.clone()) == rhs {
            trace(m, C_DEBUG_SIMP.get(), |_| {
                m!(
                    "Not applying ",
                    pp_simp_theorem(thm),
                    " with type",
                    indent_expr(ty),
                    "\nto",
                    indent_expr(e),
                    "\nas the result is structurally equal to the original expression"
                )
            })?;
            return Ok(None);
        }
        if thm.perm() {
            // `.reduceSimpleOnly`: how the discrimination tree was indexed (issue #1815).
            if !lc::meta::ac_lt::ac_lt(m.meta_m(), rhs.clone(), e.clone(), 1)? {
                trace(m, C_REWRITE.get(), |_| {
                    m!(
                        pp_simp_theorem(thm),
                        ", perm rejected ",
                        e.clone(),
                        " ==> ",
                        rhs.clone()
                    )
                })?;
                return Ok(None);
            }
        }
        trace(m, C_REWRITE.get(), |_| {
            m!(
                pp_simp_theorem(thm),
                ":",
                indent_expr(e),
                "\n==>",
                indent_expr(&rhs)
            )
        })?;
        let rhs = if lc::meta::binder_name_hint::has_binder_name_hint(ty) {
            lc::meta::binder_name_hint::resolve_binder_name_hint(m.meta_m().inner_mut(), rhs)?
        } else {
            rhs
        };
        st::record_simp_theorem(m, thm.origin().clone())?;
        Ok(Some(mk_result(rhs, proof, true)))
    } else {
        if !lhs.is_mvar() {
            trace(m, C_UNIFY.get(), |_| {
                m!(
                    pp_simp_theorem(thm),
                    ", failed to unify",
                    indent_expr(lhs),
                    "\nwith",
                    indent_expr(e)
                )
            })?;
        }
        Ok(None)
    }
}

/// `forallMetaTelescopeReducing (← inferType (← thm.getValue))`, then `whnf` of the instantiated
/// conclusion: `(val, xs, bis, type)`.
fn theorem_telescope(
    m: &mut SimpM<'_>,
    thm: &SimpTheorem,
) -> R<(Expr, Vec<Expr>, Vec<BinderInfo>, Expr)> {
    let val = lc::meta::tactic::simp::simp_theorems::get_value(m.meta_m(), thm.clone())?;
    let ty = m.meta_m().infer_type(val.clone())?;
    let t = lc::meta::basic::forall_meta_telescope_reducing(
        m.meta_m(),
        ty,
        lean_types::Option::from_option(None),
        0,
    )?;
    let xs: Vec<Expr> = t.fst().iter().cloned().collect();
    let bis: Vec<BinderInfo> = t.snd().fst().iter().map(|b| b.get()).collect();
    let ty = t.snd().snd().clone();
    let ty = m.meta_m().instantiate_mvars(ty);
    let ty = m.meta_m().whnf(ty)?;
    Ok((val, xs, bis, ty))
}

/// `tryTheoremWithExtraArgs? e thm numExtraArgs`.
pub fn try_theorem_with_extra_args_q(
    m: &mut SimpM<'_>,
    e: &Expr,
    thm: &SimpTheorem,
    num_extra_args: usize,
) -> R<Option<SimpResult>> {
    m.with_new_mctx_depth(false, |m| {
        let (val, xs, bis, ty) = theorem_telescope(m, thm)?;
        let lhs = lc::expr::app_arg_bang(&lc::expr::app_fn_bang(&ty));
        try_theorem_core(m, &lhs, &xs, &bis, &val, &ty, e, thm, num_extra_args)
    })
}

/// `tryTheorem? e thm`.
pub fn try_theorem_q(m: &mut SimpM<'_>, e: &Expr, thm: &SimpTheorem) -> R<Option<SimpResult>> {
    m.with_new_mctx_depth(false, |m| {
        let (val, xs, bis, ty) = theorem_telescope(m, thm)?;
        let lhs = lc::expr::app_arg_bang(&lc::expr::app_fn_bang(&ty));
        match try_theorem_core(m, &lhs, &xs, &bis, &val, &ty, e, thm, 0)? {
            Some(r) => Ok(Some(r)),
            None => {
                let lhs_num_args = lhs.get_app_num_args();
                let e_num_args = e.get_app_num_args();
                if e_num_args > lhs_num_args {
                    try_theorem_core(
                        m,
                        &lhs,
                        &xs,
                        &bis,
                        &val,
                        &ty,
                        e,
                        thm,
                        e_num_args - lhs_num_args,
                    )
                } else {
                    Ok(None)
                }
            }
        }
    })
}

/// `rewrite? e s erased tag rflOnly`.
pub fn rewrite_q(
    m: &mut SimpM<'_>,
    e: &Expr,
    s: &DiscrTree<SimpTheorem>,
    erased: &Obj,
    tag: &str,
    rfl_only: bool,
) -> R<Option<SimpResult>> {
    if m.simp_ctx().config().index() {
        rewrite_using_index_q(m, e, s, erased, tag, rfl_only)
    } else {
        rewrite_no_index_q(m, e, s, erased, tag, rfl_only)
    }
}

fn sort_by_priority<T>(v: &mut [T], prio: impl Fn(&T) -> Nat) {
    // `insertionSort fun e₁ e₂ => e₁.priority > e₂.priority`: stable, highest priority first.
    v.sort_by(|a, b| prio(b).cmp(&prio(a)));
}

fn rewrite_using_index_q(
    m: &mut SimpM<'_>,
    e: &Expr,
    s: &DiscrTree<SimpTheorem>,
    erased: &Obj,
    tag: &str,
    rfl_only: bool,
) -> R<Option<SimpResult>> {
    let candidates = with_simp_index_config(m, |m| {
        slean_meta::discr_tree::main::get_match_with_extra(m.meta_m(), s, e.clone())
    })?;
    if candidates.is_empty() {
        trace(m, C_DEBUG_SIMP.get(), |_| {
            m!("no theorems found for ", tag, "-rewriting ", e.clone())
        })?;
        return Ok(None);
    }
    let mut candidates: Vec<(SimpTheorem, usize)> = candidates
        .iter()
        .map(|p| (p.fst().clone(), p.snd().to_small().unwrap_or(usize::MAX)))
        .collect();
    sort_by_priority(&mut candidates, |c| c.0.priority().clone());
    let use_backward = option_bool(m, lc::def_eq_attrib::USE_BACKWARD.get());
    for (thm, num_extra_args) in candidates {
        m.meta_m().check_system("simp")?;
        if lc::meta::tactic::simp::rewrite::in_erased_set(erased, &thm) {
            continue;
        }
        if rfl_only && !(thm.rfl() || (use_backward && thm.backward_rfl())) {
            if option_bool(
                m,
                lc::meta::tactic::simp::simp_theorems::CHECK_DEF_EQ_ATTR.get(),
            ) && option_bool(
                m,
                lc::meta::tactic::simp::simp_theorems::USE_DEF_EQ_ATTR.get(),
            ) {
                check_def_eq_attr(m, &thm)?;
            }
            continue;
        }
        if let Some(result) = try_theorem_with_extra_args_q(m, e, &thm, num_extra_args)? {
            trace(m, C_DEBUG_SIMP.get(), |_| {
                m!("rewrite result ", e.clone(), " => ", result.expr().clone())
            })?;
            if rfl_only && !thm.rfl() && thm.backward_rfl() {
                trace(m, C_BACKWARD_DEFEQ.get(), |_| {
                    m!(
                        "used `[backward_defeq]` theorem ",
                        pp_origin(thm.origin()),
                        " to rewrite",
                        indent_expr(e)
                    )
                })?;
            }
            return Ok(Some(result));
        }
    }
    Ok(None)
}

/// `debug.tactic.simp.checkDefEqAttr`: warns about a theorem that was `rfl` before
/// `backward.dsimp.useDefEqAttr`.
fn check_def_eq_attr(m: &mut SimpM<'_>, thm: &SimpTheorem) -> R<()> {
    use lean_types::lean::data::options::OptionApi as _;
    let opt = lc::meta::tactic::simp::simp_theorems::USE_DEF_EQ_ATTR.get();
    let name = opt.name().clone();
    let proof = thm.proof().clone();
    // `withOptions f x`: `f` is `reportViolation` inside a computation recording its
    // dependencies.
    let recording = {
        use lean_types::lean::core_m::ContextApi as _;
        m.meta_m().inner().ctx().is_recording_deps()
    };
    let is_rfl_old = slean_meta::synth_instance::with_options_unrestricted_meta(
        m.meta_m(),
        |o| {
            if recording {
                lc::core_m::report_violation(o)
            } else {
                slean_core::rt::imports::options_set_bool(o, name.clone(), false)
            }
        },
        &|m| lc::meta::tactic::simp::simp_theorems::is_rfl_proof(m, proof.clone()),
    )?;
    if is_rfl_old {
        lc::meta::tactic::simp::rewrite::log_warning_at_rewrite_using_index(
            m,
            m!("theorem ", thm.proof().clone(), " is no longer rfl"),
        )?;
    }
    Ok(())
}

fn rewrite_no_index_q(
    m: &mut SimpM<'_>,
    e: &Expr,
    s: &DiscrTree<SimpTheorem>,
    erased: &Obj,
    tag: &str,
    rfl_only: bool,
) -> R<Option<SimpResult>> {
    let (candidates, num_args) = with_simp_index_config(m, |m| {
        slean_meta::discr_tree::main::get_match_liberal(m.meta_m(), s, e.clone())
    })?;
    if candidates.is_empty() {
        trace(m, C_DEBUG_SIMP.get(), |_| {
            m!("no theorems found for ", tag, "-rewriting ", e.clone())
        })?;
        return Ok(None);
    }
    let mut candidates: Vec<SimpTheorem> = candidates.iter().cloned().collect();
    sort_by_priority(&mut candidates, |c| c.priority().clone());
    let use_backward = option_bool(m, lc::def_eq_attrib::USE_BACKWARD.get());
    for thm in candidates {
        m.meta_m().check_system("simp")?;
        if lc::meta::tactic::simp::rewrite::in_erased_set(erased, &thm)
            || (rfl_only && !(thm.rfl() || (use_backward && thm.backward_rfl())))
        {
            continue;
        }
        let result = m.with_new_mctx_depth(false, |m| {
            let (val, xs, bis, ty) = theorem_telescope(m, &thm)?;
            let lhs = lc::expr::app_arg_bang(&lc::expr::app_fn_bang(&ty));
            let lhs_num_args = lhs.get_app_num_args();
            try_theorem_core(
                m,
                &lhs,
                &xs,
                &bis,
                &val,
                &ty,
                e,
                &thm,
                num_args.saturating_sub(lhs_num_args),
            )
        })?;
        if let Some(result) = result {
            trace(m, C_DEBUG_SIMP.get(), |_| {
                m!("rewrite result ", e.clone(), " => ", result.expr().clone())
            })?;
            if rfl_only && !thm.rfl() && thm.backward_rfl() {
                trace(m, C_BACKWARD_DEFEQ.get(), |_| {
                    m!(
                        "used `[backward_defeq]` theorem ",
                        pp_origin(thm.origin()),
                        " to rewrite",
                        indent_expr(e)
                    )
                })?;
            }
            diagnose_when_no_index(m, e, s, &thm)?;
            return Ok(Some(result));
        }
    }
    Ok(None)
}

/// `rewrite?.diagnoseWhenNoIndex thm`.
fn diagnose_when_no_index(
    m: &mut SimpM<'_>,
    e: &Expr,
    s: &DiscrTree<SimpTheorem>,
    thm: &SimpTheorem,
) -> R<()> {
    if st::diag_enabled(m) {
        let candidates = with_simp_index_config(m, |m| {
            slean_meta::discr_tree::main::get_match_with_extra(m.meta_m(), s, e.clone())
        })?;
        let addr = thm.as_obj().addr();
        if candidates.iter().any(|c| c.fst().as_obj().addr() == addr) {
            return Ok(());
        }
        st::record_theorem_with_bad_keys(m, thm.clone())?;
    }
    Ok(())
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {
    use super::*;

    pub fn discharge_q_prime(m: &mut SimpM<'_>, thm_id: Origin, x: Expr, ty: Expr) -> R<bool> {
        super::discharge_q_prime(m, thm_id, x, ty)
    }

    pub fn synthesize_args(
        m: &mut SimpM<'_>,
        thm_id: Origin,
        bis: LArray<lean_types::Boxed<BinderInfo>>,
        xs: &LArray<Expr>,
    ) -> R<bool> {
        let bis: Vec<BinderInfo> = bis.iter().map(|b| b.get()).collect();
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        super::synthesize_args(m, &thm_id, &bis, &xs)
    }

    pub fn try_theorem_with_extra_args_q(
        m: &mut SimpM<'_>,
        e: Expr,
        thm: SimpTheorem,
        num_extra_args: Nat,
    ) -> R<lean_types::Option<SimpResult>> {
        let n = num_extra_args.to_small().unwrap_or(usize::MAX);
        Ok(lean_types::Option::from_option(
            super::try_theorem_with_extra_args_q(m, &e, &thm, n)?,
        ))
    }

    pub fn try_theorem_q(
        m: &mut SimpM<'_>,
        e: Expr,
        thm: SimpTheorem,
    ) -> R<lean_types::Option<SimpResult>> {
        Ok(lean_types::Option::from_option(super::try_theorem_q(
            m, &e, &thm,
        )?))
    }

    pub fn rewrite_q(
        m: &mut SimpM<'_>,
        e: Expr,
        s: &DiscrTree<SimpTheorem>,
        erased: &Obj,
        tag: lean_obj::LString,
        rfl_only: bool,
    ) -> R<lean_types::Option<SimpResult>> {
        Ok(lean_types::Option::from_option(super::rewrite_q(
            m,
            &e,
            s,
            erased,
            tag.as_str(),
            rfl_only,
        )?))
    }
}
