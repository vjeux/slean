//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/Rewrite.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: rewriting with simp theorems (`rewrite?`,
//! `tryTheorem?`, `tryTheoremCore`) and discharging their hypotheses (`synthesizeArgs`,
//! `discharge?'`).

use crate::core::rt::message::{indent_d, indent_expr, of_text_string};
use crate::core::rt::trace::{
    add_trace, default_trace_result, is_tracing_enabled_for, with_trace_node,
};
use crate::core::rt::views::*;
use crate::m;
use crate::simp::main::{with_simp_index_config, with_simp_meta_config};
use crate::simp::runtime::*;
use crate::simp::simp_theorems::{pp_origin, pp_simp_theorem};
use crate::simp::simproc::SimprocsArray;
use crate::simp::types::{self as st, R, mk_result};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, SimpTheorem, SimpTheoremApi};
use lean_types::lean::meta::transform::{TransformStep, TransformStepApi, TransformStepView};

crate::static_name! {
    C_DISCHARGE = "Meta.Tactic.simp.discharge";
    C_DEBUG_SIMP = "Debug.Meta.Tactic.simp";
    C_REWRITE = "Meta.Tactic.simp.rewrite";
    C_UNIFY = "Meta.Tactic.simp.unify";
    C_BACKWARD_DEFEQ = "Meta.Tactic.simp.backwardDefEq";
    C_GROUND = "Meta.Tactic.simp.ground";
    N_EQ_REWRITE = "Eq";
    N_TRUE = "True";
    N_FALSE = "False";
    N_TRUE_B = "Bool.true";
    N_FALSE_B = "Bool.false";
    N_EQ_TRUE_OF_DECIDE = "eq_true_of_decide";
    N_EQ_FALSE_OF_DECIDE = "eq_false_of_decide";
    N_NAT = "Nat";
    N_INT = "Int";
    N_RFL = "rfl";
    N_EQ_MPR = "Eq.mpr";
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
    crate::data::data::options::get_bool(&opts, opt.name(), opt.def_value().get())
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
            let check = of_text_string(
                crate::lean_globals::lean::util::trace::CHECK_EMOJI
                    .get()
                    .clone(),
            );
            let cross = of_text_string(
                crate::lean_globals::lean::util::trace::CROSS_EMOJI
                    .get()
                    .clone(),
            );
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
                    indent_d(crate::core::rt::imports::exception_to_message_data(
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
    let ctx2 = crate::core::rt::core_m::copy_of(&ctx)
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
    let skip_assigned_instances = option_bool(
        m,
        crate::lean_globals::lean::meta::tactic::util::SKIP_ASSIGNED_INSTANCES.get(),
    );
    for (x, bi) in xs.iter().zip(bis.iter()) {
        let ty = m.meta_m().infer_type(x.clone())?;
        if !skip_assigned_instances
            && *bi == BinderInfo::InstImplicit
            && !synthesize_instance(m, thm_id, x, &ty)?
        {
            return Ok(false);
        }
        if m.meta_m().instantiate_mvars(x.clone()).is_mvar() {
            if crate::meta::basic_misc::exports::is_class_q(m.meta_m(), ty.clone())?
                .get()
                .is_some()
                && synthesize_instance(m, thm_id, x, &ty)?
            {
                continue;
            }
            if crate::meta::infer_type::is_prop(m.meta_m(), &ty)?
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
    let r = crate::meta::synth_instance::exports::try_synth_instance(
        m.meta_m(),
        ty.clone(),
        lean_types::Option::from_option(None),
    )?;
    match r.view() {
        LOptionView::Some { a0: val } => {
            let val = val.clone();
            let ok = m
                .meta_m()
                .with_transparency(crate::meta::basic::TransparencyMode::Instances, |m| {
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
    if thm.rfl()
        || (thm.backward_rfl()
            && option_bool(
                m,
                crate::lean_globals::lean::def_eq_attrib::USE_BACKWARD.get(),
            ))
    {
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
    // lean4#17034: the extra arguments are stripped in place for the match and collected only
    // after a rewrite (`e.appFn!` past the spine keeps Lean's panic through the compiled path).
    let mut stripped = e;
    for _ in 0..num_extra_args {
        match stripped.view() {
            ExprView::App { r#fn, .. } => stripped = r#fn,
            _ => {
                return try_theorem_core_compiled_args(
                    m,
                    lhs,
                    xs,
                    bis,
                    val,
                    ty,
                    e,
                    thm,
                    num_extra_args,
                );
            }
        }
    }
    match try_theorem_core_go(m, lhs, xs, bis, val, ty, stripped, thm)? {
        None => Ok(None),
        Some(r) => {
            if crate::meta::has_assignable_mvar::exports::has_assignable_mvar(
                m.meta_m(),
                r.expr().clone(),
            )? {
                trace(m, C_REWRITE.get(), |_| {
                    m!(
                        pp_simp_theorem(thm),
                        ", resulting expression has unassigned metavariables"
                    )
                })?;
                return Ok(None);
            }
            // `e`'s last `numExtraArgs` arguments, in order
            let mut extra_args = Vec::with_capacity(num_extra_args);
            let mut cur = e;
            for _ in 0..num_extra_args {
                if let ExprView::App { r#fn, arg } = cur.view() {
                    extra_args.push(arg.clone());
                    cur = r#fn;
                }
            }
            extra_args.reverse();
            Ok(Some(st::result_add_extra_args(
                m.meta_m(),
                &r,
                &extra_args,
            )?))
        }
    }
}

/// [`try_theorem_core`] with the extra arguments split off through the compiled `appArg!` and
/// `appFn!` (Lean's panics) when `e`'s spine is shorter than `numExtraArgs`.
#[allow(clippy::too_many_arguments)]
fn try_theorem_core_compiled_args(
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
    let mut extra_args = Vec::with_capacity(num_extra_args);
    let mut e = e.clone();
    for _ in 0..num_extra_args {
        extra_args.push(crate::data::vocab::expr::app_arg_bang(&e));
        e = crate::data::vocab::expr::app_fn_bang(&e);
    }
    extra_args.reverse();
    match try_theorem_core_go(m, lhs, xs, bis, val, ty, &e, thm)? {
        None => Ok(None),
        Some(r) => {
            if crate::meta::has_assignable_mvar::exports::has_assignable_mvar(
                m.meta_m(),
                r.expr().clone(),
            )? {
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
    // spec 023: a candidate whose left-hand side provably fails to unify with `e` skips the
    // unifier, its failure's effects made. A walk that does not reject leaves no trace: the
    // unifier runs from the state before it (the walk's `getFunInfo` calls can mint names the
    // unifier never mints, which shifted LCNF's fresh variables in 63 Mathlib modules).
    if crate::simp::simp_reject::ENABLED && !m.meta_m().options().has_trace() {
        let snapshot = crate::simp::simp_reject::snapshot(m.meta_m());
        let rejected = with_simp_meta_config(m, |m| {
            crate::simp::simp_reject::rigid_mismatch(m.meta_m(), lhs, e, xs)
        })?;
        if rejected.is_some() {
            slean_leanobj::abi::add_heartbeats(crate::simp::simp_reject::REJECT_HEARTBEATS);
            return Ok(None);
        }
        crate::simp::simp_reject::restore(m.meta_m(), &snapshot);
    }
    let unified = with_simp_meta_config(m, |m| m.meta_m().is_def_eq(lhs.clone(), e.clone()))?;
    if unified {
        if !synthesize_args(m, thm.origin(), bis, xs)? {
            return Ok(None);
        }
        let proof = if use_implicit_def_eq_proof(m, thm) {
            None
        } else {
            let proof = m.meta_m().instantiate_mvars(app_n(val, xs));
            if crate::meta::has_assignable_mvar::exports::has_assignable_mvar(
                m.meta_m(),
                proof.clone(),
            )? {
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
        let rhs = crate::data::vocab::expr::app_arg_bang(&m.meta_m().instantiate_mvars(ty.clone()));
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
            if !crate::meta::ac_lt::ac_lt(
                m.meta_m(),
                &rhs,
                e,
                crate::meta::ac_lt::ReduceMode::ReduceSimpleOnly,
            )? {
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
        let rhs = if crate::meta::binder_name_hint::has_binder_name_hint(ty) {
            crate::meta::binder_name_hint::resolve_binder_name_hint(m.meta_m().inner_mut(), &rhs)?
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
    let val = crate::simp::simp_theorems::get_value(m.meta_m(), thm)?;
    let ty = m.meta_m().infer_type(val.clone())?;
    let (xs, bis, ty) = crate::simp::main::forall_meta_telescope_reducing(m.meta_m(), ty)?;
    let ty = m.meta_m().instantiate_mvars(ty);
    // lean4#17034: a conclusion `@Eq α a b` is already in weak head normal form (`Eq` is an
    // inductive type, `whnf` returns it as is), so `whnf` runs only for other conclusions, or
    // when tracing could show its `Meta.whnf` node.
    let ty = if is_eq_app(&ty) && !m.meta_m().options().has_trace() {
        ty
    } else {
        m.meta_m().whnf(ty)?
    };
    Ok((val, xs, bis, ty))
}

/// `e.isAppOfArity ``Eq 3`, read in place.
fn is_eq_app(e: &Expr) -> bool {
    let mut f = e;
    for _ in 0..3 {
        let ExprView::App { r#fn, .. } = f.view() else {
            return false;
        };
        f = r#fn;
    }
    matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == N_EQ_REWRITE.get())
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
        let lhs =
            crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(&ty));
        try_theorem_core(m, &lhs, &xs, &bis, &val, &ty, e, thm, num_extra_args)
    })
}

/// `tryTheorem? e thm`.
pub fn try_theorem_q(m: &mut SimpM<'_>, e: &Expr, thm: &SimpTheorem) -> R<Option<SimpResult>> {
    m.with_new_mctx_depth(false, |m| {
        let (val, xs, bis, ty) = theorem_telescope(m, thm)?;
        let lhs =
            crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(&ty));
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
    // A tactic's code (`norm_cast`'s squash step, `Simp.rewrite?`'s callers) is answered by the
    // native engine (spec 027 FR27); this port's loop takes its own steps.
    let op = crate::meta::whnf_shadow::simp_native::Op::Rewrite {
        tree: s.as_obj().clone(),
        erased: erased.clone(),
        rfl_only,
    };
    if let Some(r) = exports::native_step::<lean_types::Option<SimpResult>>(m, e, op)? {
        return Ok(r.get().cloned());
    }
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
        crate::meta::discr_tree::main::get_match_with_extra(m.meta_m(), s, e.clone())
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
    let use_backward = option_bool(
        m,
        crate::lean_globals::lean::def_eq_attrib::USE_BACKWARD.get(),
    );
    for (thm, num_extra_args) in candidates {
        m.meta_m().check_system("simp")?;
        if exports::in_erased_set(erased, &thm) {
            continue;
        }
        if rfl_only && !(thm.rfl() || (use_backward && thm.backward_rfl())) {
            if option_bool(
                m,
                crate::lean_globals::lean::meta::tactic::simp::simp_theorems::CHECK_DEF_EQ_ATTR
                    .get(),
            ) && option_bool(
                m,
                crate::lean_globals::lean::meta::tactic::simp::simp_theorems::USE_DEF_EQ_ATTR.get(),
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
    let opt = crate::lean_globals::lean::meta::tactic::simp::simp_theorems::USE_DEF_EQ_ATTR.get();
    let name = opt.name().clone();
    let proof = thm.proof().clone();
    // `withOptions f x`: `f` is `reportViolation` inside a computation recording its
    // dependencies.
    let recording =
        lean_types::lean::core_m::ContextApi::is_recording_deps(m.meta_m().inner().ctx());
    let is_rfl_old = crate::meta::synth_instance::with_options_unrestricted_meta(
        m.meta_m(),
        |o| {
            if recording {
                crate::env::globals::core_report_violation(o)
            } else {
                crate::core::rt::imports::options_set_bool(o, name.clone(), false)
            }
        },
        &|m| crate::simp::simp_theorems::is_rfl_proof(m, &proof),
    )?;
    if is_rfl_old {
        crate::core::rt::log::log_warning(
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
        crate::meta::discr_tree::main::get_match_liberal(m.meta_m(), s, e.clone())
    })?;
    if candidates.is_empty() {
        trace(m, C_DEBUG_SIMP.get(), |_| {
            m!("no theorems found for ", tag, "-rewriting ", e.clone())
        })?;
        return Ok(None);
    }
    let mut candidates: Vec<SimpTheorem> = candidates.iter().cloned().collect();
    sort_by_priority(&mut candidates, |c| c.priority().clone());
    let use_backward = option_bool(
        m,
        crate::lean_globals::lean::def_eq_attrib::USE_BACKWARD.get(),
    );
    for thm in candidates {
        m.meta_m().check_system("simp")?;
        if exports::in_erased_set(erased, &thm)
            || (rfl_only && !(thm.rfl() || (use_backward && thm.backward_rfl())))
        {
            continue;
        }
        let result = m.with_new_mctx_depth(false, |m| {
            let (val, xs, bis, ty) = theorem_telescope(m, &thm)?;
            let lhs =
                crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(&ty));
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
            crate::meta::discr_tree::main::get_match_with_extra(m.meta_m(), s, e.clone())
        })?;
        let addr = thm.as_obj().addr();
        if candidates.iter().any(|c| c.fst().as_obj().addr() == addr) {
            return Ok(());
        }
        st::record_theorem_with_bad_keys(m, thm.clone())?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// The default simprocs and dischargers.

fn step_continue() -> Step {
    Step::r#continue(lean_types::Option::from_option(None))
}

fn dstep_continue() -> TransformStep {
    TransformStep::r#continue(lean_types::Option::from_option(None))
}

/// `andThen f g e` (`f >> g` on `Simproc`s).
pub fn and_then(
    m: &mut SimpM<'_>,
    e: &Expr,
    f: impl FnOnce(&mut SimpM<'_>, &Expr) -> R<Step>,
    g: impl FnOnce(&mut SimpM<'_>, &Expr) -> R<Step>,
) -> R<Step> {
    use lean_types::lean::meta::tactic::simp::types::StepView as V;
    let s = f(m, e)?;
    match s.view() {
        V::Done { .. } | V::Visit { .. } => Ok(s),
        V::Continue { e_q } => match e_q.get() {
            None => g(m, e),
            Some(r) => {
                let r = r.clone();
                let s2 = g(m, r.expr())?;
                st::mk_eq_trans_result_step(m.meta_m(), &r, s2)
            }
        },
    }
}

/// `dandThen f g e` (`f >> g` on `DSimproc`s).
pub fn dand_then(
    m: &mut SimpM<'_>,
    e: &Expr,
    f: impl FnOnce(&mut SimpM<'_>, &Expr) -> R<TransformStep>,
    g: impl FnOnce(&mut SimpM<'_>, &Expr) -> R<TransformStep>,
) -> R<TransformStep> {
    let s = f(m, e)?;
    match s.view() {
        TransformStepView::Done { .. } | TransformStepView::Visit { .. } => Ok(s),
        TransformStepView::Continue { e_q } => match e_q.get() {
            None => g(m, e),
            Some(e_new) => {
                let e_new = e_new.clone();
                g(m, &e_new)
            }
        },
    }
}

/// `withTransparency mode x` seen from `SimpM`.
pub(crate) fn with_transparency<T>(
    m: &mut SimpM<'_>,
    mode: crate::meta::basic::TransparencyMode,
    f: impl FnOnce(&mut SimpM<'_>) -> T,
) -> T {
    use lean_types::lean::meta::basic::ContextApi as _;
    if m.meta_m().transparency() == mode {
        return f(m);
    }
    let keyed = crate::meta::imports::config_with_key_set_transparency(
        mode as u8,
        m.meta_m().ctx().keyed_config().clone(),
    );
    let ctx = crate::core::rt::core_m::copy_of(m.meta_m().ctx()).with_keyed_config(keyed);
    crate::simp::main::with_meta_ctx(m, &ctx, f)
}

/// `simpUsingDecide e`.
pub fn simp_using_decide(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
    if !m.simp_ctx().config().decide() {
        return Ok(step_continue());
    }
    if e.has_fvar()
        || e.has_mvar()
        || crate::data::vocab::expr2::is_true(e.clone())
        || crate::data::vocab::expr2::is_false(e.clone())
    {
        return Ok(step_continue());
    }
    let e = e.clone();
    lean_obj::except::try_catch(
        m,
        |m| {
            let d = crate::meta::app_builder::exports::mk_decide(m.meta_m(), e.clone())?;
            let r = m
                .meta_m()
                .with_transparency(crate::meta::basic::TransparencyMode::Default, |mm| {
                    mm.whnf(d.clone())
                })?;
            let mk = |m: &mut SimpM<'_>, value: &Name, prop: &Name, thm: &Name| -> R<Step> {
                let c = Expr::r#const(value.clone(), List::nil());
                let refl = crate::meta::app_builder::exports::mk_eq_refl(m.meta_m(), c)?;
                let pr = [e.clone(), crate::data::vocab::expr::app_arg_bang(&d), refl]
                    .into_iter()
                    .fold(Expr::r#const(thm.clone(), List::nil()), Expr::app);
                Ok(Step::done(mk_result(
                    Expr::r#const(prop.clone(), List::nil()),
                    Some(pr),
                    true,
                )))
            };
            if r.is_const() && r.const_name() == Some(N_TRUE_B.get()) {
                mk(m, N_TRUE_B.get(), N_TRUE.get(), N_EQ_TRUE_OF_DECIDE.get())
            } else if r.is_const() && r.const_name() == Some(N_FALSE_B.get()) {
                mk(
                    m,
                    N_FALSE_B.get(),
                    N_FALSE.get(),
                    N_EQ_FALSE_OF_DECIDE.get(),
                )
            } else {
                Ok(step_continue())
            }
        },
        |_, _| Ok(step_continue()),
    )
}

/// `simpArith e`.
pub fn simp_arith(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
    use crate::simp::arith::{int, nat, util};
    if !m.simp_ctx().config().arith() {
        return Ok(step_continue());
    }
    let pair = |(r, h): (Expr, Expr)| Step::visit(mk_result(r, Some(h), true));
    if util::is_linear_cnstr(e) {
        if let Some(p) = nat::simp_cnstr_q(m.meta_m(), e)? {
            return Ok(pair(p));
        }
        if let Some(p) = int::simp_rel_q(m.meta_m(), e)? {
            return Ok(pair(p));
        }
        if let Some(p) = int::simp_eq_q(m.meta_m(), e)? {
            return Ok(pair(p));
        }
        return Ok(step_continue());
    }
    if let Some(alpha) = util::is_linear_term_q(e) {
        if crate::simp::arith::util::parent_is_target(m.simp_ctx().parent_q()) {
            return Ok(Step::r#continue(lean_types::Option::from_option(Some(
                mk_result(e.clone(), None, false),
            ))));
        }
        // `match_expr α with | Nat => … | Int => … | _ => .continue` (a `do` element).
        if crate::meta::expr_match::safe::app_args_m(m.meta_m(), &alpha, N_NAT.get(), 0).is_some() {
            if let Some(p) = nat::simp_expr_q(m.meta_m(), e)? {
                return Ok(pair(p));
            }
        } else if crate::meta::expr_match::safe::app_args_m(m.meta_m(), &alpha, N_INT.get(), 0)
            .is_some()
        {
            if let Some(p) = int::simp_expr_q(m.meta_m(), e)? {
                return Ok(pair(p));
            }
        } else {
            return Ok(step_continue());
        }
    }
    if util::is_dvd_cnstr(e) {
        if let Some(p) = int::simp_dvd_q(m.meta_m(), e)? {
            return Ok(pair(p));
        }
    }
    Ok(step_continue())
}

/// `simpMatchDiscrs? info e`.
pub fn simp_match_discrs_q(
    m: &mut SimpM<'_>,
    info: &lean_types::lean::meta::r#match::matcher_info::MatcherInfo,
    e: &Expr,
) -> R<Option<SimpResult>> {
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
    let num_args = e.get_app_num_args();
    let arity = crate::meta_match::match_::matcher_info::exports::arity(info)
        .to_small()
        .unwrap_or(usize::MAX);
    if num_args < arity {
        return Ok(None);
    }
    let prefix_size = info.num_params().to_small().unwrap_or(usize::MAX) + 1;
    let n = num_args - prefix_size;
    let f = crate::data::vocab::expr::strip_args_n(e, Nat::small(n));
    let infos =
        crate::meta::fun_info::exports::get_fun_info_n_args(m.meta_m(), f.clone(), Nat::small(n))?
            .param_info()
            .clone();
    let args = crate::data::vocab::expr_odb::entries::get_app_args_n(e.clone(), Nat::small(n));
    let mut r = st::result_of(f);
    let mut modified = false;
    let num_discrs = info.num_discrs().to_small().unwrap_or(usize::MAX);
    for i in 0..num_discrs {
        let arg = args
            .get(i)
            .cloned()
            .unwrap_or_else(|| Expr::bvar(Nat::small(0)));
        let fwd = infos.get(i).map(|p| p.has_fwd_deps());
        if fwd == Some(false) {
            let arg_new = st::simp(m, arg.clone())?;
            if arg_new.expr() != &arg {
                modified = true;
            }
            r = st::mk_congr(m.meta_m(), &r, &arg_new)?;
        } else {
            let t = m.meta_m().infer_type(r.expr().clone())?;
            let t = m.meta_m().whnf_d(t)?;
            if crate::data::vocab::expr::is_arrow(&t) {
                let arg_new = st::simp(m, arg.clone())?;
                if arg_new.expr() != &arg {
                    modified = true;
                }
                r = st::mk_congr(m.meta_m(), &r, &arg_new)?;
            } else {
                let arg_new = st::dsimp(m, arg.clone())?;
                if arg_new != arg {
                    modified = true;
                }
                r = st::mk_congr_fun(m.meta_m(), &r, arg_new)?;
            }
        }
    }
    if !modified {
        return Ok(None);
    }
    for i in num_discrs..args.len() {
        r = st::mk_congr_fun(m.meta_m(), &r, args.get(i).expect("in range").clone())?;
    }
    Ok(Some(r))
}

/// `{ origin := .decl n, proof := mkConst n, rfl := (← isRflTheorem n), backwardRfl := … }`.
fn eqn_simp_theorem(m: &mut SimpM<'_>, n: &Name) -> R<SimpTheorem> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::{
        OriginApi as _, SimpTheoremApi as _,
    };
    let rfl = crate::simp::simp_theorems::is_rfl_theorem(m.meta_m().inner_mut(), n)?;
    let backward_rfl =
        crate::simp::simp_theorems::is_backward_rfl_theorem(m.meta_m().inner_mut(), n)?;
    Ok(SimpTheorem::mk(
        LArray::new(),
        LArray::new(),
        Expr::r#const(n.clone(), List::nil()),
        Nat::small(1000),
        true,
        false,
        Origin::decl(n.clone(), true, false),
        rfl,
        backward_rfl,
    ))
}

/// `matchValueKey? e` (private): a normal form of `e` if it is a `match` value (a `String` or `Nat`
/// literal, …); two `match` values of the same type differ iff their normal forms are structurally
/// different.
fn match_value_key_q(m: &mut crate::meta::basic::MetaM<'_>, e: &Expr) -> R<Option<Expr>> {
    if !crate::meta_match::match_::value::is_match_value(m, e)? {
        return Ok(None);
    }
    let e = crate::meta::lit_values::norm_lit_value(m, e)?;
    Ok(Some(crate::meta_match::match_::value::norm_match_value(
        m, &e,
    )?))
}

/// `skipMatchEqn info discrValues matchEq` (private): whether the match equation `matchEq` cannot
/// rewrite a matcher application whose discriminants `discrValues` describe (`some v` for a value
/// with normal form `v`): one discriminant is a value and the equation's pattern for it a different
/// value.
fn skip_match_eqn(
    m: &mut crate::meta::basic::MetaM<'_>,
    info: &lean_types::lean::meta::r#match::matcher_info::MatcherInfo,
    discr_values: &[Option<Expr>],
    match_eq: &Name,
) -> R<bool> {
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
    let cval = crate::meta::imports::get_const_val(m, match_eq.clone())?;
    let body = crate::data::vocab::expr::get_forall_body(cval.r#type());
    let Some((_, lhs, _)) = crate::tactic::calls::eq_q(&body) else {
        return Ok(false);
    };
    let args = crate::data::vocab::expr::get_app_args(lhs);
    let start = info.num_params().to_small().unwrap_or(usize::MAX) + 1;
    for (i, discr_value) in (start..).zip(discr_values.iter()) {
        let Some(discr_value) = discr_value else {
            continue;
        };
        let Some(pat) = args.get(i) else {
            continue;
        };
        // A pattern with loose bound variables is not a value.
        if crate::data::vocab::expr::has_loose_bvars(pat) {
            continue;
        }
        let Some(pat_value) = match_value_key_q(m, pat)? else {
            continue;
        };
        if pat_value != *discr_value {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `simpMatchCore matcherName e`: the matcher application `e` rewritten with the first match
/// equation of `matcherName` that applies, skipping the equations whose value patterns differ from
/// the discriminants' values (`skipMatchEqn`).
pub fn simp_match_core(m: &mut SimpM<'_>, matcher_name: &Name, e: &Expr) -> R<Step> {
    use lean_types::lean::meta::r#match::match_eqs_ext::MatchEqnsApi as _;
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
    let env = m.meta_m().env();
    let Some(info) = crate::meta::imports::get_matcher_info_q(&env, matcher_name) else {
        return Ok(step_continue());
    };
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    let start = info.num_params().to_small().unwrap_or(usize::MAX) + 1;
    let num_discrs = info.num_discrs().to_small().unwrap_or(0);
    let mut discr_values = Vec::with_capacity(num_discrs);
    for i in start..start + num_discrs {
        discr_values.push(match args.get(i) {
            Some(discr) => match_value_key_q(m.meta_m(), discr)?,
            None => None,
        });
    }
    let has_value = discr_values.iter().any(Option::is_some);
    let eqns = crate::meta_match::match_::match_eqs::exports::get_equations_for_impl(
        m.meta_m(),
        matcher_name.clone(),
    )?;
    for match_eq in eqns.eqn_names().iter() {
        if has_value && skip_match_eqn(m.meta_m(), &info, &discr_values, match_eq)? {
            continue;
        }
        let thm = eqn_simp_theorem(m, match_eq)?;
        let r = with_transparency(m, crate::meta::basic::TransparencyMode::Reducible, |m| {
            try_theorem_q(m, e, &thm)
        })?;
        if let Some(r) = r {
            return Ok(Step::visit(r));
        }
    }
    Ok(step_continue())
}

/// `simpMatch e`.
pub fn simp_match(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
    if !m.simp_ctx().config().iota() {
        return Ok(step_continue());
    }
    if let Some(e2) = with_simp_meta_config(m, |m| {
        crate::meta::whnf::reduce_rec_matcher_q(m.meta_m(), e)
    })? {
        return Ok(Step::visit(st::result_of(e2)));
    }
    let Some(decl_name) = e.get_app_fn().const_name().cloned() else {
        return Ok(step_continue());
    };
    let info = m
        .meta_m()
        .with_env_ref(|env| crate::meta::imports::get_matcher_info_q(env, &decl_name));
    let Some(info) = info else {
        return Ok(step_continue());
    };
    if let Some(r) = simp_match_discrs_q(m, &info, e)? {
        return Ok(Step::visit(r));
    }
    simp_match_core(m, &decl_name, e)
}

fn rewrite_with(
    m: &mut SimpM<'_>,
    e: &Expr,
    post: bool,
    tag: &str,
    rfl_only: bool,
) -> R<Option<SimpResult>> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheoremsApi as _;
    let thms_array = m.simp_ctx().simp_theorems().clone();
    for thms in thms_array.iter() {
        let tree = if post { thms.post() } else { thms.pre() };
        if let Some(r) = rewrite_q(m, e, tree, thms.erased(), tag, rfl_only)? {
            return Ok(Some(r));
        }
    }
    Ok(None)
}

/// `rewritePre rflOnly e`.
pub fn rewrite_pre(m: &mut SimpM<'_>, e: &Expr, rfl_only: bool) -> R<Step> {
    Ok(match rewrite_with(m, e, false, "pre", rfl_only)? {
        Some(r) => Step::visit(r),
        None => step_continue(),
    })
}

/// `rewritePost rflOnly e`.
pub fn rewrite_post(m: &mut SimpM<'_>, e: &Expr, rfl_only: bool) -> R<Step> {
    Ok(match rewrite_with(m, e, true, "post", rfl_only)? {
        Some(r) => Step::visit(r),
        None => step_continue(),
    })
}

/// `drewritePre e`.
pub fn drewrite_pre(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
    Ok(match rewrite_with(m, e, false, "dpre", true)? {
        Some(r) => TransformStep::visit(r.expr().clone()),
        None => dstep_continue(),
    })
}

/// `drewritePost e`.
pub fn drewrite_post(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
    Ok(match rewrite_with(m, e, true, "dpost", true)? {
        Some(r) => TransformStep::visit(r.expr().clone()),
        None => dstep_continue(),
    })
}

/// `dpreDefault s e`.
pub fn dpre_default(m: &mut SimpM<'_>, s: &SimprocsArray, e: &Expr) -> R<TransformStep> {
    dand_then(m, e, drewrite_pre, |m, e| {
        crate::simp::simproc::user_pre_dsimprocs(m, s, e)
    })
}

/// `dpostDefault s e`.
pub fn dpost_default(m: &mut SimpM<'_>, s: &SimprocsArray, e: &Expr) -> R<TransformStep> {
    dand_then(m, e, drewrite_post, |m, e| {
        crate::simp::simproc::user_post_dsimprocs(m, s, e)
    })
}

/// `dischargeGround e`.
pub fn discharge_ground(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Expr>> {
    let r = st::simp(m, e.clone())?;
    if crate::data::vocab::expr2::is_true(r.expr().clone()) {
        lean_obj::except::try_catch(
            m,
            |m| {
                let p = st::result_get_proof(m.meta_m(), &r)?;
                Ok(Some(crate::meta::app_builder::exports::mk_of_eq_true(
                    m.meta_m(),
                    p,
                )?))
            },
            |_, _| Ok(None),
        )
    } else {
        Ok(None)
    }
}

/// `seval e`.
pub fn seval(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    use lean_types::lean::meta::tactic::simp::types::UsedSimpsApi as _;
    let methods = crate::simp::rewrite::exports::mk_seval_methods(m.meta_m().inner_mut())?;
    let ctx = crate::simp::rewrite::exports::mk_seval_context(m.meta_m())?;
    let (cache_saved, used_saved) =
        m.with_simp_state(|s| (s.cache().clone(), s.used_theorems().clone()));
    let r = m.with_methods(&methods, |m| {
        m.with_simp_ctx(&ctx, |m| {
            m.modify_simp_state(|s| {
                let s = set_cache(s, |_| {
                    use slean_rt::containers::SMapExt;
                    lean_types::lean::data::s_map::SMap::<Expr, SimpResult>::empty().into_obj()
                });
                let empty_map = {
                    use slean_rt::containers::PersistentHashMapExt;
                    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Nat>::empty().into_obj()
                };
                let empty_used = lean_types::lean::meta::tactic::simp::types::UsedSimps::mk(empty_map, Nat::small(0));
                s.with_used_theorems(empty_used)
            });
            st::simp(m, e.clone())
        })
    });
    m.modify_simp_state(|s| set_cache(s, |_| cache_saved).with_used_theorems(used_saved));
    r
}

/// `getConstInfo n`.
fn get_const_info(m: &mut SimpM<'_>, n: &Name) -> R<lean_types::lean::declaration::ConstantInfo> {
    match m
        .meta_m()
        .with_env_ref(|env| crate::env::environment::find_meta(env, n, false))
    {
        Some(info) => Ok(info),
        None => crate::meta::imports::throw_unknown_constant(m.meta_m(), n.clone()),
    }
}

fn is_matcher(m: &mut SimpM<'_>, n: &Name) -> bool {
    m.meta_m()
        .with_env_ref(|env| crate::meta::imports::is_matcher_core(env, n))
}

fn origin_decl(n: &Name) -> Origin {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    Origin::decl(n.clone(), true, false)
}

/// `sevalGround e`.
pub fn seval_ground(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
    if !(!e.has_expr_mvar() && !e.has_fvar()) {
        return Ok(step_continue());
    }
    let f = e.get_app_fn().clone();
    let ExprView::Const {
        decl_name,
        us: lvls,
    } = f.view()
    else {
        return Ok(step_continue());
    };
    let (decl_name, lvls) = (decl_name.clone(), lvls.clone());
    let thms = m.simp_ctx().simp_theorems().clone();
    if crate::simp::simp_theorems::simp_theorems_array_is_erased(&thms, &origin_decl(&decl_name)) {
        return Ok(step_continue());
    }
    if is_matcher(m, &decl_name) {
        return Ok(step_continue());
    }
    let eqns = m
        .meta_m()
        .with_transparency(crate::meta::basic::TransparencyMode::Default, |mm| {
            crate::meta::eqns::exports::get_eqns_for_q(mm, decl_name.clone())
        })?;
    if let Some(eqns) = eqns.get() {
        for eqn in eqns.iter() {
            let thm = eqn_simp_theorem(m, eqn)?;
            if let Some(result) = try_theorem_q(m, e, &thm)? {
                trace(m, C_GROUND.get(), |_| {
                    m!("unfolded, ", e.clone(), " => ", result.expr().clone())
                })?;
                return Ok(Step::visit(result));
            }
        }
        return Ok(step_continue());
    }
    if e.is_const() {
        let t = m.meta_m().infer_type(e.clone())?;
        let t = m.meta_m().whnf_d(t)?;
        if t.is_forall() {
            return Ok(step_continue());
        }
    }
    let info = get_const_info(m, &decl_name)?;
    let num_lps = crate::data::vocab::declaration::level_params(&info).len();
    if !(crate::data::vocab::declaration::has_value(&info, false) && num_lps == lvls.len()) {
        return Ok(step_continue());
    }
    let f_body = crate::env::core_m_ops::instantiate_value_level_params(
        m.meta_m().inner_mut(),
        &info,
        lvls,
        false,
    )?;
    let mut rev = e.get_app_args();
    rev.reverse();
    let e_new = crate::data::vocab::expr2::beta_rev(f_body, &LArray::from_vec(rev), true, false);
    trace(m, C_GROUND.get(), |_| {
        m!("delta, ", e.clone(), " => ", e_new.clone())
    })?;
    Ok(Step::visit(st::result_of(e_new)))
}

/// `preSEval s e`.
pub fn pre_seval(m: &mut SimpM<'_>, s: &SimprocsArray, e: &Expr) -> R<Step> {
    and_then(
        m,
        e,
        |m, e| rewrite_pre(m, e, false),
        |m, e| {
            and_then(m, e, simp_match, |m, e| {
                crate::simp::simproc::user_pre_simprocs(m, s, e)
            })
        },
    )
}

/// `postSEval s e`.
pub fn post_seval(m: &mut SimpM<'_>, s: &SimprocsArray, e: &Expr) -> R<Step> {
    and_then(
        m,
        e,
        |m, e| rewrite_post(m, e, false),
        |m, e| {
            and_then(
                m,
                e,
                |m, e| crate::simp::simproc::user_post_simprocs(m, s, e),
                seval_ground,
            )
        },
    )
}

/// `simpGround e`.
pub fn simp_ground(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
    if !m.simp_ctx().config().ground() {
        return Ok(step_continue());
    }
    if !(!e.has_expr_mvar() && !e.has_fvar()) {
        return Ok(step_continue());
    }
    let Some(decl_name) = e.get_app_fn().const_name().cloned() else {
        return Ok(step_continue());
    };
    let thms = m.simp_ctx().simp_theorems().clone();
    if crate::simp::simp_theorems::simp_theorems_array_is_erased(&thms, &origin_decl(&decl_name)) {
        return Ok(step_continue());
    }
    if is_matcher(m, &decl_name) {
        return Ok(step_continue());
    }
    let e2 = e.clone();
    let mut t = SimpTrace(m);
    let r = with_trace_node(
        &mut t,
        C_GROUND.get(),
        default_trace_result,
        |_, r: &R<SimpResult>| {
            Ok(match r {
                Ok(r) => m!("seval: ", e2.clone(), " => ", r.expr().clone()),
                Err(err) => m!(
                    "seval: ",
                    e2.clone(),
                    " => ",
                    crate::core::rt::imports::exception_to_message_data(err.clone())
                ),
            })
        },
        |t| seval(t.0, e),
        true,
        "",
    )?;
    Ok(Step::done(r))
}

/// `preDefault s e`.
pub fn pre_default(m: &mut SimpM<'_>, s: &SimprocsArray, e: &Expr) -> R<Step> {
    and_then(
        m,
        e,
        |m, e| rewrite_pre(m, e, false),
        |m, e| {
            and_then(m, e, simp_match, |m, e| {
                and_then(
                    m,
                    e,
                    |m, e| crate::simp::simproc::user_pre_simprocs(m, s, e),
                    simp_using_decide,
                )
            })
        },
    )
}

/// `postDefault s e`.
pub fn post_default(m: &mut SimpM<'_>, s: &SimprocsArray, e: &Expr) -> R<Step> {
    and_then(
        m,
        e,
        |m, e| rewrite_post(m, e, false),
        |m, e| {
            and_then(
                m,
                e,
                |m, e| crate::simp::simproc::user_post_simprocs(m, s, e),
                |m, e| {
                    and_then(m, e, simp_ground, |m, e| {
                        and_then(m, e, simp_arith, simp_using_decide)
                    })
                },
            )
        },
    )
}

/// `isEqnThmHypothesis e`.
pub fn is_eqn_thm_hypothesis(e: &Expr) -> bool {
    fn go(e: &Expr) -> bool {
        match e.view() {
            ExprView::ForallE {
                binder_type: d,
                body: b,
                ..
            } => {
                (crate::data::util::recognizers::is_eq(d)
                    || crate::data::util::recognizers::is_heq(d)
                    || slean_leanobj::loose_bvars::has_loose_bvar_at(b, &Nat::small(0)))
                    && go(b)
            }
            _ => crate::data::vocab::expr2::is_false(e.clone()),
        }
    }
    e.is_forall() && go(e)
}

/// `dischargeUsingAssumption? e`.
pub(crate) fn discharge_using_assumption_q(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Expr>> {
    let lctx_init_indices = m
        .simp_ctx()
        .lctx_init_indices()
        .to_small()
        .unwrap_or(usize::MAX);
    let contextual = m.simp_ctx().config().contextual();
    // `(← getLCtx).findDeclRevM?`: the declarations from the last.
    let decls = {
        use lean_types::lean::local_context::LocalContextApi as _;
        m.meta_m().lctx().decls().clone()
    };
    let n = slean_rt::containers::PersistentArrayExt::size(&decls);
    for i in (0..n).rev() {
        let decl = {
            match slean_rt::containers::PersistentArrayExt::get(&decls, i).and_then(|d| d.get()) {
                Some(d) => d.clone(),
                None => continue,
            }
        };
        if crate::data::vocab::local_context::is_implementation_detail(&decl) {
            continue;
        }
        let index = crate::data::vocab::local_context::index(&decl)
            .to_small()
            .unwrap_or(usize::MAX);
        if !contextual && index >= lctx_init_indices {
            continue;
        }
        let ty = crate::data::vocab::local_context::ty(&decl);
        if with_simp_meta_config(m, |m| m.meta_m().is_def_eq(e.clone(), ty.clone()))? {
            return Ok(Some(crate::data::vocab::local_context::to_expr(decl)));
        }
    }
    Ok(None)
}

/// `dischargeRfl e`.
pub fn discharge_rfl(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Expr>> {
    let (ctx, xs, body) = m
        .meta_m()
        .forall_telescope(e.clone(), false, |mm, xs, body| {
            Ok((mm.ctx().clone(), xs.to_vec(), body))
        })?;
    crate::simp::main::with_meta_ctx(m, &ctx, |m| {
        let Some(eq) = crate::data::util::recognizers::eq_q(&body).get().cloned() else {
            return Ok(None);
        };
        let t = eq.fst().clone();
        let a = eq.snd().fst().clone();
        let b = eq.snd().snd().clone();
        if !(a.get_app_fn().is_mvar() || b.get_app_fn().is_mvar()) {
            return Ok(None);
        }
        if with_simp_meta_config(m, |m| m.meta_m().is_def_eq(a.clone(), b.clone()))? {
            trace(m, C_DISCHARGE.get(), |_| {
                m!("Discharging with rfl: ", body.clone())
            })?;
            let u = crate::meta::infer_type::get_level(m.meta_m(), &t)?;
            let proof = Expr::app(
                Expr::app(
                    Expr::r#const(N_RFL.get().clone(), List::cons(u, List::nil())),
                    t,
                ),
                a,
            );
            let proof = crate::meta::binding::exports::mk_lambda_fvars(
                m.meta_m(),
                &LArray::from_vec(xs.clone()),
                proof,
                false,
                true,
                false,
                true,
                BinderInfo::Implicit,
            )?;
            return Ok(Some(proof));
        }
        Ok(None)
    })
}

/// `dischargeDefault? e`.
pub fn discharge_default_q(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Expr>> {
    let e = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    if is_eqn_thm_hypothesis(&e) {
        if let Some(r) = discharge_using_assumption_q(m, &e)? {
            return Ok(Some(r));
        }
        if let Some(r) =
            crate::simp::rewrite::exports::discharge_eqn_thm_hypothesis_q(m.meta_m(), e.clone())?
                .get()
        {
            return Ok(Some(r.clone()));
        }
    }
    let r = st::simp(m, e.clone())?;
    if let Some(p) = discharge_rfl(m, r.expr())? {
        let pr = st::result_get_proof(m.meta_m(), &r)?;
        let c = Expr::r#const(
            N_EQ_MPR.get().clone(),
            List::cons(Level::zero(), List::nil()),
        );
        Ok(Some(
            [e, r.expr().clone(), pr, p].into_iter().fold(c, Expr::app),
        ))
    } else if crate::data::vocab::expr2::is_true(r.expr().clone()) {
        let pr = st::result_get_proof(m.meta_m(), &r)?;
        Ok(Some(crate::meta::app_builder::exports::mk_of_eq_true(
            m.meta_m(),
            pr,
        )?))
    } else {
        Ok(None)
    }
}

/// `dischargeEqnThmHypothesis?.go? mvarId`: introduce the next hypothesis and unify it when it is
/// an equation (`unifyEq?`, closing the goal when that fails), until an exception leaves the goal
/// open (returned).
pub fn discharge_eqn_thm_hypothesis_go_q(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<Option<MVarId>> {
    let mvar_id0 = mvar_id.clone();
    lean_obj::except::try_catch(
        m,
        |m| {
            let r = crate::meta::meta_tactic::intro::exports::intro1(m, mvar_id)?;
            let (fvar_id, mvar_id) = (r.fst().clone(), r.snd().clone());
            m.with_mvar_context(&mvar_id.clone(), |m| {
                use crate::meta::basic::LocalDeclExt as _;
                let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
                let ty = decl.type_().clone();
                if crate::data::util::recognizers::is_eq(&ty)
                    || crate::data::util::recognizers::is_heq(&ty)
                {
                    let acyclic = lean_obj::closure::Closure::from_monadic_fn::<
                        lean_types::monad::MetaFamily,
                    >(2, |_, _| Ok(lean_obj::Obj::boxed(0)));
                    let empty = lean_types::lean::meta::tactic::f_var_subst::FVarSubst::from_obj(
                        lean_obj::Obj::boxed(0),
                    );
                    match crate::meta::meta_tactic::unify_eq::exports::unify_eq_q(
                        m,
                        mvar_id,
                        fvar_id,
                        empty,
                        acyclic.into_obj(),
                        lean_types::Option::none(),
                    )?
                    .get()
                    {
                        Some(res) => {
                            use lean_types::lean::meta::tactic::unify_eq::UnifyEqResultApi as _;
                            let g = res.mvar_id().clone();
                            discharge_eqn_thm_hypothesis_go_q(m, g)
                        }
                        None => Ok(None),
                    }
                } else {
                    discharge_eqn_thm_hypothesis_go_q(m, mvar_id)
                }
            })
        },
        |_, _| Ok(Some(mvar_id0)),
    )
}

/// `dischargeEqnThmHypothesis? e`: `e` (an equation-theorem hypothesis, asserted) proved by
/// introducing and unifying its hypotheses in a synthetic opaque goal, matchers unfoldable; the
/// instantiated proof when the goal closes.
pub fn discharge_eqn_thm_hypothesis_q(m: &mut MetaM<'_>, e: Expr) -> R<Option<Expr>> {
    use lean_types::init::prelude::InhabitedApi as _;
    if !is_eqn_thm_hypothesis(&e) {
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &lean_obj::LString::new("Lean.Meta.Tactic.Simp.Rewrite"),
            &lean_obj::LString::new("Lean.Meta.Simp.dischargeEqnThmHypothesis?"),
            Nat::small(645),
            Nat::small(2),
            &lean_obj::LString::new("assertion violation: isEqnThmHypothesis e\n  "),
        );
        let _: Nat = lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
            msg,
        );
        return Err(
            crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                .get()
                .default()
                .clone(),
        );
    }
    let mvar = crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(
        m,
        e,
        Name::anonymous(),
    )?;
    let ctx = crate::core::rt::core_m::copy_of(m.context());
    let keyed =
        crate::meta::imports::config_with_key_with_can_unfold_at_matcher_pred(ctx.keyed_config());
    let ctx = ctx
        .with_custom_can_unfold_predicate_q(lean_types::Option::none())
        .with_keyed_config(keyed);
    m.with_meta_ctx(&ctx, |m| {
        let g = crate::data::vocab::expr::mvar_id_bang(&mvar);
        match discharge_eqn_thm_hypothesis_go_q(m, g)? {
            None => Ok(Some(m.instantiate_mvars(mvar.clone()))),
            Some(_) => Ok(None),
        }
    })
}

lean_obj::import! {
    pap fn pre_default_pap(s: SimprocsArray) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_preDefault___boxed" / 10;
    pap fn post_default_pap(s: SimprocsArray) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_postDefault___boxed" / 10;
    pap fn dpre_default_pap(s: SimprocsArray) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_dpreDefault___boxed" / 10;
    pap fn dpost_default_pap(s: SimprocsArray) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_dpostDefault___boxed" / 10;
    pap fn pre_seval_pap(s: SimprocsArray) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_preSEval___boxed" / 10;
    pap fn post_seval_pap(s: SimprocsArray) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_postSEval___boxed" / 10;
    pap fn discharge_default_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_dischargeDefault_x3f___boxed" / 9;
    pap fn discharge_ground_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_dischargeGround___boxed" / 9;
}

/// `mkMethods s discharge? wellBehavedDischarge`: the default pre/post/dpre/dpost steps over the
/// simprocs `s` (`pap`s of the compiled entries, as Lean builds them).
pub fn mk_methods(
    s: SimprocsArray,
    discharge_q: Obj,
    well_behaved_discharge: bool,
) -> lean_types::lean::meta::tactic::simp::types::Methods {
    let methods = methods_of(s.clone(), discharge_q, well_behaved_discharge);
    crate::meta::whnf_shadow::simp_native::register_methods(&methods, &s, false, false);
    methods
}

/// `mkMethods s discharge? wellBehavedDischarge`'s structure.
fn methods_of(
    s: SimprocsArray,
    discharge_q: Obj,
    well_behaved_discharge: bool,
) -> lean_types::lean::meta::tactic::simp::types::Methods {
    use lean_types::lean::meta::tactic::simp::types::MethodsApi as _;
    lean_types::lean::meta::tactic::simp::types::Methods::mk(
        pre_default_pap(s.clone()).into_obj(),
        post_default_pap(s.clone()).into_obj(),
        dpre_default_pap(s.clone()).into_obj(),
        dpost_default_pap(s).into_obj(),
        discharge_q,
        well_behaved_discharge,
    )
}

/// `mkDefaultMethodsCore simprocs`: `dischargeDefault?`, well behaved.
pub fn mk_default_methods_core(
    simprocs: SimprocsArray,
) -> lean_types::lean::meta::tactic::simp::types::Methods {
    let methods = methods_of(simprocs.clone(), discharge_default_pap().into_obj(), true);
    crate::meta::whnf_shadow::simp_native::register_methods(&methods, &simprocs, true, false);
    methods
}

/// `mkDefaultMethods`: the default methods over the `simp` simprocs, none when the `simprocs`
/// option is off.
pub fn mk_default_methods(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
) -> R<lean_types::lean::meta::tactic::simp::types::Methods> {
    use crate::core::rt::core_m::CoreOps as _;
    let (name, default) = crate::core::rt::imports::bool_option(
        crate::lean_globals::lean::meta::tactic::simp::simproc::SIMPROCS.get(),
    );
    if crate::data::data::options::get_bool(m.options(), &name, default) {
        let s = crate::simp::simproc::exports::get_simprocs(m)?;
        Ok(mk_default_methods_core(LArray::new().push(s)))
    } else {
        Ok(mk_default_methods_core(LArray::new()))
    }
}

/// `mkSEvalMethods`: the `seval` steps over the `seval` simprocs, `dischargeGround`, well behaved.
pub fn mk_seval_methods(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
) -> R<lean_types::lean::meta::tactic::simp::types::Methods> {
    use lean_types::lean::meta::tactic::simp::types::MethodsApi as _;
    let s = crate::simp::simproc::exports::get_seval_simprocs(m)?;
    let arr: SimprocsArray = LArray::new().push(s);
    let methods = lean_types::lean::meta::tactic::simp::types::Methods::mk(
        pre_seval_pap(arr.clone()).into_obj(),
        post_seval_pap(arr.clone()).into_obj(),
        dpre_default_pap(arr.clone()).into_obj(),
        dpost_default_pap(arr.clone()).into_obj(),
        discharge_ground_pap().into_obj(),
        true,
    );
    crate::meta::whnf_shadow::simp_native::register_methods(&methods, &arr, false, true);
    Ok(methods)
}

/// `mkSEvalContext`: the `seval` theorems and the congruence theorems, configuration
/// `{ ground := true }`.
pub fn mk_seval_context(
    m: &mut MetaM<'_>,
) -> R<lean_types::lean::meta::tactic::simp::types::Context> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    let s = crate::simp::attr::get_s_eval_theorems(m.inner_mut())?;
    let c = crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.inner_mut())?;
    let thms = LArray::new().push(s);
    let config = slean_init::lean_globals::init::meta_types::INST_INHABITED_CONFIG_DEFAULT
        .get()
        .clone()
        .with_ground(true);
    Ok(crate::simp::types::mk_context(
        m,
        config,
        thms,
        c,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    ))
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {
    /// `inErasedSet thm` (`rewrite?`'s private where-helper, Rewrite.lean:283):
    /// `erased.contains thm.origin`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Rewrite.0.Lean.Meta.Simp.rewrite?.inErasedSet",
        boxed
    )]
    pub fn in_erased_set(
        erased: &lean_obj::Obj,
        thm: &lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorem,
    ) -> bool {
        use lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheoremApi as _;
        use slean_rt::containers::PersistentHashSetExt as _;
        lean_types::lean::data::persistent_hash_set::PersistentHashSet::<
            lean_types::lean::meta::tactic::simp::simp_theorems::Origin,
        >::cast_ref(erased)
        .contains(thm.origin())
    }

    /// `withPreservedCache x`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withPreservedCache", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_preserved_cache_e(m: &mut SimpM<'_>, x: Obj) -> R<Obj> {
        super::with_preserved_cache(m, |m| {
            lean_obj::closure::Closure::cast_ref(&x)
                .call(m, Vec::new())
                .map_err(Exception::from_obj)
        })
    }

    /// `andThen f g e` with `f`, `g` Lean simprocs.
    #[lean_obj::lean_export("Lean.Meta.Simp.andThen", monad = MetaSimpM, boxed)]
    pub fn and_then_e(m: &mut SimpM<'_>, f: Obj, g: Obj, e: Expr) -> R<Step> {
        let call = |m: &mut SimpM<'_>, p: &Obj, e: &Expr| -> R<Step> {
            lean_obj::closure::Closure::cast_ref(p)
                .call(m, vec![e.clone().into_obj()])
                .map(Step::from_obj)
                .map_err(Exception::from_obj)
        };
        super::and_then(m, &e, |m, e| call(m, &f, e), |m, e| call(m, &g, e))
    }
    /// `dandThen f g e` with `f`, `g` Lean dsimprocs.
    #[lean_obj::lean_export("Lean.Meta.Simp.dandThen", monad = MetaSimpM, boxed)]
    pub fn dand_then_e(m: &mut SimpM<'_>, f: Obj, g: Obj, e: Expr) -> R<TransformStep> {
        let call = |m: &mut SimpM<'_>, p: &Obj, e: &Expr| -> R<TransformStep> {
            lean_obj::closure::Closure::cast_ref(p)
                .call(m, vec![e.clone().into_obj()])
                .map(TransformStep::from_obj)
                .map_err(Exception::from_obj)
        };
        super::dand_then(m, &e, |m, e| call(m, &f, e), |m, e| call(m, &g, e))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Rewrite.0.Lean.Meta.Simp.dischargeEqnThmHypothesis?.go?",
        boxed
    )]
    pub fn discharge_eqn_thm_hypothesis_go_q(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
    ) -> R<lean_types::Option<MVarId>> {
        Ok(lean_types::Option::from_option(
            super::discharge_eqn_thm_hypothesis_go_q(m, mvar_id)?,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.dischargeEqnThmHypothesis?", boxed)]
    pub fn discharge_eqn_thm_hypothesis_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(
            super::discharge_eqn_thm_hypothesis_q(m, e)?,
        ))
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.mkMethods", boxed)]
    pub fn mk_methods(
        s: SimprocsArray,
        discharge_q: Obj,
        well_behaved_discharge: bool,
    ) -> lean_types::lean::meta::tactic::simp::types::Methods {
        super::mk_methods(s, discharge_q, well_behaved_discharge)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkDefaultMethodsCore")]
    pub fn mk_default_methods_core(
        simprocs: SimprocsArray,
    ) -> lean_types::lean::meta::tactic::simp::types::Methods {
        super::mk_default_methods_core(simprocs)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkDefaultMethods", boxed)]
    pub fn mk_default_methods(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
    ) -> R<lean_types::lean::meta::tactic::simp::types::Methods> {
        super::mk_default_methods(m)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkSEvalMethods", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn mk_seval_methods(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
    ) -> R<lean_types::lean::meta::tactic::simp::types::Methods> {
        super::mk_seval_methods(m)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkSEvalContext", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn mk_seval_context(
        m: &mut MetaM<'_>,
    ) -> R<lean_types::lean::meta::tactic::simp::types::Context> {
        super::mk_seval_context(m)
    }

    // The helpers' own entries (the module's sweep).

    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Rewrite.0.Lean.Meta.Simp.synthesizeArgs.synthesizeInstance", monad = MetaSimpM, boxed)]
    pub fn synthesize_instance_e(m: &mut SimpM<'_>, thm_id: Origin, x: Expr, ty: Expr) -> R<bool> {
        super::synthesize_instance(m, &thm_id, &x, &ty)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Rewrite.0.Lean.Meta.Simp.useImplicitDefEqProof", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn use_implicit_def_eq_proof_e(m: &mut SimpM<'_>, thm: &SimpTheorem) -> R<bool> {
        Ok(super::use_implicit_def_eq_proof(m, thm))
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Rewrite.0.Lean.Meta.Simp.tryTheoremCore", monad = MetaSimpM, boxed)]
    pub fn try_theorem_core_e(
        m: &mut SimpM<'_>,
        lhs: Expr,
        xs: &lean_obj::LArray<Expr>,
        bis: lean_obj::LArray<lean_types::Boxed<BinderInfo>>,
        val: Expr,
        ty: Expr,
        e: Expr,
        thm: SimpTheorem,
        num_extra_args: &Nat,
    ) -> R<lean_types::Option<SimpResult>> {
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        let bis: Vec<BinderInfo> = bis.iter().map(|b| b.get()).collect();
        let n = num_extra_args.to_u64().map_or(usize::MAX, |n| n as usize);
        Ok(lean_types::Option::from_option(super::try_theorem_core(
            m, &lhs, &xs, &bis, &val, &ty, &e, &thm, n,
        )?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Rewrite.0.Lean.Meta.Simp.rewrite?.diagnoseWhenNoIndex", monad = MetaSimpM, boxed)]
    pub fn diagnose_when_no_index_e(
        m: &mut SimpM<'_>,
        e: Expr,
        s: &DiscrTree<SimpTheorem>,
        thm: SimpTheorem,
    ) -> R<()> {
        super::diagnose_when_no_index(m, &e, s, &thm)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Rewrite.0.Lean.Meta.Simp.rewrite?.rewriteNoIndex?", monad = MetaSimpM, boxed)]
    pub fn rewrite_no_index_q_e(
        m: &mut SimpM<'_>,
        e: Expr,
        s: &DiscrTree<SimpTheorem>,
        erased: &Obj,
        tag: lean_obj::LString,
        rfl_only: bool,
    ) -> R<lean_types::Option<SimpResult>> {
        Ok(lean_types::Option::from_option(super::rewrite_no_index_q(
            m,
            &e,
            s,
            erased,
            tag.as_str(),
            rfl_only,
        )?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Rewrite.0.Lean.Meta.Simp.rewrite?.rewriteUsingIndex?", monad = MetaSimpM, boxed)]
    pub fn rewrite_using_index_q_e(
        m: &mut SimpM<'_>,
        e: Expr,
        s: &DiscrTree<SimpTheorem>,
        erased: &Obj,
        tag: lean_obj::LString,
        rfl_only: bool,
    ) -> R<lean_types::Option<SimpResult>> {
        Ok(lean_types::Option::from_option(
            super::rewrite_using_index_q(m, &e, s, erased, tag.as_str(), rfl_only)?,
        ))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Rewrite.0.Lean.Meta.Simp.dischargeUsingAssumption?", monad = MetaSimpM, boxed)]
    pub fn discharge_using_assumption_q_e(
        m: &mut SimpM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(
            super::discharge_using_assumption_q(m, &e)?,
        ))
    }
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Simp.discharge?'", monad = MetaSimpM, boxed)]
    pub fn discharge_q_prime(m: &mut SimpM<'_>, thm_id: Origin, x: Expr, ty: Expr) -> R<bool> {
        super::discharge_q_prime(m, thm_id, x, ty)
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.synthesizeArgs", monad = MetaSimpM, boxed)]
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

    #[lean_obj::lean_export("Lean.Meta.Simp.tryTheoremWithExtraArgs?", monad = MetaSimpM, boxed)]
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

    /// `tryTheorem? e thm`: the native engine's step ([`native_step`]), else this port's.
    #[lean_obj::lean_export("Lean.Meta.Simp.tryTheorem?", monad = MetaSimpM, boxed)]
    pub fn try_theorem_q(
        m: &mut SimpM<'_>,
        e: Expr,
        thm: SimpTheorem,
    ) -> R<lean_types::Option<SimpResult>> {
        let op = crate::meta::whnf_shadow::simp_native::Op::TryTheorem(thm.clone());
        if let Some(r) = native_step(m, &e, op)? {
            return Ok(r);
        }
        Ok(lean_types::Option::from_option(super::try_theorem_q(
            m, &e, &thm,
        )?))
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.rewrite?", monad = MetaSimpM, boxed)]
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

    type Res = R<SimpResult>;
    type St = R<Step>;
    type DSt = R<TransformStep>;
    type Opt = R<lean_types::Option<Expr>>;

    #[lean_obj::lean_export("Lean.Meta.Simp.rewritePre", monad = MetaSimpM, boxed)]
    pub fn rewrite_pre(m: &mut SimpM<'_>, rfl_only: bool, e: Expr) -> St {
        super::rewrite_pre(m, &e, rfl_only)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.rewritePost", monad = MetaSimpM, boxed)]
    pub fn rewrite_post(m: &mut SimpM<'_>, rfl_only: bool, e: Expr) -> St {
        super::rewrite_post(m, &e, rfl_only)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.drewritePre", monad = MetaSimpM, boxed)]
    pub fn drewrite_pre(m: &mut SimpM<'_>, e: Expr) -> DSt {
        super::drewrite_pre(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.drewritePost", monad = MetaSimpM, boxed)]
    pub fn drewrite_post(m: &mut SimpM<'_>, e: Expr) -> DSt {
        super::drewrite_post(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.dpreDefault", monad = MetaSimpM, boxed)]
    pub fn dpre_default(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> DSt {
        super::dpre_default(m, s, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.dpostDefault", monad = MetaSimpM, boxed)]
    pub fn dpost_default(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> DSt {
        super::dpost_default(m, s, &e)
    }
    /// `preDefault s e`. A tactic's methods' call (from a closure the native simp runs or not) is
    /// answered by the native engine (spec 027 FR27); this port's loop takes its own steps, and
    /// the steps the engine declines.
    #[lean_obj::lean_export("Lean.Meta.Simp.preDefault", monad = MetaSimpM, boxed)]
    pub fn pre_default(m: &mut SimpM<'_>, s: SimprocsArray, e: Expr) -> St {
        default_step(m, &s, &e, false)
    }
    /// `postDefault s e`, as [`pre_default`].
    #[lean_obj::lean_export("Lean.Meta.Simp.postDefault", monad = MetaSimpM, boxed)]
    pub fn post_default(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> St {
        default_step(m, s, &e, true)
    }
    /// [`pre_default`]'s and [`post_default`]'s step: the native engine's, else this port's.
    fn default_step(m: &mut SimpM<'_>, s: &SimprocsArray, e: &Expr, post: bool) -> St {
        let op = crate::meta::whnf_shadow::simp_native::Op::Default {
            post,
            simprocs: s.clone(),
        };
        if let Some(r) = native_step(m, e, op)? {
            return Ok(r);
        }
        if post {
            super::post_default(m, s, e)
        } else {
            super::pre_default(m, s, e)
        }
    }
    /// The native engine's answer to the step `op` a tactic's code takes at `e` (spec 027 FR27),
    /// unless this port's loop takes it (its own steps) or the engine declines it.
    pub(super) fn native_step<T: Value>(
        m: &mut SimpM<'_>,
        e: &Expr,
        op: crate::meta::whnf_shadow::simp_native::Op,
    ) -> R<Option<T>> {
        use crate::meta::whnf_shadow::simp_native;
        if crate::simp::main::in_obj_loop() || simp_native::shadow_enabled() {
            return Ok(None);
        }
        match simp_native::promote_op(m, e, op)? {
            Some(p) => Ok(Some(simp_native::apply_op(m, p)?)),
            None => Ok(None),
        }
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpMatch", monad = MetaSimpM, boxed)]
    pub fn simp_match(m: &mut SimpM<'_>, e: Expr) -> St {
        super::simp_match(m, &e)
    }
    /// `simpMatchCore matcherName e`: the native engine's step ([`native_step`]), else this
    /// port's.
    #[lean_obj::lean_export("Lean.Meta.Simp.simpMatchCore", monad = MetaSimpM, boxed)]
    pub fn simp_match_core(m: &mut SimpM<'_>, matcher_name: Name, e: Expr) -> St {
        let op = crate::meta::whnf_shadow::simp_native::Op::SimpMatchCore(matcher_name.clone());
        if let Some(r) = native_step(m, &e, op)? {
            return Ok(r);
        }
        super::simp_match_core(m, &matcher_name, &e)
    }
    /// `simpMatchDiscrs? info e`: the native engine's step ([`native_step`]), else this port's.
    #[lean_obj::lean_export("Lean.Meta.Simp.simpMatchDiscrs?", monad = MetaSimpM, boxed)]
    pub fn simp_match_discrs_q(
        m: &mut SimpM<'_>,
        info: lean_types::lean::meta::r#match::matcher_info::MatcherInfo,
        e: Expr,
    ) -> R<lean_types::Option<SimpResult>> {
        use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
        let sizes = (info.num_params().to_small(), info.num_discrs().to_small());
        if let (Some(num_params), Some(ndiscrs)) = sizes {
            let op = crate::meta::whnf_shadow::simp_native::Op::SimpMatchDiscrs {
                prefix: num_params + 1,
                ndiscrs,
                arity: crate::meta_match::match_::matcher_info::arity(&info),
            };
            if let Some(r) = native_step(m, &e, op)? {
                return Ok(r);
            }
        }
        Ok(lean_types::Option::from_option(super::simp_match_discrs_q(
            m, &info, &e,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpUsingDecide", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn simp_using_decide(m: &mut SimpM<'_>, e: Expr) -> St {
        super::simp_using_decide(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpArith", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn simp_arith(m: &mut SimpM<'_>, e: Expr) -> St {
        super::simp_arith(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpGround", monad = MetaSimpM, boxed)]
    pub fn simp_ground(m: &mut SimpM<'_>, e: Expr) -> St {
        super::simp_ground(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.seval", monad = MetaSimpM, boxed, red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn seval(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::seval(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.sevalGround", monad = MetaSimpM, boxed)]
    pub fn seval_ground(m: &mut SimpM<'_>, e: Expr) -> St {
        super::seval_ground(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.preSEval", monad = MetaSimpM, boxed)]
    pub fn pre_seval(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> St {
        super::pre_seval(m, s, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.postSEval", monad = MetaSimpM, boxed)]
    pub fn post_seval(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> St {
        super::post_seval(m, s, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.dischargeGround", monad = MetaSimpM, boxed)]
    pub fn discharge_ground(m: &mut SimpM<'_>, e: Expr) -> Opt {
        Ok(lean_types::Option::from_option(super::discharge_ground(
            m, &e,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.dischargeDefault?", monad = MetaSimpM, boxed)]
    pub fn discharge_default_q(m: &mut SimpM<'_>, e: &Expr) -> Opt {
        Ok(lean_types::Option::from_option(super::discharge_default_q(
            m, e,
        )?))
    }
    /// `dischargeRfl e`: the native engine's step ([`native_step`]), else this port's.
    #[lean_obj::lean_export("Lean.Meta.Simp.dischargeRfl", monad = MetaSimpM, boxed)]
    pub fn discharge_rfl(m: &mut SimpM<'_>, e: Expr) -> Opt {
        let op = crate::meta::whnf_shadow::simp_native::Op::DischargeRfl;
        if let Some(r) = native_step(m, &e, op)? {
            return Ok(r);
        }
        Ok(lean_types::Option::from_option(super::discharge_rfl(
            m, &e,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.isEqnThmHypothesis", boxed)]
    pub fn is_eqn_thm_hypothesis(e: &Expr) -> bool {
        super::is_eqn_thm_hypothesis(e)
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "rewrite/derived.rs"]
pub mod derived;
