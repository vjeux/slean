<<<<<<< branch
//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/Rewrite.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: rewriting with simp theorems (`rewrite?`,
//! `tryTheorem?`, `tryTheoremCore`) and discharging their hypotheses (`synthesizeArgs`,
//! `discharge?'`).

use crate::core::rt::message::{indent_d, indent_expr, of_text_string};
use crate::core::rt::trace::{
    add_trace, default_trace_result, is_tracing_enabled_for, with_trace_node,
};
||||||| base
//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Rewrite.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: rewriting with simp theorems (`rewrite?`,
//! `tryTheorem?`, `tryTheoremCore`) and discharging their hypotheses (`synthesizeArgs`,
//! `discharge?'`).

use crate::core::rt::message::{indent_d, indent_expr, of_text_string};
use crate::core::rt::trace::{
    add_trace, default_trace_result, is_tracing_enabled_for, with_trace_node,
};
=======
//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Rewrite.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: the methods' constructors (`mkMethods`,
//! `mkDefaultMethodsCore`, `mkSEvalMethods`), the steps' combinators (`andThen`, `dandThen`,
//! `withPreservedCache`), `simpGround` and `seval`, and the dischargers Lean's code runs for the
//! native engine (`dischargeUsingAssumption?`, `dischargeEqnThmHypothesis?`). The steps themselves
//! (`rewrite?`, `tryTheorem?`, `preDefault`, `dischargeDefault?`, ...) are the native engine's
//! (spec 027 FR27).

use crate::core::rt::trace::{default_trace_result, with_trace_node};
>>>>>>> main
use crate::core::rt::views::*;
use crate::m;
use crate::simp::main::with_simp_meta_config;
use crate::simp::runtime::*;
use crate::simp::simproc::SimprocsArray;
use crate::simp::types::{self as st, R};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, SimpTheorem};
use lean_types::lean::meta::transform::{TransformStep, TransformStepView};

crate::static_name! {
    C_DEBUG_SIMP = "Debug.Meta.Tactic.simp";
    C_GROUND = "Meta.Tactic.simp.ground";
    N_TRUE = "True";
    N_FALSE = "False";
    N_EQ_TRUE_OF_DECIDE = "eq_true_of_decide";
    N_EQ_FALSE_OF_DECIDE = "eq_false_of_decide";
    N_NAT = "Nat";
    N_INT = "Int";
    N_RFL = "rfl";
    N_EQ_MPR = "Eq.mpr";
}

/// `Simp.State.cache`'s index, and `SMap`'s fields (`map₁`, `map₂`, the byte `stage₁`).
const STATE_CACHE: usize = 0;

fn set_cache(s: State, f: impl FnOnce(&Obj) -> Obj) -> State {
    let mut o = s.into_obj();
    {
        let mut sm = o.make_mut().expect("Simp.State: a constructor");
        let c = sm.take(STATE_CACHE);
        sm.set(STATE_CACHE, f(&c));
    }
    State::from_obj(o)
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
    // `tag` names only `Debug` traces, which the engine does not make.
    let _ = tag;
    // A tactic's code (`norm_cast`'s squash step, `Simp.rewrite?`'s callers) is answered by the
    // native engine (spec 027 FR27).
    let op = crate::meta::arena::simp_native::Op::Rewrite {
        tree: s.as_obj().clone(),
        erased: erased.clone(),
        rfl_only,
    };
<<<<<<< branch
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
||||||| base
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
    let recording = lean_types::compat::core_ctx_is_recording_deps(m.meta_m().inner().ctx());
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
=======
    let r = exports::native_step::<lean_types::Option<SimpResult>>(m, e, op)?;
    Ok(r.get().cloned())
>>>>>>> main
}

// ---------------------------------------------------------------------------------------------
// The default simprocs and dischargers.

fn step_continue() -> Step {
    Step::r#continue(lean_types::Option::from_option(None))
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

<<<<<<< branch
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

||||||| base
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

/// `simpMatchCore matcherName e`.
pub fn simp_match_core(m: &mut SimpM<'_>, matcher_name: &Name, e: &Expr) -> R<Step> {
    // Held on v4.37 (it skips equations by the discriminants' values there): Rust callers reach the
    // compiled original.
    {
        use lean_types::lean::meta::r#match::match_eqs_ext::MatchEqnsApi as _;
        let eqns = crate::meta_match::match_::match_eqs::exports::get_equations_for_impl(
            m.meta_m(),
            matcher_name.clone(),
        )?;
        for match_eq in eqns.eqn_names().iter() {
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

=======
>>>>>>> main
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

fn is_matcher(m: &mut SimpM<'_>, n: &Name) -> bool {
    m.meta_m()
        .with_env_ref(|env| crate::meta::imports::is_matcher_core(env, n))
}

fn origin_decl(n: &Name) -> Origin {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    Origin::decl(n.clone(), true, false)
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
    crate::meta::arena::simp_native::register_methods(&methods, &s, false, false);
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
    crate::meta::arena::simp_native::register_methods(&methods, &simprocs, true, false);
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
    crate::meta::arena::simp_native::register_methods(&methods, &arr, false, true);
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

    /// `andThen f g e` with `f`, `g` Lean simprocs.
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
    pub fn dand_then_e(m: &mut SimpM<'_>, f: Obj, g: Obj, e: Expr) -> R<TransformStep> {
        let call = |m: &mut SimpM<'_>, p: &Obj, e: &Expr| -> R<TransformStep> {
            lean_obj::closure::Closure::cast_ref(p)
                .call(m, vec![e.clone().into_obj()])
                .map(TransformStep::from_obj)
                .map_err(Exception::from_obj)
        };
        super::dand_then(m, &e, |m, e| call(m, &f, e), |m, e| call(m, &g, e))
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
    pub fn mk_seval_methods(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
    ) -> R<lean_types::lean::meta::tactic::simp::types::Methods> {
        super::mk_seval_methods(m)
    }
    pub fn mk_seval_context(
        m: &mut MetaM<'_>,
    ) -> R<lean_types::lean::meta::tactic::simp::types::Context> {
        super::mk_seval_context(m)
    }

    // The helpers' own entries (the module's sweep).

    use super::*;

    /// `tryTheorem? e thm`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.tryTheorem?", monad = MetaSimpM, boxed)]
    pub fn try_theorem_q(
        m: &mut SimpM<'_>,
        e: Expr,
        thm: SimpTheorem,
    ) -> R<lean_types::Option<SimpResult>> {
        let op = crate::meta::arena::simp_native::Op::TryTheorem(thm);
        native_step(m, &e, op)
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

    /// `dpreDefault s e`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.dpreDefault", monad = MetaSimpM, boxed)]
    pub fn dpre_default(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> DSt {
        let op = crate::meta::arena::simp_native::Op::DDefault {
            post: false,
            simprocs: s.clone(),
        };
        native_step(m, &e, op)
    }
    /// `dpostDefault s e`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.dpostDefault", monad = MetaSimpM, boxed)]
    pub fn dpost_default(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> DSt {
        let op = crate::meta::arena::simp_native::Op::DDefault {
            post: true,
            simprocs: s.clone(),
        };
        native_step(m, &e, op)
    }
    /// `preDefault s e`: a tactic's methods' call (from a closure the native simp runs or not),
    /// answered by the native engine (spec 027 FR27).
    #[lean_obj::lean_export("Lean.Meta.Simp.preDefault", monad = MetaSimpM, boxed)]
    pub fn pre_default(m: &mut SimpM<'_>, s: SimprocsArray, e: Expr) -> St {
        default_step(m, &s, &e, false)
    }
    /// `postDefault s e`, as [`pre_default`].
    #[lean_obj::lean_export("Lean.Meta.Simp.postDefault", monad = MetaSimpM, boxed)]
    pub fn post_default(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> St {
        default_step(m, s, &e, true)
    }
    /// [`pre_default`]'s and [`post_default`]'s step: the native engine's.
    fn default_step(m: &mut SimpM<'_>, s: &SimprocsArray, e: &Expr, post: bool) -> St {
        let op = crate::meta::arena::simp_native::Op::Default {
            post,
            simprocs: s.clone(),
            seval: false,
        };
        native_step(m, e, op)
    }
    /// The native engine's answer to the step `op` a tactic's code takes at `e` (spec 027 FR27).
    pub(super) fn native_step<T: Value>(
        m: &mut SimpM<'_>,
        e: &Expr,
        op: crate::meta::arena::simp_native::Op,
    ) -> R<T> {
        use crate::meta::arena::simp_native;
        let p = simp_native::promote_op(m, e, op)?;
        simp_native::apply_op(m, p)
    }
    /// `simpMatchCore matcherName e`: the native engine's step ([`native_step`]).
    pub fn simp_match_core(m: &mut SimpM<'_>, matcher_name: Name, e: Expr) -> St {
        let op = crate::meta::arena::simp_native::Op::SimpMatchCore(matcher_name);
        native_step(m, &e, op)
    }
    /// `simpMatchDiscrs? info e`: the native engine's step ([`native_step`]).
    pub fn simp_match_discrs_q(
        m: &mut SimpM<'_>,
        info: lean_types::lean::meta::r#match::matcher_info::MatcherInfo,
        e: Expr,
    ) -> R<lean_types::Option<SimpResult>> {
        use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
        let small = |n: &lean_obj::Nat| n.to_small().unwrap_or(usize::MAX);
        let op = crate::meta::arena::simp_native::Op::SimpMatchDiscrs {
            prefix: small(info.num_params()).saturating_add(1),
            ndiscrs: small(info.num_discrs()),
            arity: crate::meta_match::match_::matcher_info::arity(&info),
        };
        native_step(m, &e, op)
    }
    pub fn simp_ground(m: &mut SimpM<'_>, e: Expr) -> St {
        super::simp_ground(m, &e)
    }
    pub fn seval(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::seval(m, &e)
    }
    /// `preSEval s e`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.preSEval", monad = MetaSimpM, boxed)]
    pub fn pre_seval(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> St {
        let op = crate::meta::arena::simp_native::Op::Default {
            post: false,
            simprocs: s.clone(),
            seval: true,
        };
        native_step(m, &e, op)
    }
    /// `postSEval s e`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.postSEval", monad = MetaSimpM, boxed)]
    pub fn post_seval(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> St {
        let op = crate::meta::arena::simp_native::Op::Default {
            post: true,
            simprocs: s.clone(),
            seval: true,
        };
        native_step(m, &e, op)
    }
    /// `dischargeGround e`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.dischargeGround", monad = MetaSimpM, boxed)]
    pub fn discharge_ground(m: &mut SimpM<'_>, e: Expr) -> Opt {
        let op = crate::meta::arena::simp_native::Op::Discharge { ground: true };
        native_step(m, &e, op)
    }
<<<<<<< branch
    #[lean_obj::lean_export("Lean.Meta.Simp.dischargeDefault?", monad = MetaSimpM, boxed)]
    pub fn discharge_default_q(m: &mut SimpM<'_>, e: &Expr) -> Opt {
        Ok(lean_types::Option::from_option(super::discharge_default_q(
            m, e,
        )?))
||||||| base
    /// `e` is borrowed by v4.37's compiled signature (as in `isEqnThmHypothesis`) and owned before.
    #[lean_obj::lean_export("Lean.Meta.Simp.dischargeDefault?", monad = MetaSimpM, boxed, types(x0 = "lean_types::lean::expr::Expr"))]
    pub fn discharge_default_q(m: &mut SimpM<'_>, e: impl std::borrow::Borrow<Expr>) -> Opt {
        Ok(lean_types::Option::from_option(super::discharge_default_q(
            m,
            e.borrow(),
        )?))
=======
    /// `dischargeDefault? e`: the native engine's step ([`native_step`]). `e` is borrowed by
    /// v4.37's compiled signature (as in `isEqnThmHypothesis`) and owned before.
    #[lean_obj::lean_export("Lean.Meta.Simp.dischargeDefault?", monad = MetaSimpM, boxed, types(x0 = "lean_types::lean::expr::Expr"))]
    pub fn discharge_default_q(m: &mut SimpM<'_>, e: impl std::borrow::Borrow<Expr>) -> Opt {
        let op = crate::meta::arena::simp_native::Op::Discharge { ground: false };
        native_step(m, e.borrow(), op)
>>>>>>> main
    }
    /// `dischargeRfl e`: the native engine's step ([`native_step`]).
    pub fn discharge_rfl(m: &mut SimpM<'_>, e: Expr) -> Opt {
        let op = crate::meta::arena::simp_native::Op::DischargeRfl;
        native_step(m, &e, op)
    }
<<<<<<< branch
    #[lean_obj::lean_export("Lean.Meta.Simp.isEqnThmHypothesis", boxed)]
    pub fn is_eqn_thm_hypothesis(e: &Expr) -> bool {
        super::is_eqn_thm_hypothesis(e)
||||||| base
    #[lean_obj::lean_export(
        "Lean.Meta.Simp.isEqnThmHypothesis",
        boxed,
        types(x0 = "lean_types::lean::expr::Expr")
    )]
    pub fn is_eqn_thm_hypothesis(e: impl std::borrow::Borrow<Expr>) -> bool {
        super::is_eqn_thm_hypothesis(e.borrow())
=======
    pub fn is_eqn_thm_hypothesis(e: impl std::borrow::Borrow<Expr>) -> bool {
        super::is_eqn_thm_hypothesis(e.borrow())
>>>>>>> main
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "rewrite/derived.rs"]
pub mod derived;
