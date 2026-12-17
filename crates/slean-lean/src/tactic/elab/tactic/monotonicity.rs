//! `Lean.Elab.Tactic.Monotonicity` (`Lean/Elab/Tactic/Monotonicity.lean`): the `monotonicity`
//! tactic proving `Lean.Order.monotone` goals for `partial_fixpoint`.
//!
//! Not ported (the compiled originals run): the `partial_fixpoint_monotone` attribute.

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::trace;
use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Obj, Value};
use lean_types::List;
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, MVarId};
use lean_types::lean::meta::r#match::matcher_info::{MatcherInfo, MatcherInfoApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_MONOTONE: LeanStatic<Name> = LeanStatic::new();
static NAME_MONOTONE_CONST: LeanStatic<Name> = LeanStatic::new();
static NAME_MONOTONE_ID: LeanStatic<Name> = LeanStatic::new();
static NAME_MONOTONE_APPLY: LeanStatic<Name> = LeanStatic::new();
static NAME_MONOTONE_OF_MONOTONE_APPLY: LeanStatic<Name> = LeanStatic::new();
static NAME_INST_ORDER_PI: LeanStatic<Name> = LeanStatic::new();
static NAME_INST_PARTIAL_ORDER_PPROD: LeanStatic<Name> = LeanStatic::new();
static NAME_PPROD_MONOTONE_FST: LeanStatic<Name> = LeanStatic::new();
static NAME_PPROD_MONOTONE_SND: LeanStatic<Name> = LeanStatic::new();
static NAME_F: LeanStatic<Name> = LeanStatic::new();
static TRACE_MONO: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_MONOTONE.set(dotted(&["Lean", "Order", "monotone"]));
    NAME_MONOTONE_CONST.set(dotted(&["Lean", "Order", "monotone_const"]));
    NAME_MONOTONE_ID.set(dotted(&["Lean", "Order", "monotone_id"]));
    NAME_MONOTONE_APPLY.set(dotted(&["Lean", "Order", "monotone_apply"]));
    NAME_MONOTONE_OF_MONOTONE_APPLY.set(dotted(&["Lean", "Order", "monotone_of_monotone_apply"]));
    NAME_INST_ORDER_PI.set(dotted(&["Lean", "Order", "instOrderPi"]));
    NAME_INST_PARTIAL_ORDER_PPROD.set(dotted(&["Lean", "Order", "instPartialOrderPProd"]));
    NAME_PPROD_MONOTONE_FST.set(dotted(&["Lean", "Order", "PProd", "monotone_fst"]));
    NAME_PPROD_MONOTONE_SND.set(dotted(&["Lean", "Order", "PProd", "monotone_snd"]));
    NAME_F.set(names::simple("f"));
    TRACE_MONO.set(dotted(&["Elab", "Tactic", "monotonicity"]));
}

fn is_lambda(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lam { .. })
}

fn head_beta(e: &Expr) -> Expr {
    crate::data::vocab::expr2::head_beta(e.clone())
}

/// `headBetaUnderLambda f`.
pub fn head_beta_under_lambda(f: &Expr) -> Expr {
    let mut f = head_beta(f);
    if is_lambda(&f) {
        loop {
            let (bn, bt, body, bi) = match f.view() {
                ExprView::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => (
                    binder_name.clone(),
                    binder_type.clone(),
                    body.clone(),
                    binder_info.clone(),
                ),
                _ => break,
            };
            if !crate::data::vocab::expr2::is_head_beta_target(&body, false) {
                break;
            }
            f = Expr::lam(bn, bt, head_beta(&body), bi);
        }
    }
    f
}

/// `findMonoThms e`: the `@[partial_fixpoint_monotone]` theorems matching `e`.
pub fn find_mono_thms(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Vec<Name>> {
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi};
    type Tree = lean_types::lean::meta::discr_tree::types::DiscrTree<Name>;
    let ext: ScopedEnvExtension<Obj, Obj, Tree> = ScopedEnvExtension::from_obj(
        crate::lean_globals::lean::elab::tactic::monotonicity::MONOTONE_EXT
            .get()
            .clone(),
    );
    let inh = ::lean_obj::retype(crate::meta::discr_tree::basic::exports::inst_inhabited());
    let async_mode = ext.ext().to_env_extension().async_mode();
    let tree: Tree =
        crate::core::rt::compat::scoped_ext_get_state(&inh, &ext, m.env(), async_mode, false);
    Ok(
        crate::meta::discr_tree::main::get_match(m, &tree, e.clone())?
            .iter()
            .cloned()
            .collect(),
    )
}

/// `defaultFailK f monoThms`.
fn default_fail_k<T>(m: &mut MetaM<'_>, f: &Expr, mono_thms: &[Name]) -> MetaResult<T> {
    let extra = if mono_thms.is_empty() {
        calls::string_to_message_data("")
    } else {
        let items: Vec<lean_types::lean::message::MessageData> =
            mono_thms.iter().map(|n| m!("'", n.clone(), "'")).collect();
        m!(
            "Tried to apply ",
            crate::data::vocab::message::message_and_list(List::from_vec(items)),
            ", but failed."
        )
    };
    let msg = m!(
        "Failed to prove monotonicity of:",
        indent_expr(f),
        "\n",
        extra
    );
    throw_error(m, msg)
}

/// The `failK` continuation: Lean's default, or a closure from the caller.
#[derive(Clone)]
pub enum FailK {
    Default,
    Lean(Obj),
}

fn fail_k<T>(m: &mut MetaM<'_>, k: &FailK, f: &Expr, mono_thms: &[Name]) -> MetaResult<T> {
    match k {
        FailK::Default => default_fail_k(m, f, mono_thms),
        FailK::Lean(c) => {
            // `failK {α} f monoThms`: the erased type argument comes first.
            let r = Closure::from_obj(c.clone())
                .call(
                    m,
                    vec![
                        Obj::boxed(0),
                        f.clone().into_obj(),
                        LArray::from_vec(mono_thms.to_vec()).into_obj(),
                    ],
                )
                .map_err(Exception::from_obj);
            match r {
                Err(e) => Err(e),
                Ok(_) => throw_error(m, calls::string_to_message_data("failK returned")),
            }
        }
    }
}

/// `applyConst goal name`: `goal.applyConst name` with `synthAssignedInstances := false`, its
/// errors prefixed.
fn apply_const(m: &mut MetaM<'_>, goal: &MVarId, name: &Name) -> MetaResult<List<MVarId>> {
    use lean_types::init::meta::defs::{ApplyConfig, ApplyConfigApi, ApplyNewGoals};
    let cfg = ApplyConfig::mk(ApplyNewGoals::NonDependentFirst, false, false, true);
    let prefix = m!(
        "Could not apply ",
        crate::data::vocab::message_format::of_const_name_port(name.clone(), false),
        ":"
    );
    prepend_error(m, prefix, |m| {
        let c = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(m, name.clone())?;
        crate::tactic::meta::tactic::apply::apply(m, goal, c, &cfg, None)
    })
}

fn app_args_of(e: &Expr, n: &Name, arity: usize) -> Option<Vec<Expr>> {
    let args = e.get_app_args();
    match e.get_app_fn().view() {
        ExprView::Const { decl_name, .. }
            if calls::name_beq(decl_name, n) && args.len() == arity =>
        {
            Some(args)
        }
        _ => None,
    }
}

fn mk_app_opt_m(m: &mut MetaM<'_>, n: &Name, args: Vec<Option<Expr>>) -> MetaResult<Expr> {
    let args: Vec<lean_types::Option<Expr>> = args
        .into_iter()
        .map(|a| match a {
            Some(e) => lean_types::Option::some(e),
            None => lean_types::Option::none(),
        })
        .collect();
    crate::meta::app_builder::exports::mk_app_opt_m(m, n.clone(), LArray::from_vec(args))
}

fn internal_error<T>(
    m: &mut MetaM<'_>,
    e: &Expr,
    what: lean_types::lean::message::MessageData,
) -> MetaResult<T> {
    let msg = calls::message_append(
        m!("Internal error in `solveMonoCall ", e.clone(), "`: "),
        what,
    );
    throw_error(m, msg)
}

/// `solveMonoCall α inst_α e`.
pub fn solve_mono_call(
    m: &mut MetaM<'_>,
    alpha: &Expr,
    inst_alpha: &Expr,
    e: &Expr,
) -> MetaResult<Option<Expr>> {
    if let ExprView::App { r#fn, arg } = e.view() {
        if arg.loose_bvar_range() == 0 {
            let Some(hmono) = solve_mono_call(m, alpha, inst_alpha, r#fn)? else {
                return Ok(None);
            };
            let ty = m.infer_type(hmono.clone())?;
            let Some(margs) = app_args_of(&ty, NAME_MONOTONE.get(), 5) else {
                return internal_error(m, e, m!("unexpected type ", ty));
            };
            let inst = margs[3].clone();
            let Some(inst) =
                crate::meta::whnf::exports::whnf_until(m, inst.clone(), NAME_INST_ORDER_PI.get())?
                    .get()
                    .cloned()
            else {
                return internal_error(m, e, m!("unexpected instance ", inst));
            };
            let Some(iargs) = app_args_of(&inst, NAME_INST_ORDER_PI.get(), 3) else {
                return internal_error(m, e, m!("whnfUntil failed?", indent_expr(&inst)));
            };
            let r = mk_app_opt_m(
                m,
                NAME_MONOTONE_APPLY.get(),
                vec![
                    Some(iargs[0].clone()),
                    Some(iargs[1].clone()),
                    Some(alpha.clone()),
                    Some(inst_alpha.clone()),
                    Some(iargs[2].clone()),
                    Some(arg.clone()),
                    None,
                    Some(hmono),
                ],
            )?;
            return Ok(Some(r));
        }
    }
    if let ExprView::Proj { idx, r#struct, .. } = e.view() {
        let Some(hmono) = solve_mono_call(m, alpha, inst_alpha, r#struct)? else {
            return Ok(None);
        };
        let ty = m.infer_type(hmono.clone())?;
        let Some(margs) = app_args_of(&ty, NAME_MONOTONE.get(), 5) else {
            return internal_error(m, e, m!("unexpected type ", ty));
        };
        let inst = margs[3].clone();
        let Some(inst) = crate::meta::whnf::exports::whnf_until(
            m,
            inst.clone(),
            NAME_INST_PARTIAL_ORDER_PPROD.get(),
        )?
        .get()
        .cloned() else {
            return internal_error(m, e, m!("unexpected instance ", inst));
        };
        let Some(iargs) = app_args_of(&inst, NAME_INST_PARTIAL_ORDER_PPROD.get(), 4) else {
            return internal_error(m, e, m!("whnfUntil failed?", indent_expr(&inst)));
        };
        let n = if calls::nat_to_usize(idx) == 0 {
            NAME_PPROD_MONOTONE_FST.get()
        } else {
            NAME_PPROD_MONOTONE_SND.get()
        };
        let r = mk_app_opt_m(
            m,
            n,
            vec![
                Some(iargs[0].clone()),
                Some(iargs[1].clone()),
                Some(alpha.clone()),
                Some(iargs[2].clone()),
                Some(iargs[3].clone()),
                Some(inst_alpha.clone()),
                None,
                Some(hmono),
            ],
        )?;
        return Ok(Some(r));
    }
    if matches!(e.view(), ExprView::Bvar { de_bruijn_index } if calls::nat_to_usize(de_bruijn_index) == 0)
    {
        let r = mk_app_opt_m(
            m,
            NAME_MONOTONE_ID.get(),
            vec![Some(alpha.clone()), Some(inst_alpha.clone())],
        )?;
        return Ok(Some(r));
    }
    Ok(None)
}

fn eta_expand_if_needed(m: &mut MetaM<'_>, f: Expr) -> MetaResult<Expr> {
    if is_lambda(&f) {
        Ok(f)
    } else {
        crate::meta::basic_misc::exports::eta_expand(m, f)
    }
}

fn update_lambda_body(f: &Expr, body: Expr) -> Expr {
    match f.view() {
        ExprView::Lam {
            binder_name,
            binder_type,
            binder_info,
            ..
        } => Expr::lam(
            binder_name.clone(),
            binder_type.clone(),
            body,
            binder_info.clone(),
        ),
        _ => f.clone(),
    }
}

/// `solveMonoStep failK goal`.
pub fn solve_mono_step(m: &mut MetaM<'_>, k: &FailK, goal: &MVarId) -> MetaResult<List<MVarId>> {
    m.with_mvar_context(goal, |m| {
        trace(m, TRACE_MONO.get(), || {
            m!(
                "monotonicity at\n",
                lean_types::lean::message::MessageData::of_goal(goal.clone())
            )
        })?;
        let ty = crate::tactic::meta::tactic::util::get_type(m, goal)?;
        if matches!(ty.view(), ExprView::ForallE { .. }) {
            let (_, g) = crate::tactic::meta::tactic::intro::intro1p(m, goal)?;
            return Ok(List::cons(g, List::nil()));
        }
        let Some(margs) = app_args_of(&ty, NAME_MONOTONE.get(), 5) else {
            let msg = m!(
                "Unexpected goal:",
                lean_types::lean::message::MessageData::of_goal(goal.clone())
            );
            return throw_error(m, msg);
        };
        let (alpha, inst_alpha) = (margs[0].clone(), margs[1].clone());
        let f = m.instantiate_mvars(margs[4].clone());
        let f = head_beta(&f);
        let f = eta_expand_if_needed(m, f)?;
        let f = head_beta_under_lambda(&f);
        let (domain, e) = match f.view() {
            ExprView::Lam {
                binder_type, body, ..
            } => (binder_type.clone(), body.clone()),
            _ => (calls::default_expr(), calls::default_expr()),
        };
        let ty_fn = match ty.view() {
            ExprView::App { r#fn, .. } => r#fn.clone(),
            _ => calls::default_expr(),
        };
        if e.loose_bvar_range() == 0 {
            return apply_const(m, goal, NAME_MONOTONE_CONST.get());
        }
        if let ExprView::Mdata { expr, .. } = e.view() {
            let f2 = update_lambda_body(&f, expr.clone());
            let g2 = calls::mk_fresh_expr_mvar(
                m,
                Expr::app(ty_fn, f2),
                lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
                names::anonymous(),
            )?;
            calls::assign(m, goal, g2.clone());
            return Ok(List::cons(g2.mvar_id().clone(), List::nil()));
        }
        if let ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } = e.view()
        {
            if r#type.loose_bvar_range() > 0 || value.loose_bvar_range() > 0 {
                let b2 = update_lambda_body(&f, calls::instantiate1(body, value));
                let g2 = calls::mk_fresh_expr_mvar(
                    m,
                    Expr::app(ty_fn, b2),
                    lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
                    names::anonymous(),
                )?;
                calls::assign(m, goal, g2.clone());
                return Ok(List::cons(g2.mvar_id().clone(), List::nil()));
            }
            let g2 = m.with_let_decl(
                decl_name.clone(),
                r#type.clone(),
                value.clone(),
                nondep.clone(),
                0,
                |m, x| {
                    let b2 = update_lambda_body(&f, calls::instantiate1(body, &x));
                    let g2 = calls::mk_fresh_expr_mvar(
                        m,
                        Expr::app(ty_fn.clone(), b2),
                        lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
                        names::anonymous(),
                    )?;
                    let v = calls::mk_let_fvars(
                        m,
                        &[x],
                        g2.clone(),
                        false,
                        false,
                        BinderInfo::Implicit,
                    )?;
                    calls::assign(m, goal, v);
                    Ok(g2)
                },
            )?;
            return Ok(List::cons(g2.mvar_id().clone(), List::nil()));
        }
        if let ExprView::Lam { binder_name, .. } = e.view() {
            let gs = apply_const(m, goal, NAME_MONOTONE_OF_MONOTONE_APPLY.get())?;
            let gs: Vec<MVarId> = gs.iter().cloned().collect();
            if gs.len() != 1 {
                let msg = m!(
                    "Unexpected number of goals after `",
                    crate::data::vocab::message_format::of_const_name_port(
                        NAME_MONOTONE_OF_MONOTONE_APPLY.get().clone(),
                        false
                    ),
                    "`."
                );
                return throw_error(m, msg);
            }
            let (_, g) = crate::tactic::meta::tactic::intro::intro(m, &gs[0], binder_name.clone())?;
            return Ok(List::cons(g, List::nil()));
        }
        if matches!(e.view(), ExprView::Bvar { .. }) {
            return apply_const(m, goal, NAME_MONOTONE_ID.get());
        }
        if let Some(hmono) = solve_mono_call(m, &alpha, &inst_alpha, &e)? {
            trace(m, TRACE_MONO.get(), || {
                m!("Found recursive call ", e.clone(), ":", indent_expr(&hmono))
            })?;
            let hmono_type = m.infer_type(hmono.clone())?;
            if !m.is_def_eq(hmono_type.clone(), ty.clone())? {
                trace(m, TRACE_MONO.get(), || {
                    m!(
                        "Failed to assign ",
                        hmono.clone(),
                        " : ",
                        hmono_type.clone(),
                        " to goal"
                    )
                })?;
                return fail_k(m, k, &f, &[]);
            }
            calls::assign(m, goal, hmono);
            return Ok(List::nil());
        }
        let mono_thms = m.with_local_decl(
            NAME_F.get().clone(),
            BinderInfo::Default,
            domain.clone(),
            |m, fv| find_mono_thms(m, &calls::instantiate1(&e, &fv)),
        )?;
        trace(m, TRACE_MONO.get(), || {
            let items: Vec<lean_types::lean::message::MessageData> = mono_thms
                .iter()
                .map(|n| crate::data::vocab::message_format::of_const_name_port(n.clone(), false))
                .collect();
            m!(
                "Found monoThms: ",
                crate::core::rt::message::of_list(List::from_vec(items))
            )
        })?;
        for thm in &mono_thms {
            let r = lean_obj::except::try_catch(
                m,
                |m| {
                    let gs = apply_const(m, goal, thm)?;
                    trace(m, TRACE_MONO.get(), || {
                        m!(
                            "Succeeded with ",
                            crate::data::vocab::message_format::of_const_name_port(
                                thm.clone(),
                                false
                            )
                        )
                    })?;
                    Ok(Some(gs))
                },
                |m, ex| {
                    let msg = crate::env::exception::to_message_data(ex);
                    trace(m, TRACE_MONO.get(), || msg)?;
                    Ok(None)
                },
            )?;
            if let Some(gs) = r {
                return Ok(gs);
            }
        }
        let info: Option<MatcherInfo> =
            crate::meta_match::match_::matcher_info::exports::is_matcher_app_core_q(
                m.env().clone(),
                &e,
            )
            .get()
            .cloned();
        if let Some(info) = info {
            let args = e.get_app_args();
            let first = calls::nat_to_usize(
                &crate::meta_match::match_::matcher_info::exports::get_first_discr_pos(&info),
            );
            let candidate = (first..first + calls::nat_to_usize(info.num_discrs()))
                .all(|i| args.get(i).is_some_and(|a| a.loose_bvar_range() == 0));
            if candidate {
                // `Split.splitMatch` through its export.
                return crate::tactic::meta::tactic::split::exports::split_match(
                    m,
                    goal.clone(),
                    e.clone(),
                );
            }
        }
        fail_k(m, k, &f, &mono_thms)
    })
}

/// `solveMono failK goal`.
pub fn solve_mono(m: &mut MetaM<'_>, k: &FailK, goal: &MVarId) -> MetaResult<()> {
    let gs = solve_mono_step(m, k, goal)?;
    for g in gs.iter() {
        solve_mono(m, k, g)?;
    }
    Ok(())
}

/// `evalMonotonicity`.
pub fn eval_monotonicity(
    t: &mut lean_types::monad::TacticM<'_>,
    _stx: &lean_types::init::prelude::Syntax,
) -> crate::tactic::runtime::TacticResult<()> {
    crate::tactic::elab::tactic::basic::lift_meta_tactic(t, |m, g| {
        solve_mono_step(m, &FailK::Default, &g)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    /// `findMonoThms e` (user code that inlines `solveMonoStep`'s lambda calls it).
    #[lean_obj::lean_export("Lean.Meta.Monotonicity.findMonoThms", boxed)]
    pub fn find_mono_thms(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<lean_obj::LArray<lean_types::init::prelude::Name>> {
        crate::tactic::init_ports();
        super::find_mono_thms(m, &e).map(lean_obj::LArray::from_vec)
    }

    #[lean_obj::lean_export("Lean.Meta.Monotonicity.headBetaUnderLambda")]
    pub fn head_beta_under_lambda(f: Expr) -> Expr {
        crate::tactic::init_ports();
        super::head_beta_under_lambda(&f)
    }

    #[lean_obj::lean_export("Lean.Meta.Monotonicity.solveMonoStep", boxed)]
    pub fn solve_mono_step(
        m: &mut MetaM<'_>,
        fail_k: Obj,
        goal: MVarId,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::solve_mono_step(m, &FailK::Lean(fail_k), &goal)
    }

    #[lean_obj::lean_export("Lean.Meta.Monotonicity.solveMono", boxed, types(ret = "()"))]
    pub fn solve_mono(m: &mut MetaM<'_>, fail_k: Obj, goal: MVarId) -> MetaResult<Obj> {
        crate::tactic::init_ports();
        super::solve_mono(m, &FailK::Lean(fail_k), &goal).map(|()| Obj::boxed(0))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Order.monotonicity",
        decl = "Lean.Meta.Monotonicity.evalMonotonicity",
        lean_src = "Lean/Elab/Tactic/Monotonicity.lean:216"
    )]
    #[lean_obj::lean_export("Lean.Meta.Monotonicity.evalMonotonicity", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn eval_monotonicity(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: &lean_types::init::prelude::Syntax,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_monotonicity(t, stx)
    }
}

/// `Core.prependError msg x`: an error of `x` becomes `msg` followed by the indented message
/// (`mapErrorImp`, the composed message under `CoreM`'s message context).
fn prepend_error<T>(
    m: &mut MetaM<'_>,
    prefix: lean_types::lean::message::MessageData,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    use crate::core::rt::trace::TraceM;
    use lean_types::lean::exception::ExceptionView;
    // `mapErrorImp`'s `try .. catch` (`Core.tryCatch`).
    lean_obj::except::try_catch(m, x, |m, ex| match ex.view() {
        ExceptionView::Error { r#ref, msg } => {
            let composed =
                calls::message_append(prefix, crate::core::rt::message::indent_d(msg.clone()));
            let msg2 = m.inner_mut().add_message_context(composed)?;
            Err(Exception::error(r#ref.clone(), msg2))
        }
        _ => Err(ex),
    })
}
