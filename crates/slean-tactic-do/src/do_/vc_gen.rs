//! `Lean.Elab.Tactic.Do.VCGen` (`Lean/Elab/Tactic/Do/VCGen.lean`): the legacy `mvcgen` driver,
//! and its submodules.
//!
//! Ported: `genVCs`' mutually recursive helpers (`onFail`, `assignMVars`, `onGoal`, `onWPApp`,
//! `onSplit`, `onJoinPoint`, `onJumpSite`) and `MGoal.withNewProg`. The monad-generic proof-mode,
//! spec and split helpers they call run as their compiled `VCGenM` specializations
//! (`lean_calls::...::do::vc_gen`'s `*_at_gen_vcs`), given the Rust continuations as Lean
//! closures. Stays compiled: `genVCs` itself (it sets up `VCGenM`'s state), `tryGoal` (over
//! `OptionT VCGenM`), and the elaborators (`elabInvariants`, `elabVCs`, `elabMVCGen`,
//! `elabMVCGenHint`: syntax quotations and `TacticM` evaluation).

pub mod basic;
pub mod pm;
pub mod split;
pub mod suggest_invariant;

use crate::do_::conjunctive_pre::match_expr;
use crate::do_::proof_mode::m_goal::{
    empty_hyp, mgoal_to_expr, parse_mgoal_q, type_list_length, with_target,
};
use crate::name;
use crate::util::{
    beta, beta_rev, const_levels, consume_mdata, get_app_args, get_app_fn, is_const_of, mk_app_n,
};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, TSyntaxApi};
use lean_types::lean::elab::tactic::r#do::attr::{DoSpecAttrSpecTheorem, DoSpecAttrSpecTheoremApi};
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{MGoal, MGoalApi};
#[allow(unused_imports)]
use lean_types::lean::elab::tactic::r#do::vc_gen::basic::ContextApi;
use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{JumpSiteInfo, JumpSiteInfoApi};
use lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfo;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::local_context::LocalDecl;
#[allow(unused_imports)]
use lean_types::lean::local_context::LocalDeclApi;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi};
use lean_types::lean::meta::whnf::ReduceMatcherResultView;
use lean_types::monad::{DoVCGenFamily, DoVCGenM, MetaM, MetaSimpFamily};
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::trace::trace;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;
use slean_tactic::calls;
use slean_tactic::meta::tactic::util::{get_tag, get_type, is_assigned, throw_error};

name! {
    WP_WP = "Std.Do.WP.wp",
    SPRED_IMP = "Std.Do.SPred.imp",
    PRED_TRANS_APPLY = "Std.Do.PredTrans.apply",
    POST_SHAPE_ARGS = "Std.Do.PostShape.args",
    TRACE_VCGEN = "Elab.Tactic.Do.vcgen",
    E = "e",
    H = "h",
    JOIN_PRF = "joinPrf",
    UNDERSCORE = "_",
    UNIT = "Unit",
    UNIT_UNIT = "Unit.unit",
    EXISTS = "Exists",
    EXISTS_INTRO = "Exists.intro",
    SPRED_TRUE_INTRO = "Std.Do.SPred.true_intro",
    SPRED_ENTAILS_TRANS = "Std.Do.SPred.entails.trans",
}

use pm::{meta, with_meta_ctx};

/// A `VCGenM Expr` action as a Lean closure.
fn action_k(f: impl Fn(&mut DoVCGenM<'_>) -> MetaResult<Expr> + 'static) -> Obj {
    Closure::from_monadic_fn::<DoVCGenFamily>(0, move |v, _| {
        f(v).map(Value::into_obj).map_err(Value::into_obj)
    })
    .into_obj()
}

/// `e.getAppFn'`: the head, through metadata.
fn get_app_fn_prime(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn, .. } => get_app_fn_prime(r#fn),
        ExprView::Mdata { expr, .. } => get_app_fn_prime(expr),
        _ => e.clone(),
    }
}

/// `e.getAppRevArgs`.
fn get_app_rev_args(e: &Expr) -> Vec<Expr> {
    let mut args = get_app_args(e);
    args.reverse();
    args
}

/// `args[i]!`.
fn arg_bang(args: &[Expr], i: usize) -> Expr {
    args.get(i).cloned().unwrap_or_else(calls::default_expr)
}

/// `MGoal.withNewProg goal e`: the goal with the program of its `wp⟦·⟧` replaced by `e`.
pub fn mgoal_with_new_prog(goal: &MGoal, e: &Expr) -> MGoal {
    let wp_app = goal.target();
    let f = get_app_fn(wp_app).clone();
    let args = get_app_args(wp_app);
    match args.get(2).map(|w| w.view()) {
        Some(ExprView::App { r#fn: rest, .. }) => {
            let mut args2 = args.clone();
            args2[2] = Expr::app(rest.clone(), e.clone());
            with_target(goal, mk_app_n(f, &args2))
        }
        _ => goal.clone(),
    }
}

/// `onFail goal name`.
pub fn on_fail(v: &mut DoVCGenM<'_>, goal: &MGoal, name: &Name) -> MetaResult<Expr> {
    basic::emit_vc(v, &mgoal_to_expr(goal), name)
}

/// `assignMVars mvars`: each unassigned spec hole closed by `tryGoal`, or turned into a VC.
pub fn assign_mvars(v: &mut DoVCGenM<'_>, mvars: &[MVarId]) -> MetaResult<()> {
    for mvar in mvars {
        if is_assigned(meta(v), mvar) {
            continue;
        }
        let r = lean_calls::lean::elab::tactic::r#do::vc_gen::try_goal(v, mvar.clone())?;
        let Some(prf) = r.get().cloned() else {
            basic::add_sub_goal_as_vc(v, mvar)?;
            continue;
        };
        if is_assigned(meta(v), mvar) {
            let tag = get_tag(meta(v), mvar)?;
            return throw_error(
                meta(v),
                m!(
                    "Tried to assign metavariable `",
                    tag,
                    "`, but it has already been assigned. MVar: ",
                    MessageData::of_goal(mvar.clone()),
                    "\nAssignment: ",
                    Expr::mvar(mvar.clone()),
                    "\nNew assignment: ",
                    prf
                ),
            );
        }
        calls::assign(meta(v), mvar, prf);
    }
    Ok(())
}

/// `onGoal goal name`.
pub fn on_goal(v: &mut DoVCGenM<'_>, goal: &MGoal, name: &Name) -> MetaResult<Expr> {
    let t = goal.target().clone();
    let t = basic::reduce_proj_beta_q(meta(v), &t)?.unwrap_or(t);
    let goal = with_target(goal, t.clone());
    let f = get_app_fn(&t).clone();
    if let ExprView::Lam { binder_name, .. } = f.view() {
        basic::burn_one(v);
        let n = calls::mk_fresh_user_name(meta(v), binder_name.clone())?;
        let ident = lean_calls::init::meta::defs::lean_mk_ident(n);
        return pm::m_intro_forall(v, &goal, ident.raw(), |v, g| on_goal(v, &g, name));
    }
    if matches!(f.view(), ExprView::LetE { .. }) || is_const_of(&f, SPRED_IMP.get()) {
        basic::burn_one(v);
        let ident = pm::binder_ident_hole(meta(v));
        return pm::m_intro(v, &goal, ident.raw(), |v, g| on_goal(v, &g, name));
    }
    if is_const_of(&f, PRED_TRANS_APPLY.get()) {
        return on_wp_app(v, &goal, name);
    }
    on_fail(v, &with_target(&goal, t), name)
}

/// `withLetDeclShared name type val k` (`kind := .default`), from `VCGenM`.
fn with_let_decl_shared(
    v: &mut DoVCGenM<'_>,
    name: Name,
    ty: Expr,
    val: Expr,
    k: impl FnOnce(
        &mut DoVCGenM<'_>,
        bool,
        Expr,
        &dyn Fn(&mut DoVCGenM<'_>, Expr) -> MetaResult<Expr>,
    ) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    if basic::is_duplicable(&val) {
        return k(v, false, val, &|_, e| Ok(e));
    }
    let (ctx, fv) =
        meta(v).with_let_decl(name, ty, val, false, 0, |m, fv| Ok((m.ctx().clone(), fv)))?;
    with_meta_ctx(v, &ctx, |v| {
        let fv2 = fv.clone();
        k(v, true, fv, &move |v, e| {
            calls::mk_let_fvars(
                meta(v),
                std::slice::from_ref(&fv2),
                e,
                true,
                true,
                BinderInfo::Implicit,
            )
        })
    })
}

/// `{xs}` for an array of `(Name × Expr)` pairs: `ToMessageData`'s `Array`, `List` and `Prod`
/// instances.
fn name_expr_pairs_message(xs: &[(Name, Expr)]) -> MessageData {
    use slean_core::rt::message::of_text;
    let mut mds = List::nil();
    for (n, e) in xs.iter().rev() {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        use slean_core::rt::message::{of_expr, of_format, of_name};
        let md = lean_calls::lean::message::paren(MessageData::compose(
            MessageData::compose(
                MessageData::compose(of_name(n), of_text(",")),
                of_format(Format::line()),
            ),
            of_expr(e),
        ));
        mds = List::cons(md, mds);
    }
    lean_calls::lean::message::of_list(mds)
}

/// `{spec.proof}`: `SpecProof`'s `ToMessageData`.
fn proof_message(spec: &DoSpecAttrSpecTheorem) -> MessageData {
    let inst = <Closure as Value>::from_obj(Value::into_obj(
        lean_calls::lean::elab::tactic::r#do::attr::SPEC_ATTR_INST_TO_MESSAGE_DATA_SPEC_PROOF_
            .get()
            .clone(),
    ));
    MessageData::from_obj(inst.apply1(Value::into_obj(spec.proof().clone())))
}

/// `withLocalDecl `e .default (mkApp m α) fun e => mkLambdaFVars #[e] (goal.withNewProg e).toExpr`.
fn prog_context(m: &mut MetaM<'_>, goal: &MGoal, mo: &Expr, alpha: &Expr) -> MetaResult<Expr> {
    m.with_local_decl(
        E.get().clone(),
        BinderInfo::Default,
        Expr::app(mo.clone(), alpha.clone()),
        |m, e| {
            let body = mgoal_to_expr(&mgoal_with_new_prog(goal, &e));
            calls::mk_lambda_fvars(m, std::slice::from_ref(&e), body)
        },
    )
}

/// The outcome of `onWPApp`'s spec attempt: the proof and the spec holes, or the result its
/// `catch` returned.
enum SpecAttempt {
    Applied(Expr, Vec<MVarId>),
    Returned(Expr),
}

/// `onWPApp goal name`.
pub fn on_wp_app(v: &mut DoVCGenM<'_>, goal: &MGoal, name: &Name) -> MetaResult<Expr> {
    // `ifOutOfFuel (onFail goal name) do …`
    if basic::out_of_fuel(v) {
        return on_fail(v, goal, name);
    }
    let args = get_app_args(goal.target());
    let trans = arg_bang(&args, 2);
    let wp = slean_meta::offset::instantiate_mvars_if_mvar_app(meta(v), &trans);
    let Some(wa) = match_expr(&wp, WP_WP.get(), 5) else {
        return on_fail(v, goal, name);
    };
    let (mo, alpha) = (wa[0].clone(), wa[3].clone());
    let e = slean_meta::offset::instantiate_mvars_if_mvar_app(meta(v), &wa[4]);
    let e = calls::head_beta(consume_mdata(&e));
    // to persist the instantiation of `e` and `trans`
    let goal = mgoal_with_new_prog(goal, &e);
    let e2 = e.clone();
    slean_core::rt::trace::with_trace_node(
        v,
        TRACE_VCGEN.get(),
        slean_core::rt::trace::default_trace_result,
        move |_, _| Ok(m!("Program: ", e2)),
        |v| on_wp_app_body(v, &goal, name, &wp, &mo, &alpha, &e),
        true,
        "",
    )
}

/// The body of `onWPApp`, under its trace node.
fn on_wp_app_body(
    v: &mut DoVCGenM<'_>,
    goal: &MGoal,
    name: &Name,
    wp: &Expr,
    mo: &Expr,
    alpha: &Expr,
    e: &Expr,
) -> MetaResult<Expr> {
    let head = get_app_fn_prime(e);
    if let ExprView::LetE {
        decl_name: x,
        r#type: ty,
        value: val,
        body,
        ..
    } = head.view()
    {
        basic::burn_one(v);
        let n = calls::mk_fresh_user_name(meta(v), x.clone())?;
        let (x, body, val0) = (x.clone(), body.clone(), val.clone());
        let rev_args = get_app_rev_args(e);
        return with_let_decl_shared(v, n, ty.clone(), val.clone(), |v, shared, fv, leave| {
            let e2 = beta_rev(lean_calls::lean::expr::instantiate1(&body, &fv), &rev_args);
            let info = crate::do_::vc_gen::split::get_split_info_q(meta(v), &e2)?;
            let jp = shared && basic::is_jp(&x) && v.ctx().config().view().jp;
            match info {
                Some(info) if jp => {
                    let r =
                        on_join_point(v, &fv, &val0, &mgoal_with_new_prog(goal, &e2), &info, name)?;
                    leave(v, r)
                }
                _ => {
                    let r = on_wp_app(v, &mgoal_with_new_prog(goal, &e2), name)?;
                    leave(v, r)
                }
            }
        });
    }
    if let Some(info) = crate::do_::vc_gen::split::get_split_info_q(meta(v), e)? {
        return on_split(v, goal, &info, name, AltCtx::Default);
    }
    let f = get_app_fn_prime(e);
    if let ExprView::Fvar { fvar_id } = f.view() {
        let val = lean_calls::lean::meta::basic::get_value_q(meta(v), fvar_id.clone(), false)?;
        if let Some(val) = val.get().cloned() {
            basic::burn_one(v);
            trace(v, TRACE_VCGEN.get(), || m!("Call site of ", f.clone()))?;
            let jp = lean_calls::lean::elab::tactic::r#do::vc_gen::basic::known_jp_q(v, fvar_id)?;
            if let Some(info) = jp.get().cloned() {
                return on_jump_site(v, &mgoal_with_new_prog(goal, e), &info);
            }
            let e2 = beta_rev(val, &get_app_rev_args(e));
            return on_wp_app(v, &mgoal_with_new_prog(goal, &e2), name);
        }
    }
    if matches!(f.view(), ExprView::Const { .. } | ExprView::Fvar { .. }) {
        basic::burn_one(v);
        let attempt = lean_obj::except::try_catch(
            v,
            |v| {
                let thms = v.ctx().spec_thms().clone();
                let spec_thm = crate::do_::spec::find_spec(meta(v), &thms, wp)?;
                trace(v, TRACE_VCGEN.get(), || {
                    m!(
                        "Candidate spec for ",
                        f.clone(),
                        ": ",
                        proof_message(&spec_thm)
                    )
                })?;
                let n = type_list_length(meta(v), goal.u3c3s())?;
                let (prf, holes) = pm::collect_fresh_mvars(v, |v| {
                    pm::m_intro_forall_n(v, goal, n, |v, g| {
                        pm::m_spec(v, &g, &|_, _| Ok(spec_thm.clone()), name, false)
                    })
                })?;
                Ok(SpecAttempt::Applied(prf, holes))
            },
            |v, ex: Exception| {
                trace(v, TRACE_VCGEN.get(), || {
                    m!(
                        "Failed to find spec for ",
                        wp.clone(),
                        ". Trying simp. Reason: ",
                        lean_calls::lean::exception::to_message_data(ex.clone())
                    )
                })?;
                let e3 = e.clone();
                let simp = Closure::from_monadic_fn::<MetaSimpFamily>(0, move |s, _| {
                    lean_calls::lean::meta::tactic::simp::types::simp(s, e3.clone())
                        .map(Value::into_obj)
                        .map_err(Value::into_obj)
                })
                .into_obj();
                let res: SimpResult =
                    lean_calls::lean::elab::tactic::r#do::vc_gen::basic::lift_simp_m(v, simp)?;
                if calls::expr_eqv(res.expr(), e) {
                    return Ok(SpecAttempt::Returned(on_fail(v, goal, name)?));
                }
                basic::burn_one(v);
                trace(v, TRACE_VCGEN.get(), || {
                    m!("Simplified program to ", res.expr().clone())
                })?;
                let prf = on_wp_app(v, &mgoal_with_new_prog(goal, res.expr()), name)?;
                let context = prog_context(meta(v), goal, mo, alpha)?;
                let res = lean_calls::lean::meta::tactic::simp::types::mk_congr_arg(
                    meta(v),
                    context,
                    res,
                )?;
                Ok(SpecAttempt::Returned(
                    lean_calls::lean::meta::tactic::simp::types::mk_eq_mpr(meta(v), res, prf)?,
                ))
            },
        )?;
        let (prf, spec_holes) = match attempt {
            SpecAttempt::Applied(prf, holes) => (prf, holes),
            SpecAttempt::Returned(r) => return Ok(r),
        };
        assign_mvars(v, &spec_holes)?;
        let unassigned: Vec<(Name, Expr)> = spec_holes
            .iter()
            .filter(|h| !is_assigned(meta(v), h))
            .map(|h| (h.name().clone(), Expr::mvar(h.clone())))
            .collect();
        trace(v, TRACE_VCGEN.get(), || {
            m!(
                "Unassigned specHoles: ",
                name_expr_pairs_message(&unassigned)
            )
        })?;
        return Ok(prf);
    }
    on_fail(v, goal, name)
}

/// `withAltCtx idx params k` of `onSplit`, as data: the default (run `k`), `onJoinPoint`'s
/// (register the jump site with `withJP`), or a Lean closure (the export's caller's).
#[derive(Clone)]
pub enum AltCtx {
    Default,
    JoinPoint {
        fv: FVarId,
        num_join_params: usize,
        hyps_mvars: Vec<Expr>,
        join_prf: Expr,
    },
    Lean(Obj),
}

/// `withAltCtx idx params doGoal`.
fn run_alt_ctx(
    v: &mut DoVCGenM<'_>,
    alt_ctx: &AltCtx,
    idx: usize,
    params: &[Expr],
    do_goal: Obj,
) -> MetaResult<Expr> {
    match alt_ctx {
        AltCtx::Default => <Closure as Value>::from_obj(do_goal)
            .call(v, vec![])
            .map(Expr::from_obj)
            .map_err(Exception::from_obj),
        AltCtx::JoinPoint {
            fv,
            num_join_params,
            hyps_mvars,
            join_prf,
        } => {
            let alt_lctx_idx = lean_calls::lean::local_context::num_indices(meta(v).lctx().clone());
            let info = JumpSiteInfo::mk(
                Nat::small(*num_join_params),
                Nat::small(idx),
                LArray::from_vec(params.to_vec()),
                alt_lctx_idx,
                crate::util::mvar_id_bang(&arg_bang(hyps_mvars, idx)),
                join_prf.clone(),
            );
            lean_calls::lean::elab::tactic::r#do::vc_gen::basic::with_jp(
                v,
                fv.clone(),
                info,
                do_goal,
            )
        }
        AltCtx::Lean(f) => <Closure as Value>::from_obj(f.clone())
            .call(
                v,
                vec![
                    Value::into_obj(Nat::small(idx)),
                    Value::into_obj(LArray::from_vec(params.to_vec())),
                    do_goal,
                ],
            )
            .map(Expr::from_obj)
            .map_err(Exception::from_obj),
    }
}

/// `onSplit goal info name withAltCtx`.
pub fn on_split(
    v: &mut DoVCGenM<'_>,
    goal: &MGoal,
    info: &SplitInfo,
    name: &Name,
    alt_ctx: AltCtx,
) -> MetaResult<Expr> {
    let args = get_app_args(goal.target());
    let Some(wa) = match_expr(&arg_bang(&args, 2), WP_WP.get(), 5) else {
        return throw_error(
            meta(v),
            m!(
                "Expected wp⟦e⟧ Q in goal.target, got ",
                goal.target().clone()
            ),
        );
    };
    let (mo, alpha, e) = (wa[0].clone(), wa[3].clone(), wa[4].clone());
    // returns/continues only if old e is defeq to new e
    let (info2, e2) = (info.clone(), e.clone());
    let discrs = Closure::from_monadic_fn::<MetaSimpFamily>(0, move |s, _| {
        crate::do_::vc_gen::split::simp_discrs_q(s, &info2, &e2)
            .map(|r| Value::into_obj(lean_types::Option::from_option(r)))
            .map_err(Value::into_obj)
    })
    .into_obj();
    let r: lean_types::Option<SimpResult> =
        lean_calls::lean::elab::tactic::r#do::vc_gen::basic::lift_simp_m(v, discrs)?;
    if let Some(res) = r.get().cloned() {
        basic::burn_one(v);
        let prf = on_wp_app(v, &mgoal_with_new_prog(goal, res.expr()), name)?;
        let context = prog_context(meta(v), goal, &mo, &alpha)?;
        let res = lean_calls::lean::meta::tactic::simp::types::mk_congr_arg(meta(v), context, res)?;
        return lean_calls::lean::meta::tactic::simp::types::mk_eq_mpr(meta(v), res, prf);
    }
    let rm = lean_calls::lean::meta::whnf::reduce_matcher_q(meta(v), &e)?;
    if let ReduceMatcherResultView::Reduced { val } = rm.view() {
        basic::burn_one(v);
        return on_wp_app(v, &mgoal_with_new_prog(goal, val), name);
    }
    trace(v, TRACE_VCGEN.get(), || m!("split match: ", e.clone()))?;
    basic::burn_one(v);
    let goal_expr = mgoal_to_expr(goal);
    let (name2, mo2, alpha2) = (name.clone(), mo, alpha);
    let on_alt = Closure::from_monadic_fn::<DoVCGenFamily>(4, move |v, args| {
        let mut it = args.into_iter();
        let alt_suff = Name::from_obj(it.next().expect("altSuff"));
        let exp_alt_type = Expr::from_obj(it.next().expect("expAltType"));
        let idx = Nat::from_obj(it.next().expect("idx"));
        let alt_fvars =
            lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars::from_obj(
                it.next().expect("altFVars"),
            );
        split_alt(
            v,
            &alt_suff,
            &exp_alt_type,
            &idx,
            &alt_fvars,
            &name2,
            &mo2,
            &alpha2,
            &alt_ctx,
        )
        .map(Value::into_obj)
        .map_err(Value::into_obj)
    })
    .into_obj();
    lean_calls::lean::elab::tactic::r#do::vc_gen::split_with_at_gen_vcs(
        v,
        info.clone(),
        goal_expr,
        on_alt,
        true,
    )
}

/// `onSplit`'s alternative callback: the alternative's goal, its program rewritten by the
/// matcher's equation, solved under `withAltCtx`.
#[allow(clippy::too_many_arguments)]
fn split_alt(
    v: &mut DoVCGenM<'_>,
    alt_suff: &Name,
    exp_alt_type: &Expr,
    idx: &Nat,
    alt_fvars: &lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars,
    name: &Name,
    mo: &Expr,
    alpha: &Expr,
    alt_ctx: &AltCtx,
) -> MetaResult<Expr> {
    use lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVarsApi;
    let mut params: Vec<Expr> = alt_fvars.args().iter().cloned().collect();
    params.extend(alt_fvars.discr_eqs().iter().cloned());
    basic::burn_one(v);
    let Some(goal) = parse_mgoal_q(exp_alt_type) else {
        return throw_error(
            meta(v),
            m!(
                "Bug in `mvcgen`: Expected alt type ",
                exp_alt_type.clone(),
                " could not be parsed as an MGoal."
            ),
        );
    };
    let e = arg_bang(&get_app_args(&arg_bang(&get_app_args(goal.target()), 2)), 4);
    let e = slean_meta::offset::instantiate_mvars_if_mvar_app(meta(v), &e);
    let res = lean_calls::lean::elab::tactic::r#do::vc_gen::split::rw_if_or_matcher(
        meta(v),
        idx.clone(),
        e.clone(),
    )?;
    if res.proof_q().get().is_none() {
        return throw_error(
            meta(v),
            m!(
                "Bug in `mvcgen`: `rwMatcher` failed to rewrite ",
                slean_core::rt::message::indent_expr(&e),
                "\nCheck the output of `trace.Elab.Tactic.Do.vcgen.split` for more info."
            ),
        );
    }
    let (goal2, res_expr, name2) = (
        goal.clone(),
        res.expr().clone(),
        calls::name_append(name, alt_suff),
    );
    let do_goal = action_k(move |v| on_wp_app(v, &mgoal_with_new_prog(&goal2, &res_expr), &name2));
    let prf = run_alt_ctx(
        v,
        alt_ctx,
        idx.to_small().unwrap_or(usize::MAX),
        &params,
        do_goal,
    )?;
    let context = prog_context(meta(v), &goal, mo, alpha)?;
    let res = lean_calls::lean::meta::tactic::simp::types::mk_congr_arg(meta(v), context, res)?;
    lean_calls::lean::meta::tactic::simp::types::mk_eq_mpr(meta(v), res, prf)
}

/// `forallBoundedTelescope type n k` from `VCGenM`: the telescope's context and variables, `k`
/// run under them.
fn forall_bounded_telescope_v<R>(
    v: &mut DoVCGenM<'_>,
    ty: &Expr,
    n: usize,
    k: impl FnOnce(&mut DoVCGenM<'_>, Vec<Expr>) -> MetaResult<R>,
) -> MetaResult<R> {
    let (ctx, xs) =
        meta(v).forall_telescope_reducing_aux(ty.clone(), Some(n), false, false, |m, xs, _| {
            Ok((m.ctx().clone(), xs.to_vec()))
        })?;
    with_meta_ctx(v, &ctx, |v| k(v, xs))
}

/// `onJoinPoint fv zetadVal goal info name`.
pub fn on_join_point(
    v: &mut DoVCGenM<'_>,
    fv: &Expr,
    zetad_val: &Expr,
    goal: &MGoal,
    info: &SplitInfo,
    name: &Name,
) -> MetaResult<Expr> {
    basic::burn_one(v);
    let args = get_app_args(goal.target());
    let Some(wa) = match_expr(&arg_bang(&args, 2), WP_WP.get(), 5) else {
        return throw_error(
            meta(v),
            m!(
                "Expected wp⟦e⟧ Q in goal.target, got ",
                goal.target().clone()
            ),
        );
    };
    let c = get_app_fn(&calls::cleanup_annotations(arg_bang(&args, 2))).clone();
    let (mo, ps, inst_wp, alpha, e) = (
        wa[0].clone(),
        wa[1].clone(),
        wa[2].clone(),
        wa[3].clone(),
        wa[4].clone(),
    );
    trace(v, TRACE_VCGEN.get(), || {
        m!(
            "Join point ",
            fv.clone(),
            " with matcher ",
            get_app_fn(&e).clone()
        )
    })?;
    let Some(res_ty) = crate::do_::vc_gen::split::res_ty(info) else {
        return throw_error(
            meta(v),
            m!(
                "Encountered dependent motive of ",
                e.clone(),
                " despite there being a join point."
            ),
        );
    };
    let levels: Vec<Level> = const_levels(&c).iter().cloned().collect();
    let [u_wp, _] = levels.as_slice() else {
        return throw_error(meta(v), m!("PredTrans.apply has wrong number of levels"));
    };
    let u_wp = u_wp.clone();
    let join_ty = meta(v).infer_type(fv.clone())?;
    let num_join_params = basic::get_num_join_params(meta(v), &join_ty, &res_ty)?;

    let alt_infos = crate::do_::vc_gen::split::alt_infos(info);
    let hyps_tys = meta(v).forall_telescope_reducing_aux(
        join_ty.clone(),
        Some(num_join_params),
        false,
        false,
        |m, join_args, _| {
            let mut hyps_tys = Vec::new();
            for (num_params, alt) in alt_infos.iter() {
                let t = slean_meta::imports::lambda_telescope_imp(
                    m,
                    alt.clone(),
                    true,
                    false,
                    true,
                    false,
                    Some(*num_params),
                    false,
                    |m, alt_params, _| {
                        let mut xs = join_args.to_vec();
                        xs.extend(alt_params.iter().cloned());
                        calls::mk_forall_fvars(m, &xs, Expr::sort(Level::zero()))
                    },
                )?;
                hyps_tys.push(t);
            }
            Ok(hyps_tys)
        },
    )?;
    let mut hyps_mvars = Vec::with_capacity(hyps_tys.len());
    for (i, t) in hyps_tys.into_iter().enumerate() {
        hyps_mvars.push(calls::mk_fresh_expr_synthetic_opaque_mvar(
            meta(v),
            t,
            calls::name_append_index_after(name, i),
        )?);
    }

    let (join_prf, join_goal) = forall_bounded_telescope_v(
        v,
        &join_ty,
        num_join_params,
        |v, join_params| {
            let (hm, jp) = (hyps_mvars.clone(), join_params.clone());
            let on_alt = Closure::from_monadic_fn::<DoVCGenFamily>(4, move |_, args| {
                use lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVarsApi;
                let mut it = args.into_iter();
                let _suff = it.next();
                let _exp_alt_type = it.next();
                let idx = Nat::from_obj(it.next().expect("idx"));
                let fvars = lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars::from_obj(
                    it.next().expect("altFVars"),
                );
                let mut xs = jp.clone();
                xs.extend(fvars.args().iter().cloned());
                xs.extend(fvars.discr_eqs().iter().cloned());
                let h = arg_bang(&hm, idx.to_small().unwrap_or(usize::MAX));
                Ok(Value::into_obj(mk_app_n(h, &xs)))
            })
            .into_obj();
            let phi = lean_calls::lean::elab::tactic::r#do::vc_gen::split_with_at_gen_vcs(
                v,
                info.clone(),
                Expr::sort(Level::zero()),
                on_alt,
                false,
            )?;
            let h_name = calls::mk_fresh_user_name(meta(v), H.get().clone())?;
            let (ctx, h) = meta(v).with_local_decl(h_name, BinderInfo::Default, phi, |m, h| {
                Ok((m.ctx().clone(), h))
            })?;
            with_meta_ctx(v, &ctx, |v| {
                let mk_join_goal = |e: Expr| -> MGoal {
                    let wp = mk_app_n(
                        c.clone(),
                        &[mo.clone(), ps.clone(), inst_wp.clone(), alpha.clone(), e],
                    );
                    let σs = Expr::app(
                        Expr::r#const(
                            POST_SHAPE_ARGS.get().clone(),
                            List::from_vec(vec![u_wp.clone()]),
                        ),
                        ps.clone(),
                    );
                    let mut args2 = args.clone();
                    if args2.len() > 2 {
                        args2[2] = wp;
                    }
                    args2.truncate(4);
                    let target = mk_app_n(
                        Expr::r#const(
                            PRED_TRANS_APPLY.get().clone(),
                            List::from_vec(vec![u_wp.clone()]),
                        ),
                        &args2,
                    );
                    MGoal::mk(u_wp.clone(), σs.clone(), empty_hyp(&u_wp, &σs), target)
                };
                let mut xs = join_params.clone();
                xs.push(h.clone());
                let body = on_wp_app(v, &mk_join_goal(mk_app_n(fv.clone(), &join_params)), name)?;
                let join_prf = calls::mk_lambda_fvars(meta(v), &xs, body)?;
                let jg = mgoal_to_expr(&mk_join_goal(beta(zetad_val.clone(), &join_params)));
                let join_goal = calls::mk_forall_fvars(meta(v), &xs, jg)?;
                Ok((join_prf, join_goal))
            })
        },
    )?;
    let jp_name = calls::mk_fresh_user_name(meta(v), JOIN_PRF.get().clone())?;
    let (ctx, join_prf_fv) = meta(v).with_let_decl(
        jp_name,
        join_goal,
        join_prf,
        false,
        lean_types::lean::local_context::LocalDeclKind::ImplDetail as u8,
        |m, x| Ok((m.ctx().clone(), x)),
    )?;
    with_meta_ctx(v, &ctx, |v| {
        let alt_ctx = AltCtx::JoinPoint {
            fv: match fv.view() {
                ExprView::Fvar { fvar_id } => fvar_id.clone(),
                _ => FVarId::mk(Name::anonymous()),
            },
            num_join_params,
            hyps_mvars: hyps_mvars.clone(),
            join_prf: join_prf_fv.clone(),
        };
        let prf = on_split(v, goal, info, name, alt_ctx)?;
        calls::mk_let_fvars(
            meta(v),
            std::slice::from_ref(&join_prf_fv),
            prf,
            true,
            true,
            BinderInfo::Implicit,
        )
    })
}

/// `{xs}` for an array of expressions: `ToMessageData (Array Expr)`.
fn exprs_message(xs: &[Expr]) -> MessageData {
    let mut mds = List::nil();
    for e in xs.iter().rev() {
        mds = List::cons(slean_core::rt::message::of_expr(e), mds);
    }
    lean_calls::lean::message::of_list(mds)
}

/// A local declaration's fields (`LocalDecl.userName`, `type`, `value? (allowNondep := false)`,
/// `isNondep`, `binderInfo`, `isImplementationDetail`, `toExpr`).
struct Decl {
    user_name: Name,
    ty: Expr,
    value: Option<Expr>,
    nondep: bool,
    bi: BinderInfo,
    impl_detail: bool,
    expr: Expr,
}

fn decl_of(d: &LocalDecl) -> Decl {
    use lean_types::lean::local_context::{LocalDeclKind, LocalDeclView};
    match d.view() {
        LocalDeclView::Cdecl {
            fvar_id,
            user_name,
            r#type,
            bi,
            kind,
            ..
        } => Decl {
            user_name: user_name.clone(),
            ty: r#type.clone(),
            value: None,
            nondep: false,
            bi,
            impl_detail: kind != LocalDeclKind::Default,
            expr: Expr::fvar(fvar_id.clone()),
        },
        LocalDeclView::Ldecl {
            fvar_id,
            user_name,
            r#type,
            value,
            nondep,
            kind,
            ..
        } => Decl {
            user_name: user_name.clone(),
            ty: r#type.clone(),
            value: if nondep { None } else { Some(value.clone()) },
            nondep,
            bi: BinderInfo::Default,
            impl_detail: kind != LocalDeclKind::Default,
            expr: Expr::fvar(fvar_id.clone()),
        },
        _ => unreachable!(),
    }
}

/// `onJumpSite goal info`: the jump to a join point, its hypothesis `info.hyps` assigned from the
/// jump's arguments and the alternative's new locals.
pub fn on_jump_site(v: &mut DoVCGenM<'_>, goal: &MGoal, info: &JumpSiteInfo) -> MetaResult<Expr> {
    let args = get_app_args(goal.target());
    let Some(wa) = match_expr(&arg_bang(&args, 2), WP_WP.get(), 5) else {
        return throw_error(
            meta(v),
            m!(
                "Expected wp⟦e⟧ Q in goal.target, got ",
                goal.target().clone()
            ),
        );
    };
    let c = get_app_fn(&calls::cleanup_annotations(arg_bang(&args, 2))).clone();
    let (ps, e) = (wa[1].clone(), wa[4].clone());
    let levels: Vec<Level> = const_levels(&c).iter().cloned().collect();
    let [u_wp, _] = levels.as_slice() else {
        return throw_error(meta(v), m!("PredTrans.apply has wrong number of levels"));
    };
    let u_wp = u_wp.clone();
    let σs = Expr::app(
        Expr::r#const(
            POST_SHAPE_ARGS.get().clone(),
            List::from_vec(vec![u_wp.clone()]),
        ),
        ps,
    );
    let n_revert = args.len().saturating_sub(4);
    pm::m_try_frame(v, goal, |v, goal| {
        let hyp_name = calls::mk_fresh_user_name(meta(v), UNDERSCORE.get().clone())?;
        pm::m_revert_forall_n(v, &goal, n_revert, &hyp_name, |v, goal| {
            jump_site_core(v, &goal, info, &e, &u_wp, &σs)
        })
    })
}

/// The body of `onJumpSite`, after framing and reverting the excess state arguments.
fn jump_site_core(
    v: &mut DoVCGenM<'_>,
    goal: &MGoal,
    info: &JumpSiteInfo,
    e: &Expr,
    u_wp: &Level,
    σs: &Expr,
) -> MetaResult<Expr> {
    let join_args = get_app_args(e);
    let lctx = meta(v).lctx().clone();
    let decls = {
        use lean_types::lean::local_context::LocalContextApi;
        slean_core::rt::imports::persistent_array_to_array(lctx.decls())
    };
    let start = info.alt_l_ctx_idx().to_small().unwrap_or(usize::MAX);
    let new_local_decls: Vec<Decl> = decls
        .iter()
        .skip(start)
        .filter_map(|d| d.get().map(decl_of))
        .filter(|d| !d.impl_detail)
        .collect();
    let new_locals: Vec<Expr> = new_local_decls.iter().map(|d| d.expr.clone()).collect();
    let alt_params: Vec<Expr> = info.alt_params().iter().cloned().collect();
    trace(v, TRACE_VCGEN.get(), || {
        m!(
            "altParams: ",
            exprs_message(&alt_params),
            ", newLocals: ",
            exprs_message(&new_locals)
        )
    })?;
    let hyps_ty = get_type(meta(v), info.hyps())?;
    let num_join_params = info.num_join_params().to_small().unwrap_or(usize::MAX);
    let (phi, prf) = meta(v).forall_telescope_reducing_aux(
        hyps_ty,
        Some(num_join_params),
        false,
        false,
        |m, join_params, _| {
            trace(m, TRACE_VCGEN.get(), || {
                m!(
                    "joinParams: ",
                    exprs_message(join_params),
                    ", actual joinParams: ",
                    exprs_message(&get_app_args(e))
                )
            })?;
            let mut eqs = Vec::new();
            for (p, a) in join_params.iter().zip(join_args.iter()) {
                eqs.push(calls::mk_eq(m, p.clone(), a.clone())?);
            }
            let phi = lean_calls::lean::expr::mk_and_n(List::from_vec(eqs));
            let mut refls = Vec::new();
            for a in join_args.iter() {
                refls.push(lean_calls::lean::meta::app_builder::mk_eq_refl(
                    m,
                    a.clone(),
                )?);
            }
            let prf =
                lean_calls::lean::meta::app_builder::mk_and_intro_n(m, List::from_vec(refls))?;
            let mut phi =
                lean_calls::lean::expr::r_abstract(&phi, &LArray::from_vec(new_locals.clone()));
            let mut prf = prf;
            let mut locals = new_locals.clone();
            for decl in new_local_decls.iter().rev() {
                locals.pop();
                let locals_arr = LArray::from_vec(locals.clone());
                match decl.value.clone() {
                    Some(val) => {
                        let ty = m.instantiate_mvars(decl.ty.clone());
                        let ty = lean_calls::lean::expr::r_abstract(&ty, &locals_arr);
                        let val = m.instantiate_mvars(val);
                        let val = lean_calls::lean::expr::r_abstract(&val, &locals_arr);
                        phi = Expr::let_e(decl.user_name.clone(), ty, val, phi, decl.nondep);
                    }
                    None => {
                        let ty0 = m.instantiate_mvars(decl.ty.clone());
                        let ty = lean_calls::lean::expr::r_abstract(&ty0, &locals_arr);
                        trace(m, TRACE_VCGEN.get(), || {
                            m!(
                                decl.ty.clone(),
                                " abstracted over ",
                                exprs_message(&locals),
                                ": ",
                                ty.clone()
                            )
                        })?;
                        let u = calls::get_level(m, decl.ty.clone())?;
                        let psi =
                            Expr::lam(decl.user_name.clone(), ty.clone(), phi.clone(), decl.bi);
                        let psi_prf = Expr::lam(
                            decl.user_name.clone(),
                            decl.ty.clone(),
                            phi.clone(),
                            decl.bi,
                        );
                        phi = mk_app_n(
                            Expr::r#const(EXISTS.get().clone(), List::from_vec(vec![u.clone()])),
                            &[ty, psi],
                        );
                        prf = mk_app_n(
                            Expr::r#const(EXISTS_INTRO.get().clone(), List::from_vec(vec![u])),
                            &[decl.ty.clone(), psi_prf, decl.expr.clone(), prf],
                        );
                    }
                }
            }
            let unit_unit = Expr::r#const(UNIT_UNIT.get().clone(), List::nil());
            let phi = if alt_params.len() == 1 && calls::expr_eqv(&alt_params[0], &unit_unit) {
                // See `Match.forallAltVarsTelescope`
                Expr::lam(
                    UNDERSCORE.get().clone(),
                    Expr::r#const(UNIT.get().clone(), List::nil()),
                    phi,
                    BinderInfo::Default,
                )
            } else {
                calls::mk_lambda_fvars(m, &alt_params, phi)?
            };
            Ok((
                calls::mk_lambda_fvars(m, join_params, phi)?,
                calls::mk_lambda_fvars(m, join_params, prf)?,
            ))
        },
    )?;
    calls::assign(meta(v), info.hyps(), phi.clone());
    let mut ja = join_args.clone();
    ja.extend(alt_params.iter().cloned());
    let phi = beta(phi, &ja);
    let prf = beta(prf, &join_args);
    let jump_prf = mk_app_n(info.join_prf().clone(), &join_args);
    let jump_goal = meta(v).infer_type(jump_prf)?;
    let ExprView::ForallE {
        binder_type: phi_prime,
        ..
    } = jump_goal.view()
    else {
        return throw_error(
            meta(v),
            m!("jumpGoal ", jump_goal.clone(), " is not a forall"),
        );
    };
    let phi_prime = phi_prime.clone();
    let prf_ty = meta(v).infer_type(prf.clone())?;
    trace(v, TRACE_VCGEN.get(), || {
        m!(
            "φ applied: ",
            phi.clone(),
            ", prf applied: ",
            prf.clone(),
            ", type: ",
            prf_ty.clone()
        )
    })?;
    let rw_prf = lean_calls::lean::elab::tactic::r#do::vc_gen::split::rw_if_or_matcher(
        meta(v),
        info.alt_idx().clone(),
        phi_prime,
    )?;
    let jp_ty = meta(v).infer_type(info.join_prf().clone())?;
    trace(v, TRACE_VCGEN.get(), || m!("joinPrf: ", jp_ty.clone()))?;
    let mpr = lean_calls::lean::meta::tactic::simp::types::mk_eq_mpr(meta(v), rw_prf, prf)?;
    let mut ja2 = join_args.clone();
    ja2.push(mpr);
    let jump_prf = mk_app_n(info.join_prf().clone(), &ja2);
    let prf1 = mk_app_n(
        Expr::r#const(
            SPRED_TRUE_INTRO.get().clone(),
            List::from_vec(vec![u_wp.clone()]),
        ),
        &[σs.clone(), goal.hyps().clone()],
    );
    calls::mk_app_m(meta(v), SPRED_ENTAILS_TRANS.get(), &[prf1, jump_prf])
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;

    pub fn mgoal_with_new_prog(goal: MGoal, e: Expr) -> MGoal {
        super::mgoal_with_new_prog(&goal, &e)
    }

    pub fn on_fail(v: &mut DoVCGenM<'_>, goal: MGoal, name: Name) -> MetaResult<Expr> {
        crate::util::init();
        super::on_fail(v, &goal, &name)
    }

    pub fn assign_mvars(v: &mut DoVCGenM<'_>, mvars: &List<MVarId>) -> MetaResult<()> {
        crate::util::init();
        let mvars: Vec<MVarId> = mvars.iter().cloned().collect();
        super::assign_mvars(v, &mvars)
    }

    pub fn on_goal(v: &mut DoVCGenM<'_>, goal: MGoal, name: Name) -> MetaResult<Expr> {
        crate::util::init();
        super::on_goal(v, &goal, &name)
    }

    pub fn on_wp_app(v: &mut DoVCGenM<'_>, goal: MGoal, name: Name) -> MetaResult<Expr> {
        crate::util::init();
        super::on_wp_app(v, &goal, &name)
    }

    pub fn on_split(
        v: &mut DoVCGenM<'_>,
        goal: MGoal,
        info: SplitInfo,
        name: Name,
        with_alt_ctx: Obj,
    ) -> MetaResult<Expr> {
        crate::util::init();
        super::on_split(v, &goal, &info, &name, AltCtx::Lean(with_alt_ctx))
    }

    pub fn on_join_point(
        v: &mut DoVCGenM<'_>,
        fv: Expr,
        zetad_val: Expr,
        goal: MGoal,
        info: SplitInfo,
        name: Name,
    ) -> MetaResult<Expr> {
        crate::util::init();
        super::on_join_point(v, &fv, &zetad_val, &goal, &info, &name)
    }

    pub fn on_jump_site(v: &mut DoVCGenM<'_>, goal: MGoal, info: JumpSiteInfo) -> MetaResult<Expr> {
        crate::util::init();
        super::on_jump_site(v, &goal, &info)
    }
}
