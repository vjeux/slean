//! `Lean.Elab.Tactic.Do.VCGen` (`Lean/Elab/Tactic/Do/VCGen.lean`): the legacy `mvcgen` driver,
//! and its submodules.
//!
//! Ported: `genVCs`' mutually recursive helpers (`onFail`, `assignMVars`, `onGoal`, `onWPApp`,
//! `onSplit`, `onJoinPoint`, `onJumpSite`) and `MGoal.withNewProg`. The monad-generic proof-mode,
//! spec and split helpers they call run at `VCGenM` (such as `split_with_vcgen`), given the Rust
//! continuations as Lean closures. Stays compiled: `genVCs` itself (it sets up `VCGenM`'s state), `tryGoal` (over
//! `OptionT VCGenM`), and the elaborators (`elabInvariants`, `elabVCs`, `elabMVCGen`,
//! `elabMVCGenHint`: syntax quotations and `TacticM` evaluation).

pub mod basic;
pub mod pm;
pub mod split;
pub mod suggest_invariant;

use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{get_tag, get_type, is_assigned, throw_error};
use crate::tactic_do::do_::conjunctive_pre::match_expr;
use crate::tactic_do::do_::proof_mode::m_goal::{
    empty_hyp, mgoal_to_expr, parse_mgoal_q, type_list_length, with_target,
};
use crate::tactic_do::util::{
    beta, beta_rev, const_levels, get_app_args, get_app_fn, is_const_of, mk_app_n,
};
use crate::tactic_do_name;
use lean_obj::closure::Closure;
use lean_obj::except::LeanException;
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

tactic_do_name! {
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
    Closure::from_monadic_fn_local::<DoVCGenFamily>(0, move |v, _| {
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
        let Some(prf) = try_goal(v, mvar)? else {
            basic::add_sub_goal_as_vc(v, mvar)?;
            continue;
        };
        if is_assigned(meta(v), mvar) {
            let tag = get_tag(meta(v), mvar)?;
            return throw_error(
                meta(v),
                m!(
                    "Tried to assign already assigned metavariable `",
                    tag,
                    "`. MVar: ",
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
        let ident = slean_init::core_data::init::meta::defs::mk_ident(n);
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
    use crate::core::rt::message::of_text;
    let mut mds = List::nil();
    for (n, e) in xs.iter().rev() {
        use crate::core::rt::message::{of_expr, of_format, of_name};
        use lean_types::init::data::format::basic::{Format, FormatApi};
        let md = crate::data::vocab::message::message_paren(MessageData::compose(
            MessageData::compose(
                MessageData::compose(of_name(n), of_text(",")),
                of_format(Format::line()),
            ),
            of_expr(e),
        ));
        mds = List::cons(md, mds);
    }
    crate::data::vocab::message::message_of_list(mds)
}

/// `{spec.proof}`: `SpecProof`'s `ToMessageData`.
fn proof_message(spec: &DoSpecAttrSpecTheorem) -> MessageData {
    crate::tactic_do::do_::attr::do_spec_proof_to_message_data(spec.proof())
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
    let wp = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(v), &trans);
    let Some(wa) = match_expr(&wp, WP_WP.get(), 5) else {
        return on_fail(v, goal, name);
    };
    let (mo, alpha) = (wa[0].clone(), wa[3].clone());
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(v), &wa[4]);
    let e = calls::head_beta(e);
    // to persist the instantiation of `e` and `trans`
    let goal = mgoal_with_new_prog(goal, &e);
    let e2 = e.clone();
    crate::core::rt::trace::with_trace_node(
        v,
        TRACE_VCGEN.get(),
        crate::core::rt::trace::default_trace_result,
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
            let e2 = beta_rev(
                slean_leanobj::instantiate::instantiate1(&body, &fv),
                &rev_args,
            );
            let info = crate::tactic_do::do_::vc_gen::split::get_split_info_q(meta(v), &e2)?;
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
    if let Some(info) = crate::tactic_do::do_::vc_gen::split::get_split_info_q(meta(v), e)? {
        return on_split(v, goal, &info, name, AltCtx::Default);
    }
    let f = get_app_fn_prime(e);
    if let ExprView::Fvar { fvar_id } = f.view() {
        let val =
            crate::meta::meta_basic::exports::fvar_id_get_value_q(meta(v), fvar_id.clone(), false)?;
        if let Some(val) = val.get().cloned() {
            basic::burn_one(v);
            trace(v, TRACE_VCGEN.get(), || m!("Call site of ", f.clone()))?;
            if let Some(info) = basic::known_jp_q(v, fvar_id) {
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
                let spec_thm = crate::tactic_do::do_::spec::find_spec(meta(v), &thms, wp)?;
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
                        crate::env::exception::to_message_data(ex.clone())
                    )
                })?;
                let e3 = e.clone();
                let simp = Closure::from_monadic_fn_local::<MetaSimpFamily>(0, move |s, _| {
                    crate::simp::main::exports::simp_impl(s, e3.clone())
                        .map(Value::into_obj)
                        .map_err(Value::into_obj)
                })
                .into_obj();
                let res: SimpResult = lean_obj::Value::from_obj(
                    crate::tactic_do::do_::vc_gen::basic::lift_simp_m(v, simp)?,
                );
                if calls::expr_eqv(res.expr(), e) {
                    return Ok(SpecAttempt::Returned(on_fail(v, goal, name)?));
                }
                basic::burn_one(v);
                trace(v, TRACE_VCGEN.get(), || {
                    m!("Simplified program to ", res.expr().clone())
                })?;
                let prf = on_wp_app(v, &mgoal_with_new_prog(goal, res.expr()), name)?;
                let context = prog_context(meta(v), goal, mo, alpha)?;
                let res = crate::simp::types::exports::mk_congr_arg(meta(v), context, res)?;
                Ok(SpecAttempt::Returned(
                    crate::simp::types::exports::result_mk_eq_mpr_e(meta(v), res, prf)?,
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
            let alt_lctx_idx =
                crate::data::vocab::local_context::num_indices(meta(v).lctx().clone());
            let info = JumpSiteInfo::mk(
                Nat::small(*num_join_params),
                Nat::small(idx),
                LArray::from_vec(params.to_vec()),
                alt_lctx_idx,
                crate::tactic_do::util::mvar_id_bang(&arg_bang(hyps_mvars, idx)),
                join_prf.clone(),
            );
            ::lean_obj::retype_result(crate::tactic_do::do_::vc_gen::basic::exports::with_jp(
                v,
                fv.clone(),
                info,
                do_goal,
            ))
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
    let discrs = Closure::from_monadic_fn_local::<MetaSimpFamily>(0, move |s, _| {
        crate::tactic_do::do_::vc_gen::split::simp_discrs_q(s, &info2, &e2)
            .map(|r| Value::into_obj(lean_types::Option::from_option(r)))
            .map_err(Value::into_obj)
    })
    .into_obj();
    let r: lean_types::Option<SimpResult> = lean_obj::Value::from_obj(
        crate::tactic_do::do_::vc_gen::basic::lift_simp_m(v, discrs)?,
    );
    if let Some(res) = r.get().cloned() {
        basic::burn_one(v);
        let prf = on_wp_app(v, &mgoal_with_new_prog(goal, res.expr()), name)?;
        let context = prog_context(meta(v), goal, &mo, &alpha)?;
        let res = crate::simp::types::exports::mk_congr_arg(meta(v), context, res)?;
        return crate::simp::types::exports::result_mk_eq_mpr_e(meta(v), res, prf);
    }
    let rm = crate::meta::whnf::exports::reduce_matcher_q(meta(v), &e)?;
    if let ReduceMatcherResultView::Reduced { val } = rm.view() {
        basic::burn_one(v);
        return on_wp_app(v, &mgoal_with_new_prog(goal, val), name);
    }
    trace(v, TRACE_VCGEN.get(), || m!("split match: ", e.clone()))?;
    basic::burn_one(v);
    let goal_expr = mgoal_to_expr(goal);
    let (name2, mo2, alpha2) = (name.clone(), mo, alpha);
    let on_alt = Closure::from_monadic_fn_local::<DoVCGenFamily>(4, move |v, args| {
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
    split_with_vcgen(v, info, &goal_expr, &on_alt, true)
}

/// `info.splitWith resTy onAlt useSplitter` at `VCGenM` (the specialization at `genVCs.onSplit`):
/// MetaM's, with `onAlt` (a `VCGenM` closure) run on this layer's context and state reference
/// over each alternative's `MetaM`.
pub(crate) fn split_with_vcgen(
    v: &mut DoVCGenM<'_>,
    info: &lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfo,
    res_ty: &Expr,
    on_alt: &lean_obj::Obj,
    use_splitter: bool,
) -> MetaResult<Expr> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = v.ctx().clone();
    let st = v.state_ref();
    crate::tactic_do::do_::vc_gen::split::split_with(
        v.inner_mut(),
        info,
        res_ty,
        &|m, name, ty, idx, fvars| {
            lean_obj::monad::Layer::with_state_ref(&ctx, &st, m.reborrow(), |v| {
                lean_obj::closure::Closure::cast_ref(on_alt)
                    .call(
                        v,
                        vec![
                            name.into_obj(),
                            ty.into_obj(),
                            lean_obj::Nat::small(idx).into_obj(),
                            fvars.into_obj(),
                        ],
                    )
                    .map(Expr::from_obj)
                    .map_err(lean_types::lean::exception::Exception::from_obj)
            })
        },
        use_splitter,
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
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(v), &e);
    let res = crate::tactic_do::do_::vc_gen::split::rw_if_or_matcher(meta(v), idx, &e)?;
    if res.proof_q().get().is_none() {
        return throw_error(
            meta(v),
            m!(
                "Bug in `mvcgen`: `rwMatcher` failed to rewrite ",
                crate::core::rt::message::indent_expr(&e),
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
    let res = crate::simp::types::exports::mk_congr_arg(meta(v), context, res)?;
    crate::simp::types::exports::result_mk_eq_mpr_e(meta(v), res, prf)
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
    let Some(res_ty) = crate::tactic_do::do_::vc_gen::split::res_ty(info) else {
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

    let alt_infos = crate::tactic_do::do_::vc_gen::split::alt_infos(info);
    let hyps_tys = meta(v).forall_telescope_reducing_aux(
        join_ty.clone(),
        Some(num_join_params),
        false,
        false,
        |m, join_args, _| {
            let mut hyps_tys = Vec::new();
            for (num_params, alt) in alt_infos.iter() {
                let t = crate::meta::imports::lambda_telescope_imp(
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
            let on_alt = Closure::from_monadic_fn_local::<DoVCGenFamily>(4, move |_, args| {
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
            let phi = split_with_vcgen(v, info, &Expr::sort(Level::zero()), &on_alt, false)?;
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
        mds = List::cons(crate::core::rt::message::of_expr(e), mds);
    }
    crate::data::vocab::message::message_of_list(mds)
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
        crate::core::rt::imports::persistent_array_to_array(lctx.decls())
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
            let phi = crate::data::vocab::expr3::mk_and_n(List::from_vec(eqs));
            let mut refls = Vec::new();
            for a in join_args.iter() {
                refls.push(crate::meta::app_builder::exports::mk_eq_refl(m, a.clone())?);
            }
            let prf = crate::meta::app_builder::exports::mk_and_intro_n(m, List::from_vec(refls))?;
            let mut phi =
                slean_leanobj::abstract_::abstract_(&phi, &LArray::from_vec(new_locals.clone()));
            let mut prf = prf;
            let mut locals = new_locals.clone();
            for decl in new_local_decls.iter().rev() {
                locals.pop();
                let locals_arr = LArray::from_vec(locals.clone());
                match decl.value.clone() {
                    Some(val) => {
                        let ty = m.instantiate_mvars(decl.ty.clone());
                        let ty = slean_leanobj::abstract_::abstract_(&ty, &locals_arr);
                        let val = m.instantiate_mvars(val);
                        let val = slean_leanobj::abstract_::abstract_(&val, &locals_arr);
                        phi = Expr::let_e(decl.user_name.clone(), ty, val, phi, decl.nondep);
                    }
                    None => {
                        let ty0 = m.instantiate_mvars(decl.ty.clone());
                        let ty = slean_leanobj::abstract_::abstract_(&ty0, &locals_arr);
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
    let rw_prf = crate::tactic_do::do_::vc_gen::split::rw_if_or_matcher(
        meta(v),
        info.alt_idx(),
        &phi_prime,
    )?;
    let jp_ty = meta(v).infer_type(info.join_prf().clone())?;
    trace(v, TRACE_VCGEN.get(), || m!("joinPrf: ", jp_ty.clone()))?;
    let mpr = crate::simp::types::exports::result_mk_eq_mpr_e(meta(v), rw_prf, prf)?;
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

/// `Simp.State`'s `{}` (`Lean/Meta/Tactic/Simp/Types.lean`): empty caches, no used theorems, no
/// steps, empty diagnostics.
fn simp_state_empty() -> lean_types::lean::meta::tactic::simp::types::State {
    use lean_types::lean::meta::tactic::simp::types::{
        State as SimpState, StateApi as SimpStateApi,
    };
    use slean_rt::containers::hash_map::HashMapExt;
    use slean_rt::containers::smap::SMapExt;
    let cache: lean_types::lean::data::s_map::SMap<
        Expr,
        lean_types::lean::meta::tactic::simp::types::Result,
    > = lean_types::lean::data::s_map::SMap::empty();
    let congr_cache: lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Obj> =
        lean_types::lean_std::data::hash_map::basic::HashMap::empty();
    let dsimp_cache: lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Expr> =
        lean_types::lean_std::data::hash_map::basic::HashMap::empty();
    SimpState::mk(
        cache.into_obj(),
        congr_cache.into_obj(),
        dsimp_cache.into_obj(),
        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_USED_SIMPS_DEFAULT
            .get()
            .clone(),
        Nat::small(0),
        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_DIAGNOSTICS_DEFAULT
            .get()
            .clone(),
    )
}

/// `genVCs goal ctx fuel`: the verification conditions of the proof-mode goal `goal` (its
/// invariants tagged `inv1, inv2, …` and its VCs `vc1…, vc2…`), `goal` assigned to the proof.
pub fn gen_v_cs(
    m: &mut MetaM<'_>,
    goal: &MVarId,
    ctx: &lean_types::lean::elab::tactic::r#do::vc_gen::basic::Context,
    fuel: &lean_types::lean::elab::tactic::r#do::vc_gen::basic::Fuel,
) -> MetaResult<lean_types::lean::elab::tactic::r#do::vc_gen::Result> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{
        State as DoState, StateApi as DoStateApi,
    };
    use lean_types::lean::elab::tactic::r#do::vc_gen::{
        Result as DoResult, ResultApi as DoResultApi,
    };
    let (mvar, mgoal) = crate::tactic_do::do_::proof_mode::basic::m_start_mvar(m, goal)?;
    m.with_mvar_context(&mvar, |m| {
        m.with_reducible(|m| {
            let tag = crate::tactic::meta::tactic::util::get_tag(m, &mvar)?;
            let st0 = DoState::mk(
                fuel.clone(),
                simp_state_empty(),
                LArray::new(),
                LArray::new(),
            );
            let (prf, st) = lean_obj::monad::Layer::run(ctx, st0, m.reborrow(), |v| {
                let mut v2 = v.reborrow();
                on_goal(&mut v2, &mgoal, &tag)
            });
            let prf = prf?;
            calls::assign(m, &mvar, prf);
            for (idx, mv) in st.invariants().iter().enumerate() {
                let n = Name::str(
                    Name::anonymous(),
                    lean_obj::LString::new(&format!("inv{}", idx + 1)),
                );
                crate::tactic::meta::tactic::util::set_tag(m, mv, n);
            }
            for (idx, mv) in st.vcs().iter().enumerate() {
                let t = crate::tactic::meta::tactic::util::get_tag(m, mv)?;
                let n = slean_init::core_data::init::prelude::name_append(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::new(&format!("vc{}", idx + 1)),
                    ),
                    slean_init::core_data::init::prelude::name_erase_macro_scopes(&t),
                );
                crate::tactic::meta::tactic::util::set_tag(m, mv, n);
            }
            Ok(DoResult::mk(st.invariants().clone(), st.vcs().clone()))
        })
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    /// `SplitInfo.splitWith` specialized at `genVCs.onSplit` (`spec_20`, at `VCGenM`).
    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.Do.SplitInfo.splitWith._at_._private.Lean.Elab.Tactic.Do.VCGen.0.Lean.Elab.Tactic.Do.VCGen.genVCs.onSplit.spec_20",
        via = "Lean.Elab.Tactic.Do.VCGenM",
        boxed
    )]
    pub fn split_with_spec(
        v: &mut DoVCGenM<'_>,
        info: lean_obj::Obj,
        res_ty: lean_obj::Obj,
        on_alt: lean_obj::Obj,
        use_splitter: u8,
    ) -> MetaResult<lean_obj::Obj> {
        let info = lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfo::from_obj(info);
        super::split_with_vcgen(
            v,
            &info,
            &Expr::from_obj(res_ty),
            &on_alt,
            use_splitter != 0,
        )
        .map(|e| e.into_obj())
    }

    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.VCGen.genVCs", boxed)]
    pub fn gen_v_cs(
        m: &mut MetaM<'_>,
        goal: MVarId,
        ctx: lean_types::lean::elab::tactic::r#do::vc_gen::basic::Context,
        fuel: lean_types::lean::elab::tactic::r#do::vc_gen::basic::Fuel,
    ) -> MetaResult<lean_types::lean::elab::tactic::r#do::vc_gen::Result> {
        crate::tactic_do::util::init();
        super::gen_v_cs(m, &goal, &ctx, &fuel)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mvcgen",
        decl = "Lean.Elab.Tactic.Do.elabMVCGen",
        lean_src = "Lean/Elab/Tactic/Do/VCGen.lean:456"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.elabMVCGen", boxed)]
    pub fn elab_mvcgen(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: lean_types::init::prelude::Syntax,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_mvcgen(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mvcgenHint",
        decl = "Lean.Elab.Tactic.Do.elabMVCGenHint",
        lean_src = "Lean/Elab/Tactic/Do/VCGen.lean:491"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.elabMVCGenHint", boxed)]
    pub fn elab_mvcgen_hint(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: lean_types::init::prelude::Syntax,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_mvcgen_hint(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.elabInvariants", boxed)]
    pub fn elab_invariants(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: &lean_types::init::prelude::Syntax,
        invariants: &LArray<MVarId>,
        suggest_invariant: Obj,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic_do::util::init();
        let invs: Vec<MVarId> = invariants.iter().cloned().collect();
        let f = <Closure as Value>::from_obj(suggest_invariant);
        super::elab_invariants(t, stx, &invs, &mut |t, mv| {
            let r = f
                .call(t, vec![Value::into_obj(mv.clone())])
                .map_err(Exception::from_obj)?;
            Ok(<lean_types::init::prelude::Syntax as Value>::from_obj(r))
        })
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.elabVCs", boxed)]
    pub fn elab_vcs(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: &lean_types::init::prelude::Syntax,
        vcs: LArray<MVarId>,
    ) -> crate::tactic::runtime::TacticResult<List<MVarId>> {
        crate::tactic_do::util::init();
        let vcs: Vec<MVarId> = vcs.iter().cloned().collect();
        super::elab_vcs(t, stx, &vcs)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.0.Lean.Elab.Tactic.Do.elabVCs.applyPreTac",
        boxed
    )]
    pub fn apply_pre_tac(
        t: &mut lean_types::monad::TacticM<'_>,
        vcs: LArray<MVarId>,
        tactic: lean_types::Option<lean_types::init::prelude::Syntax>,
    ) -> crate::tactic::runtime::TacticResult<LArray<MVarId>> {
        crate::tactic_do::util::init();
        let vcs: Vec<MVarId> = vcs.iter().cloned().collect();
        super::apply_pre_tac(t, &vcs, tactic.get()).map(LArray::from_vec)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.0.Lean.Elab.Tactic.Do.elabVCs.evalAlts",
        boxed
    )]
    pub fn eval_alts(
        t: &mut lean_types::monad::TacticM<'_>,
        vcs: LArray<MVarId>,
        alts: &Obj,
    ) -> crate::tactic::runtime::TacticResult<List<MVarId>> {
        crate::tactic_do::util::init();
        let vcs: Vec<MVarId> = vcs.iter().cloned().collect();
        let alts = <LArray<lean_types::init::prelude::Syntax> as Value>::from_obj(alts.clone());
        let alts: Vec<lean_types::init::prelude::Syntax> = alts.iter().cloned().collect();
        super::eval_alts(t, &vcs, &alts)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.0.Lean.Elab.Tactic.Do.patchVCAltIntoCaseTactic"
    )]
    pub fn patch_vc_alt_into_case_tactic(
        alt: lean_types::init::prelude::TSyntax,
    ) -> lean_types::init::prelude::TSyntax {
        lean_types::init::prelude::TSyntax::mk(super::patch_vc_alt_into_case_tactic(alt.raw()))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.0.Lean.Elab.Tactic.Do.VCGen.genVCs.tryGoal",
        boxed
    )]
    pub fn try_goal(v: &mut DoVCGenM<'_>, mvar: MVarId) -> MetaResult<lean_types::Option<Expr>> {
        crate::tactic_do::util::init();
        super::try_goal(v, &mvar).map(lean_types::Option::from_option)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.0.Lean.Elab.Tactic.Do.ProofMode.MGoal.withNewProg"
    )]
    pub fn mgoal_with_new_prog(goal: MGoal, e: Expr) -> MGoal {
        super::mgoal_with_new_prog(&goal, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.0.Lean.Elab.Tactic.Do.VCGen.genVCs.onFail",
        boxed
    )]
    pub fn on_fail(v: &mut DoVCGenM<'_>, goal: MGoal, name: Name) -> MetaResult<Expr> {
        crate::tactic_do::util::init();
        super::on_fail(v, &goal, &name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.0.Lean.Elab.Tactic.Do.VCGen.genVCs.assignMVars",
        boxed
    )]
    pub fn assign_mvars(v: &mut DoVCGenM<'_>, mvars: &List<MVarId>) -> MetaResult<()> {
        crate::tactic_do::util::init();
        let mvars: Vec<MVarId> = mvars.iter().cloned().collect();
        super::assign_mvars(v, &mvars)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.0.Lean.Elab.Tactic.Do.VCGen.genVCs.onGoal",
        boxed
    )]
    pub fn on_goal(v: &mut DoVCGenM<'_>, goal: MGoal, name: Name) -> MetaResult<Expr> {
        crate::tactic_do::util::init();
        super::on_goal(v, &goal, &name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.0.Lean.Elab.Tactic.Do.VCGen.genVCs.onWPApp",
        boxed
    )]
    pub fn on_wp_app(v: &mut DoVCGenM<'_>, goal: MGoal, name: Name) -> MetaResult<Expr> {
        crate::tactic_do::util::init();
        super::on_wp_app(v, &goal, &name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.0.Lean.Elab.Tactic.Do.VCGen.genVCs.onSplit",
        boxed
    )]
    pub fn on_split(
        v: &mut DoVCGenM<'_>,
        goal: MGoal,
        info: SplitInfo,
        name: Name,
        with_alt_ctx: Obj,
    ) -> MetaResult<Expr> {
        crate::tactic_do::util::init();
        super::on_split(v, &goal, &info, &name, AltCtx::Lean(with_alt_ctx))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.0.Lean.Elab.Tactic.Do.VCGen.genVCs.onJoinPoint",
        boxed
    )]
    pub fn on_join_point(
        v: &mut DoVCGenM<'_>,
        fv: Expr,
        zetad_val: Expr,
        goal: MGoal,
        info: SplitInfo,
        name: Name,
    ) -> MetaResult<Expr> {
        crate::tactic_do::util::init();
        super::on_join_point(v, &fv, &zetad_val, &goal, &info, &name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.0.Lean.Elab.Tactic.Do.VCGen.genVCs.onJumpSite",
        boxed
    )]
    pub fn on_jump_site(v: &mut DoVCGenM<'_>, goal: MGoal, info: JumpSiteInfo) -> MetaResult<Expr> {
        crate::tactic_do::util::init();
        super::on_jump_site(v, &goal, &info)
    }
}

// ---------------------------------------------------------------------------------------------
// The `mvcgen` elaborators.

crate::tactic_do_name! {
    KIND_MVCGEN = "Lean.Parser.Tactic.mvcgen",
    KIND_INVARIANT_ALTS = "Lean.Parser.Tactic.invariantAlts",
    KIND_INVARIANTS_KW = "Lean.Parser.Tactic.invariantsKW",
    KIND_VC_ALTS = "Lean.Parser.Tactic.vcAlts",
    KIND_CASE = "Lean.Parser.Tactic.case",
    KIND_NULL = "null",
}

/// `` `token.«invariants? »` ``: the kind the `invariants?` keyword's token node carries.
fn token_invariants_q_kind() -> Name {
    use lean_types::init::prelude::NameApi;
    Name::str(
        Name::str(Name::anonymous(), lean_obj::LString::new("token")),
        lean_obj::LString::new("invariants? "),
    )
}

/// `SourceInfo.fromRef (← getRef)`: the info a syntax quotation gives the nodes it builds.
fn quot_info(t: &lean_types::monad::TacticM<'_>) -> lean_types::init::prelude::SourceInfo {
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    let r = t.inner().inner().inner().ctx().r#ref().clone();
    slean_init::core_data::init::prelude::source_info_from_ref(&r, false)
}

/// `elabMVCGenHint`: `mvcgen?` suggests the `mvcgen … invariants?` call.
pub fn elab_mvcgen_hint(
    t: &mut lean_types::monad::TacticM<'_>,
    stx: &lean_types::init::prelude::Syntax,
) -> crate::tactic::runtime::TacticResult<()> {
    use lean_types::init::prelude::{Syntax, SyntaxApi, SyntaxView, TSyntax, TSyntaxApi};
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
        let info = quot_info(t);
        // `(invariantAlts| invariants?)`
        let atom = Syntax::atom(info.clone(), lean_obj::LString::new("invariants?"));
        let tok = Syntax::node(
            info.clone(),
            token_invariants_q_kind(),
            LArray::from_vec(vec![atom]),
        );
        let kw = Syntax::node(
            info.clone(),
            KIND_INVARIANTS_KW.get().clone(),
            LArray::from_vec(vec![tok]),
        );
        let empty = Syntax::node(info.clone(), KIND_NULL.get().clone(), LArray::new());
        let alts = Syntax::node(
            info,
            KIND_INVARIANT_ALTS.get().clone(),
            LArray::from_vec(vec![kw, empty]),
        );
        // `stx |>.setKind ``mvcgen |>.modifyArgs (·.set! 0 (mkAtom "mvcgen") |>.push … |>.push …)`
        let stx2 = match stx.view() {
            SyntaxView::Node { info: i, args, .. } => {
                let mut a: Vec<Syntax> = args.iter().cloned().collect();
                if !a.is_empty() {
                    a[0] = Syntax::atom(
                        lean_types::init::prelude::SourceInfo::none(),
                        lean_obj::LString::new("mvcgen"),
                    );
                }
                a.push(Syntax::node(
                    lean_types::init::prelude::SourceInfo::none(),
                    KIND_NULL.get().clone(),
                    LArray::from_vec(vec![alts]),
                ));
                a.push(Syntax::node(
                    lean_types::init::prelude::SourceInfo::none(),
                    KIND_NULL.get().clone(),
                    LArray::new(),
                ));
                Syntax::node(i.clone(), KIND_MVCGEN.get().clone(), LArray::from_vec(a))
            }
            _ => stx.clone(),
        };
        let sugg = Suggestion::mk(
            SuggestionText::tsyntax(KIND_MVCGEN.get().clone(), TSyntax::mk(stx2)),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
        );
        let core = t.inner_mut().inner_mut().inner_mut();
        crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
            core,
            stx.clone(),
            sugg,
            lean_types::Option::none(),
            lean_obj::LString::new("Try this:"),
            lean_types::Option::none(),
            lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
            crate::lean_globals::lean::message::NIL.get().clone(),
        )?;
        Ok(())
    })
}

/// `patchVCAltIntoCaseTactic alt`: a `| tag => tacs` alternative as a `case tag => tacs` tactic.
fn patch_vc_alt_into_case_tactic(
    alt: &lean_types::init::prelude::Syntax,
) -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::{Syntax, SyntaxApi};
    let s =
        slean_init::core_data::init::prelude::syntax_set_kind(alt.clone(), KIND_CASE.get().clone());
    crate::tactic_do::util::set_arg(
        &s,
        0,
        Syntax::atom(
            lean_types::init::prelude::SourceInfo::none(),
            lean_obj::LString::new("case"),
        ),
    )
}

/// `elabVCs stx vcs`: the `with tac? | vc₁ => …` clause of `mvcgen` run on the VCs; the goals
/// that remain.
pub fn elab_vcs(
    t: &mut lean_types::monad::TacticM<'_>,
    stx: &lean_types::init::prelude::Syntax,
    vcs: &[MVarId],
) -> crate::tactic::runtime::TacticResult<List<MVarId>> {
    let Some(stx) = crate::tactic_do::util::get_optional_q(stx) else {
        return Ok(List::from_vec(vcs.to_vec()));
    };
    if !crate::tactic_do::util::is_of_kind(&stx, KIND_VC_ALTS.get()) {
        log_error_at_tactic(
            t,
            &stx,
            m!(
                "Expected inductionAlts, got ",
                crate::data::vocab::message_format::of_syntax(stx.clone())
            ),
        )?;
        return Ok(List::from_vec(vcs.to_vec()));
    }
    let tactic = crate::tactic_do::util::get_optional_q(&crate::tactic_do::util::arg(&stx, 1));
    let alts: Vec<lean_types::init::prelude::Syntax> =
        crate::tactic_do::util::get_args(&crate::tactic_do::util::arg(&stx, 2));
    let vcs = apply_pre_tac(t, vcs, tactic.as_ref())?;
    eval_alts(t, &vcs, &alts)
}

/// `elabVCs.applyPreTac vcs tactic`: the `with tac` tactic run on each VC.
pub fn apply_pre_tac(
    t: &mut lean_types::monad::TacticM<'_>,
    vcs: &[MVarId],
    tactic: Option<&lean_types::init::prelude::Syntax>,
) -> crate::tactic::runtime::TacticResult<Vec<MVarId>> {
    let Some(tac) = tactic else {
        return Ok(vcs.to_vec());
    };
    let mut new_vcs = Vec::new();
    for vc in vcs {
        let gs = crate::tactic::elab::tactic::basic::eval_tactic_at(t, tac.clone(), vc.clone())?;
        new_vcs.extend(gs.iter().cloned());
    }
    Ok(new_vcs)
}

/// `elabVCs.evalAlts vcs alts`: the `| tag => tacs` alternatives run as `case` tactics on the
/// VCs; the goals that remain (the goal list is restored).
pub fn eval_alts(
    t: &mut lean_types::monad::TacticM<'_>,
    vcs: &[MVarId],
    alts: &[lean_types::init::prelude::Syntax],
) -> crate::tactic::runtime::TacticResult<List<MVarId>> {
    use crate::tactic::runtime::{TacticCtxOps, TacticOps};
    let old_goals = t.get_goals();
    let r = (|| {
        t.set_goals(List::from_vec(vcs.to_vec()));
        for alt in alts.iter() {
            let case = patch_vc_alt_into_case_tactic(alt);
            t.with_ref_tactic(alt, |t| {
                crate::tactic::elab::tactic::basic::eval_tactic(t, case)
            })?;
        }
        crate::tactic::elab::tactic::basic::prune_solved_goals(t);
        Ok(t.get_goals())
    })();
    t.set_goals(old_goals);
    r
}

/// `logErrorAt ref msg` at `TacticM` (the module's compiled specialization).
fn log_error_at_tactic(
    t: &mut lean_types::monad::TacticM<'_>,
    r: &lean_types::init::prelude::Syntax,
    msg: MessageData,
) -> crate::tactic::runtime::TacticResult<()> {
    crate::core::rt::log::log_error_at(t, r, msg)
}

crate::tactic_do_name! {
    KIND_INVARIANT_DOT_ALT = "Lean.Parser.Tactic.invariantDotAlt",
    KIND_INVARIANT_CASE_ALT = "Lean.Parser.Tactic.invariantCaseAlt",
    KIND_CDOT_TK = "Lean.cdotTk",
    KIND_CASE_ARG = "Lean.Parser.Tactic.caseArg",
    KIND_BINDER_IDENT = "Lean.binderIdent",
    KIND_IDENT = "ident",
    KIND_EXACT = "Lean.Parser.Tactic.exact",
    KIND_RENAME_I = "Lean.Parser.Tactic.renameI",
    KIND_SEQ1 = "Lean.Parser.Tactic.seq1",
}

/// `` `token.«invariants »` ``: the kind of the `invariants` keyword's token node.
fn token_invariants_kind() -> Name {
    use lean_types::init::prelude::NameApi;
    Name::str(
        Name::str(Name::anonymous(), lean_obj::LString::new("token")),
        lean_obj::LString::new("invariants "),
    )
}

/// `Syntax.node info kind args`.
fn snode(
    info: &lean_types::init::prelude::SourceInfo,
    kind: &Name,
    args: Vec<lean_types::init::prelude::Syntax>,
) -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::{Syntax, SyntaxApi};
    Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args))
}

/// `Syntax.atom info val`.
fn satom(
    info: &lean_types::init::prelude::SourceInfo,
    val: &str,
) -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::{Syntax, SyntaxApi};
    Syntax::atom(info.clone(), lean_obj::LString::new(val))
}

/// `MessageData.ofFormat (Format.text (toString n))`: a `Nat` interpolated in `m!`.
fn nat_msg(n: usize) -> MessageData {
    crate::core::rt::message::of_text(&n.to_string())
}

/// `s.dropPrefix? "inv" >>= String.Slice.toNat?`.
fn inv_label_index(s: &str) -> Option<usize> {
    let rest = s.strip_prefix("inv")?;
    // `String.Slice.isNat`: digits with single `_` separators, not starting or ending with `_`.
    let mut last_was_digit = false;
    for c in rest.chars() {
        if c == '_' {
            if !last_was_digit {
                return None;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return None;
        }
    }
    if !last_was_digit {
        return None;
    }
    let mut n: usize = 0;
    for c in rest.chars() {
        if c != '_' {
            n = n.wrapping_mul(10).wrapping_add(c as usize - '0' as usize);
        }
    }
    Some(n)
}

/// `elabInvariants stx invariants suggestInvariant`: the `invariants` clause of `mvcgen` run on
/// the invariant goals (`· rhs` by position, `| inv<n> args => rhs` by label), and for
/// `invariants?` the suggestions for the missing ones.
pub fn elab_invariants(
    t: &mut lean_types::monad::TacticM<'_>,
    stx: &lean_types::init::prelude::Syntax,
    invariants: &[MVarId],
    suggest_invariant: &mut dyn FnMut(
        &mut lean_types::monad::TacticM<'_>,
        &MVarId,
    ) -> crate::tactic::runtime::TacticResult<
        lean_types::init::prelude::Syntax,
    >,
) -> crate::tactic::runtime::TacticResult<()> {
    use crate::tactic::runtime::{TacticCtxOps, TacticOps};
    use lean_types::init::prelude::TSyntax;
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    let Some(stx) = crate::tactic_do::util::get_optional_q(stx) else {
        return Ok(());
    };
    let stx2 = stx.clone();
    t.with_ref_tactic(&stx2, |t| {
        if !crate::tactic_do::util::is_of_kind(&stx, KIND_INVARIANT_ALTS.get()) {
            return log_error_at_tactic(
                t,
                &stx,
                m!(
                    "Expected invariantAlts, got ",
                    crate::data::vocab::message_format::of_syntax(stx.clone())
                ),
            );
        }
        let invariants_kw = crate::tactic_do::util::arg(&stx, 0);
        let alts = crate::tactic_do::util::get_args(&crate::tactic_do::util::arg(&stx, 1));
        let invariants: Vec<MVarId> = invariants
            .iter()
            .filter(|mv| !is_assigned(t.inner_mut().inner_mut(), mv))
            .cloned()
            .collect();
        // `.true` => dot
        let mut dot_or_case: Option<bool> = None;
        for (n, alt) in alts.iter().enumerate() {
            if crate::tactic_do::util::is_of_kind(alt, KIND_INVARIANT_DOT_ALT.get())
                && crate::tactic_do::util::is_of_kind(
                    &crate::tactic_do::util::arg(alt, 0),
                    KIND_CDOT_TK.get(),
                )
            {
                let rhs = crate::tactic_do::util::arg(alt, 1);
                if dot_or_case == Some(false) {
                    log_error_at_tactic(
                        t,
                        alt,
                        m!(
                            "Alternation between labelled and bulleted invariants is not supported."
                        ),
                    )?;
                    break;
                }
                dot_or_case = Some(true);
                let Some(mv) = invariants.get(n) else {
                    log_error_at_tactic(
                        t,
                        alt,
                        m!(
                            "More invariants have been defined (",
                            nat_msg(alts.len()),
                            ") than there were unassigned invariants goals `inv<n>` (",
                            nat_msg(invariants.len()),
                            ")."
                        ),
                    )?;
                    continue;
                };
                t.with_ref_tactic(&rhs, |t| {
                    let info = quot_info(t);
                    let tac = snode(
                        &info,
                        KIND_EXACT.get(),
                        vec![satom(&info, "exact"), rhs.clone()],
                    );
                    crate::tactic::elab::tactic::basic::eval_tactic_at(t, tac, mv.clone())
                })?;
            } else if crate::tactic_do::util::is_of_kind(alt, KIND_INVARIANT_CASE_ALT.get())
                && crate::tactic_do::util::is_of_kind(
                    &crate::tactic_do::util::arg(alt, 1),
                    KIND_CASE_ARG.get(),
                )
            {
                let case_arg = crate::tactic_do::util::arg(alt, 1);
                let tag = crate::tactic_do::util::arg(&case_arg, 0);
                let args =
                    crate::tactic_do::util::get_args(&crate::tactic_do::util::arg(&case_arg, 1));
                let rhs = crate::tactic_do::util::arg(alt, 3);
                if dot_or_case == Some(true) {
                    log_error_at_tactic(
                        t,
                        alt,
                        m!(
                            "Alternation between labelled and bulleted invariants is not supported."
                        ),
                    )?;
                    break;
                }
                dot_or_case = Some(false);
                let n_q: Option<usize> =
                    if crate::tactic_do::util::is_of_kind(&tag, KIND_BINDER_IDENT.get())
                        && crate::tactic_do::util::is_of_kind(
                            &crate::tactic_do::util::arg(&tag, 0),
                            KIND_IDENT.get(),
                        )
                    {
                        let id = slean_init::core_data::init::prelude::syntax_get_id(
                            &crate::tactic_do::util::arg(&tag, 0),
                        );
                        match name_str_of_anonymous(&id) {
                            Some(s) => inv_label_index(&s),
                            None => None,
                        }
                    } else {
                        // fall back to ordinal
                        Some(n)
                    };
                let Some(mv) = n_q
                    .and_then(|k| invariants.get(k.saturating_sub(1)))
                    .cloned()
                else {
                    let repr = ::lean_types::init::prelude::lean_syntax_inst_repr_tsyntax_repr::<
                        crate::data::derive_rt::Rt,
                        _,
                    >(
                        &List::<lean_obj::Obj>::nil(),
                        TSyntax::mk(tag.clone()),
                        &Nat::small(0),
                    );
                    log_error_at_tactic(
                        t,
                        alt,
                        m!(
                            "No invariant with label ",
                            crate::data::vocab::message_format::of_syntax(tag.clone()),
                            " ",
                            crate::data::vocab::message::message_of_format(repr),
                            "."
                        ),
                    )?;
                    continue;
                };
                if is_assigned(t.inner_mut().inner_mut(), &mv) {
                    log_error_at_tactic(
                        t,
                        alt,
                        m!(
                            "Invariant ",
                            nat_msg(n_q.unwrap_or(0)),
                            " is already assigned."
                        ),
                    )?;
                    continue;
                }
                t.with_ref_tactic(&rhs, |t| {
                    let info = quot_info(t);
                    let null = KIND_NULL.get();
                    let rename = snode(
                        &info,
                        KIND_RENAME_I.get(),
                        vec![satom(&info, "rename_i"), snode(&info, null, args.clone())],
                    );
                    let exact = snode(
                        &info,
                        KIND_EXACT.get(),
                        vec![satom(&info, "exact"), rhs.clone()],
                    );
                    let seq = snode(&info, null, vec![rename, satom(&info, ";"), exact]);
                    let tac = snode(&info, KIND_SEQ1.get(), vec![seq]);
                    crate::tactic::elab::tactic::basic::eval_tactic_at(t, tac, mv.clone())
                })?;
            } else {
                log_error_at_tactic(
                    t,
                    alt,
                    m!(
                        "Expected `invariantDotAlt`, got ",
                        crate::data::vocab::message_format::of_syntax(alt.clone())
                    ),
                )?;
            }
        }
        if crate::tactic_do::util::is_of_kind(&invariants_kw, KIND_INVARIANTS_KW.get())
            && crate::tactic_do::util::is_of_kind(
                &crate::tactic_do::util::arg(&invariants_kw, 0),
                &token_invariants_kind(),
            )
        {
            if alts.len() < invariants.len() {
                let mut missing = Vec::new();
                for mv in &invariants[alts.len()..] {
                    missing.push(crate::data::vocab::message_format::of_expr_port(get_type(
                        t.inner_mut().inner_mut(),
                        mv,
                    )?));
                }
                let list =
                    crate::data::vocab::message_format::to_message_list(LArray::from_vec(missing));
                return crate::tactic::calls::throw_error_at(
                    t.inner_mut().inner_mut(),
                    &stx,
                    m!("Lacking definitions for the following invariants.\n", list),
                );
            }
            Ok(())
        } else {
            // `invariants?`: suggest the missing invariants.
            let mut suggestions = Vec::new();
            for mv in invariants.iter() {
                if is_assigned(t.inner_mut().inner_mut(), mv) {
                    continue;
                }
                let invariant =
                    t.try_catch_restore(|t| suggest_invariant(t, mv).map(Some), |_, _| Ok(None))?;
                if let Some(invariant) = invariant {
                    let info = quot_info(t);
                    let cdot = snode(&info, KIND_CDOT_TK.get(), vec![satom(&info, "·")]);
                    suggestions.push(snode(
                        &info,
                        KIND_INVARIANT_DOT_ALT.get(),
                        vec![cdot, invariant],
                    ));
                }
            }
            let n_sugg = suggestions.len();
            let mut alts2 = alts.clone();
            alts2.extend(suggestions);
            let info = quot_info(t);
            let tok = snode(
                &info,
                &token_invariants_kind(),
                vec![satom(&info, "invariants")],
            );
            let kw = snode(&info, KIND_INVARIANTS_KW.get(), vec![tok]);
            let stx2 = snode(
                &info,
                KIND_INVARIANT_ALTS.get(),
                vec![kw, snode(&info, KIND_NULL.get(), alts2)],
            );
            if n_sugg > 0 {
                let sugg = Suggestion::mk(
                    SuggestionText::tsyntax(KIND_INVARIANT_ALTS.get().clone(), TSyntax::mk(stx2)),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                );
                let core = t.inner_mut().inner_mut().inner_mut();
                crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
                    core,
                    stx.clone(),
                    sugg,
                    lean_types::Option::none(),
                    lean_obj::LString::new("Try this:"),
                    lean_types::Option::none(),
                    lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
                    crate::lean_globals::lean::message::NIL.get().clone(),
                )?;
                Ok(())
            } else {
                crate::core::rt::log::log_info_at(
                    t,
                    &stx,
                    m!("There were no suggestions for missing invariants."),
                )
            }
        }
    })
}

/// `n` when it is `.str .anonymous s`: `s`.
fn name_str_of_anonymous(n: &Name) -> Option<String> {
    use lean_types::init::prelude::NameView;
    match n.view() {
        NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
            Some(str.as_str().to_string())
        }
        _ => None,
    }
}

/// `withLocalSpecs xs k` (Do/VCGen/Basic.lean) at `VCGenM`: `k` with the spec theorems of the
/// hypotheses `xs` added; a hypothesis that is no spec is skipped, and so is one whose
/// remaining continuation throws an `.error` (Lean's `try` covers the rest of the loop).
pub fn with_local_specs<R>(
    v: &mut DoVCGenM<'_>,
    xs: &[Expr],
    k: &mut dyn FnMut(&mut DoVCGenM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    fn go<R>(
        v: &mut DoVCGenM<'_>,
        xs: &[Expr],
        i: usize,
        k: &mut dyn FnMut(&mut DoVCGenM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R> {
        let Some(x) = xs.get(i) else {
            return k(v);
        };
        let fvar = crate::data::vocab::expr::fvar_id_bang(x);
        // `try … catch ex => match ex with | .internal .. => throw ex | .error .. => loop (i + 1)`
        let r = (|| {
            let thm = crate::tactic_do::do_::attr::exports::do_mk_spec_theorem_from_local(
                meta(v),
                fvar.clone(),
                Nat::small(100),
            )?;
            trace(v, TRACE_VCGEN.get(), || {
                m!("adding ", do_spec_proof_message(&thm))
            })?;
            let ctx = v.ctx().clone();
            let thms =
                crate::tactic_do::do_::attr::do_spec_theorems_insert(ctx.spec_thms().clone(), thm);
            let ctx2 = ctx.with_spec_thms(thms);
            v.with_ctx(&ctx2, |v| go(v, xs, i + 1, &mut *k))
        })();
        match r {
            Err(ex) if !(ex.is_interrupt() || ex.is_runtime()) => {
                use lean_types::lean::exception::ExceptionView;
                match ex.view() {
                    ExceptionView::Internal { .. } => Err(ex),
                    _ => go(v, xs, i + 1, k),
                }
            }
            r => r,
        }
    }
    go(v, xs, 0, k)
}

/// `thm.proof` of a `Do.SpecAttr.SpecTheorem` as a message.
fn do_spec_proof_message(thm: &DoSpecAttrSpecTheorem) -> MessageData {
    proof_message(thm)
}

/// `genVCs.tryGoal mvar`: proves `mvar` by running `onGoal` on it when its type (under its
/// binders, whose specs become local specs) is a proof-mode goal.
pub fn try_goal(v: &mut DoVCGenM<'_>, mvar: &MVarId) -> MetaResult<Option<Expr>> {
    let ctx = meta(v).with_mvar_context(mvar, |m| Ok(m.ctx().clone()))?;
    with_meta_ctx(v, &ctx, |v| {
        let ty = get_type(meta(v), mvar)?;
        let (ctx2, xs, body) = meta(v).forall_telescope(ty, false, |m, xs, body| {
            Ok((m.ctx().clone(), xs.to_vec(), body))
        })?;
        with_meta_ctx(v, &ctx2, |v| {
            with_local_specs(v, &xs, &mut |v| {
                let res = match lean_obj::except::try_catch(
                    v,
                    |v| crate::tactic_do::do_::proof_mode::basic::m_start(meta(v), &body).map(Some),
                    |_, _: Exception| Ok(None),
                )? {
                    Some(r) => r,
                    None => return Ok(None),
                };
                let tag = get_tag(meta(v), mvar)?;
                let mut prf = on_goal(v, res.goal(), &tag)?;
                if let Some(proof) = res.proof_q().get() {
                    prf = Expr::app(proof.clone(), prf);
                }
                Ok(Some(calls::mk_lambda_fvars(meta(v), &xs, prf)?))
            })
        })
    })
}

crate::tactic_do_name! {
    KIND_TACTIC_TRY = "Lean.Parser.Tactic.tacticTry_",
    KIND_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq",
    KIND_TACTIC_SEQ1_INDENTED = "Lean.Parser.Tactic.tacticSeq1Indented",
    KIND_MLEAVE = "Lean.Parser.Tactic.mleave",
    KIND_MVCGEN_TRIVIAL = "Lean.Parser.Tactic.tacticMvcgen_trivial",
}

/// `` `(tactic| try $tac) `` for a one-atom tactic `tac` of kind `kind`.
fn try_one_atom_tactic(
    info: &lean_types::init::prelude::SourceInfo,
    kind: &Name,
    atom: &str,
) -> lean_types::init::prelude::Syntax {
    let tac = snode(info, kind, vec![satom(info, atom)]);
    let seq1 = snode(
        info,
        KIND_TACTIC_SEQ1_INDENTED.get(),
        vec![snode(info, KIND_NULL.get(), vec![tac])],
    );
    let seq = snode(info, KIND_TACTIC_SEQ.get(), vec![seq1]);
    snode(info, KIND_TACTIC_TRY.get(), vec![satom(info, "try"), seq])
}

/// The goals' tags as `MessageData` (`toMessageData` of an `Array Name`).
fn tags_message(m: &mut MetaM<'_>, goals: &[MVarId]) -> MetaResult<MessageData> {
    let mut msgs = Vec::new();
    for g in goals {
        msgs.push(crate::data::vocab::message::message_of_name(get_tag(m, g)?));
    }
    Ok(crate::data::vocab::message::message_of_list(
        List::from_vec(msgs),
    ))
}

/// `trace[Elab.Tactic.Do.vcgen] "{label}{← (goals).mapM fun m => m.getTag}"` at `TacticM`.
fn trace_tags(
    t: &mut lean_types::monad::TacticM<'_>,
    label: &str,
    goals: &[MVarId],
) -> crate::tactic::runtime::TacticResult<()> {
    use crate::core::rt::trace::TraceM;
    if crate::core::rt::trace::is_tracing_enabled_for(t.trace_core(), TRACE_VCGEN.get()) {
        let tags = tags_message(t.inner_mut().inner_mut(), goals)?;
        crate::core::rt::trace::add_trace(t, TRACE_VCGEN.get(), m!(label, tags))?;
    }
    Ok(())
}

/// `runOnVCs tac extraMsg vcs` (local to `elabMVCGen`): `tac` run on each VC (in `TermElabM`,
/// synthesizing pending mvars), the remaining goals collected; a failure, runtime ones
/// included, becomes an error naming the tactic and the goal.
fn run_on_vcs(
    t: &mut lean_types::monad::TacticM<'_>,
    tac: &lean_types::init::prelude::Syntax,
    extra_msg: &MessageData,
    vcs: &[MVarId],
) -> crate::tactic::runtime::TacticResult<Vec<MVarId>> {
    use lean_types::monad::{TacticFamily, TermFamily};
    let term = t.inner_mut();
    let mut out = Vec::new();
    for vc in vcs {
        let (tac2, vc2) = (tac.clone(), vc.clone());
        let r = lean_obj::except::try_catch_runtime(
            term,
            |term| {
                let k = Closure::from_monadic_fn_local::<TermFamily>(0, move |term, _| {
                    let tac3 = tac2.clone();
                    let x = Closure::from_monadic_fn_local::<TacticFamily>(0, move |t, _| {
                        crate::tactic::elab::tactic::basic::eval_tactic(t, tac3.clone())
                            .map_err(Value::into_obj)?;
                        crate::tactic::elab::tactic::basic::prune_solved_goals(t);
                        Ok(Obj::boxed(0))
                    });
                    crate::tactic::elab::tactic::basic::exports::tactic_run(
                        term,
                        vc2.clone(),
                        x.into_obj(),
                    )
                    .map(Value::into_obj)
                    .map_err(Value::into_obj)
                });
                let r = crate::elab::synthetic_m_vars::with_synthesize_imp(
                    term,
                    k.into_obj(),
                    lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::No,
                )?;
                Ok(<List<MVarId> as Value>::from_obj(r))
            },
            |term, ex: Exception| {
                let msg = m!(
                    "Error while running ",
                    crate::data::vocab::message_format::of_syntax(tac.clone()),
                    " on ",
                    MessageData::of_goal(vc.clone()),
                    "Message: ",
                    crate::data::vocab::message::indent_d(crate::env::exception::to_message_data(
                        ex
                    )),
                    "\n",
                    extra_msg.clone()
                );
                crate::core::rt::monad_env::throw_error(term, msg)
            },
        )?;
        out.extend(r.iter().cloned());
    }
    Ok(out)
}

crate::tactic_do_name! {
    MVCGEN_WARNING = "mvcgen.warning",
}

/// `elabMVCGen`: the `mvcgen` tactic.
pub fn elab_mvcgen(
    t: &mut lean_types::monad::TacticM<'_>,
    stx: &lean_types::init::prelude::Syntax,
) -> crate::tactic::runtime::TacticResult<()> {
    use lean_types::lean::elab::tactic::r#do::vc_gen::ResultApi as VCGenResultApi;
    use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{Fuel, FuelApi};
    use lean_types::lean_std::tactic::r#do::syntax::ConfigApi as VCGenConfigApi;
    crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
        let opts =
            crate::core::rt::compat::core_ctx_checked_options(t.inner().inner().inner().ctx());
        if crate::data::data::options::option_get_bool(opts, MVCGEN_WARNING.get().clone(), true) {
            crate::core::rt::log::log_warning_at(
                t,
                stx,
                crate::core::rt::message::of_text(
                    "The `mvcgen` tactic is experimental and still under development. Avoid using it in production projects.",
                ),
            )?;
        }
        let ctx = crate::tactic_do::do_::vc_gen::basic::exports::mk_spec_context(
            t,
            crate::tactic_do::util::arg(stx, 1),
            &crate::tactic_do::util::arg(stx, 2),
            false,
        )?;
        let config = ctx.config().clone();
        let fuel = match config.step_limit().get() {
            Some(n) => Fuel::limited(n.clone()),
            None => Fuel::unlimited(),
        };
        let goal = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
        let goal = if config.elim_lets() {
            crate::tactic_do::do_::let_elim::elim_lets(t.inner_mut().inner_mut(), &goal, true)?
        } else {
            goal
        };
        let res = gen_v_cs(t.inner_mut().inner_mut(), &goal, &ctx, &fuel)?;
        let invariants: Vec<MVarId> = res.invariants().iter().cloned().collect();
        let vcs: Vec<MVarId> = res.vcs().iter().cloned().collect();
        let all = |a: &[MVarId], b: &[MVarId]| -> Vec<MVarId> {
            a.iter().chain(b.iter()).cloned().collect()
        };
        trace_tags(t, "after genVCs ", &all(&invariants, &vcs))?;
        let invariants = if config.leave() {
            let info = quot_info(t);
            let tac = try_one_atom_tactic(&info, KIND_MLEAVE.get(), "mleave");
            run_on_vcs(
                t,
                &tac,
                &crate::core::rt::message::of_text("Try again with -leave."),
                &invariants,
            )?
        } else {
            invariants
        };
        trace_tags(t, "before elabInvariants ", &all(&invariants, &vcs))?;
        elab_invariants(
            t,
            &crate::tactic_do::util::arg(stx, 3),
            &invariants,
            &mut |t, mv| {
                crate::tactic_do::do_::vc_gen::suggest_invariant::suggest_invariant(t, &vcs, mv)
            },
        )?;
        let invariants: Vec<MVarId> = invariants
            .into_iter()
            .filter(|mv| !is_assigned(t.inner_mut().inner_mut(), mv))
            .collect();
        trace_tags(t, "before trying trivial VCs ", &all(&invariants, &vcs))?;
        let vcs = if config.trivial() {
            let info = quot_info(t);
            let tac = try_one_atom_tactic(&info, KIND_MVCGEN_TRIVIAL.get(), "mvcgen_trivial");
            run_on_vcs(
                t,
                &tac,
                &crate::core::rt::message::of_text("Try again with -trivial."),
                &vcs,
            )?
        } else {
            vcs
        };
        let vcs = if config.leave() {
            let info = quot_info(t);
            let tac = try_one_atom_tactic(&info, KIND_MLEAVE.get(), "mleave");
            run_on_vcs(
                t,
                &tac,
                &crate::core::rt::message::of_text("Try again with -leave."),
                &vcs,
            )?
        } else {
            vcs
        };
        trace_tags(t, "before elabVCs ", &all(&invariants, &vcs))?;
        let vcs: Vec<MVarId> = elab_vcs(t, &crate::tactic_do::util::arg(stx, 4), &vcs)?
            .iter()
            .cloned()
            .collect();
        trace_tags(t, "before replacing main goal ", &all(&invariants, &vcs))?;
        crate::tactic::elab::tactic::basic::replace_main_goal(
            t,
            &List::from_vec(all(&invariants, &vcs)),
        )
    })
}
