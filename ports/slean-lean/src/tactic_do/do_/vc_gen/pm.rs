//! The legacy `mvcgen` driver's proof-mode and spec helpers at `Lean.Elab.Tactic.Do.VCGenM`:
//! Rust instances, in the caller's monad, of the monad-generic `mIntro`, `mIntroForall`,
//! `mIntroForallN` (`Lean.Elab.Tactic.Do.ProofMode.Intro`), `mFrameCore`/`mTryFrame`
//! (`ProofMode.Frame`), `mRevertForallN` (`ProofMode.Revert`), `collectFreshMVars`
//! (`Lean.Elab.Tactic.ElabTerm`) and `mSpec` with its dischargers (`Lean.Elab.Tactic.Do.Spec`).
//! A continuation runs under the binder scope its Lean original opens: the `MetaM` context of
//! the scope is captured and the `VCGenM` handle rebound to it.

use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{get_type, is_assigned, throw_error};
use crate::tactic_do::do_::conjunctive_pre::match_expr;
use crate::tactic_do::do_::proof_mode::frame::transfer_hyp_names;
use crate::tactic_do::do_::proof_mode::m_goal::{
    add_hyp_info, add_local_var_info, get_fresh_hyp_name, hyp_to_expr, mgoal_to_expr,
    push_forall_context_into_hyps, spred_mk_and, spred_mk_pure, type_list_mk_cons,
};
use crate::tactic_do::util::{
    app_c1, app3_q, beta_rev, binder_ident_ident, consume_mdata, get_app_args, get_app_fn,
    instantiate1, mk_app_n, mk_const1,
};
use crate::tactic_do_name;
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::{Name, SourceInfo, Syntax, SyntaxApi, TSyntax, TSyntaxApi};
use lean_types::lean::elab::tactic::r#do::attr::{DoSpecAttrSpecTheorem, DoSpecAttrSpecTheoremApi};
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{Hyp, HypApi, MGoal, MGoalApi};
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::basic::Context as MetaContext;
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::{DoVCGenM, MetaM};
use lean_types::prelude::*;

tactic_do_name! {
    SPRED_IMP = "Std.Do.SPred.imp",
    INTRO_INTRO = "Std.Do.SPred.Tactic.Intro.intro",
    LIST_CONS = "List.cons",
    SPRED_ENTAILS_CONS_INTRO = "Std.Do.SPred.entails_cons_intro",
    S = "s",
    H = "h",
    R = "r",
    E = "e",
    BINDER_IDENT = "Lean.binderIdent",
    HOLE = "Lean.Parser.Term.hole",
    SPRED = "Std.Do.SPred",
    HAS_FRAME = "Std.Do.SPred.Tactic.HasFrame",
    TRUE = "True",
    FRAME_FRAME = "Std.Do.SPred.Tactic.Frame.frame",
    REVERT_AND_PURE_INTRO_R = "Std.Do.SPred.Tactic.Revert.and_pure_intro_r",
    PRED_TRANS_APPLY = "Std.Do.PredTrans.apply",
    TRIPLE = "Std.Do.Triple",
    WP_WP = "Std.Do.WP.wp",
    TRACE_SPEC = "Elab.Tactic.Do.spec",
    PRE = "pre",
    POST = "post",
    SPRED_ENTAILS_TRANS = "Std.Do.SPred.entails.trans",
    PRED_TRANS_MONO = "Std.Do.PredTrans.mono",
    POST_COND_ENTAILS = "Std.Do.PostCond.entails",
    POST_COND_ENTAILS_REFL = "Std.Do.PostCond.entails.refl",
    POST_SHAPE_ARGS = "Std.Do.PostShape.args",
    POST_SHAPE_PURE = "Std.Do.PostShape.pure",
    POST_SHAPE_ARG = "Std.Do.PostShape.arg",
    POST_SHAPE_EXCEPT = "Std.Do.PostShape.except",
    TRUE_INTRO = "True.intro",
    EXCEPT_CONDS_ENTAILS = "Std.Do.ExceptConds.entails",
    EXCEPT_CONDS_ENTAILS_REFL = "Std.Do.ExceptConds.entails.refl",
    EXCEPT_CONDS_FALSE = "Std.Do.ExceptConds.false",
    EXCEPT_CONDS_ENTAILS_FALSE = "Std.Do.ExceptConds.entails_false",
    EXCEPT_CONDS_TRUE = "Std.Do.ExceptConds.true",
    EXCEPT_CONDS_ENTAILS_TRUE = "Std.Do.ExceptConds.entails_true",
    PROD = "Prod",
    AND_INTRO = "And.intro",
    SUCCESS = "success",
    EXCEPT = "except",
    HANDLE = "handle",
}

/// `(binderIdent| _)`, as a syntax quotation in `MetaM` builds it from the current reference.
pub fn binder_ident_hole(m: &MetaM<'_>) -> TSyntax {
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    let r = m.inner().ctx().r#ref().clone();
    let info: SourceInfo = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let atom = Syntax::atom(info.clone(), lean_obj::LString::new("_"));
    let hole = Syntax::node(
        info.clone(),
        HOLE.get().clone(),
        LArray::from_vec(vec![atom]),
    );
    TSyntax::mk(Syntax::node(
        info,
        BINDER_IDENT.get().clone(),
        LArray::from_vec(vec![hole]),
    ))
}

/// `e.getNumHeadLambdas`.
fn get_num_head_lambdas(e: &Expr) -> usize {
    match e.view() {
        ExprView::Lam { body, .. } => get_num_head_lambdas(body) + 1,
        ExprView::Mdata { expr, .. } => get_num_head_lambdas(expr),
        _ => 0,
    }
}

/// `mkFreshExprSyntheticOpaqueMVar ty tag`.
fn mk_synthetic(m: &mut MetaM<'_>, ty: Expr, tag: Name) -> MetaResult<Expr> {
    calls::mk_fresh_expr_synthetic_opaque_mvar(m, ty, tag)
}

/// `PostShape.args ps` at level `u`.
fn post_shape_args(u: &Level, ps: &Expr) -> Expr {
    Expr::app(mk_const1(POST_SHAPE_ARGS.get(), u), ps.clone())
}

/// `withDefault <| isDefEqGuarded a b`.
fn is_def_eq_default(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
    m.with_transparency(
        lean_types::init::meta_types::TransparencyMode::Default,
        |m| calls::is_def_eq_guarded(m, a, b),
    )
}

/// `dischargePostEntails α ps Q Q' goalTag` (`Lean.Elab.Tactic.Do.Spec`): a proof of
/// `Q ⊢ₚ Q'`, its open parts as new goals.
pub fn discharge_post_entails(
    m: &mut MetaM<'_>,
    alpha: &Expr,
    ps: &Expr,
    q: &Expr,
    q2: &Expr,
    goal_tag: &Name,
) -> MetaResult<Expr> {
    let u = calls::get_level(m, alpha.clone())?;
    let u = crate::meta::dec_level::exports::dec_level(m, u)?;
    if is_def_eq_default(m, q.clone(), q2.clone())? {
        return Ok(app_c1(
            POST_COND_ENTAILS_REFL.get(),
            &u,
            &[alpha.clone(), ps.clone(), q2.clone()],
        ));
    }
    let q = m.whnf_r(q.clone())?;
    let q2 = m.whnf_r(q2.clone())?;
    if matches!(q.view(), ExprView::Fvar { .. }) {
        return mk_synthetic(
            m,
            app_c1(
                POST_COND_ENTAILS.get(),
                &u,
                &[alpha.clone(), ps.clone(), q.clone(), q2.clone()],
            ),
            calls::name_append(goal_tag, POST.get()),
        );
    }
    let r = calls::mk_fresh_user_name(m, R.get().clone())?;
    let prf1 = m.with_local_decl(r, BinderInfo::Default, alpha.clone(), |m, a| {
        let q1a = beta_rev(
            crate::tactic_do::do_::spec::mk_proj_prime(m, PROD.get(), &Nat::small(0), &q)?,
            std::slice::from_ref(&a),
        );
        let q21a = beta_rev(
            crate::tactic_do::do_::spec::mk_proj_prime(m, PROD.get(), &Nat::small(0), &q2)?,
            std::slice::from_ref(&a),
        );
        let σs = post_shape_args(&u, ps);
        let uniq = m.mk_fresh_id();
        let name = calls::mk_fresh_user_name(m, H.get().clone())?;
        let goal = MGoal::mk(u.clone(), σs, hyp_to_expr(&Hyp::mk(name, uniq, q1a)), q21a);
        let mv = mk_synthetic(
            m,
            mgoal_to_expr(&goal),
            calls::name_append(goal_tag, SUCCESS.get()),
        )?;
        calls::mk_lambda_fvars(m, &[a], mv)
    })?;
    let q_snd = crate::tactic_do::do_::spec::mk_proj_prime(m, PROD.get(), &Nat::small(1), &q)?;
    let q2_snd = crate::tactic_do::do_::spec::mk_proj_prime(m, PROD.get(), &Nat::small(1), &q2)?;
    let prf2 = discharge_fail_entails(
        m,
        &u,
        ps,
        &q_snd,
        &q2_snd,
        &calls::name_append(goal_tag, EXCEPT.get()),
    )?;
    calls::mk_app_m(m, AND_INTRO.get(), &[prf1, prf2])
}

/// `dischargeFailEntails u ps Q Q' goalTag` (`Lean.Elab.Tactic.Do.Spec`).
pub fn discharge_fail_entails(
    m: &mut MetaM<'_>,
    u: &Level,
    ps: &Expr,
    q: &Expr,
    q2: &Expr,
    goal_tag: &Name,
) -> MetaResult<Expr> {
    if crate::tactic_do::util::is_app_of(ps, POST_SHAPE_PURE.get()) {
        return Ok(Expr::r#const(TRUE_INTRO.get().clone(), List::nil()));
    }
    if is_def_eq_default(m, q.clone(), q2.clone())? {
        return Ok(app_c1(
            EXCEPT_CONDS_ENTAILS_REFL.get(),
            u,
            &[ps.clone(), q.clone()],
        ));
    }
    let ec_false = Expr::app(mk_const1(EXCEPT_CONDS_FALSE.get(), u), ps.clone());
    if is_def_eq_default(m, q.clone(), ec_false)? {
        return Ok(app_c1(
            EXCEPT_CONDS_ENTAILS_FALSE.get(),
            u,
            &[ps.clone(), q2.clone()],
        ));
    }
    let ec_true = Expr::app(mk_const1(EXCEPT_CONDS_TRUE.get(), u), ps.clone());
    if is_def_eq_default(m, q2.clone(), ec_true)? {
        return Ok(app_c1(
            EXCEPT_CONDS_ENTAILS_TRUE.get(),
            u,
            &[ps.clone(), q.clone()],
        ));
    }
    if let Some((_σ, ps2)) = crate::tactic_do::util::app2_q(ps, POST_SHAPE_ARG.get()) {
        return discharge_fail_entails(m, u, &ps2, q, q2, goal_tag);
    }
    if let Some((eps, ps2)) = crate::tactic_do::util::app2_q(ps, POST_SHAPE_EXCEPT.get()) {
        let q = m.whnf_r(q.clone())?;
        let q2 = m.whnf_r(q2.clone())?;
        let en = calls::mk_fresh_user_name(m, E.get().clone())?;
        let prf1 = m.with_local_decl(en, BinderInfo::Default, eps, |m, e| {
            let q1e = beta_rev(
                crate::tactic_do::do_::spec::mk_proj_prime(m, PROD.get(), &Nat::small(0), &q)?,
                std::slice::from_ref(&e),
            );
            let q21e = beta_rev(
                crate::tactic_do::do_::spec::mk_proj_prime(m, PROD.get(), &Nat::small(0), &q2)?,
                std::slice::from_ref(&e),
            );
            let σs = post_shape_args(u, &ps2);
            let uniq = m.mk_fresh_id();
            let hn = calls::mk_fresh_user_name(m, H.get().clone())?;
            let goal = MGoal::mk(u.clone(), σs, hyp_to_expr(&Hyp::mk(hn, uniq, q1e)), q21e);
            let mv = mk_synthetic(
                m,
                mgoal_to_expr(&goal),
                calls::name_append(goal_tag, HANDLE.get()),
            )?;
            calls::mk_lambda_fvars(m, &[e], mv)
        })?;
        let q_snd = crate::tactic_do::do_::spec::mk_proj_prime(m, PROD.get(), &Nat::small(1), &q)?;
        let q2_snd =
            crate::tactic_do::do_::spec::mk_proj_prime(m, PROD.get(), &Nat::small(1), &q2)?;
        let prf2 = discharge_fail_entails(
            m,
            u,
            &ps2,
            &q_snd,
            &q2_snd,
            &calls::name_append(goal_tag, EXCEPT.get()),
        )?;
        return calls::mk_app_m(m, AND_INTRO.get(), &[prf1, prf2]);
    }
    mk_synthetic(
        m,
        app_c1(
            EXCEPT_CONDS_ENTAILS.get(),
            u,
            &[ps.clone(), q.clone(), q2.clone()],
        ),
        goal_tag.clone(),
    )
}

/// `dischargeMGoal goal goalTag tryTrivial` (`Lean.Elab.Tactic.Do.Spec`).
pub fn discharge_mgoal(
    m: &mut MetaM<'_>,
    goal: &MGoal,
    goal_tag: &Name,
    try_trivial: bool,
) -> MetaResult<Expr> {
    trace(m, TRACE_SPEC.get(), || {
        m!("dischargeMGoal: ", goal.target().clone())
    })?;
    let prf = if try_trivial {
        match crate::tactic_do::do_::proof_mode::pure::m_goal_pure_trivial(m, goal)? {
            Some(p) => Some(p),
            None => match crate::tactic_do::do_::proof_mode::assumption::mgoal_assumption(m, goal)?
            {
                Some(p) => Some(p),
                None => {
                    crate::tactic_do::do_::proof_mode::assumption::mgoal_assumption_pure(m, goal)?
                }
            },
        }
    } else {
        crate::tactic_do::do_::proof_mode::pure::mgoal_pure_rfl_and_and_intro(m, goal)?
    };
    let Some(prf) = prf else {
        return mk_synthetic(m, mgoal_to_expr(goal), goal_tag.clone());
    };
    trace(m, TRACE_SPEC.get(), || m!("proof: ", prf.clone()))?;
    Ok(prf)
}

/// The proof-mode helpers of the generic Lean definitions, instantiated per handle (Lean
/// specializes them at each use site): `meta` and `with_meta_ctx` come from the instance module.
macro_rules! pm_instance {
    ($h:ident) => {
        /// `withLocalDecl n bi ty k` from `VCGenM`.
        pub fn with_local_decl<R>(
            v: &mut $h<'_>,
            n: Name,
            bi: BinderInfo,
            ty: Expr,
            k: impl FnOnce(&mut $h<'_>, Expr) -> MetaResult<R>,
        ) -> MetaResult<R> {
            let (ctx, x) = meta(v).with_local_decl(n, bi, ty, |m, x| Ok((m.ctx().clone(), x)))?;
            with_meta_ctx(v, &ctx, |v| k(v, x))
        }

        /// `withLetDecl n ty val k (nondep) (kind)` from `VCGenM`.
        pub fn with_let_decl<R>(
            v: &mut $h<'_>,
            n: Name,
            ty: Expr,
            val: Expr,
            nondep: bool,
            kind: u8,
            k: impl FnOnce(&mut $h<'_>, Expr) -> MetaResult<R>,
        ) -> MetaResult<R> {
            let (ctx, x) =
                meta(v).with_let_decl(n, ty, val, nondep, kind, |m, x| Ok((m.ctx().clone(), x)))?;
            with_meta_ctx(v, &ctx, |v| k(v, x))
        }

        /// `mIntro goal ident k` at `VCGenM`.
        pub fn m_intro(
            v: &mut $h<'_>,
            goal: &MGoal,
            ident: &Syntax,
            k: impl FnOnce(&mut $h<'_>, MGoal) -> MetaResult<Expr>,
        ) -> MetaResult<Expr> {
            if let Some((σs, h, tt)) = app3_q(goal.target(), SPRED_IMP.get()) {
                let (name, r) = get_fresh_hyp_name(meta(v).inner_mut(), ident)?;
                let uniq = meta(v).mk_fresh_id();
                let hyp = Hyp::mk(name, uniq, h);
                add_hyp_info(meta(v), &r, &σs, &hyp, true)?;
                let q = goal.hyps().clone();
                let h = hyp_to_expr(&hyp);
                let (p, hand) = spred_mk_and(goal.u(), goal.u3c3s(), goal.hyps(), &h);
                let prf = k(v, goal.clone().with_hyps(p.clone()).with_target(tt.clone()))?;
                Ok(app_c1(
                    INTRO_INTRO.get(),
                    goal.u(),
                    &[σs, p, q, h, tt, hand, prf],
                ))
            } else if let ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                ..
            } = goal.target().view()
            {
                let name = match binder_ident_ident(ident) {
                    Some(name) => crate::tactic::syntax::get_id(&name),
                    None => calls::mk_fresh_user_name(meta(v), decl_name.clone())?,
                };
                // Even if `_nondep = true` we want to retain the value of the let binding for the proof.
                let body = body.clone();
                with_let_decl(
                    v,
                    name,
                    r#type.clone(),
                    value.clone(),
                    false,
                    0,
                    |v, val| {
                        let prf = k(v, goal.clone().with_target(instantiate1(&body, &val)))?;
                        calls::mk_let_fvars(meta(v), &[val], prf, true, true, BinderInfo::Implicit)
                    },
                )
            } else {
                throw_error(
                    meta(v),
                    m!("Target not an implication or let-binding ", goal.target()),
                )
            }
        }

        /// `mIntroForall goal ident k` at `VCGenM`.
        pub fn m_intro_forall(
            v: &mut $h<'_>,
            goal: &MGoal,
            ident: &Syntax,
            k: impl FnOnce(&mut $h<'_>, MGoal) -> MetaResult<Expr>,
        ) -> MetaResult<Expr> {
            let w = meta(v).whnf(goal.u3c3s().clone())?;
            let Some((_, σ, σs_prime)) = app3_q(&w, LIST_CONS.get()) else {
                return throw_error(meta(v), m!("Ambient state list not a cons ", goal.u3c3s()));
            };
            let name = match binder_ident_ident(ident) {
                Some(name) => crate::tactic::syntax::get_id(&name),
                None => calls::mk_fresh_user_name(meta(v), S.get().clone())?,
            };
            with_local_decl(v, name, BinderInfo::Default, σ.clone(), |v, s| {
                let lctx = meta(v).lctx().clone();
                add_local_var_info(meta(v), ident, &lctx, &s, Some(&σ), true)?;
                let h = push_forall_context_into_hyps(
                    &σs_prime,
                    &Expr::app(goal.hyps().clone(), s.clone()),
                );
                let tt = beta_rev(goal.target().clone(), std::slice::from_ref(&s));
                let prf = k(v, MGoal::mk(goal.u().clone(), σs_prime.clone(), h, tt))?;
                let prf = calls::mk_lambda_fvars(meta(v), &[s], prf)?;
                Ok(app_c1(
                    SPRED_ENTAILS_CONS_INTRO.get(),
                    goal.u(),
                    &[
                        σs_prime.clone(),
                        σ.clone(),
                        goal.hyps().clone(),
                        goal.target().clone(),
                        prf,
                    ],
                ))
            })
        }

        /// `mIntroForallN goal n k` at `VCGenM`.
        pub fn m_intro_forall_n(
            v: &mut $h<'_>,
            goal: &MGoal,
            n: usize,
            k: impl FnOnce(&mut $h<'_>, MGoal) -> MetaResult<Expr>,
        ) -> MetaResult<Expr> {
            if n == 0 {
                return k(v, goal.clone());
            }
            let hole = binder_ident_hole(meta(v));
            m_intro_forall(v, goal, hole.raw(), |v, g| {
                m_intro_forall_n(v, &g, n - 1, k)
            })
        }

        /// `mFrameCore goal kFail kSuccess` at `VCGenM`.
        pub fn m_frame_core(
            v: &mut $h<'_>,
            goal: &MGoal,
            k_fail: impl FnOnce(&mut $h<'_>) -> MetaResult<Expr>,
            k_success: impl FnOnce(&mut $h<'_>, Expr, Expr, MGoal) -> MetaResult<Expr>,
        ) -> MetaResult<Expr> {
            let p = goal.hyps().clone();
            let φ = crate::tactic_do::do_::proof_mode::basic::mk_fresh_expr_mvar(
                meta(v),
                Expr::sort(Level::zero()),
            )?;
            let p_prime = crate::tactic_do::do_::proof_mode::basic::mk_fresh_expr_mvar(
                meta(v),
                Expr::app(mk_const1(SPRED.get(), goal.u()), goal.u3c3s().clone()),
            )?;
            let r = crate::tactic_do::util::try_synth_instance(
                meta(v),
                app_c1(
                    HAS_FRAME.get(),
                    goal.u(),
                    &[goal.u3c3s().clone(), p.clone(), p_prime.clone(), φ.clone()],
                ),
            )?;
            let crate::tactic_do::util::TrySynth::Some(inst) = r else {
                return k_fail(v);
            };
            if meta(v).is_def_eq(Expr::r#const(TRUE.get().clone(), List::nil()), φ.clone())? {
                return k_fail(v);
            }
            // copy the name of P to P' if it is a named hypothesis
            let p_prime = transfer_hyp_names(meta(v), &p, &p_prime)?;
            let goal = goal.clone().with_hyps(p_prime.clone());
            let n = calls::mk_fresh_user_name(meta(v), H.get().clone())?;
            with_local_decl(v, n, BinderInfo::Default, φ.clone(), |v, hφ| {
                let prf = k_success(v, φ.clone(), hφ.clone(), goal.clone())?;
                let prf = calls::mk_lambda_fvars(meta(v), &[hφ], prf)?;
                Ok(app_c1(
                    FRAME_FRAME.get(),
                    goal.u(),
                    &[
                        goal.u3c3s().clone(),
                        p.clone(),
                        p_prime.clone(),
                        goal.target().clone(),
                        φ.clone(),
                        inst,
                        prf,
                    ],
                ))
            })
        }

        /// `mTryFrame goal k` at `VCGenM`: `k` on the framed goal, or on `goal` when nothing frames.
        pub fn m_try_frame(
            v: &mut $h<'_>,
            goal: &MGoal,
            k: impl Fn(&mut $h<'_>, MGoal) -> MetaResult<Expr>,
        ) -> MetaResult<Expr> {
            m_frame_core(v, goal, |v| k(v, goal.clone()), |v, _, _, g| k(v, g))
        }

        /// `mRevertForallN goal n hypName k` at `VCGenM`.
        pub fn m_revert_forall_n(
            v: &mut $h<'_>,
            goal: &MGoal,
            n: usize,
            hyp_name: &Name,
            k: impl FnOnce(&mut $h<'_>, MGoal) -> MetaResult<Expr>,
        ) -> MetaResult<Expr> {
            if n == 0 {
                return k(v, goal.clone());
            }
            let h = goal.hyps().clone();
            let tt = consume_mdata(goal.target());
            let f = get_app_fn(&tt).clone();
            let mut args = get_app_args(&tt);
            args.reverse(); // `T.getAppRevArgs`
            let revert_args: Vec<Expr> = args[..n.min(args.len())].iter().rev().cloned().collect();
            if revert_args.len() != n {
                return throw_error(
                    meta(v),
                    m!(
                        "mrevert: expected ",
                        n,
                        " excess arguments in ",
                        &tt,
                        ", got ",
                        revert_args.len()
                    ),
                );
            }
            let m = meta(v);
            let mut revert_args_types = Vec::with_capacity(n);
            for e in &revert_args {
                revert_args_types.push(m.infer_type(e.clone())?);
            }
            let mut decl_infos = Vec::with_capacity(n);
            for (i, ty) in revert_args_types.iter().enumerate() {
                let s = calls::mk_fresh_user_name(m, S.get().clone())?;
                decl_infos.push((calls::name_append_index_after(&s, i + 1), ty.clone()));
            }
            // Build `fun s₁ ... sₙ => H ∧ ⌜s₁ = e₁ ∧ ... ∧ sₙ = eₙ⌝`
            let (h, φ) = crate::tactic_do::do_::proof_mode::revert::with_local_decls_dnd(
                m,
                &decl_infos,
                |m, ss| {
                    let mut eqs = Vec::with_capacity(n);
                    for (e, s) in revert_args.iter().zip(ss.iter()) {
                        eqs.push(calls::mk_eq(m, s.clone(), e.clone())?);
                    }
                    let φ = crate::data::vocab::expr3::mk_and_n(List::from_vec(eqs));
                    let φ = spred_mk_pure(goal.u(), goal.u3c3s(), &φ);
                    let uniq = calls::mk_fresh_user_name(m, hyp_name.clone())?;
                    let p = calls::mk_lambda_fvars(m, &ss, φ)?;
                    let φ = hyp_to_expr(&Hyp::mk(hyp_name.clone(), uniq, p));
                    Ok((calls::mk_lambda_fvars(m, &ss, h.clone())?, φ))
                },
            )?;
            // Build `⟨rfl, ..., rfl⟩ : e₁ = e₁ ∧ ... ∧ eₙ = eₙ`
            let mut prfs = Vec::with_capacity(n);
            for e in &revert_args {
                prfs.push(calls::mk_eq_refl(m, e.clone())?);
            }
            let hh = crate::meta::app_builder::exports::mk_and_intro_n(m, List::from_vec(prfs))?;
            // Push `fun s₁ ... sₙ =>` into the hyps in `H`
            let u = goal.u().clone();
            let σs_prime = revert_args_types
                .iter()
                .rev()
                .fold(goal.u3c3s().clone(), |acc, t| {
                    type_list_mk_cons(&u, t, &acc)
                });
            let h = crate::meta::offset::instantiate_mvars_if_mvar_app(m, &h);
            let h = push_forall_context_into_hyps(&σs_prime, &h);
            let (h, hand) = spred_mk_and(&u, &σs_prime, &h, &φ);
            // Prove `((fun s₁ ... sₙ => H) ∧ (fun s₁ ... sₙ => ⌜s₁ = e₁ ∧ ... ∧ sₙ = eₙ⌝)) ⊢ₛ T`
            let target =
                crate::data::vocab::expr::mk_app_rev(f, &LArray::from_vec(args[n..].to_vec()));
            let goal_prime = MGoal::mk(u.clone(), σs_prime, h.clone(), target);
            let prf = k(v, goal_prime)?;
            // Build the proof for `H ⊢ₛ T e₁ ... eₙ`
            let hh_ty = meta(v).infer_type(hh.clone())?;
            Ok(app_c1(
                REVERT_AND_PURE_INTRO_R.get(),
                goal.u(),
                &[
                    goal.u3c3s().clone(),
                    hh_ty,
                    goal.hyps().clone(),
                    mk_app_n(h, &revert_args),
                    goal.target().clone(),
                    hh,
                    mk_app_n(hand, &revert_args),
                    mk_app_n(prf, &revert_args),
                ],
            ))
        }

        /// `collectFreshMVars k` at `VCGenM`: `k`'s result and the unassigned metavariables it created,
        /// by index.
        pub fn collect_fresh_mvars(
            v: &mut $h<'_>,
            k: impl FnOnce(&mut $h<'_>) -> MetaResult<Expr>,
        ) -> MetaResult<(Expr, Vec<MVarId>)> {
            use crate::tactic::elab::tactic::elab_term::{
                filter_old_mvars, sort_mvar_ids_by_index,
            };
            let saved = calls::mvar_counter(meta(v));
            let val = k(v)?;
            let new_ids = calls::get_mvars_no_delayed(meta(v), val.clone())?;
            let new_ids = filter_old_mvars(meta(v), &new_ids, &saved);
            let new_ids = sort_mvar_ids_by_index(meta(v), new_ids);
            Ok((val, new_ids))
        }

        /// `mSpec goal elabSpecAtWP goalTag tryTrivial` at `VCGenM` (`Lean.Elab.Tactic.Do.Spec`): the
        /// spec `elabSpecAtWP` names applied to the goal `P ⊢ₛ wp⟦x⟧ Q s…`.
        pub fn m_spec(
            v: &mut $h<'_>,
            goal: &MGoal,
            elab_spec_at_wp: &dyn Fn(&mut $h<'_>, &Expr) -> MetaResult<DoSpecAttrSpecTheorem>,
            goal_tag: &Name,
            try_trivial: bool,
        ) -> MetaResult<Expr> {
            let n = get_num_head_lambdas(&consume_mdata(goal.target()));
            m_intro_forall_n(v, goal, n, |v, goal| {
                let tt = consume_mdata(goal.target());
                let head_name = match get_app_fn(&tt).view() {
                    ExprView::Const { decl_name, .. } => decl_name.clone(),
                    _ => Name::anonymous(),
                };
                if !crate::tactic_do::util::name_eq(&head_name, PRED_TRANS_APPLY.get()) {
                    return throw_error(
                        meta(v),
                        m!(
                            "target not a PredTrans.apply application ",
                            crate::core::rt::message::indent_expr(&tt)
                        ),
                    );
                }
                let wp = get_app_args(&tt)
                    .get(2)
                    .cloned()
                    .unwrap_or_else(calls::default_expr);
                let spec_thm = elab_spec_at_wp(v, &wp)?;
                let eta = spec_thm.eta_potential().to_small().unwrap_or(usize::MAX);
                let residual_eta = eta.saturating_sub(get_app_args(&tt).len().saturating_sub(4));
                m_intro_forall_n(v, &goal, residual_eta, |v, goal| {
                    m_try_frame(v, &goal, |v, goal| {
                        m_spec_core(v, &goal, &spec_thm, &wp, goal_tag, try_trivial)
                    })
                })
            })
        }

        /// The body of `mSpec` after introducing the head lambdas and framing.
        fn m_spec_core(
            v: &mut $h<'_>,
            goal: &MGoal,
            spec_thm: &DoSpecAttrSpecTheorem,
            wp: &Expr,
            goal_tag: &Name,
            try_trivial: bool,
        ) -> MetaResult<Expr> {
            let m = meta(v);
            let (mvars, _, spec, spec_ty) =
                crate::tactic_do::do_::attr::do_spec_proof_instantiate(m, spec_thm.proof())?;
            let spec_ty = m.whnf_r(spec_ty)?;
            let env = m.env();
            for mv in mvars.iter() {
                let id = crate::tactic_do::util::mvar_id_bang(mv);
                let ty = get_type(m, &id)?;
                if crate::tactic_do::do_::attr::exports::is_spec_invariant_type(env.clone(), &ty) {
                    calls::set_kind(m, &id, MetavarKind::SyntheticOpaque);
                }
            }
            let tt = consume_mdata(goal.target());
            let args = get_app_args(&tt);
            let q2 = args.get(3).cloned().unwrap_or_else(calls::default_expr);
            let mut excess_args: Vec<Expr> = args.get(4..).map(|s| s.to_vec()).unwrap_or_default();
            excess_args.reverse();
            let Some(t) = match_expr(&spec_ty, TRIPLE.get(), 7) else {
                return throw_error(m, m!("target not a Triple application ", spec_ty.clone()));
            };
            let f = get_app_fn(&calls::cleanup_annotations(spec_ty.clone())).clone();
            let (mo, ps, inst_wp, alpha, prog, p, q) = (
                t[0].clone(),
                t[1].clone(),
                t[2].clone(),
                t[3].clone(),
                t[4].clone(),
                t[5].clone(),
                t[6].clone(),
            );
            let wp2 = mk_app_n(
                Expr::r#const(
                    WP_WP.get().clone(),
                    crate::tactic_do::util::const_levels(&f),
                ),
                &[mo, ps.clone(), inst_wp, alpha.clone(), prog.clone()],
            );
            if !calls::is_def_eq_guarded(m, wp.clone(), wp2.clone())? {
                return ::lean_obj::retype_result(
                    crate::elab::term::term_elab_m::throw_type_mismatch_error(
                        m,
                        &lean_types::Option::none(),
                        wp.clone(),
                        wp2,
                        spec.clone(),
                        lean_types::Option::none(),
                        &lean_types::Option::none(),
                    ),
                );
            }
            for mv in mvars.iter() {
                let id = crate::tactic_do::util::mvar_id_bang(mv);
                let kind = m.get_mvar_decl(&id)?.kind();
                if kind == MetavarKind::Synthetic && !is_assigned(m, &id) {
                    let ty = get_type(m, &id)?;
                    match crate::tactic_do::util::try_synth_instance(m, ty)? {
                        crate::tactic_do::util::TrySynth::Some(prf) => calls::assign(m, &id, prf),
                        crate::tactic_do::util::TrySynth::None => continue,
                        crate::tactic_do::util::TrySynth::Undef => {
                            trace(m, TRACE_SPEC.get(), || {
                                m!(
                                    "Failed to synthesize synthetic MVar ",
                                    lean_types::lean::message::MessageData::of_goal(id.clone()),
                                    " from unifying ",
                                    spec_ty.clone(),
                                    " against ",
                                    prog.clone(),
                                    ".\nThis likely leaves behind an additional subgoal."
                                )
                            })?;
                        }
                    }
                }
            }
            let p = crate::meta::offset::instantiate_mvars_if_mvar_app(m, &p);
            let q = crate::meta::offset::instantiate_mvars_if_mvar_app(m, &q);
            let p = beta_rev(p, &excess_args);
            let spec = beta_rev(spec, &excess_args);
            let u = goal.u().clone();
            let hyps = goal.hyps().clone();
            let (hp_rfl, qq_rfl) =
                crate::tactic_do::util::full_approx_def_eq(m, |m| -> MetaResult<(bool, bool)> {
                    let a = calls::is_def_eq_guarded(m, p.clone(), hyps.clone())?;
                    let b = calls::is_def_eq_guarded(m, q.clone(), q2.clone())?;
                    Ok((a, b))
                })?;
            let mut pre_prf: Option<(Expr, Expr)> = None; // (HPPrf, P) for `SPred.entails.trans`
            if !hp_rfl {
                let tag = if !qq_rfl {
                    calls::name_append(goal_tag, PRE.get())
                } else {
                    goal_tag.clone()
                };
                let hp_prf =
                    discharge_mgoal(m, &goal.clone().with_target(p.clone()), &tag, try_trivial)?;
                pre_prf = Some((hp_prf, p.clone()));
            }
            let mut post: Option<Expr> = None; // `QQ'mono` and the applied `wp`s
            let mut wp_apply_q = calls::default_expr();
            let mut wp_apply_q2 = calls::default_expr();
            if !qq_rfl {
                let tag = if !hp_rfl {
                    calls::name_append(goal_tag, POST.get())
                } else {
                    goal_tag.clone()
                };
                wp_apply_q = app_c1(
                    PRED_TRANS_APPLY.get(),
                    &u,
                    &[ps.clone(), alpha.clone(), wp.clone(), q.clone()],
                );
                wp_apply_q2 = app_c1(
                    PRED_TRANS_APPLY.get(),
                    &u,
                    &[ps.clone(), alpha.clone(), wp.clone(), q2.clone()],
                );
                let qq = discharge_post_entails(m, &alpha, &ps, &q, &q2, &tag)?;
                post = Some(app_c1(
                    PRED_TRANS_MONO.get(),
                    &u,
                    &[
                        ps.clone(),
                        alpha.clone(),
                        wp.clone(),
                        q.clone(),
                        q2.clone(),
                        qq,
                    ],
                ));
            }
            // `prePrf (postPrf spec)`
            let mut prf = spec;
            if let Some(qq_mono) = post {
                prf = app_c1(
                    SPRED_ENTAILS_TRANS.get(),
                    &u,
                    &[
                        goal.u3c3s().clone(),
                        p.clone(),
                        beta_rev(wp_apply_q, &excess_args),
                        beta_rev(wp_apply_q2, &excess_args),
                        prf,
                        beta_rev(qq_mono, &excess_args),
                    ],
                );
            }
            if let Some((hp_prf, p)) = pre_prf {
                prf = app_c1(
                    SPRED_ENTAILS_TRANS.get(),
                    &u,
                    &[
                        goal.u3c3s().clone(),
                        goal.hyps().clone(),
                        p,
                        goal.target().clone(),
                        hp_prf,
                        prf,
                    ],
                );
            }
            Ok(prf)
        }
    };
}

/// The `VCGenM` (`Lean.Elab.Tactic.Do.VCGenM`) instance.
pub mod vcgen_m {
    use super::*;

    /// The `MetaM` handle under a `VCGenM` one.
    pub fn meta<'b, 'a>(v: &'b mut DoVCGenM<'a>) -> &'b mut MetaM<'a> {
        v.inner_mut()
    }

    /// Runs `k` with the `MetaM` context replaced by `ctx`, from `VCGenM`.
    pub fn with_meta_ctx<R>(
        v: &mut DoVCGenM<'_>,
        ctx: &MetaContext,
        k: impl FnOnce(&mut DoVCGenM<'_>) -> R,
    ) -> R {
        let mut v2 = v.map_inner(|m| m.rebind(ctx));
        k(&mut v2)
    }

    pm_instance!(DoVCGenM);
}

/// The `TacticM` instance.
pub mod tactic_m {
    use super::*;
    use lean_types::monad::TacticM;

    /// The `MetaM` handle under a `TacticM` one.
    pub fn meta<'b, 'a>(t: &'b mut TacticM<'a>) -> &'b mut MetaM<'a> {
        t.inner_mut().inner_mut()
    }

    /// Runs `k` with the `MetaM` context replaced by `ctx`, from `TacticM`.
    pub fn with_meta_ctx<R>(
        t: &mut TacticM<'_>,
        ctx: &MetaContext,
        k: impl FnOnce(&mut TacticM<'_>) -> R,
    ) -> R {
        use crate::tactic::runtime::TacticOps;
        t.with_meta_ctx(ctx, k)
    }

    pm_instance!(TacticM);
}

pub use vcgen_m::*;
