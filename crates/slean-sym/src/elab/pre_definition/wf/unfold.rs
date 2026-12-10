//! Port of `rwFixEq`, `isForallMotive` and `splitMatchOrCasesOn` from Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/WF/Unfold.lean` (Copyright (c) 2022 Microsoft Corporation, Apache
//! 2.0): steps of the unfolding lemma of a function defined by well-founded recursion.

use crate::elab::pre_definition::structural::b_rec_on::{get_app, mk_app_n, mk_lambda_fvars};
use crate::elab::pre_definition::structural::eqns::with_context;
use crate::elab::pre_definition::util::{Res, c, throw};
use lean_obj::{LArray, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::meta::r#match::matcher_app::basic::MatcherApp;
use lean_types::lean::meta::r#match::matcher_info::MatcherInfo;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::rt::message::{of_expr, of_str};
use slean_meta::basic::MetaOps;

crate::name! {
    WF_FIX = "WellFounded.fix",
    WF_FIX_EQ = "WellFounded.fix_eq",
    NAT_FIX = "WellFounded.Nat.fix",
    NAT_FIX_EQ = "WellFounded.Nat.fix_eq",
    RW_FIX_EQ = "rwFixEq",
}

/// `e.eq?`.
fn eq_q(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let p = lean_calls::lean::util::recognizers::eq_q(e)
        .get()
        .cloned()?;
    let (t, rest) = (p.fst().clone(), p.snd().clone());
    Some((t, rest.fst().clone(), rest.snd().clone()))
}

/// `rwFixEq mvarId`: the goal's `WellFounded.fix` (or `WellFounded.Nat.fix`) application on the
/// left unrolled once with its `fix_eq`.
pub fn rw_fix_eq(m: &mut MetaM<'_>, mvar_id: &MVarId) -> Res<MVarId> {
    with_context(m, mvar_id, |m| {
        let target = lean_calls::lean::meta::tactic::util::get_type_prime(m, mvar_id.clone())?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            crate::sym_m::lean_panic(
                "PANIC at _private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.rwFixEq Lean.Elab.PreDefinition.WF.Unfold:34:41: unreachable code has been reached",
            );
            return Err(lean_calls::lean::exception::INST_INHABITED_EXCEPTION
                .get()
                .default()
                .clone());
        };
        let all =
            lean_obj::closure::Closure::from_fn(1, |_| lean_types::Boxed::new(true).into_obj());
        let delta = lean_calls::lean::meta::tactic::delta::delta_q(
            m.inner_mut(),
            lhs.clone(),
            all.into_obj(),
            false,
        )?;
        let Some(lhs2) = delta.get().cloned() else {
            return throw(m, c(of_str("rwFixEq: cannot delta-reduce "), of_expr(&lhs)));
        };
        let levels = || {
            lean_calls::lean::expr::const_levels_bang(&lean_calls::lean::expr::get_app_fn(&lhs2))
        };
        let h = if slean_meta::expr_match::safe::app_args_m(m, &lhs2, WF_FIX.get(), 6).is_some() {
            mk_app_n(
                Expr::r#const(WF_FIX_EQ.get().clone(), levels()),
                &get_app(&lhs2).1,
            )
        } else if slean_meta::expr_match::safe::app_args_m(m, &lhs2, NAT_FIX.get(), 5).is_some() {
            mk_app_n(
                Expr::r#const(NAT_FIX_EQ.get().clone(), levels()),
                &get_app(&lhs2).1,
            )
        } else {
            let msg = c(
                of_str("expected saturated fixed-point application in "),
                of_expr(&lhs2),
            );
            return lean_calls::lean::meta::tactic::util::throw_tactic_ex(
                m,
                RW_FIX_EQ.get().clone(),
                mvar_id.clone(),
                lean_types::Option::some(msg),
            );
        };
        let f = lean_calls::lean::expr::app_arg_bang(&lean_calls::lean::expr::app_fn_bang(&lhs2));
        let x = lean_calls::lean::expr::app_arg_bang(&lhs2);
        let fx_ty = m.infer_type(Expr::app(f.clone(), x.clone()))?;
        let ftype = lean_calls::lean::expr::binding_domain_bang(&fx_ty);
        let lhs_fn = lean_calls::lean::expr::app_fn_bang(&lhs);
        let f2 = m.forall_telescope_reducing_aux(ftype, Some(2), false, false, |m, ys, _| {
            let y0 = crate::elab::pre_definition::util::get_bang(ys, 0);
            mk_lambda_fvars(m, ys, Expr::app(lhs_fn.clone(), y0))
        })?;
        let lhs_new = Expr::app(Expr::app(f, x), f2);
        let target_new = lean_calls::lean::meta::app_builder::mk_eq(m, lhs_new, rhs)?;
        let mvar_new = slean_meta::imports::mk_fresh_expr_mvar(
            m,
            Some(target_new),
            lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
            Name::anonymous(),
        )?;
        let pf = lean_calls::lean::meta::app_builder::mk_eq_trans(m, h, mvar_new.clone())?;
        slean_meta::imports::mvar_id_assign(m, mvar_id.clone(), pf)?;
        Ok(lean_calls::lean::expr::mvar_id_bang(&mvar_new))
    })
}

/// `isForallMotive matcherApp`: the motive's codomain without its leading (non-dependent)
/// `∀`, when the motive is one.
pub fn is_forall_motive(m: &mut MetaM<'_>, matcher_app: &MatcherApp) -> Res<Option<Expr>> {
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi;
    let n = matcher_app.discrs().len();
    crate::elab::pre_definition::structural::b_rec_on::lambda_bounded_telescope(
        m,
        matcher_app.motive().clone(),
        n,
        |m, xs, t| {
            if xs.len() == n && matches!(t.view(), lean_types::lean::expr::ExprView::ForallE { .. })
            {
                let body = lean_calls::lean::expr::binding_body_bang(&t);
                if !lean_calls::lean::expr::has_loose_b_var(&body, &lean_obj::Nat::small(0)) {
                    return Ok(Some(mk_lambda_fvars(m, xs, body)?));
                }
            }
            Ok(None)
        },
    )
}

/// `splitMatchOrCasesOn mvarId e matcherInfo`: `Split.splitMatch`, or `cases` on the major
/// premise of a `casesOn` application.
pub fn split_match_or_cases_on(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    e: &Expr,
    matcher_info: &MatcherInfo,
) -> Res<lean_types::List<MVarId>> {
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
    if {
        use slean_core::rt::core_m::CoreOps;
        let env = m.inner().env();
        lean_calls::lean::meta::r#match::matcher_info::is_matcher_app_core(env, e)
    } {
        return lean_calls::lean::meta::tactic::split::split_match(m, mvar_id.clone(), e.clone());
    }
    let args = get_app(e).1;
    let i = matcher_info
        .num_params()
        .to_u64()
        .unwrap_or(u64::MAX)
        .saturating_add(matcher_info.num_discrs().to_u64().unwrap_or(u64::MAX));
    let discr = crate::elab::pre_definition::util::get_bang(
        &args,
        usize::try_from(i).unwrap_or(usize::MAX),
    );
    if !matches!(discr.view(), lean_types::lean::expr::ExprView::Fvar { .. }) {
        crate::sym_m::lean_panic(
            "PANIC at _private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.splitMatchOrCasesOn Lean.Elab.PreDefinition.WF.Unfold:79:4: assertion violation: discr.isFVar\n    ",
        );
    }
    let fvar = lean_calls::lean::expr::fvar_id_bang(&discr);
    let subgoals = lean_calls::lean::meta::tactic::cases::m_var_id_cases(
        m,
        mvar_id.clone(),
        fvar,
        LArray::from_vec(Vec::new()),
        false,
        lean_types::Option::none(),
    )?;
    use lean_types::lean::meta::tactic::cases::CasesSubgoalApi;
    use lean_types::lean::meta::tactic::induction::InductionSubgoalApi;
    let ids: Vec<MVarId> = subgoals
        .iter()
        .map(|g| g.to_induction_subgoal().mvar_id().clone())
        .collect();
    Ok(ids
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, g| lean_types::List::cons(g, l)))
}

// ----- C entries (the compiled signatures' argument forms)

/// `rwFixEq mvarId`.
pub fn entry_rw_fix_eq(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    rw_fix_eq(m, &mvar_id)
}

/// `isForallMotive matcherApp`.
pub fn entry_is_forall_motive(
    m: &mut MetaM<'_>,
    matcher_app: MatcherApp,
) -> Res<lean_types::Option<Expr>> {
    Ok(lean_types::Option::from_option(is_forall_motive(
        m,
        &matcher_app,
    )?))
}

/// `splitMatchOrCasesOn mvarId e matcherInfo`.
pub fn entry_split_match_or_cases_on(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    e: Expr,
    matcher_info: &MatcherInfo,
) -> Res<lean_types::List<MVarId>> {
    split_match_or_cases_on(m, &mvar_id, &e, matcher_info)
}
