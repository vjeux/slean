//! Port of Lean v4.36.0's `src/Lean/Meta/SplitSparseCasesOn.lean` (Copyright Lean FRO, Apache
//! 2.0) on SAFETY.md's safe API: rewriting and splitting the goals of sparse `casesOn`
//! applications (`rewriteGoalUsingEq`, `reduceSparseCasesOn`, `splitSparseCasesOn`), used by the
//! equation lemmas of `match`.

#![forbid(unsafe_code)]

use crate::core::rt::message::MessageData;
use crate::core::rt::trace::{
    add_trace, default_trace_result, is_tracing_enabled_for, with_trace_node,
};
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::meta::defs::{ApplyNewGoals, Config as RewriteConfig, ConfigApi as _};
use lean_types::init::meta_types::{Occurrences, OccurrencesApi as _, TransparencyMode};
use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
use lean_types::lean::message::MessageDataApi as _;
use lean_types::lean::meta::constructions::sparse_cases_on::SparseCasesOnInfoApi as _;
use lean_types::lean::meta::tactic::cases::CasesSubgoalApi as _;
use lean_types::lean::meta::tactic::induction::InductionSubgoalApi as _;
use lean_types::lean::meta::tactic::rewrite::RewriteResultApi as _;
use lean_types::monad::MetaFamily;

type R<T> = MetaResult<T>;

crate::static_name! {
    C_MATCH_EQS = "Meta.Match.matchEqs";
}

fn throw<T>(m: &mut MetaM<'_>, msg: MessageData) -> R<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

fn usize_of(n: &Nat) -> usize {
    n.to_u64().unwrap_or(u64::MAX) as usize
}

/// `rewriteGoalUsingEq goal eq symm`.
pub fn rewrite_goal_using_eq(m: &mut MetaM<'_>, goal: &MVarId, eq: &Expr, symm: bool) -> R<MVarId> {
    let ty = crate::meta::tactic_util::exports::get_type(m, goal.clone())?;
    let cfg = RewriteConfig::mk(
        TransparencyMode::Reducible,
        true,
        Occurrences::all(),
        ApplyNewGoals::NonDependentFirst,
    );
    let r = crate::tactic::meta::tactic::rewrite::exports::rewrite(
        m,
        goal.clone(),
        ty,
        eq.clone(),
        symm,
        cfg,
    )?;
    crate::meta::meta_tactic::replace::exports::replace_target_eq(
        m,
        goal.clone(),
        r.e_new().clone(),
        r.eq_proof().clone(),
    )
}

/// `mvarId.modifyTargetEqLHS unfoldDefinition`.
fn unfold_target_lhs(m: &mut MetaM<'_>, goal: &MVarId) -> R<MVarId> {
    let f = Closure::from_monadic_fn::<MetaFamily>(1, |m, args| {
        let lhs = Expr::from_obj(args[0].clone());
        crate::meta::whnf::exports::unfold_definition(m, lhs)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    crate::meta::meta_tactic::replace::exports::modify_target_eq_lhs(m, goal.clone(), f.into_obj())
}

/// The sparse `casesOn` application on the goal's left-hand side.
fn goal_sparse_cases_on(
    m: &mut MetaM<'_>,
    goal: &MVarId,
) -> R<(
    Expr,
    Name,
    lean_types::lean::meta::constructions::sparse_cases_on::SparseCasesOnInfo,
    Vec<Expr>,
)> {
    let ty = crate::meta::tactic_util::exports::get_type(m, goal.clone())?;
    let Some(p) = crate::meta::match_util::exports::match_eq_heq_lhs_q(m, ty)?
        .get()
        .cloned()
    else {
        return throw(m, m!("Target not an equality"));
    };
    let lhs = p.snd().clone();
    let ExprView::Const { decl_name, .. } = lhs.get_app_fn().view() else {
        return throw(m, m!("Not a const application"));
    };
    let match_decl_name = decl_name.clone();
    let Some(info) =
        crate::meta_match::constructions::sparse_cases_on::queries::get_sparse_cases_on_info(
            m.core_mut(),
            match_decl_name.clone(),
        )?
        .get()
        .cloned()
    else {
        return throw(m, m!("Not a sparse casesOn application"));
    };
    let xs = lhs.get_app_args();
    Ok((lhs, match_decl_name, info, xs))
}

/// The theorem `sparseCasesOn.else_eq` applied to `lhs`'s first `arity` arguments.
fn else_eq_proof(m: &mut MetaM<'_>, match_decl_name: &Name, lhs: &Expr, arity: usize) -> R<Expr> {
    let eq_name =
        crate::meta_match::constructions::sparse_cases_on_eq::exports::get_sparse_cases_on_eq(
            m,
            match_decl_name.clone(),
        )?;
    let us = match lhs.get_app_fn().view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    };
    let args = lhs.get_app_args();
    let take = arity.min(args.len());
    Ok(args[..take]
        .iter()
        .fold(Expr::r#const(eq_name, us), |f, a| Expr::app(f, a.clone())))
}

/// `reduceSparseCasesOn mvarId`.
pub fn reduce_sparse_cases_on(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<Vec<MVarId>> {
    let (lhs, match_decl_name, info, xs) = goal_sparse_cases_on(m, mvar_id)?;
    with_trace_node(
        m,
        C_MATCH_EQS.get(),
        default_trace_result,
        |_, _| Ok(m!("splitSparseCasesOn")),
        |m| {
            let arity = usize_of(info.arity());
            if xs.len() < arity {
                return throw(m, m!("Not enough arguments for sparse casesOn application"));
            }
            let major = xs
                .get(usize_of(info.major_pos()))
                .cloned()
                .unwrap_or_else(|| crate::data::vocab::expr::mk_bvar(Nat::small(0)));
            let Some(ctor_info) =
                crate::meta::dec_level::exports::is_constructor_app_prime_q(m, major.clone())?
                    .get()
                    .cloned()
            else {
                return throw(
                    m,
                    m!(
                        "Major premise is not a constructor application:",
                        crate::core::rt::message::indent_expr(&major)
                    ),
                );
            };
            let ctor_name =
                lean_types::lean::declaration::ConstantValApi::name(ctor_info.to_constant_val())
                    .clone();
            if info.insteresting_ctors().iter().any(|n| *n == ctor_name) {
                let g = unfold_target_lhs(m, mvar_id)?;
                return Ok(LArray::from_vec(vec![g]));
            }
            let mut proof = else_eq_proof(m, &match_decl_name, &lhs, arity)?;
            let mut idxs = Vec::new();
            for n in info.insteresting_ctors().iter() {
                let c = match crate::meta::imports::environment_find_q(&m.env(), n)
                    .as_ref()
                    .map(|c| c.view())
                {
                    Some(ConstantInfoView::CtorInfo { val }) => val.clone(),
                    Some(_) => {
                        return throw(
                            m,
                            m!(
                                "`",
                                crate::data::vocab::message_format::of_const_name_port(
                                    n.clone(),
                                    false
                                ),
                                "` is not a constructor"
                            ),
                        );
                    }
                    None => return crate::meta::imports::throw_unknown_constant(m, n.clone()),
                };
                idxs.push(c.cidx().clone());
            }
            let not_bit = crate::meta::small_utils::mk_has_not_bit_proof(
                m,
                &Expr::lit(Literal::nat_val(ctor_info.cidx().clone())),
                &idxs,
            )?;
            proof = Expr::app(proof, not_bit);
            let g = rewrite_goal_using_eq(m, mvar_id, &proof, false)?;
            Ok(LArray::from_vec(vec![g]))
        },
        true,
        "",
    )
    .map(|a: LArray<MVarId>| a.iter().cloned().collect())
}

/// `splitSparseCasesOn mvarId`.
pub fn split_sparse_cases_on(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<Vec<MVarId>> {
    let (_lhs, match_decl_name, info, xs) = goal_sparse_cases_on(m, mvar_id)?;
    with_trace_node(
        m,
        C_MATCH_EQS.get(),
        default_trace_result,
        |_, _| Ok(m!("splitSparseCasesOn")),
        |m| {
            let r = (|| -> R<LArray<MVarId>> {
                if is_tracing_enabled_for(m.inner(), C_MATCH_EQS.get()) {
                    let msg = m!(
                        "splitSparseCasesOn running on\n",
                        MessageData::of_goal(mvar_id.clone())
                    );
                    add_trace(m, C_MATCH_EQS.get(), msg)?;
                }
                let arity = usize_of(info.arity());
                if xs.len() < arity {
                    return throw(m, m!("Not enough arguments for sparse casesOn application"));
                }
                let major = xs
                    .get(usize_of(info.major_pos()))
                    .cloned()
                    .unwrap_or_else(|| crate::data::vocab::expr::mk_bvar(Nat::small(0)));
                let ExprView::Fvar { fvar_id } = major.view() else {
                    return throw(
                        m,
                        m!(
                            "Major premise is not a free variable:",
                            crate::core::rt::message::indent_expr(&major)
                        ),
                    );
                };
                let fvar_id = fvar_id.clone();
                let subgoals = crate::tactic::meta::tactic::cases::exports::mvar_cases(
                    m,
                    mvar_id.clone(),
                    fvar_id,
                    LArray::new(),
                    false,
                    lean_types::Option::some(info.insteresting_ctors().clone()),
                )?;
                let mut out = Vec::new();
                for s in subgoals.iter() {
                    let sg = s.to_induction_subgoal();
                    let g = sg.mvar_id().clone();
                    let fields: Vec<Expr> = sg.fields().iter().cloned().collect();
                    let r = m.with_mvar_context(&g, |m| -> R<MVarId> {
                        if s.ctor_name().get().is_none() {
                            if fields.len() != 1 {
                                let msg = m!(
                                    "Unexpected number of fields for catch-all branch: ",
                                    crate::meta::app_builder::msg_exprs(&fields)
                                );
                                return throw(m, msg);
                            }
                            let ty = crate::meta::tactic_util::exports::get_type(m, g.clone())?;
                            let Some(p) =
                                crate::meta::match_util::exports::match_eq_heq_lhs_q(m, ty)?
                                    .get()
                                    .cloned()
                            else {
                                return throw(m, m!("Target not an equality"));
                            };
                            let lhs = p.snd().clone();
                            let proof = else_eq_proof(m, &match_decl_name, &lhs, arity)?;
                            let proof = Expr::app(proof, fields[0].clone());
                            rewrite_goal_using_eq(m, &g, &proof, false)
                        } else {
                            unfold_target_lhs(m, &g)
                        }
                    })?;
                    out.push(r);
                }
                Ok(LArray::from_vec(out))
            })();
            match r {
                Ok(v) => Ok(v),
                Err(e) => {
                    if crate::meta::meta_basic::caught(&e)
                        && is_tracing_enabled_for(m.inner(), C_MATCH_EQS.get())
                    {
                        let msg = m!(
                            "splitSparseCasesOn failed",
                            crate::core::rt::message::indent_d(
                                crate::env::exception::to_message_data(e.clone())
                            )
                        );
                        add_trace(m, C_MATCH_EQS.get(), msg)?;
                    }
                    Err(e)
                }
            }
        },
        true,
        "",
    )
    .map(|a: LArray<MVarId>| a.iter().cloned().collect())
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Meta.SplitSparseCasesOn.0.Lean.Meta.rewriteGoalUsingEq",
        boxed
    )]
    pub fn rewrite_goal_using_eq(
        m: &mut MetaM<'_>,
        goal: MVarId,
        eq: Expr,
        symm: bool,
    ) -> R<MVarId> {
        super::rewrite_goal_using_eq(m, &goal, &eq, symm)
    }
    #[lean_obj::lean_export("Lean.Meta.reduceSparseCasesOn", boxed)]
    pub fn reduce_sparse_cases_on(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<LArray<MVarId>> {
        Ok(LArray::from_vec(super::reduce_sparse_cases_on(
            m, &mvar_id,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.splitSparseCasesOn", boxed)]
    pub fn split_sparse_cases_on(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<LArray<MVarId>> {
        Ok(LArray::from_vec(super::split_sparse_cases_on(m, &mvar_id)?))
    }
}
