//! `Lean.Meta.Tactic.Apply` (`Lean/Meta/Tactic/Apply.lean`): `apply` and its variants
//! (`applyConst`, `applyN`), the instance-argument synthesis tactics share
//! (`synthAppInstances`, `postprocessAppMVars`), `splitAnd`, `exfalso`, `nthConstructor`,
//! `iffOfEq`, `propext`, `proofIrrelHeq` and `subsingletonElim`.
//!
//! The error message of a failed `apply` (`throwApplyError`, a lazy message built with Lean's
//! pretty-printing helpers) and the approximate unifier call (`isDefEqApply`) are the compiled
//! originals, through [`crate::meta::meta_tactic::calls`].

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::meta::meta_tactic::calls;
use crate::meta::meta_tactic::expr_util::{app_fn_args, mk_app_n};
use crate::meta::meta_tactic::names;
use crate::meta::tactic_util::{
    append_tag, check_not_assigned, get_tag, get_type, get_type_prime, head_beta_type,
    mk_fresh_expr_synthetic_opaque_mvar, set_tag, throw_error, throw_tactic_ex,
};
use lean_obj::{LeanStatic, Nat};
use lean_types::List;
use lean_types::init::meta::defs::{ApplyConfig, ApplyConfigApi, ApplyNewGoals};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, MVarId};
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;

static NAME_APPLY: LeanStatic<Name> = LeanStatic::new();
static NAME_SPLIT_AND: LeanStatic<Name> = LeanStatic::new();
static NAME_EXFALSO: LeanStatic<Name> = LeanStatic::new();
static NAME_AND: LeanStatic<Name> = LeanStatic::new();
static NAME_AND_INTRO: LeanStatic<Name> = LeanStatic::new();
static NAME_FALSE: LeanStatic<Name> = LeanStatic::new();
static NAME_FALSE_ELIM: LeanStatic<Name> = LeanStatic::new();
static NAME_H: LeanStatic<Name> = LeanStatic::new();
static NAME_IFF_OF_EQ: LeanStatic<Name> = LeanStatic::new();
static NAME_PROPEXT: LeanStatic<Name> = LeanStatic::new();
static NAME_PROOF_IRREL_HEQ: LeanStatic<Name> = LeanStatic::new();
static NAME_PROOF_IRREL_HEQ_TACTIC: LeanStatic<Name> = LeanStatic::new();
static NAME_SUBSINGLETON_ELIM: LeanStatic<Name> = LeanStatic::new();
static NAME_SUBSINGLETON_ELIM_TACTIC: LeanStatic<Name> = LeanStatic::new();
static MSG_FAILED_TO_ASSIGN: LeanStatic<MessageData> = LeanStatic::new();
static MSG_NOT_INDUCTIVE: LeanStatic<MessageData> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_APPLY.set(names::simple("apply"));
    NAME_SPLIT_AND.set(names::simple("splitAnd"));
    NAME_EXFALSO.set(names::simple("exfalso"));
    NAME_AND.set(names::simple("And"));
    NAME_AND_INTRO.set(dotted(&["And", "intro"]));
    NAME_FALSE.set(names::simple("False"));
    NAME_FALSE_ELIM.set(dotted(&["False", "elim"]));
    NAME_H.set(names::simple("h"));
    NAME_IFF_OF_EQ.set(names::simple("iff_of_eq"));
    NAME_PROPEXT.set(names::simple("propext"));
    NAME_PROOF_IRREL_HEQ.set(names::simple("proof_irrel_heq"));
    NAME_PROOF_IRREL_HEQ_TACTIC.set(names::simple("proofIrrelHeq"));
    NAME_SUBSINGLETON_ELIM.set(dotted(&["Subsingleton", "elim"]));
    NAME_SUBSINGLETON_ELIM_TACTIC.set(names::simple("subsingletonElim"));
    MSG_FAILED_TO_ASSIGN.set(calls::string_to_message_data(
        "failed to assign synthesized instance",
    ));
    MSG_NOT_INDUCTIVE.set(calls::string_to_message_data(
        "target is not an inductive datatype",
    ));
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a metavariable"),
    }
}

fn is_mvar(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Mvar { .. })
}

/// `getExpectedNumArgsAux e`: the arguments `e`'s type takes, and whether its result is headed by
/// a metavariable (`withDefault <| forallTelescopeReducing e ...`).
pub fn get_expected_num_args_aux(m: &mut MetaM<'_>, e: Expr) -> MetaResult<(usize, bool)> {
    m.with_transparency(TransparencyMode::Default, |m| {
        m.forall_telescope_reducing(e, false, false, |_, xs, body| {
            Ok((xs.len(), is_mvar(&app_fn_args(&body).0)))
        })
    })
}

/// `getExpectedNumArgs e`.
pub fn get_expected_num_args(m: &mut MetaM<'_>, e: Expr) -> MetaResult<usize> {
    Ok(get_expected_num_args_aux(m, e)?.0)
}

/// `synthAppInstances tacticName mvarId mvarsNew binderInfos synthAssignedInstances
/// allowSynthFailures`: synthesizes the instance-implicit new metavariables, retrying those that
/// failed while others made progress (an instance may need another's output parameters).
pub fn synth_app_instances(
    m: &mut MetaM<'_>,
    tactic_name: &Name,
    mvar_id: &MVarId,
    mvars_new: &[Expr],
    binder_infos: &[BinderInfo],
    synth_assigned_instances: bool,
    allow_synth_failures: bool,
) -> MetaResult<()> {
    let mut todo = Vec::new();
    for (mvar, bi) in mvars_new.iter().zip(binder_infos) {
        if *bi == BinderInfo::InstImplicit
            && (synth_assigned_instances || m.get_expr_mvar_assignment(&mvar_id_of(mvar)).is_none())
        {
            todo.push(mvar.clone());
        }
    }
    while !todo.is_empty() {
        todo = synth_step(m, tactic_name, mvar_id, &todo, allow_synth_failures)?;
    }
    Ok(())
}

/// `synthAppInstances.step mvars`: the metavariables to try again.
fn synth_step(
    m: &mut MetaM<'_>,
    tactic_name: &Name,
    mvar_id: &MVarId,
    mvars: &[Expr],
    allow_synth_failures: bool,
) -> MetaResult<Vec<Expr>> {
    // The first failure of this step, and whether an instance was found after it.
    let mut ex = None;
    let mut progress_after_ex = false;
    let mut postponed: Vec<Expr> = Vec::new();
    for mvar in mvars {
        let ty = m.infer_type(mvar.clone())?;
        let had_postponed = !postponed.is_empty();
        let val = lean_obj::except::try_catch(
            m,
            |m| calls::synth_instance(m, ty).map(Some),
            |_, e| {
                ex = Some(e);
                postponed.push(mvar.clone());
                Ok(None)
            },
        )?;
        if let Some(val) = val {
            if had_postponed {
                progress_after_ex = true;
            }
            if !m.is_def_eq(mvar.clone(), val)? && !allow_synth_failures {
                // No point in trying again for this kind of failure.
                return throw_tactic_ex(m, tactic_name, mvar_id, Some(MSG_FAILED_TO_ASSIGN.get()));
            }
        }
    }
    match ex {
        Some(_) if progress_after_ex => Ok(postponed),
        Some(_) if allow_synth_failures => Ok(Vec::new()),
        Some(e) => Err(e),
        None => Ok(Vec::new()),
    }
}

/// `appendParentTag mvarId newMVars binderInfos`: a single new goal inherits the parent's tag;
/// several get it as a prefix (assigned and instance-implicit ones excepted).
pub fn append_parent_tag(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    new_mvars: &[Expr],
    binder_infos: &[BinderInfo],
) -> MetaResult<()> {
    let parent = get_tag(m, mvar_id)?;
    if new_mvars.len() == 1 {
        set_tag(m, &mvar_id_of(&new_mvars[0]), parent);
        return Ok(());
    }
    if matches!(
        parent.view(),
        lean_types::init::prelude::NameView::Anonymous
    ) {
        return Ok(());
    }
    for (i, mvar) in new_mvars.iter().enumerate() {
        let id = mvar_id_of(mvar);
        if m.get_expr_mvar_assignment(&id).is_some() {
            continue;
        }
        if binder_infos[i] == BinderInfo::InstImplicit {
            continue;
        }
        let curr = get_tag(m, &id)?;
        set_tag(m, &id, append_tag(&parent, &curr));
    }
    Ok(())
}

/// `postprocessAppMVars tacticName mvarId newMVars binderInfos synthAssignedInstances
/// allowSynthFailures`.
pub fn postprocess_app_mvars(
    m: &mut MetaM<'_>,
    tactic_name: &Name,
    mvar_id: &MVarId,
    new_mvars: &[Expr],
    binder_infos: &[BinderInfo],
    synth_assigned_instances: bool,
    allow_synth_failures: bool,
) -> MetaResult<()> {
    synth_app_instances(
        m,
        tactic_name,
        mvar_id,
        new_mvars,
        binder_infos,
        synth_assigned_instances,
        allow_synth_failures,
    )
}

/// Whether the metavariable `id` occurs in `e` (`e.findMVar? (· == id)`).
fn occurs_mvar(e: &Expr, id: &MVarId) -> bool {
    if !e.has_expr_mvar() {
        return false;
    }
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id == id,
        ExprView::App { r#fn, arg } => occurs_mvar(r#fn, id) || occurs_mvar(arg, id),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => occurs_mvar(binder_type, id) || occurs_mvar(body, id),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => occurs_mvar(r#type, id) || occurs_mvar(value, id) || occurs_mvar(body, id),
        ExprView::Mdata { expr, .. } => occurs_mvar(expr, id),
        ExprView::Proj { r#struct, .. } => occurs_mvar(r#struct, id),
        _ => false,
    }
}

/// `dependsOnOthers mvar otherMVars`: whether another metavariable's type mentions `mvar`.
fn depends_on_others(m: &mut MetaM<'_>, mvar: &Expr, others: &[Expr]) -> MetaResult<bool> {
    let id = mvar_id_of(mvar);
    for other in others {
        if calls::expr_eqv(mvar, other) {
            continue;
        }
        let ty = m.infer_type(other.clone())?;
        if occurs_mvar(&ty, &id) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `partitionDependentMVars mvars`: (independent, dependent).
fn partition_dependent_mvars(
    m: &mut MetaM<'_>,
    mvars: &[Expr],
) -> MetaResult<(Vec<MVarId>, Vec<MVarId>)> {
    let (mut non_deps, mut deps) = (Vec::new(), Vec::new());
    for mvar in mvars {
        if depends_on_others(m, mvar, mvars)? {
            deps.push(mvar_id_of(mvar));
        } else {
            non_deps.push(mvar_id_of(mvar));
        }
    }
    Ok((non_deps, deps))
}

/// `reorderGoals mvars newGoals`.
fn reorder_goals(
    m: &mut MetaM<'_>,
    mvars: &[Expr],
    new_goals: ApplyNewGoals,
) -> MetaResult<Vec<MVarId>> {
    match new_goals {
        ApplyNewGoals::NonDependentFirst => {
            let (mut non_deps, deps) = partition_dependent_mvars(m, mvars)?;
            non_deps.extend(deps);
            Ok(non_deps)
        }
        ApplyNewGoals::NonDependentOnly => Ok(partition_dependent_mvars(m, mvars)?.0),
        ApplyNewGoals::All => Ok(mvars.iter().map(mvar_id_of).collect()),
    }
}

/// `mvarId.apply e cfg term?`: closes the goal with `e` applied to as many new metavariables as
/// make its type unify with the target; the new goals.
pub fn apply(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    e: Expr,
    cfg: &ApplyConfig,
    term: Option<MessageData>,
) -> MetaResult<List<MVarId>> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_APPLY.get())?;
        let target = get_type(m, mvar_id)?;
        let e_type = m.infer_type(e.clone())?;
        let (num_args, has_mvar_head) = get_expected_num_args_aux(m, e_type.clone())?;
        // `apply` adds `_`s to `e`; without a metavariable head, every count from
        // `numArgs - targetTypeNumArgs` up is tried.
        let lower = if has_mvar_head {
            num_args
        } else {
            num_args.saturating_sub(get_expected_num_args(m, target.clone())?)
        };
        let upper = num_args + 1;
        let mut found = None;
        for i in lower..upper {
            let s = m.save_state()?;
            let (new_mvars, binder_infos, ty) =
                calls::forall_meta_telescope_reducing(m, e_type.clone(), Some(i))?;
            if is_def_eq_apply(m, cfg.approx(), ty, target.clone())? {
                found = Some((new_mvars, binder_infos));
                break;
            }
            m.restore(&s)?;
        }
        let Some((new_mvars, binder_infos)) = found else {
            let conclusion = if lower == 0 {
                None
            } else {
                Some(calls::forall_meta_telescope_reducing(m, e_type.clone(), Some(lower))?.2)
            };
            // `throw_apply_error` renders under `approx`'s configuration from v4.36 only
            // (`if_else_ge_4_36!` there); v4.35's parenthesized ranges above change nothing (no
            // `if_else_ge_4_35!`).
            return throw_apply_error(m, mvar_id, e_type, conclusion, target, term, cfg.approx());
        };
        postprocess_app_mvars(
            m,
            NAME_APPLY.get(),
            mvar_id,
            &new_mvars,
            &binder_infos,
            cfg.synth_assigned_instances(),
            cfg.allow_synth_failures(),
        )?;
        let e = m.instantiate_mvars(e);
        calls::assign(m, mvar_id, mk_app_n(e.clone(), new_mvars.clone()));
        let mut kept_mvars = Vec::new();
        for mvar in &new_mvars {
            if m.get_expr_mvar_assignment(&mvar_id_of(mvar)).is_none() {
                kept_mvars.push(mvar.clone());
            }
        }
        // `appendParentTag` indexes the unfiltered binder infos by the filtered position, as
        // Lean's does.
        append_parent_tag(m, mvar_id, &kept_mvars, &binder_infos)?;
        let others = calls::get_mvars_no_delayed(m, e)?;
        let new_ids = reorder_goals(m, &kept_mvars, cfg.new_goals())?;
        let mut result = new_ids.clone();
        result.extend(others.into_iter().filter(|id| !new_ids.contains(id)));
        for g in &result {
            head_beta_type(m, g)?;
        }
        Ok(List::from_vec(result))
    })
}

/// `mvar.applyConst c cfg`.
pub fn apply_const(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    c: &Name,
    cfg: &ApplyConfig,
) -> MetaResult<List<MVarId>> {
    let e = calls::mk_const_with_fresh_mvar_levels(m, c.clone())?;
    let term = m!("'", calls::message_data_of_const_name(c), "'");
    apply(m, mvar_id, e, cfg, Some(term))
}

/// `mvarId.applyN e n useApproxDefEq`: `e` applied to exactly `n` new metavariables.
pub fn apply_n(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    e: Expr,
    n: &Nat,
    use_approx_def_eq: bool,
) -> MetaResult<List<MVarId>> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_APPLY.get())?;
        let target = get_type(m, mvar_id)?;
        let e_type = m.infer_type(e.clone())?;
        let (mvars, _, e_type) = calls::forall_meta_bounded_telescope(m, e_type, n.clone())?;
        if n.to_small() != Some(mvars.len()) {
            let msg = m!(
                "Applied type takes fewer than ",
                n.to_string(),
                " arguments:\n",
                indent_expr(&e_type)
            );
            return throw_error(m, msg);
        }
        if !is_def_eq_apply(m, use_approx_def_eq, e_type.clone(), target.clone())? {
            let msg = m!(
                "Type mismatch: target is",
                indent_expr(&target),
                "\nbut applied expression has type",
                indent_expr(&e_type),
                "\nafter applying ",
                n.to_string(),
                " arguments."
            );
            return throw_error(m, msg);
        }
        calls::assign(m, mvar_id, calls::beta(e, &mvars));
        Ok(List::from_vec(mvars.iter().map(mvar_id_of).collect()))
    })
}

/// `type.isAppOfArity c n`.
fn is_app_of_arity(e: &Expr, c: &Name, n: usize) -> bool {
    let (f, args) = app_fn_args(e);
    args.len() == n
        && matches!(f.view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, c))
}

/// `mvarId.splitAndCore`: `And.intro` applied as far as possible; the remaining goals, tagged
/// `tag.h_1`, `tag.h_2`, ...
pub fn split_and_core(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<List<MVarId>> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_SPLIT_AND.get())?;
        let ty = get_type_prime(m, mvar_id)?;
        if !is_app_of_arity(&ty, NAME_AND.get(), 2) {
            return Ok(List::cons(mvar_id.clone(), List::nil()));
        }
        let tag = get_tag(m, mvar_id)?;
        let mut goals = Vec::new();
        let val = split_go(m, &tag, ty, &mut goals)?;
        calls::assign(m, mvar_id, val);
        Ok(List::from_vec(goals))
    })
}

fn split_go(m: &mut MetaM<'_>, tag: &Name, ty: Expr, goals: &mut Vec<MVarId>) -> MetaResult<Expr> {
    let ty = m.whnf(ty)?;
    if is_app_of_arity(&ty, NAME_AND.get(), 2) {
        let (_, args) = app_fn_args(&ty);
        let (p1, p2) = (args[0].clone(), args[1].clone());
        let a = split_go(m, tag, p1.clone(), goals)?;
        let b = split_go(m, tag, p2.clone(), goals)?;
        let c = Expr::r#const(NAME_AND_INTRO.get().clone(), List::nil());
        return Ok(mk_app_n(c, vec![p1, p2, a, b]));
    }
    let idx = goals.len() + 1;
    let name = calls::name_append(tag, &calls::name_append_index_after(NAME_H.get(), idx));
    let g = mk_fresh_expr_synthetic_opaque_mvar(m, ty, name)?;
    goals.push(mvar_id_of(&g));
    Ok(g)
}

/// `mvarId.splitAnd`.
pub fn split_and(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<List<MVarId>> {
    split_and_core(m, mvar_id)
}

/// `mvarId.exfalso`: the goal `False`.
pub fn exfalso(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_EXFALSO.get())?;
        let target = get_type(m, mvar_id)?;
        let target = m.instantiate_mvars(target);
        let u = calls::get_level(m, target.clone())?;
        let tag = get_tag(m, mvar_id)?;
        let fls = Expr::r#const(NAME_FALSE.get().clone(), List::nil());
        let g = mk_fresh_expr_synthetic_opaque_mvar(m, fls, tag)?;
        let elim = Expr::r#const(NAME_FALSE_ELIM.get().clone(), List::cons(u, List::nil()));
        calls::assign(m, mvar_id, mk_app_n(elim, vec![target, g.clone()]));
        Ok(mvar_id_of(&g))
    })
}

/// The constructors and universe levels of the inductive type at the head of `e`, if any
/// (`matchConstInduct e.getAppFn`).
pub fn match_const_induct(
    m: &mut MetaM<'_>,
    f: &Expr,
) -> Option<(Vec<Name>, List<lean_types::lean::level::Level>)> {
    let ExprView::Const { decl_name, us } = f.view() else {
        return None;
    };
    let ctors = calls::inductive_ctors(m, decl_name)?;
    Some((ctors, us.clone()))
}

/// `nthConstructor name idx expected? goal`: `apply` with the `idx`-th constructor of the
/// target's inductive type.
pub fn nth_constructor(
    m: &mut MetaM<'_>,
    name: &Name,
    idx: &Nat,
    expected: Option<&Nat>,
    goal: &MVarId,
) -> MetaResult<List<MVarId>> {
    m.with_mvar_context(goal, |m| {
        check_not_assigned(m, goal, name)?;
        let target = get_type_prime(m, goal)?;
        let Some((ctors, us)) = match_const_induct(m, &app_fn_args(&target).0) else {
            return throw_tactic_ex(m, name, goal, Some(MSG_NOT_INDUCTIVE.get()));
        };
        if let Some(e) = expected {
            if e.to_small() != Some(ctors.len()) {
                let msg = calls::string_to_message_data(&format!(
                    "{} tactic works for inductive types with exactly {e} constructors",
                    calls::name_to_string(name)
                ));
                return throw_tactic_ex(m, name, goal, Some(&msg));
            }
        }
        if let Some(i) = idx.to_small().filter(|i| *i < ctors.len()) {
            let c = Expr::r#const(ctors[i].clone(), us);
            apply(m, goal, c, &default_config(), None)
        } else {
            let msg = calls::string_to_message_data(&format!(
                "index {idx} out of bounds, only {} constructors",
                ctors.len()
            ));
            throw_tactic_ex(m, name, goal, Some(&msg))
        }
    })
}

/// `observing? x` in `MetaM`: `none`, and the state before, when `x` fails.
fn observing<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<Option<T>>,
) -> MetaResult<Option<T>> {
    let s = m.save_state()?;
    lean_obj::except::try_catch(m, x, |m, _| {
        m.restore(&s)?;
        Ok(None)
    })
}

/// `mvarId.iffOfEq`: `iff_of_eq` applied when it gives exactly one goal, else the goal unchanged.
pub fn iff_of_eq(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    let r = observing(m, |m| {
        let c = Expr::r#const(NAME_IFF_OF_EQ.get().clone(), List::nil());
        let gs = apply(m, mvar_id, c, &default_config(), None)?;
        single_or_failure(m, gs)
    })?;
    Ok(r.unwrap_or_else(|| mvar_id.clone()))
}

/// `let [g] ← gs | failure`: `failure` in `MetaM` throws (and `observing?` catches it).
fn single_or_failure(m: &mut MetaM<'_>, gs: List<MVarId>) -> MetaResult<Option<MVarId>> {
    let mut it = gs.iter();
    match (it.next(), it.next()) {
        (Some(g), None) => Ok(Some(g.clone())),
        _ => calls::failure(m),
    }
}

/// `mvarId.propext`: `propext` applied to an equality of propositions, else the goal unchanged.
pub fn propext(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    let r = observing(m, |m| {
        let tgt = m.with_reducible(|m| get_type_prime(m, mvar_id))?;
        let Some((_, x, _)) = calls::expr_eq_q(&tgt) else {
            return calls::failure(m);
        };
        if !calls::is_prop(m, x)? {
            return calls::failure(m);
        }
        let c = Expr::r#const(NAME_PROPEXT.get().clone(), List::nil());
        let gs = apply(m, mvar_id, c, &default_config(), None)?;
        single_or_failure(m, gs)
    })?;
    Ok(r.unwrap_or_else(|| mvar_id.clone()))
}

/// `mvarId.proofIrrelHeq`: whether `proof_irrel_heq` closed the goal (without assigning
/// metavariables: `mkAppM` works at a new depth).
pub fn proof_irrel_heq(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<bool> {
    m.with_mvar_context(mvar_id, |m| {
        let r = observing(m, |m| {
            check_not_assigned(m, mvar_id, NAME_PROOF_IRREL_HEQ_TACTIC.get())?;
            let tgt = m.with_reducible(|m| get_type_prime(m, mvar_id))?;
            let Some((_, lhs, _, rhs)) = calls::expr_heq_q(&tgt) else {
                return calls::failure(m);
            };
            let pf = calls::mk_app_m(m, NAME_PROOF_IRREL_HEQ.get(), &[lhs, rhs])?;
            calls::assign(m, mvar_id, pf);
            Ok(Some(true))
        })?;
        Ok(r.unwrap_or(false))
    })
}

/// `mvarId.subsingletonElim`: whether `Subsingleton.elim` closed the goal (without assigning
/// metavariables).
pub fn subsingleton_elim(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<bool> {
    m.with_mvar_context(mvar_id, |m| {
        let r = observing(m, |m| {
            check_not_assigned(m, mvar_id, NAME_SUBSINGLETON_ELIM_TACTIC.get())?;
            let tgt = m.with_reducible(|m| get_type_prime(m, mvar_id))?;
            let Some((_, lhs, rhs)) = calls::expr_eq_q(&tgt) else {
                return calls::failure(m);
            };
            let pf = calls::mk_app_m(m, NAME_SUBSINGLETON_ELIM.get(), &[lhs, rhs])?;
            calls::assign(m, mvar_id, pf);
            Ok(Some(true))
        })?;
        Ok(r.unwrap_or(false))
    })
}

/// `{} : ApplyConfig`: `newGoals := .nonDependentFirst`, `synthAssignedInstances := true`,
/// `allowSynthFailures := false`, `approx := true`.
pub fn default_config() -> ApplyConfig {
    ApplyConfig::mk(ApplyNewGoals::NonDependentFirst, true, false, true)
}

/// The generated entries' signatures (their `#[lean_export]` attributes): Lean's types in, Lean's
/// The configuration `approxDefEq` runs under: the current one with `foApprox`, `ctxApprox` and
/// `quasiPatternApprox` on.
fn approx_config(m: &MetaM<'_>) -> lean_types::lean::meta::basic::Config {
    use lean_types::lean::meta::basic::{ConfigApi as _, ConfigWithKeyApi as _, ContextApi as _};
    m.context()
        .keyed_config()
        .config()
        .clone()
        .with_fo_approx(true)
        .with_ctx_approx(true)
        .with_quasi_pattern_approx(true)
}

/// `isDefEqApply approx a b` (private): `isDefEqGuarded a b`, under `approxDefEq` when `approx`.
pub fn is_def_eq_apply(m: &mut MetaM<'_>, approx: bool, a: Expr, b: Expr) -> MetaResult<bool> {
    if approx {
        let cfg = approx_config(m);
        crate::meta::imports::with_config(m, cfg, |m| {
            crate::meta::meta_basic::is_expr_def_eq_guarded(m, a, b)
        })
    } else {
        crate::meta::meta_basic::is_expr_def_eq_guarded(m, a, b)
    }
}

/// `throwApplyError mvarId eType conclusionType? targetType term? approx` (private): `apply`'s
/// failure, its message built lazily (`MessageData.ofLazyM`) under the configuration of the
/// failed unification.
pub fn throw_apply_error<T>(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    e_type: Expr,
    conclusion: Option<Expr>,
    target: Expr,
    term: Option<MessageData>,
    approx: bool,
) -> MetaResult<T> {
    use lean_obj::Value as _;
    use lean_types::lean::meta::basic::{ConfigWithKeyApi as _, ContextApi as _};
    let config = if approx {
        approx_config(m)
    } else {
        m.context().keyed_config().config().clone()
    };
    let es = lean_obj::LArray::from_vec(vec![e_type.clone(), target.clone()]);
    // The message is reported later, possibly on another thread: its captures are Lean values.
    let caps = vec![
        e_type.into_obj(),
        lean_types::Option::from_option(conclusion).into_obj(),
        target.into_obj(),
        lean_types::Option::from_option(term).into_obj(),
        config.into_obj(),
    ];
    let lazy = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        0,
        |m, caps, _| {
            let e_type = Expr::cast_ref(&caps[0]).clone();
            let conclusion = lean_types::Option::<Expr>::cast_ref(&caps[1])
                .get()
                .cloned();
            let target = Expr::cast_ref(&caps[2]).clone();
            let term = lean_types::Option::<MessageData>::cast_ref(&caps[3])
                .get()
                .cloned();
            let config = lean_types::lean::meta::basic::Config::cast_ref(&caps[4]).clone();
            let body = move |m: &mut MetaM<'_>| -> MetaResult<MessageData> {
                let term_msg = || {
                    term.clone()
                        .unwrap_or_else(|| crate::core::rt::message::of_str("the term"))
                };
                let conclusion_type = conclusion.clone().unwrap_or_else(|| e_type.clone());
                let note = if conclusion.is_some() {
                    crate::data::vocab::message::message_note(m!(
                        "The full type of ",
                        term_msg(),
                        " is",
                        indent_expr(&e_type)
                    ))
                } else {
                    m!("")
                };
                let (conclusion_type, target_type) =
                    crate::meta::check::add_pp_explicit_to_expose_diff(m, conclusion_type, target)?;
                let word = if conclusion.is_none() {
                    "type"
                } else {
                    "conclusion"
                };
                let unfold =
                    crate::meta::check::mk_unfold_axioms_note(m, &conclusion_type, &target_type)?;
                Ok(m!(
                    "could not unify the ",
                    word,
                    " of ",
                    term_msg(),
                    indent_expr(&conclusion_type),
                    "\nwith the goal",
                    indent_expr(&target_type),
                    note,
                    unfold
                ))
            };
            // v4.33-v4.35's `throwApplyError` has no `withConfig` around the message (and no
            // `approx`): it renders under the configuration it is reported with (spec 036).

            crate::meta::imports::with_config(m, config, body)
                .map(|msg: MessageData| msg.into_obj())
                .map_err(|e: lean_types::lean::exception::Exception| e.into_obj())
        },
    );
    let msg = crate::meta::basic_misc::exports::message_data_of_lazy_m(lazy.into_obj(), es);
    crate::meta::tactic_util::throw_tactic_ex(m, NAME_APPLY.get(), mvar_id, Some(&msg))
}

/// types out. Each builds the ports' closed terms first (the init hook is not wired yet).
pub mod exports {
    /// `reorderGoals mvars newGoals` (private; Mathlib's compiled code calls it).
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Apply.0.Lean.Meta.reorderGoals", boxed, repr(x1 = u8))]
    pub fn reorder_goals(
        m: &mut MetaM<'_>,
        mvars: lean_obj::LArray<Expr>,
        new_goals: ApplyNewGoals,
    ) -> MetaResult<lean_types::List<MVarId>> {
        let mvars: Vec<Expr> = mvars.iter().cloned().collect();
        Ok(lean_types::List::from_vec(super::reorder_goals(
            m, &mvars, new_goals,
        )?))
    }

    use super::*;
    use lean_obj::LArray;
    use lean_types::lean::expr::BinderInfo;
    use lean_types::{Boxed, BoxedApi, Option as LOption, Prod};

    /// `isDefEqApply approx a b` (private).
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Apply.0.Lean.Meta.isDefEqApply", boxed)]
    pub fn is_def_eq_apply(m: &mut MetaM<'_>, approx: bool, a: Expr, b: Expr) -> MetaResult<bool> {
        super::is_def_eq_apply(m, approx, a, b)
    }

    /// `throwApplyError mvarId eType conclusionType? targetType term? approx` (private; `α` erased).
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Apply.0.Lean.Meta.throwApplyError", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn throw_apply_error(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        e_type: Expr,
        conclusion: LOption<Expr>,
        target: Expr,
        term: LOption<MessageData>,
        approx: bool,
    ) -> MetaResult<lean_obj::Obj> {
        super::throw_apply_error(
            m,
            &mvar_id,
            e_type,
            conclusion.view().cloned(),
            target,
            term.view().cloned(),
            approx,
        )
    }

    fn infos(bis: &LArray<Boxed<BinderInfo>>) -> Vec<BinderInfo> {
        bis.iter().map(|b| b.view()).collect()
    }

    fn exprs(es: &LArray<Expr>) -> Vec<Expr> {
        es.iter().cloned().collect()
    }

    #[lean_obj::lean_export("Lean.Meta.getExpectedNumArgsAux", boxed)]
    pub fn get_expected_num_args_aux(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<Prod<Nat, Boxed<bool>>> {
        let (n, b) = super::get_expected_num_args_aux(m, e)?;
        Ok(Prod::new(Nat::small(n), Boxed::new(b)))
    }

    #[lean_obj::lean_export("Lean.Meta.getExpectedNumArgs", boxed)]
    pub fn get_expected_num_args(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Nat> {
        Ok(Nat::small(super::get_expected_num_args(m, e)?))
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.synthAppInstances", boxed)]
    pub fn synth_app_instances(
        m: &mut MetaM<'_>,
        tactic_name: Name,
        mvar_id: MVarId,
        mvars_new: &LArray<Expr>,
        binder_infos: LArray<Boxed<BinderInfo>>,
        synth_assigned_instances: bool,
        allow_synth_failures: bool,
    ) -> MetaResult<()> {
        super::synth_app_instances(
            m,
            &tactic_name,
            &mvar_id,
            &exprs(mvars_new),
            &infos(&binder_infos),
            synth_assigned_instances,
            allow_synth_failures,
        )
    }

    #[lean_obj::lean_export("Lean.Meta.appendParentTag", boxed)]
    pub fn append_parent_tag(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        new_mvars: &LArray<Expr>,
        binder_infos: &LArray<Boxed<BinderInfo>>,
    ) -> MetaResult<()> {
        super::append_parent_tag(m, &mvar_id, &exprs(new_mvars), &infos(binder_infos))
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.postprocessAppMVars", boxed)]
    pub fn postprocess_app_mvars(
        m: &mut MetaM<'_>,
        tactic_name: Name,
        mvar_id: MVarId,
        new_mvars: &LArray<Expr>,
        binder_infos: LArray<Boxed<BinderInfo>>,
        synth_assigned_instances: bool,
        allow_synth_failures: bool,
    ) -> MetaResult<()> {
        super::postprocess_app_mvars(
            m,
            &tactic_name,
            &mvar_id,
            &exprs(new_mvars),
            &infos(&binder_infos),
            synth_assigned_instances,
            allow_synth_failures,
        )
    }

    #[lean_obj::lean_export("Lean.MVarId.apply", boxed)]
    pub fn apply(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        e: Expr,
        cfg: ApplyConfig,
        term: LOption<MessageData>,
    ) -> MetaResult<List<MVarId>> {
        super::apply(m, &mvar_id, e, &cfg, term.get().cloned())
    }

    #[lean_obj::lean_export("Lean.MVarId.applyConst", boxed)]
    pub fn apply_const(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        c: Name,
        cfg: ApplyConfig,
    ) -> MetaResult<List<MVarId>> {
        super::apply_const(m, &mvar_id, &c, &cfg)
    }

    #[lean_obj::lean_export("Lean.MVarId.applyN", boxed)]
    pub fn apply_n(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        e: Expr,
        n: Nat,
        use_approx_def_eq: bool,
    ) -> MetaResult<List<MVarId>> {
        super::apply_n(m, &mvar_id, e, &n, use_approx_def_eq)
    }

    #[lean_obj::lean_export("Lean.MVarId.splitAnd", boxed)]
    pub fn split_and(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<List<MVarId>> {
        split_and_core(m, mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.splitAndCore", boxed)]
    pub fn split_and_core(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<List<MVarId>> {
        super::split_and_core(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.exfalso", boxed)]
    pub fn exfalso(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<MVarId> {
        super::exfalso(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.nthConstructor", boxed)]
    pub fn nth_constructor(
        m: &mut MetaM<'_>,
        name: Name,
        idx: Nat,
        expected: LOption<Nat>,
        goal: MVarId,
    ) -> MetaResult<List<MVarId>> {
        super::nth_constructor(m, &name, &idx, expected.get(), &goal)
    }

    #[lean_obj::lean_export("Lean.MVarId.iffOfEq", boxed)]
    pub fn iff_of_eq(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<MVarId> {
        super::iff_of_eq(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.propext", boxed)]
    pub fn propext(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<MVarId> {
        super::propext(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.proofIrrelHeq", boxed)]
    pub fn proof_irrel_heq(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<bool> {
        super::proof_irrel_heq(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.subsingletonElim", boxed)]
    pub fn subsingleton_elim(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<bool> {
        super::subsingleton_elim(m, &mvar_id)
    }
}
