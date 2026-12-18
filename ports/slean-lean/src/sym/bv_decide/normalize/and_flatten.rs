//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/AndFlatten.lean` (Copyright
//! (c) 2025 Lean FRO, LLC, Apache 2.0; author Henrik Böving): the and-flattening pass of the
//! fixpoint pipeline, which splits a hypothesis `h : (x && y) = true` into `x = true` and
//! `y = true`, recursively, so that embedded constraint substitution sees finer constraints.
//!
//! The pass's helpers run in `StateRefT AndFlattenState MetaM` (lean-types' `AndFlattenM`).

use crate::meta::basic::MetaOps as _;
use crate::meta::expr_match::safe::app_args;
use crate::sym::bv_decide::normalize::basic;
use lean_obj::LArray;
use lean_obj::monad::{MonadHandle as _, StateLayer};
use lean_obj::statics::LeanLazy;
use lean_types::containers::ListView;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, FVarId, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::local_context::LocalDeclKind;
use lean_types::lean::meta::tactic::assert::Hypothesis;
use lean_types::lean::meta::tactic::bv_decide::normalize::and_flatten::{AndFlattenState, AndHyp};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::{AndFlattenM, PreProcessM};
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_rt::containers::HashSetExt as _;

type Res<T> = Result<T, Exception>;

crate::static_name! {
    N_EQ = "Eq";
    N_BOOL = "Bool";
    N_BOOL_AND = "Bool.and";
    N_BOOL_TRUE = "Bool.true";
    N_AND_LEFT = "Std.Tactic.BVDecide.Normalize.Bool.and_left";
    N_AND_RIGHT = "Std.Tactic.BVDecide.Normalize.Bool.and_right";
}

/// `mkConst ``Eq [1]`.
static EQ_1: LeanLazy<Expr> = LeanLazy::new(|| {
    Expr::r#const(
        N_EQ.get().clone(),
        List::from_vec(vec![Level::succ(Level::zero())]),
    )
});
/// `mkConst ``Bool`.
static BOOL: LeanLazy<Expr> = LeanLazy::new(|| Expr::r#const(N_BOOL.get().clone(), List::nil()));
/// `mkConst ``Bool.true`.
static BOOL_TRUE: LeanLazy<Expr> =
    LeanLazy::new(|| Expr::r#const(N_BOOL_TRUE.get().clone(), List::nil()));
/// `mkConst ``Std.Tactic.BVDecide.Normalize.Bool.and_left`.
static AND_LEFT: LeanLazy<Expr> =
    LeanLazy::new(|| Expr::r#const(N_AND_LEFT.get().clone(), List::nil()));
/// `mkConst ``Std.Tactic.BVDecide.Normalize.Bool.and_right`.
static AND_RIGHT: LeanLazy<Expr> =
    LeanLazy::new(|| Expr::r#const(N_AND_RIGHT.get().clone(), List::nil()));

/// `andFlatteningPass.run' goal`: the conjunctions in the hypotheses split; the new hypotheses
/// inherit the rewrite and AC-normal-form marks of the ones they come from, which are cleared.
pub fn and_flattening_pass_run(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<Option<MVarId>> {
    let init = AndFlattenState::mk(LArray::new(), LArray::new(), HashSet::empty());
    let (r, state) = StateLayer::run(init, basic::meta(m).reborrow(), |sl| {
        and_flattening_pass_process_goal(&mut sl.reborrow(), &goal)
    });
    r?;
    let hyps_to_delete = state.hyps_to_delete().clone();
    let hyps_to_add = state.hyps_to_add().clone();
    if hyps_to_add.is_empty() {
        return Ok(Some(goal));
    }
    let hyps: LArray<Hypothesis> =
        LArray::from_vec(hyps_to_add.iter().map(|h| h.hyp().clone()).collect());
    let r =
        crate::meta::meta_tactic::assert::exports::assert_hypotheses(basic::meta(m), goal, hyps)?;
    let (new_fvars, goal) = (r.fst().clone(), r.snd().clone());
    for (i, hyp) in hyps_to_add.iter().enumerate() {
        let orig = hyp.original();
        let new = match new_fvars.get(i) {
            Some(f) => f.clone(),
            None => crate::compiler_ir::array_get_bang_out_of_bounds(
                <FVarId as lean_types::derive::Inhabited>::default_value(),
            ),
        };
        if basic::check_rewritten(m, orig) {
            basic::rewrite_finished(m, new.clone());
        }
        if basic::check_ac_nf(m, orig) {
            basic::ac_nf_finished(m, new);
        }
    }
    // The hypotheses were collected in context order, as `tryClearMany` needs.
    let hyps_to_delete: Vec<FVarId> = hyps_to_delete.iter().cloned().collect();
    let goal =
        crate::meta::meta_tactic::clear::try_clear_many(basic::meta(m), &goal, &hyps_to_delete)?;
    Ok(Some(goal))
}

/// `goal.withContext x` in `StateRefT AndFlattenState MetaM`: `x` with the goal's local context
/// and local instances.
fn with_goal_context<R>(
    m: &mut AndFlattenM<'_>,
    goal: &MVarId,
    x: impl FnOnce(&mut AndFlattenM<'_>) -> Res<R>,
) -> Res<R> {
    let decl = m.inner_mut().get_mvar_decl(goal)?;
    let ctx = crate::core::rt::core_m::copy_of(m.inner().ctx())
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    x(&mut m.map_inner(|meta| meta.rebind(&ctx)))
}

/// `andFlatteningPass.processGoal goal`: every propositional hypothesis of the goal processed.
pub fn and_flattening_pass_process_goal(m: &mut AndFlattenM<'_>, goal: &MVarId) -> Res<()> {
    with_goal_context(m, goal, and_flattening_pass_process_goal_lam_0)
}

/// `andFlatteningPass.processGoal`'s body in the goal's context (`_lam_0`).
fn and_flattening_pass_process_goal_lam_0(m: &mut AndFlattenM<'_>) -> Res<()> {
    let hyps = crate::meta::tactic_util::get_prop_hyps(m.inner_mut())?;
    for fvar in hyps {
        and_flattening_pass_process_fvar(m, fvar)?;
    }
    Ok(())
}

/// `andFlatteningPass.processFVar fvar`: a hypothesis whose type was seen is deleted; a
/// conjunction is deleted and split.
pub fn and_flattening_pass_process_fvar(m: &mut AndFlattenM<'_>, fvar: FVarId) -> Res<()> {
    let ty = crate::meta::meta_basic::exports::fvar_id_get_type(m.inner_mut(), fvar.clone())?;
    if m.with_state(|s| s.cache().contains(&ty)) {
        m.state()
            .update(|s| s.update_hyps_to_delete(|a| a.push(fvar)));
        return Ok(());
    }
    let user_name =
        crate::data::vocab::local_context::user_name(&m.inner_mut().get_fvar_decl(&fvar)?);
    let hyp = AndHyp::mk(
        Hypothesis::mk(
            user_name,
            ty,
            Expr::fvar(fvar.clone()),
            BinderInfo::Default,
            LocalDeclKind::Default,
        ),
        fvar.clone(),
    );
    let Some((lhs, rhs)) = and_flattening_pass_try_split(m, hyp)? else {
        return Ok(());
    };
    m.state()
        .update(|s| s.update_hyps_to_delete(|a| a.push(fvar.clone())));
    and_flattening_pass_split_ands(m, &fvar, List::cons(lhs, List::cons(rhs, List::nil())))
}

/// `andFlatteningPass.splitAnds fvar worklist`: each hypothesis of the worklist split again,
/// or recorded to be added.
pub fn and_flattening_pass_split_ands(
    m: &mut AndFlattenM<'_>,
    _fvar: &FVarId,
    worklist: List<AndHyp>,
) -> Res<()> {
    let mut worklist = worklist;
    loop {
        let (hyp, rest) = match worklist.view() {
            ListView::Nil => return Ok(()),
            ListView::Cons { head, tail } => (head.clone(), tail.clone()),
        };
        worklist = match and_flattening_pass_try_split(m, hyp.clone())? {
            Some((left, right)) => List::cons(left, List::cons(right, rest)),
            None => {
                m.state().update(|s| s.update_hyps_to_add(|a| a.push(hyp)));
                rest
            }
        };
    }
}

/// `andFlatteningPass.trySplit`'s `mkEqTrue lhs` (`trySplit._redArg._lam_0`): `lhs = true`.
fn and_flattening_pass_try_split_mk_eq_true(lhs: Expr) -> Expr {
    crate::data::vocab::expr::mk_app3(
        EQ_1.get().clone(),
        BOOL.get().clone(),
        lhs,
        BOOL_TRUE.get().clone(),
    )
}

/// `andFlatteningPass.trySplit hyp`: `hyp : (lhs && rhs) = true` split into `lhs = true` and
/// `rhs = true` (proved by `Bool.and_left` and `Bool.and_right`); `none` for any other
/// hypothesis, and for a type already seen (each type is looked at once).
pub fn and_flattening_pass_try_split(
    m: &mut AndFlattenM<'_>,
    hyp: AndHyp,
) -> Res<Option<(AndHyp, AndHyp)>> {
    let typ = hyp.hyp().r#type().clone();
    if m.with_state(|s| s.cache().contains(&typ)) {
        return Ok(None);
    }
    m.state()
        .update(|s| s.update_cache(|c| c.insert(typ.clone())));
    let Some(eq) = app_args(&typ, N_EQ.get(), 3) else {
        return Ok(None);
    };
    let Some(and) = app_args(&eq[1], N_BOOL_AND.get(), 2) else {
        return Ok(None);
    };
    if app_args(&eq[2], N_BOOL_TRUE.get(), 0).is_none() {
        return Ok(None);
    }
    let (lhs, rhs) = (and[0].clone(), and[1].clone());
    let user_name = hyp.hyp().user_name().clone();
    let value = hyp.hyp().value().clone();
    let left_hyp = Hypothesis::mk(
        user_name.clone(),
        and_flattening_pass_try_split_mk_eq_true(lhs.clone()),
        crate::data::vocab::expr::mk_app3(
            AND_LEFT.get().clone(),
            lhs.clone(),
            rhs.clone(),
            value.clone(),
        ),
        BinderInfo::Default,
        LocalDeclKind::Default,
    );
    let right_hyp = Hypothesis::mk(
        user_name,
        and_flattening_pass_try_split_mk_eq_true(rhs.clone()),
        crate::data::vocab::expr::mk_app3(AND_RIGHT.get().clone(), lhs, rhs, value),
        BinderInfo::Default,
        LocalDeclKind::Default,
    );
    let original = hyp.original().clone();
    Ok(Some((
        AndHyp::mk(left_hyp, original.clone()),
        AndHyp::mk(right_hyp, original),
    )))
}

// ---- C entries (the compiled signatures' argument forms)

/// `andFlatteningPass._lam_0 goal`: the pass's `run'`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.andFlatteningPass._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_and_flattening_pass_lam_0(
    m: &mut PreProcessM<'_>,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(and_flattening_pass_run(
        m, goal,
    )?))
}

/// `andFlatteningPass.processGoal goal`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.AndFlatten.0.Lean.Meta.Tactic.BVDecide.Normalize.andFlatteningPass.processGoal",
    boxed
)]
pub fn entry_and_flattening_pass_process_goal(m: &mut AndFlattenM<'_>, goal: MVarId) -> Res<()> {
    and_flattening_pass_process_goal(m, &goal)
}

/// `andFlatteningPass.processGoal._lam_0`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.AndFlatten.0.Lean.Meta.Tactic.BVDecide.Normalize.andFlatteningPass.processGoal._lam_0",
    via = "StateRefT _private.Lean.Meta.Tactic.BVDecide.Normalize.AndFlatten.0.Lean.Meta.Tactic.BVDecide.Normalize.AndFlattenState Lean.Meta.MetaM",
    boxed
)]
pub fn entry_and_flattening_pass_process_goal_lam_0(m: &mut AndFlattenM<'_>) -> Res<()> {
    and_flattening_pass_process_goal_lam_0(m)
}

/// `andFlatteningPass.processFVar fvar`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.AndFlatten.0.Lean.Meta.Tactic.BVDecide.Normalize.andFlatteningPass.processFVar",
    boxed,
    red_arg(x0, x1 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, void),
    red_arg_boxed
)]
pub fn entry_and_flattening_pass_process_fvar(m: &mut AndFlattenM<'_>, fvar: FVarId) -> Res<()> {
    and_flattening_pass_process_fvar(m, fvar)
}

/// `andFlatteningPass.splitAnds fvar worklist`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.AndFlatten.0.Lean.Meta.Tactic.BVDecide.Normalize.andFlatteningPass.splitAnds",
    boxed,
    red_arg(x1, x2 borrowed, void),
    red_arg_boxed
)]
pub fn entry_and_flattening_pass_split_ands(
    m: &mut AndFlattenM<'_>,
    fvar: &FVarId,
    worklist: List<AndHyp>,
) -> Res<()> {
    and_flattening_pass_split_ands(m, fvar, worklist)
}

/// `andFlatteningPass.trySplit hyp`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.AndFlatten.0.Lean.Meta.Tactic.BVDecide.Normalize.andFlatteningPass.trySplit",
    boxed,
    red_arg(x0, x1 borrowed, void),
    red_arg_boxed
)]
pub fn entry_and_flattening_pass_try_split(
    m: &mut AndFlattenM<'_>,
    hyp: AndHyp,
) -> Res<lean_types::Option<Prod<AndHyp, AndHyp>>> {
    let r = and_flattening_pass_try_split(m, hyp)?;
    Ok(lean_types::Option::from_option(
        r.map(|(l, r)| Prod::new(l, r)),
    ))
}

/// `andFlatteningPass.trySplit._redArg._lam_0 lhs`: `mkEqTrue lhs`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.AndFlatten.0.Lean.Meta.Tactic.BVDecide.Normalize.andFlatteningPass.trySplit._redArg._lam_0"
)]
pub fn entry_and_flattening_pass_try_split_lam_0(lhs: Expr) -> Expr {
    and_flattening_pass_try_split_mk_eq_true(lhs)
}

lean_obj::import! {
    /// `andFlatteningPass._lam_0`, the pass's `run'`.
    pap fn and_flattening_pass_run_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_andFlatteningPass___lam__0___boxed" / 8;
}

/// `andFlatteningPass`: `{ name := `andFlattening, run' }`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.andFlatteningPass",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.AndFlatten"
)]
pub fn and_flattening_pass() -> Pass {
    basic::mk_pass("andFlattening", and_flattening_pass_run_pap())
}
