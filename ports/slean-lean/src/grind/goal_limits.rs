//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, the goal's limits and
//! bookkeeping: the instance, split and E-matching counters against their configured bounds, the
//! local-declaration cursor, the trace tag of the goal being worked on, and the queue of new raw
//! facts.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::core::rt::message::indent_expr;
use crate::grind::handles::{Res, config, grind_ctx, meta, throw_error, trace};
use crate::grind::meta_calls::{infer_type, is_def_eq};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::name;
use lean_obj::Nat;
use lean_types::List;
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::types::{
    EMatchDiagSource, Goal, NewRawFact, SplitSource,
};
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;

name! {
    CLS_GRIND = "grind",
}

/// `getNumTheoremInstances`.
#[lean_obj::lean_export("Lean.Meta.Grind.getNumTheoremInstances", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_num_theorem_instances(g: &mut GoalM<'_>) -> Res<Nat> {
    Ok(g.with_state(|goal| goal.to_goal_state().ematch().num_instances().clone()))
}

/// `checkMaxInstancesExceeded`.
#[lean_obj::lean_export("Lean.Meta.Grind.checkMaxInstancesExceeded", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn check_max_instances_exceeded(g: &mut GoalM<'_>) -> Res<bool> {
    let n = get_num_theorem_instances(g)?;
    Ok(n >= *config(g).instances())
}

/// `checkMaxCaseSplit`: `true` if the maximum number of branches has been reached.
#[lean_obj::lean_export("Lean.Meta.Grind.checkMaxCaseSplit", boxed, red_arg(x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn check_max_case_split(g: &mut GoalM<'_>) -> Res<bool> {
    use lean_types::lean::meta::tactic::grind::types::GrindStateApi as _;
    let n = g
        .inner_mut()
        .inner_mut()
        .with_state(|s| s.num_branches().clone());
    Ok(n >= *config(g).branches())
}

/// `checkMaxEmatchExceeded`.
#[lean_obj::lean_export("Lean.Meta.Grind.checkMaxEmatchExceeded", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn check_max_ematch_exceeded(g: &mut GoalM<'_>) -> Res<bool> {
    let n = g.with_state(|goal| goal.to_goal_state().ematch().num().clone());
    Ok(n >= *config(g).ematch())
}

fn lctx_size(m: &mut MetaM<'_>, goal: &Goal) -> Res<Nat> {
    let decl = crate::meta::meta_basic::exports::mvar_id_get_decl(m, goal.mvar_id().clone())?;
    Ok(Nat::small(slean_rt::containers::PersistentArrayExt::size(
        decl.lctx().decls(),
    )))
}

/// `Goal.setNextDeclToEnd g`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.setNextDeclToEnd", boxed)]
pub fn goal_set_next_decl_to_end(m: &mut MetaM<'_>, g: Goal) -> Res<Goal> {
    let n = lctx_size(m, &g)?;
    let gs = g.to_goal_state().clone().with_next_decl_idx(n);
    Ok(g.with_to_goal_state(gs))
}

/// `setNextDeclToEnd`.
#[lean_obj::lean_export("Lean.Meta.Grind.setNextDeclToEnd", boxed, red_arg(x0 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn set_next_decl_to_end(g: &mut GoalM<'_>) -> Res<()> {
    let goal = crate::grind::handles::get_goal(g);
    let n = lctx_size(meta(g), &goal)?;
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        gsm.update(|gs| {
            let gs = gs.with_next_decl_idx(n);
            gs
        })
    });
    Ok(())
}

/// `Goal.hasPendingLocalDecls g`.
pub fn goal_has_pending_local_decls(m: &mut MetaM<'_>, g: &Goal) -> Res<bool> {
    let n = lctx_size(m, g)?;
    Ok(*g.to_goal_state().next_decl_idx() < n)
}

/// `updateLastTag`: a `working on goal` trace when the goal being worked on changes.
#[lean_obj::lean_export("Lean.Meta.Grind.updateLastTag", boxed)]
pub fn update_last_tag(g: &mut GoalM<'_>) -> Res<()> {
    if !crate::grind::handles::is_tracing_enabled(g, CLS_GRIND.get()) {
        return Ok(());
    }
    let goal = crate::grind::handles::get_goal(g);
    let tag = crate::meta::tactic_util::exports::get_tag(meta(g), goal.mvar_id().clone())?;
    let last = crate::grind::handles::grind(g)
        .inner_mut()
        .state()
        .last_tag()
        .clone();
    if tag != last {
        let t = tag.clone();
        trace(g, CLS_GRIND.get(), |_| {
            Ok(m!(
                "working on goal `",
                crate::core::rt::message::of_name(&t),
                "`"
            ))
        })?;
        crate::grind::handles::grind(g)
            .inner_mut()
            .state()
            .update(|s| s.with_last_tag(tag));
    }
    Ok(())
}

/// `addNewRawFact proof prop generation splitSource ematchDiagSource`: the fact queued (its type
/// checked in debug mode).
#[lean_obj::lean_export("Lean.Meta.Grind.addNewRawFact", boxed, red_arg(x0, x1, x2, x3, x4, x5 borrowed, x7 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, void), red_arg_boxed)]
pub fn add_new_raw_fact(
    g: &mut GoalM<'_>,
    proof: Expr,
    prop: Expr,
    generation: Nat,
    split_source: SplitSource,
    ematch_diag_source: EMatchDiagSource,
) -> Res<()> {
    if grind_ctx(g).debug() {
        let mode = if config(g).reducible() {
            TransparencyMode::Reducible
        } else {
            TransparencyMode::Default
        };
        let ok = meta(g).with_transparency(mode, |m| {
            let t = infer_type(m, proof.clone())?;
            is_def_eq(m, t, prop.clone())
        })?;
        if !ok {
            let t = infer_type(meta(g), proof.clone())?;
            return throw_error(
                g,
                m!(
                    "`grind` internal error, trying to assert",
                    indent_expr(&prop),
                    "\nwith proof",
                    indent_expr(&proof),
                    "\nwhich has type",
                    indent_expr(&t),
                    "\nwhich is not definitionally equal with `reducible` transparency setting"
                ),
            );
        }
    }
    let fact = NewRawFact::mk(proof, prop, generation, split_source, ematch_diag_source);
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        // `Std.Queue.enqueue v q`: `{ q with eList := v :: q.eList }`, the queue taken out of the
        // state so its update is in place.
        gsm.modify_struct(
            crate::grind::goal_types::gs_field::NEW_RAW_FACTS,
            |s: &lean_types::lean::meta::tactic::grind::types::GoalState| s.new_raw_facts(),
            |q| {
                let l = List::cons(fact, q.e_list().clone());
                q.with_e_list(l)
            },
        )
    });
    Ok(())
}

/// `Goal.hasPendingLocalDecls`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.hasPendingLocalDecls", boxed)]
pub fn entry_goal_has_pending_local_decls(m: &mut MetaM<'_>, g: Goal) -> Res<bool> {
    goal_has_pending_local_decls(m, &g)
}
