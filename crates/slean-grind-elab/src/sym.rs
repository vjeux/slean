//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Sym.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the `sym =>` mode's `intro`/`intros` cores, the backward-rule
//! cache, `internalize`, `internalize_all`, `by_contra` and the default `Sym.simp` discharger's
//! configuration.
//!
//! Stay Lean's: the evaluators matching `intro`/`intros`/`apply`/`simp` quotation patterns, the
//! term-elaborating backward rule, the simproc and discharger elaboration and `evalSymSimp`.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::basic::{ensure_sym, get_main_goal, lift_grind_m, lift_sym_m, replace_main_goal};
use crate::runtime::{Res, core_ctx, get, meta, modify, throw_error};
use lean_containers::PersistentHashMapExt;
use lean_obj::{Nat, Obj, Value};
use lean_types::List;
use lean_types::init::grind::config::{Config, ConfigApi};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::ContextApi as CoreContextApi;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::elab::tactic::grind::basic::{CacheApi, StateApi};
use lean_types::lean::meta::sym::apply::BackwardRule;
use lean_types::lean::meta::sym::grind::{IntrosResult, IntrosResultView};
use lean_types::lean::meta::tactic::grind::types::{ContextApi as GrindContextApi, Goal, GoalApi};
use lean_types::lean::metavar_context::MetavarDeclApi;
use lean_types::monad::{GrindM, GrindTacticM};
use lean_types::prelude::*;
use slean_core::m;
use slean_meta::basic::MetaOps;
use slean_sym::name;
use slean_tactic::syntax::{arg, get_id, is_ident, num_args};

name! {
    TACTIC_HYGIENIC = "tactic.hygienic",
    H = "h",
}

/// `tactic.hygienic.get (← getOptions)` (default `true`).
fn hygienic(t: &GrindTacticM<'_>) -> bool {
    slean_core::rt::options::get_bool(core_ctx(t).to_cold().options(), TACTIC_HYGIENIC.get(), true)
}

/// The goal of an `IntrosResult`, or `msg` thrown.
fn intro_goal(t: &mut GrindTacticM<'_>, r: IntrosResult, msg: &'static str) -> Res<Goal> {
    match r.view() {
        IntrosResultView::Goal { goal, .. } => Ok(goal.clone()),
        IntrosResultView::Failed => throw_error(t, m!(msg)),
    }
}

/// `evalIntroCore internalize ids`: one binder (or one per identifier, `_` getting a fresh
/// name) introduced on the main goal, then the goal internalized when asked.
pub fn eval_intro_core(t: &mut GrindTacticM<'_>, internalize: bool, ids: &[Syntax]) -> Res<()> {
    ensure_sym(t)?;
    let hyg = hygienic(t);
    let goal = get_main_goal(t)?;
    let goal = if ids.is_empty() {
        let r = lift_sym_m(t, move |s| {
            lean_calls::lean::meta::sym::grind::intro_n(s, goal, Nat::small(1), hyg)
        })?;
        intro_goal(t, r, "`intro` failed, no binders to introduce")?
    } else {
        let mut names = Vec::with_capacity(ids.len());
        for id in ids {
            // `binderIdent := ident <|> hole`.
            let x = arg(id, 0);
            if is_ident(&x) {
                names.push(get_id(&x));
            } else {
                names.push(
                    lean_calls::lean::meta::tactic::intro::mk_fresh_binder_name_for_tactic(
                        meta(t),
                        H.get().clone(),
                    )?,
                );
            }
        }
        let names = lean_obj::LArray::from_vec(names);
        let r = lift_sym_m(t, move |s| {
            lean_calls::lean::meta::sym::grind::intros(s, goal, names, hyg)
        })?;
        intro_goal(t, r, "`intro` failed")?
    };
    let goal = if internalize {
        lift_grind_m(t, move |g| {
            lean_calls::lean::meta::sym::grind::internalize_all(g, goal)
        })?
    } else {
        goal
    };
    replace_main_goal(t, List::cons(goal, List::nil()))
}

/// The export of `evalIntroCore` (`ids`, a `TSyntaxArray`, as the compiled array object).
pub fn entry_eval_intro_core(t: &mut GrindTacticM<'_>, internalize: bool, ids: Obj) -> Res<()> {
    let ids = lean_obj::LArray::<Syntax>::from_obj(ids);
    let ids: Vec<Syntax> = ids.iter().cloned().collect();
    eval_intro_core(t, internalize, &ids)
}

/// `evalIntrosCore internalize`: every binder introduced, then the goal internalized when asked.
pub fn eval_intros_core(t: &mut GrindTacticM<'_>, internalize: bool) -> Res<()> {
    ensure_sym(t)?;
    let hyg = hygienic(t);
    let goal = get_main_goal(t)?;
    let r = lift_sym_m(t, move |s| {
        lean_calls::lean::meta::sym::grind::intros(s, goal, lean_obj::LArray::new(), hyg)
    })?;
    match r.view() {
        IntrosResultView::Goal { goal, .. } => {
            let goal = goal.clone();
            let goal = if internalize {
                lift_grind_m(t, move |g| {
                    lean_calls::lean::meta::sym::grind::internalize_all(g, goal)
                })?
            } else {
                goal
            };
            replace_main_goal(t, List::cons(goal, List::nil()))
        }
        IntrosResultView::Failed => throw_error(t, m!("`intros` failed")),
    }
}

/// `getOrCreateBackwardRule declName`: the declaration's backward rule, cached by name.
pub fn get_or_create_backward_rule(t: &mut GrindTacticM<'_>, decl_name: Name) -> Res<BackwardRule> {
    let cache = get(t).cache().clone();
    let by_name =
        PersistentHashMap::<Name, BackwardRule>::cast_ref(cache.backward_rule_name()).clone();
    if let Some(rule) = by_name.find(&decl_name) {
        return Ok(rule.clone());
    }
    let rule = lean_calls::lean::meta::sym::apply::mk_backward_rule_from_decl(
        meta(t),
        decl_name.clone(),
        &lean_types::Option::none(),
    )?;
    let r2 = rule.clone();
    modify(t, move |s| {
        let c = s.cache().clone();
        let m = PersistentHashMap::<Name, BackwardRule>::cast_ref(c.backward_rule_name())
            .clone()
            .insert(decl_name, r2);
        s.with_cache(c.with_backward_rule_name(m.into_obj()))
    });
    Ok(rule)
}

/// `evalSymInternalize`: the next `num` hypotheses (1 by default) internalized.
pub fn eval_sym_internalize(t: &mut GrindTacticM<'_>, stx: &Syntax) -> Res<()> {
    ensure_sym(t)?;
    let goal = get_main_goal(t)?;
    let opt = arg(stx, 1);
    let num = if num_args(&opt) == 0 {
        Nat::small(1)
    } else {
        lean_calls::init::meta::defs::to_nat(&arg(&opt, 0))
    };
    let goal = lift_grind_m(t, move |g| {
        lean_calls::lean::meta::sym::grind::internalize(g, goal, num)
    })?;
    replace_main_goal(t, List::cons(goal, List::nil()))
}

/// `evalSymInternalizeAll`.
pub fn eval_sym_internalize_all(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    ensure_sym(t)?;
    let goal = get_main_goal(t)?;
    let goal = lift_grind_m(t, move |g| {
        lean_calls::lean::meta::sym::grind::internalize_all(g, goal)
    })?;
    replace_main_goal(t, List::cons(goal, List::nil()))
}

/// `evalSymByContra`: `¬target` introduced (after `exfalso` when the target is not a
/// proposition) and internalized, the goal becoming `False`.
pub fn eval_sym_by_contra(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    ensure_sym(t)?;
    let goal = get_main_goal(t)?;
    let target = meta(t).get_mvar_decl(goal.mvar_id())?.r#type().clone();
    if lean_calls::lean::expr::is_false(target.clone()) {
        return throw_error(t, m!("`by_contra` failed, target is already `False`"));
    }
    let mvar_id = if lean_calls::lean::meta::infer_type::is_prop(meta(t), target)? {
        goal.mvar_id().clone()
    } else {
        lean_calls::lean::meta::tactic::apply::exfalso(meta(t), goal.mvar_id().clone())?
    };
    let Some(mvar_id) = lean_calls::lean::meta::tactic::grind::util::by_contra_q(meta(t), mvar_id)?
        .get()
        .cloned()
    else {
        return throw_error(t, m!("`by_contra` failed"));
    };
    let r = lean_calls::lean::meta::tactic::intro::intro1(meta(t), mvar_id)?;
    let goal = goal.with_mvar_id(r.snd().clone());
    let goal = lift_grind_m(t, move |g| {
        lean_calls::lean::meta::sym::grind::internalize_all(g, goal)
    })?;
    replace_main_goal(t, List::cons(goal, List::nil()))
}

/// `defaultDischargerConfig cfg`: one round of E-matching with few instances.
pub fn default_discharger_config(cfg: Config) -> Config {
    cfg.with_ematch(Nat::small(1))
        .with_gen(Nat::small(1))
        .with_gen_local(Nat::small(1))
        .with_instances(Nat::small(20))
}

/// `mkDefaultDischarger goal`: `grind` on `goal` with `defaultDischargerConfig`.
pub fn mk_default_discharger(g: &mut GrindM<'_>, goal: Goal) -> Res<Obj> {
    let ctx = g.inner().ctx().clone();
    let cfg = default_discharger_config(ctx.config().clone());
    let ctx = ctx.with_config(cfg);
    let mut g2 = g.map_inner(|gl| gl.rebind(&ctx));
    lean_calls::lean::meta::sym::grind::goal_mk_sym_simp_discharger(&mut g2, goal)
}
