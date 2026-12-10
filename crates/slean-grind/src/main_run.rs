//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Main.lean`, the driver: `main` (the
//! `grind` run on a goal, under the profiler's `grind` category), `GrindM.runAtGoal`,
//! `checkUnusedActivations` and `collectUsedOrigins`. `GrindM.run`, `mkResult` and
//! `traceEMatchDiagsCompact` are Lean's (called through lean-calls); `runAtGoal`'s action is a
//! Lean closure capturing its Lean values (spec 003 FR13).
//!
//! Safe code over the `MetaM` / `GrindM` handles and lean-types views.

use crate::handles::Res;
use lean_containers::{HashMapExt, PersistentHashMapExt};
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::grind::config::ConfigApi;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::tactic::grind::extension::{EMatchTheorem, EMatchTheoremApi};
use lean_types::lean::meta::tactic::grind::main::{
    Params, ParamsApi, Result as GrindResult, ResultApi,
};
use lean_types::lean::meta::tactic::grind::theorems::{Origin, OriginView};
use lean_types::lean::meta::tactic::grind::types::{Counters, CountersApi, Goal, GrindStateApi};
use lean_types::lean_std::data::hash_map::basic::HashMap as LeanHashMap;
use lean_types::monad::{CoreM, GrindM, MetaM};
use lean_types::prelude::*;
use slean_meta::basic::MetaOps;

slean_sym::name! {
    CLS_THM = "thm",
    CLS_GRIND = "grind",
}

fn grind_meta<'b, 'a>(m: &'b mut GrindM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

fn grind_core<'b, 'a>(m: &'b mut GrindM<'a>) -> &'b mut CoreM<'a> {
    grind_meta(m).inner_mut()
}

/// `grind.unusedLemmaThreshold`.
fn unused_lemma_threshold(opts: &lean_types::lean::data::options::Options) -> usize {
    let (name, default) = slean_core::rt::imports::nat_option(
        lean_calls::lean::meta::tactic::grind::types::UNUSED_LEMMA_THRESHOLD.get(),
    );
    slean_core::rt::options::get_nat(opts, &name, default)
}

/// `collectUsedOrigins e map` (private): the origins (by key, as `Origin`'s `BEq`) of the theorem
/// instances `e` uses, by the `markTheoremInstanceProof` markers.
fn collect_used_origins(e: &Expr, map: &LeanHashMap<Name, EMatchTheorem>) -> Vec<Name> {
    let mut visited: std::collections::HashSet<usize> = std::collections::HashSet::new();
    let mut origins: Vec<Name> = Vec::new();
    let mut stack = vec![e.clone()];
    while let Some(e) = stack.pop() {
        if crate::mark_nested_subsingletons::is_marked_subsingleton_app(&e) {
            continue;
        }
        if !visited.insert(e.as_obj().addr()) {
            continue;
        }
        if let Some(unique_id) = crate::e_match::is_theorem_instance_proof_q(&e).get() {
            if let Some(thm) = map.get(unique_id) {
                let key = crate::theorems::key(thm.origin());
                if !origins.contains(&key) {
                    origins.push(key);
                }
            }
        }
        match e.view() {
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body.clone());
                stack.push(binder_type.clone());
            }
            ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
            ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body.clone());
                stack.push(value.clone());
                stack.push(r#type.clone());
            }
            ExprView::App { r#fn, arg } => {
                stack.push(arg.clone());
                stack.push(r#fn.clone());
            }
            _ => {}
        }
    }
    origins
}

/// `checkUnusedActivations mvarId counters`: with `grind.unusedLemmaThreshold` set, a warning
/// listing the global E-matching theorems activated that often but unused by the proof.
pub fn check_unused_activations(
    m: &mut GrindM<'_>,
    mvar_id: MVarId,
    counters: &Counters,
) -> Res<()> {
    let opts = grind_core(m).ctx().to_cold().options().clone();
    let threshold = unused_lemma_threshold(&opts);
    if threshold == 0 {
        return Ok(());
    }
    let proof = crate::handles::instantiate_mvars(grind_meta(m), Expr::mvar(mvar_id));
    let map = m.inner().with_state(|s| s.instance_map().clone());
    let used = collect_used_origins(&proof, &map);
    let threshold = Nat::small(threshold);
    let entries: Vec<(Origin, Nat)> =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Origin, Nat>::cast_ref(
            counters.thm(),
        )
        .foldl(Vec::new(), |mut v, o, c| {
            v.push((o.clone(), c.clone()));
            v
        });
    let mut unused: Vec<(Name, Nat)> = Vec::new();
    for (origin, count) in entries {
        if count < threshold {
            continue;
        }
        if let OriginView::Decl { decl_name } = origin.view() {
            if !used.contains(&crate::theorems::key(&origin)) {
                unused.push((decl_name.clone(), count));
            }
        }
    }
    if unused.is_empty() {
        return Ok(());
    }
    crate::main_result::lean_qsort(
        &mut unused,
        &|(_, c1): &(Name, Nat), (_, c2): &(Name, Nat)| c1 > c2,
    );
    let data: Vec<_> = unused
        .into_iter()
        .map(|(n, c)| {
            let msg = slean_core::m!(
                slean_core::rt::message::of_name(&n),
                " ↦ ",
                slean_core::rt::message::of_text(&c.to_string())
            );
            crate::main_result::trace_node(CLS_THM.get(), msg, Vec::new())
        })
        .collect();
    let msg = crate::main_result::trace_node(
        CLS_GRIND.get(),
        slean_core::rt::message::of_str("grind: activated but unused E-matching lemmas"),
        data,
    );
    lean_calls::lean::meta::tactic::simp::simp_theorems::log_warning_meta(grind_meta(m), msg)?;
    Ok(())
}

/// `withGTransparency x` in `GrindM`: `x` at reducible transparency under `Config.reducible`,
/// else at default transparency.
fn with_g_transparency<R>(m: &mut GrindM<'_>, x: impl FnOnce(&mut GrindM<'_>) -> Res<R>) -> Res<R> {
    let mode = if crate::grind_m::get_config(m)?.reducible() {
        lean_types::init::meta_types::TransparencyMode::Reducible
    } else {
        lean_types::init::meta_types::TransparencyMode::Default
    };
    let ctx = grind_meta(m).with_transparency(mode, |mm| Ok::<_, Exception>(mm.ctx().clone()))?;
    let mut m2 = m.map_inner(|gctx| gctx.map_inner(|sym| sym.map_inner(|meta| meta.rebind(&ctx))));
    x(&mut m2)
}

/// `GrindM.runAtGoal`'s action: `withGTransparency do let goal ← initCore mvarId; let goal ←
/// GoalM.run' goal (assertExtra params); k goal`.
fn run_at_goal_body(
    m: &mut GrindM<'_>,
    mvar_id: &MVarId,
    params: &Params,
    k: impl FnOnce(&mut GrindM<'_>, Goal) -> Res<Obj>,
) -> Res<Obj> {
    with_g_transparency(m, |m| {
        let goal = crate::main_hyps::init_core(m, mvar_id.clone())?;
        let ((), goal) =
            crate::action::goal_m_run(m, goal, |g| crate::main_hyps::assert_extra(g, params))?;
        k(m, goal)
    })
}

/// `GrindM.runAtGoal mvarId params k evalTactic?`.
pub fn run_at_goal(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    params: Params,
    k: Obj,
    eval_tactic_q: LOption<Obj>,
) -> Res<Obj> {
    use lean_types::monad::GrindFamily;
    let go = Closure::from_monadic_fn_with::<GrindFamily>(
        vec![mvar_id.into_obj(), params.clone().into_obj(), k],
        0,
        |m, caps, _| {
            let mvar_id = MVarId::cast_ref(&caps[0]);
            let params = Params::cast_ref(&caps[1]);
            let k = Closure::cast_ref(&caps[2]);
            run_at_goal_body(m, mvar_id, params, |m, goal| {
                k.call(m, vec![goal.into_obj()])
                    .map_err(Exception::from_obj)
            })
            .map_err(|e| e.into_obj())
        },
    );
    lean_calls::lean::meta::tactic::grind::main::run::<Obj>(m, go.into_obj(), params, eval_tactic_q)
}

/// `main mvarId params`: `grind` on the goal (theorem instances marked under
/// `grind.unusedLemmaThreshold`), its result, and the unused-activations warning on success.
pub fn main(m: &mut MetaM<'_>, mvar_id: MVarId, params: Params) -> Res<GrindResult> {
    use lean_types::monad::GrindFamily;
    let opts = m.inner().ctx().to_cold().options().clone();
    let params = if unused_lemma_threshold(&opts) > 0 {
        let config = params.config().clone().with_mark_instances(true);
        params.with_config(config)
    } else {
        params
    };
    let caps = vec![mvar_id.into_obj(), params.into_obj()];
    let r = slean_meta::imports::profileit_meta(m, "grind", &opts, Name::anonymous(), move |m| {
        let go = Closure::from_monadic_fn_with::<GrindFamily>(caps.clone(), 0, |m, caps, _| {
            let mvar_id = MVarId::cast_ref(&caps[0]);
            let params = Params::cast_ref(&caps[1]);
            run_at_goal_body(m, mvar_id, params, |m, goal| {
                let failure = crate::finish::solve(m, goal)?;
                let result = lean_calls::lean::meta::tactic::grind::main::mk_result(
                    m,
                    params,
                    failure.clone(),
                )?;
                if failure.get().is_none() {
                    check_unused_activations(m, mvar_id.clone(), result.counters())?;
                }
                Ok(result.into_obj())
            })
            .map_err(|e| e.into_obj())
        });
        let params = Params::cast_ref(&caps[1]).clone();
        let r: GrindResult = lean_calls::lean::meta::tactic::grind::main::run(
            m,
            go.into_obj(),
            params,
            LOption::none(),
        )?;
        Ok(Some(r))
    })?;
    match r {
        Some(r) => Ok(r),
        None => unreachable!("profileit_meta returns its action's result"),
    }
}
