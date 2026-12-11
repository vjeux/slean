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
                let result = mk_result(m, params, failure.clone())?;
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

slean_sym::name! {
    CLS_COMPACT = "grind.ematch.diagnostics.compact",
    CLS_INST = "inst",
}

/// `traceEMatchDiagsCompact diag`: with `trace.grind.ematch.diagnostics.compact`, the global
/// theorems instantiated, each with the global theorems whose instances produced its terms.
pub fn trace_ematch_diags_compact(m: &mut GrindM<'_>, diag: &Obj) -> Res<()> {
    use lean_containers::persistent_array::PersistentArrayExt;
    use lean_types::lean::data::persistent_array::PersistentArray;
    use lean_types::lean::meta::tactic::grind::types::{EMatchDiagInfo, EMatchDiagNodeApi};
    if !slean_core::rt::trace::is_tracing_enabled_for(grind_core(m), CLS_COMPACT.get()) {
        return Ok(());
    }
    if !crate::types_misc::is_ematch_diag_enabled(m)? {
        let msg = slean_core::rt::message::of_str(
            "use `set_option grind.ematch.diagnostics true` when using `set_option trace.grind.ematch.diagnostics.compact true`",
        );
        lean_calls::lean::meta::tactic::simp::simp_theorems::log_warning_meta(grind_meta(m), msg)?;
    }
    let infos: Vec<EMatchDiagInfo> =
        PersistentArray::<EMatchDiagInfo>::cast_ref(diag).foldl(Vec::new(), |mut v, d| {
            v.push(d.clone());
            v
        });
    slean_core::rt::trace::with_trace_node(
        grind_meta(m),
        CLS_COMPACT.get(),
        slean_core::rt::trace::default_trace_result,
        |_, _| Ok(slean_core::rt::message::of_str("instances")),
        |mm| {
            for info in &infos {
                let v = info.view();
                let OriginView::Decl { decl_name: target } = v.target.origin().view() else {
                    continue;
                };
                let mut sources: Vec<Name> = v
                    .sources
                    .iter()
                    .filter_map(|n| match n.origin().view() {
                        OriginView::Decl { decl_name } => Some(decl_name.clone()),
                        _ => None,
                    })
                    .collect();
                crate::main_result::lean_qsort(&mut sources, &|a: &Name, b: &Name| {
                    lean_calls::lean::data::name::lt(a, b)
                });
                let list = slean_core::rt::message::of_list(lean_types::List::from_vec(
                    sources
                        .iter()
                        .map(slean_core::rt::message::of_name)
                        .collect(),
                ));
                let msg = slean_core::m!(
                    list,
                    " => ",
                    lean_calls::lean::message::of_const_name(target.clone(), false)
                );
                slean_core::rt::trace::add_trace(mm, CLS_INST.get(), msg)?;
            }
            Ok(())
        },
        true,
        "",
    )
}

/// `mkResult params failure?`: the run's issues, counters, diagnostics and ring records (the
/// diagnostics logged on success when `diagnostics` is on).
pub fn mk_result(
    m: &mut GrindM<'_>,
    params: &Params,
    failure_q: LOption<Goal>,
) -> Res<GrindResult> {
    use lean_types::lean::meta::sym::arith::types::StateApi as ArithStateApi;
    use lean_types::lean::meta::tactic::simp::types::{StateApi as SimpStateApi, Stats};
    use slean_core::rt::core_m::CoreOps;
    let issues = lean_calls::lean::meta::sym::sym_m::get_issues(m.inner_mut().inner_mut())?;
    let (counters, split_diags, ematch_diags, simp) = m.inner().with_state(|s| {
        (
            s.counters().clone(),
            s.split_diags().clone(),
            s.ematch_diags().clone(),
            Stats::mk(s.simp().used_theorems().clone(), s.simp().diag().clone()),
        )
    });
    trace_ematch_diags_compact(m, &ematch_diags)?;
    if failure_q.get().is_none() && grind_core(m).is_diagnostics_enabled() {
        if let Some(msg) = crate::main_result::mk_global_diag(
            grind_meta(m),
            &counters,
            &simp,
            &split_diags,
            &ematch_diags,
        )? {
            lean_calls::lean::meta::diagnostics::log_info_at_report_diag(grind_meta(m), msg)?;
        }
    }
    let rings =
        lean_calls::lean::meta::sym::arith::types::get_arith_state(m.inner_mut().inner_mut())?
            .rings()
            .clone();
    Ok(GrindResult::mk(
        failure_q,
        issues,
        params.config().clone(),
        counters,
        simp,
        split_diags,
        ematch_diags,
        rings,
    ))
}

/// `mkGoalCore mvarId`: a new goal for the metavariable (its names exposed under
/// `Config.clean`), every `GoalState` field its default but the theorem sets of the extensions,
/// the clean state and the solvers' initial states; `False`, `True`, `true`, `false`, `0` and
/// `Ordering.eq` internalized.
pub fn mk_goal_core(m: &mut GrindM<'_>, mvar_id: MVarId) -> Res<Goal> {
    use lean_containers::{PersistentArrayExt, PersistentHashSetExt};
    use lean_types::List;
    use lean_types::init::data::queue::{Queue, QueueApi};
    use lean_types::lean::data::persistent_array::PersistentArray;
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
    use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi;
    use lean_types::lean::meta::tactic::grind::types::{
        EMatchState, EMatchStateApi, GoalApi, GoalState, GoalStateApi, InjectiveState,
        InjectiveStateApi, SplitState, SplitStateApi,
    };
    let config = crate::grind_m::get_config(m)?;
    let mvar_id = if config.clean() {
        lean_calls::lean::meta::tactic::expose_names::expose_names(grind_meta(m), mvar_id)?
    } else {
        mvar_id
    };
    let sym = m.inner_mut().inner_mut();
    let true_expr = slean_sym::sym_m::get_true_expr(sym)?;
    let false_expr = slean_sym::sym_m::get_false_expr(sym)?;
    let btrue_expr = slean_sym::sym_m::get_bool_true_expr(sym)?;
    let bfalse_expr = slean_sym::sym_m::get_bool_false_expr(sym)?;
    let nat_zero_expr = slean_sym::sym_m::get_nat_zero_expr(sym)?;
    let ord_eq_expr = slean_sym::sym_m::get_ordering_eq_expr(sym)?;
    let extensions = crate::grind_m::get_extensions(m)?;
    let thm_ematch: Vec<Obj> = extensions
        .iter()
        .map(|e| e.ematch().clone().into_obj())
        .collect();
    let thm_inj: Vec<Obj> = extensions
        .iter()
        .map(|e| e.inj().clone().into_obj())
        .collect();
    let clean = crate::main_hyps::mk_clean_state(m, &mvar_id)?;
    let sstates = lift_io(m, crate::types_solvers::solvers_mk_initial_states())?;
    let phash_map = || PersistentHashMap::<ExprPtr, Nat>::empty().into_obj();
    let phash_set = || PersistentHashSet::<ExprPtr>::empty().into_obj();
    let parray = || PersistentArray::<Expr>::empty().into_obj();
    let zero = || Nat::small(0);
    let ematch = EMatchState::mk(
        lean_obj::LArray::<Obj>::from_vec(thm_ematch).into_obj(),
        zero(),
        parray(),
        parray(),
        zero(),
        zero(),
        zero(),
        phash_set(),
        zero(),
        phash_set(),
        phash_map(),
    );
    let inj = InjectiveState::mk(
        lean_obj::LArray::<Obj>::from_vec(thm_inj).into_obj(),
        phash_map(),
    );
    let split = SplitState::mk(
        zero(),
        List::nil(),
        Value::from_obj(lean_containers::hash_map::raw::empty(8)),
        phash_set(),
        List::nil(),
        List::nil(),
        Value::from_obj(lean_containers::hash_map::raw::empty(8)),
        phash_map(),
    );
    let state = GoalState::mk(
        zero(),
        phash_map(),
        parray(),
        phash_map(),
        phash_set(),
        phash_map(),
        phash_set(),
        lean_obj::LArray::new(),
        lean_obj::LArray::new(),
        false,
        zero(),
        Queue::mk(List::nil(), List::nil()),
        parray(),
        phash_map(),
        ematch,
        inj,
        split,
        clean,
        sstates,
    );
    let goal = Goal::mk(state, mvar_id);
    let ((), goal) = crate::action::goal_m_run(m, goal, |g| {
        use crate::main_hyps::init_enode_core;
        init_enode_core(g, false_expr, true, false)?;
        init_enode_core(g, true_expr, true, false)?;
        init_enode_core(g, btrue_expr, false, true)?;
        init_enode_core(g, bfalse_expr, false, true)?;
        init_enode_core(g, nat_zero_expr, true, false)?;
        init_enode_core(g, ord_eq_expr, false, true)
    })?;
    Ok(goal)
}

/// `liftIOCore` (`MonadLift IO CoreM`): an `IO` error as `Exception.error ref (toString err)`.
fn lift_io<T>(
    m: &mut GrindM<'_>,
    r: std::result::Result<T, lean_types::init::system::io_error::Error>,
) -> Res<T> {
    r.map_err(|e| {
        let core = grind_core(m);
        let r = slean_core::rt::core_m::CoreOps::ref_(core);
        let msg = slean_core::rt::imports::string_to_message_data(
            lean_calls::init::system::io_error::to_string(e),
        );
        Exception::error(r, msg)
    })
}
