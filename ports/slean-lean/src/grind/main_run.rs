//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/Main.lean`, the driver: `main` (the
//! `grind` run on a goal, under the profiler's `grind` category), `GrindM.runAtGoal`,
//! `checkUnusedActivations`, `collectUsedOrigins`, `mkResult`, `traceEMatchDiagsCompact` and
//! `GrindM.run` (the context of the parameters and the empty state, run in `SymM`; its `{}`
//! `Sym.simp` methods as paps over the ported `_lam_0`/`_lam_1`).
//!
//! Safe code over the `MetaM` / `GrindM` handles and lean-types views.

use crate::grind::handles::Res;
use crate::meta::basic::MetaOps;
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
use slean_rt::containers::{HashMapExt, PersistentHashMapExt};

crate::name! {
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
    let (name, default) = crate::core::rt::imports::nat_option(
        crate::lean_globals::lean::meta::tactic::grind::types::UNUSED_LEMMA_THRESHOLD.get(),
    );
    crate::core::rt::options::get_nat(opts, &name, default)
}

/// `collectUsedOrigins e map` (private): the origins (by key, as `Origin`'s `BEq`) of the theorem
/// instances `e` uses, by the `markTheoremInstanceProof` markers.
fn collect_used_origins(e: &Expr, map: &LeanHashMap<Name, EMatchTheorem>) -> Vec<Name> {
    let mut visited: std::collections::HashSet<usize> = std::collections::HashSet::new();
    let mut origins: Vec<Name> = Vec::new();
    let mut stack = vec![e.clone()];
    while let Some(e) = stack.pop() {
        if crate::grind::mark_nested_subsingletons::is_marked_subsingleton_app(&e) {
            continue;
        }
        if !visited.insert(e.as_obj().addr()) {
            continue;
        }
        if let Some(unique_id) = crate::grind::e_match::is_theorem_instance_proof_q(&e).get() {
            if let Some(thm) = map.get(unique_id) {
                let key = crate::grind::theorems::key(thm.origin());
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
#[lean_obj::lean_export("Lean.Meta.Grind.checkUnusedActivations", boxed)]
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
    let proof = crate::grind::handles::instantiate_mvars(grind_meta(m), Expr::mvar(mvar_id));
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
            if !used.contains(&crate::grind::theorems::key(&origin)) {
                unused.push((decl_name.clone(), count));
            }
        }
    }
    if unused.is_empty() {
        return Ok(());
    }
    crate::grind::main_result::lean_qsort(
        &mut unused,
        &|(_, c1): &(Name, Nat), (_, c2): &(Name, Nat)| c1 > c2,
    );
    let data: Vec<_> = unused
        .into_iter()
        .map(|(n, c)| {
            let msg = crate::m!(
                crate::core::rt::message::of_name(&n),
                " ↦ ",
                crate::core::rt::message::of_text(&c.to_string())
            );
            crate::grind::main_result::trace_node(CLS_THM.get(), msg, Vec::new())
        })
        .collect();
    let msg = crate::grind::main_result::trace_node(
        CLS_GRIND.get(),
        crate::core::rt::message::of_str("grind: activated but unused E-matching lemmas"),
        data,
    );
    crate::core::rt::log::log_warning(grind_meta(m), msg)?;
    Ok(())
}

/// `withGTransparency x` in `GrindM`: `x` at reducible transparency under `Config.reducible`,
/// else at default transparency.
fn with_g_transparency<R>(m: &mut GrindM<'_>, x: impl FnOnce(&mut GrindM<'_>) -> Res<R>) -> Res<R> {
    let mode = if crate::grind::grind_m::get_config(m)?.reducible() {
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
        let goal = crate::grind::main_hyps::init_core(m, mvar_id.clone())?;
        let ((), goal) = crate::grind::action::goal_m_run(m, goal, |g| {
            crate::grind::main_hyps::assert_extra(g, params)
        })?;
        k(m, goal)
    })
}

/// `GrindM.runAtGoal mvarId params k evalTactic?`.
#[lean_obj::lean_export("Lean.Meta.Grind.GrindM.runAtGoal", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn run_at_goal(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    params: Params,
    k: Obj,
    eval_tactic_q: LOption<Obj>,
) -> Res<Obj> {
    grind_m_run(m, &params, &eval_tactic_q, |g| {
        run_at_goal_body(g, &mvar_id, &params, |g, goal| {
            Closure::cast_ref(&k)
                .call(g, vec![goal.into_obj()])
                .map_err(Exception::from_obj)
        })
    })
}

/// `main mvarId params`: `grind` on the goal (theorem instances marked under
/// `grind.unusedLemmaThreshold`), its result, and the unused-activations warning on success.
#[lean_obj::lean_export("Lean.Meta.Grind.main", boxed)]
pub fn main(m: &mut MetaM<'_>, mvar_id: MVarId, params: Params) -> Res<GrindResult> {
    let opts = m.inner().ctx().to_cold().options().clone();
    let params = if unused_lemma_threshold(&opts) > 0 {
        let config = params.config().clone().with_mark_instances(true);
        params.with_config(config)
    } else {
        params
    };
    let caps = vec![mvar_id.into_obj(), params.into_obj()];
    let r = crate::meta::imports::profileit_meta(m, "grind", &opts, Name::anonymous(), move |m| {
        let mvar_id = MVarId::cast_ref(&caps[0]).clone();
        let params = Params::cast_ref(&caps[1]).clone();
        let r = grind_m_run(m, &params, &LOption::none(), |g| {
            run_at_goal_body(g, &mvar_id, &params, |g, goal| {
                let failure = crate::grind::finish::solve(g, goal)?;
                let result = mk_result(g, &params, failure.clone())?;
                if failure.get().is_none() {
                    check_unused_activations(g, mvar_id.clone(), result.counters())?;
                }
                Ok(result.into_obj())
            })
        })?;
        Ok(Some(GrindResult::from_obj(r)))
    })?;
    match r {
        Some(r) => Ok(r),
        None => unreachable!("profileit_meta returns its action's result"),
    }
}

crate::name! {
    CLS_COMPACT = "grind.ematch.diagnostics.compact",
    CLS_INST = "inst",
}

/// `traceEMatchDiagsCompact diag`: with `trace.grind.ematch.diagnostics.compact`, the global
/// theorems instantiated, each with the global theorems whose instances produced its terms.
#[lean_obj::lean_export("Lean.Meta.Grind.traceEMatchDiagsCompact", boxed)]
pub fn trace_ematch_diags_compact(m: &mut GrindM<'_>, diag: &Obj) -> Res<()> {
    use lean_types::lean::data::persistent_array::PersistentArray;
    use lean_types::lean::meta::tactic::grind::types::{EMatchDiagInfo, EMatchDiagNodeApi};
    use slean_rt::containers::persistent_array::PersistentArrayExt;
    if !crate::core::rt::trace::is_tracing_enabled_for(grind_core(m), CLS_COMPACT.get()) {
        return Ok(());
    }
    if !crate::grind::types_misc::is_ematch_diag_enabled(m)? {
        let msg = crate::core::rt::message::of_str(
            "use `set_option grind.ematch.diagnostics true` when using `set_option trace.grind.ematch.diagnostics.compact true`",
        );
        crate::core::rt::log::log_warning(grind_meta(m), msg)?;
    }
    let infos: Vec<EMatchDiagInfo> =
        PersistentArray::<EMatchDiagInfo>::cast_ref(diag).foldl(Vec::new(), |mut v, d| {
            v.push(d.clone());
            v
        });
    crate::core::rt::trace::with_trace_node(
        grind_meta(m),
        CLS_COMPACT.get(),
        crate::core::rt::trace::default_trace_result,
        |_, _| Ok(crate::core::rt::message::of_str("instances")),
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
                crate::grind::main_result::lean_qsort(&mut sources, &|a: &Name, b: &Name| {
                    crate::data::data::name::lt(a, b)
                });
                let list = crate::core::rt::message::of_list(lean_types::List::from_vec(
                    sources
                        .iter()
                        .map(crate::core::rt::message::of_name)
                        .collect(),
                ));
                let msg = crate::m!(
                    list,
                    " => ",
                    crate::data::vocab::message_format::of_const_name_port(target.clone(), false)
                );
                crate::core::rt::trace::add_trace(mm, CLS_INST.get(), msg)?;
            }
            Ok(())
        },
        true,
        "",
    )
}

/// `mkResult params failure?`: the run's identity, issues, counters, diagnostics, ring records and
/// branch count (the diagnostics logged on success when `diagnostics` is on).
#[lean_obj::lean_export("Lean.Meta.Grind.mkResult", boxed)]
pub fn mk_result(
    m: &mut GrindM<'_>,
    params: &Params,
    failure_q: LOption<Goal>,
) -> Res<GrindResult> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::meta::sym::arith::types::StateApi as ArithStateApi;
    use lean_types::lean::meta::tactic::simp::types::{StateApi as SimpStateApi, Stats};
    let issues = crate::sym::sym_m::get_issues(m.inner_mut().inner_mut())?;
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
        if let Some(msg) = crate::grind::main_result::mk_global_diag(
            grind_meta(m),
            &counters,
            &simp,
            &split_diags,
            &ematch_diags,
        )? {
            crate::core::rt::log::log_info(grind_meta(m), msg)?;
        }
    }
    let rings = crate::sym::arith::types::get_arith_state(m.inner_mut().inner_mut())?
        .rings()
        .clone();
    let num_branches = m.inner().with_state(|s| s.num_branches().clone());
    Ok(GrindResult::mk(
        params.identity().clone(),
        failure_q,
        issues,
        params.config().clone(),
        counters,
        simp,
        split_diags,
        ematch_diags,
        rings,
        num_branches,
    ))
}

/// `mkGoalCore mvarId`: a new goal for the metavariable (its names exposed under
/// `Config.clean`), every `GoalState` field its default but the theorem sets of the extensions,
/// the clean state and the solvers' initial states; the local variables' anchors registered, then
/// `False`, `True`, `true`, `false`, `0` and `Ordering.eq` internalized.
#[lean_obj::lean_export("Lean.Meta.Grind.mkGoalCore", boxed)]
pub fn mk_goal_core(m: &mut GrindM<'_>, mvar_id: MVarId) -> Res<Goal> {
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
    use slean_rt::containers::{PersistentArrayExt, PersistentHashSetExt};
    let config = crate::grind::grind_m::get_config(m)?;
    let mvar_id = if config.clean() {
        crate::tactic::meta::tactic::expose_names::exports::expose_names(grind_meta(m), mvar_id)?
    } else {
        mvar_id
    };
    let sym = m.inner_mut().inner_mut();
    let true_expr = crate::sym::sym_m::get_true_expr(sym)?;
    let false_expr = crate::sym::sym_m::get_false_expr(sym)?;
    let btrue_expr = crate::sym::sym_m::get_bool_true_expr(sym)?;
    let bfalse_expr = crate::sym::sym_m::get_bool_false_expr(sym)?;
    let nat_zero_expr = crate::sym::sym_m::get_nat_zero_expr(sym)?;
    let ord_eq_expr = crate::sym::sym_m::get_ordering_eq_expr(sym)?;
    let extensions = crate::grind::grind_m::get_extensions(m)?;
    let thm_ematch: Vec<Obj> = extensions
        .iter()
        .map(|e| e.ematch().clone().into_obj())
        .collect();
    let thm_inj: Vec<Obj> = extensions
        .iter()
        .map(|e| e.inj().clone().into_obj())
        .collect();
    let clean = crate::grind::main_hyps::mk_clean_state(m, &mvar_id)?;
    let sstates = lift_io(m, crate::grind::types_solvers::solvers_mk_initial_states())?;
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
        List::nil(),
        Value::from_obj(slean_rt::containers::hash_map::raw::empty(8)),
        phash_set(),
        List::nil(),
        List::nil(),
        Value::from_obj(slean_rt::containers::hash_map::raw::empty(8)),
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
        lean_obj::LArray::new(),
        0,
        zero(),
        lean_types::lean::meta::tactic::grind::types::RelevanceState::mk(phash_set(), List::nil()),
    );
    let goal = Goal::mk(state, mvar_id);
    let ((), goal) = crate::grind::action::goal_m_run(m, goal, |g| {
        use crate::grind::main_hyps::init_enode_core;
        crate::grind::hoist::register_initial_fvar_anchors(g)?;
        init_enode_core(g, false_expr, true, false)?;
        init_enode_core(g, true_expr, true, false)?;
        init_enode_core(g, btrue_expr, false, true)?;
        init_enode_core(g, bfalse_expr, false, true)?;
        init_enode_core(g, nat_zero_expr, true, false)?;
        init_enode_core(g, ord_eq_expr, false, true)
    })?;
    Ok(goal)
}

/// `liftIOCore` (`MonadLift IO CoreM`) at `MetaM`: an `IO` error as
/// `Exception.error ref (toString err)`.
pub fn lift_io_meta<T>(
    m: &mut MetaM<'_>,
    r: std::result::Result<T, lean_types::init::system::io_error::Error>,
) -> Res<T> {
    r.map_err(|e| {
        let r = crate::core::rt::core_m::CoreOps::ref_(m.inner_mut());
        let msg = crate::core::rt::imports::string_to_message_data(
            slean_init::system::init::system::io_error::to_string(e),
        );
        Exception::error(r, msg)
    })
}

/// `liftIOCore` (`MonadLift IO CoreM`): an `IO` error as `Exception.error ref (toString err)`.
fn lift_io<T>(
    m: &mut GrindM<'_>,
    r: std::result::Result<T, lean_types::init::system::io_error::Error>,
) -> Res<T> {
    r.map_err(|e| {
        let core = grind_core(m);
        let r = crate::core::rt::core_m::CoreOps::ref_(core);
        let msg = crate::core::rt::imports::string_to_message_data(
            slean_init::system::init::system::io_error::to_string(e),
        );
        Exception::error(r, msg)
    })
}

lean_obj::import! {
    /// `discharge?` (private) as a `Simp.Discharge` closure (the expression and the legacy
    /// `SimpM`'s 8 slots).
    pap fn discharge_q_closure() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Main_0__Lean_Meta_Grind_discharge_x3f___boxed" / 9;
}

/// `Sym.Simp.Methods`' default `pre`/`post`: `fun _ => return .rfl`.
fn default_simproc() -> Closure {
    Closure::from_monadic_fn::<lean_types::monad::SimpFamily>(1, |_, _| {
        use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultApi as _};
        Ok(SResult::rfl(false, false).into_obj())
    })
}

/// `Sym.DSimp.Methods`' default `pre`/`post`: `fun _ => return .rfl`.
fn default_dsimproc() -> Closure {
    Closure::from_monadic_fn::<lean_types::monad::DSimpFamily>(1, |_, _| {
        use lean_types::lean::meta::sym::d_simp::d_simp_m::{Result as DResult, ResultApi as _};
        Ok(DResult::rfl(false).into_obj())
    })
}

/// `({} : Grind.State)`: every cache and table empty, no tag (the compiled closed terms'
/// shapes: `SMap` in its first stage, persistent arrays with a 32-slot tail).
fn empty_grind_state() -> lean_types::lean::meta::tactic::grind::types::GrindState {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{State as DState, StateApi as _};
    use lean_types::lean::meta::sym::simp::simp_m::{State as SState, StateApi as _};
    use lean_types::lean::meta::tactic::grind::types::GrindState;
    use lean_types::lean::meta::tactic::simp::types::{
        Diagnostics, DiagnosticsApi as _, State as SimpState, StateApi as _, UsedSimps,
        UsedSimpsApi as _,
    };
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    use slean_rt::containers::smap::SMapExt as _;
    let phm = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Obj>::empty()
            .into_obj()
    };
    let hm = || LeanHashMap::<Name, Obj>::empty().into_obj();
    let parr =
        || lean_types::lean::data::persistent_array::PersistentArray::<Obj>::empty().into_obj();
    let cache = lean_types::lean::data::s_map::SMap::<Name, Obj>::empty().into_obj();
    let simp = SimpState::mk(
        cache,
        hm(),
        hm(),
        UsedSimps::mk(Value::from_obj(phm()), Nat::from_u64(0)),
        Nat::from_u64(0),
        Diagnostics::mk(phm(), phm(), phm(), Value::from_obj(parr())),
    );

    GrindState::mk(
        phm(),
        simp,
        SState::mk(Nat::from_u64(0), phm(), phm(), phm()),
        DState::mk(Nat::from_u64(0), phm(), phm()),
        Name::anonymous(),
        Counters::mk(phm(), phm(), phm(), phm()),
        parr(),
        parr(),
        phm(),
        phm(),
        phm(),
        phm(),
        LeanHashMap::empty(),
        LeanHashMap::empty(),
        LeanHashMap::empty(),
        Nat::from_u64(0),
    )
}

/// `GrindM.run x params evalTactic?`: `x` in `SymM.run` and a new issue context, `Sym.Config`'s
/// `verbose` from `grind`'s, on a context of the parameters (the legacy `simp` methods with
/// `discharge?`, the `Sym.simp` methods unless `backward.grind.normalizer`, the tactic's identity,
/// the solvers the configuration enables, whether anchors may be observed, `grind.debug` and
/// `grind.ematch.diagnostics` cached) and an empty state, the exponent threshold set first.
pub fn grind_m_run<R>(
    m: &mut MetaM<'_>,
    params: &lean_types::lean::meta::tactic::grind::main::Params,
    eval_tactic_q: &LOption<Obj>,
    x: impl FnOnce(&mut GrindM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::sym::sym_m::{ConfigApi as _, ContextApi as _};
    use lean_types::lean::meta::tactic::grind::main::ParamsApi as _;
    use lean_types::lean::meta::tactic::grind::types::{
        Context, ContextApi as _, EMatchDiagSource, EMatchDiagSourceApi as _, SplitSource,
        SplitSourceApi as _,
    };
    let config = params.config().clone();
    let simp_methods = crate::simp::rewrite::exports::mk_methods(
        params.norm_procs().clone(),
        discharge_q_closure().into_obj(),
        true,
    );
    crate::sym::sym_m::sym_m_run(m, |s| {
        crate::sym::sym_m::with_new_issue_context(s, |s| {
            let sym_ctx = s.ctx().clone();
            let sym_config = sym_ctx.config().clone().with_verbose(config.verbose());
            let sym_ctx = sym_ctx.with_config(sym_config);
            s.with_ctx(&sym_ctx, |s| {
                let opts = crate::env::core_m_ops::checked_options(s.inner().inner().ctx());
                let flag =
                    |o: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>| {
                        let (name, default) = crate::core::rt::imports::bool_option(o);
                        crate::core::rt::options::get_bool(&opts, &name, default)
                    };
                // The `Sym.simp`-based normalizer is selected by `backward.grind.normalizer :=
                // false`.
                let (sym_simp_methods, sym_dsimp_methods) = if flag(
                    crate::lean_globals::lean::meta::tactic::grind::types::NORMALIZER.get(),
                ) {
                    use lean_types::lean::meta::sym::d_simp::d_simp_m::{
                        Methods as DMethods, MethodsApi as _,
                    };
                    use lean_types::lean::meta::sym::simp::simp_m::{
                        Methods as SMethods, MethodsApi as _,
                    };
                    let p = default_simproc().into_obj();
                    let d = default_dsimproc().into_obj();
                    (SMethods::mk(p.clone(), p), DMethods::mk(d.clone(), d))
                } else {
                    let thms =
                        crate::grind::norm_sym::get_norm_sym_theorems(s.inner_mut().inner_mut())?;
                    (
                        {
                            use crate::core::rt::core_m::CoreOps as _;
                            let env = s.inner_mut().inner_mut().env();
                            crate::grind::norm_sym::mk_norm_sym_methods(&env, &config, thms.clone())
                        },
                        crate::grind::norm_sym::mk_norm_sym_d_simp_methods(&config, thms),
                    )
                };
                let anchor_refs_q = params.anchor_refs_q().clone();
                let anchors =
                    config.trace() || anchor_refs_q.get().is_some() || params.interactive();
                let identity = params.identity().clone();
                // `activeSolvers ← Solvers.activeIds config` and `filterFacts ← pure
                // config.filterFacts <&&> Solvers.haveRelevanceChecks activeSolvers`.
                let (active_solvers, filter_facts) =
                    crate::grind::types_solvers::solvers_active_ids(&config)
                        .and_then(|ids| {
                            let filter = config.filter_facts()
                                && crate::grind::types_solvers::solvers_have_relevance_checks(
                                    &ids,
                                )?;
                            Ok((ids, filter))
                        })
                        .map_err(|e| {
                            let core = s.inner_mut().inner_mut();
                            let r = crate::core::rt::core_m::CoreOps::ref_(core);
                            let msg = crate::core::rt::imports::string_to_message_data(
                                slean_init::system::init::system::io_error::to_string(e),
                            );
                            Exception::error(r, msg)
                        })?;
                let relevant_symbols = relevant_symbols(&params, &config, filter_facts);
                let debug =
                    flag(crate::lean_globals::lean::meta::tactic::grind::types::DEBUG.get());
                let ematch_diag =
                    flag(crate::lean_globals::lean::meta::tactic::grind::types::DIAGNOSTICS.get());
                crate::sym::arith::types::set_exp_threshold(s, config.exp().clone())?;
                let methods = crate::grind::main_driver::mk_methods(
                    s.inner_mut().inner_mut(),
                    eval_tactic_q.clone(),
                )?;
                let ctx = Context::mk(
                    params.norm().clone(),
                    simp_methods.clone(),
                    sym_simp_methods,
                    sym_dsimp_methods,
                    config.clone(),
                    identity,
                    active_solvers,
                    filter_facts,
                    relevant_symbols,
                    anchor_refs_q,
                    anchors,
                    false,
                    true,
                    SplitSource::input(),
                    EMatchDiagSource::other(),
                    params.sym_prios().clone(),
                    params.extensions().clone(),
                    debug,
                    ematch_diag,
                );
                use lean_obj::monad::MonadHandle as _;
                let (r, _) =
                    lean_obj::monad::Layer::run(&ctx, empty_grind_state(), s.reborrow(), |l| {
                        let mut g = lean_obj::monad::ReaderLayer::new(&methods, l.reborrow());
                        x(&mut g)
                    });
                r
            })
        })
    })
}

/// `GrindM.run`'s `relevantSymbols`: with `filterFacts` and E-matching on, the symbols of the
/// active E-matching theorems (the extensions' and the extra ones); facts containing them are
/// relevant.
fn relevant_symbols(
    params: &lean_types::lean::meta::tactic::grind::main::Params,
    config: &lean_types::init::grind::config::Config,
    filter_facts: bool,
) -> lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::init::prelude::Name> {
    use lean_types::init::grind::config::ConfigApi as _;
    use lean_types::lean::meta::tactic::grind::extension::{
        EMatchTheorem, EMatchTheoremApi as _, ExtensionStateApi as _,
    };
    use lean_types::lean::meta::tactic::grind::main::ParamsApi as _;
    use slean_rt::containers::TreeSetExt as _;
    let empty = lean_types::lean_std::data::tree_set::basic::TreeSet::<
        lean_types::init::prelude::Name,
    >::empty();
    if !filter_facts || config.ematch().is_zero() {
        return empty;
    }
    let inst = crate::lean_globals::lean::meta::tactic::grind::extension::INST_THEOREM_LIKE_E_MATCH_THEOREM
        .get()
        .clone();
    let inst =
        lean_types::lean::meta::tactic::grind::theorems::TheoremLike::<lean_obj::Obj>::from_obj(
            lean_obj::Value::into_obj(inst),
        );
    let symbols = params.extensions().iter().fold(empty, |symbols, ext| {
        crate::grind::theorems::collect_symbols(
            &inst,
            lean_types::lean::meta::tactic::grind::theorems::Theorems::<lean_obj::Obj>::cast_ref(
                lean_obj::Value::as_obj(ext.ematch()),
            ),
            symbols,
        )
    });
    let extra =
        lean_types::lean::data::persistent_array::PersistentArray::<EMatchTheorem>::cast_ref(
            params.extra(),
        );
    let mut symbols = symbols;
    use slean_rt::containers::PersistentArrayExt;
    for i in 0..PersistentArrayExt::size(extra) {
        let Some(thm) = extra.get(i) else { break };
        for sym in thm.symbols().iter() {
            if let lean_types::lean::head_index::HeadIndexView::Const { const_name } = sym.view() {
                symbols = symbols.insert(slean_rt::containers::name::quick_cmp, const_name.clone());
            }
        }
    }
    symbols
}

/// `GrindM.run x params evalTactic?`'s C entry (`x` a compiled `GrindM` action).
#[lean_obj::lean_export("Lean.Meta.Grind.GrindM.run", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn entry_grind_m_run(
    m: &mut MetaM<'_>,
    x: Obj,
    params: lean_types::lean::meta::tactic::grind::main::Params,
    eval_tactic_q: LOption<Obj>,
) -> Res<Obj> {
    grind_m_run(m, &params, &eval_tactic_q, |g| {
        Closure::cast_ref(&x)
            .call(g, vec![])
            .map_err(Exception::from_obj)
    })
}
