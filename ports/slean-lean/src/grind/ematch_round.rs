//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/EMatch.lean`, its round drivers: `ematch'`,
//! `ematch` and `ematchOnly`, with `ematchCore` (one E-matching round: the active theorems with
//! the modification-time filter, the new and extra theorems without it, then the new theorems
//! moved to the active set) and `ematchOnly.go` run natively. Both run under
//! `profileitM "grind ematch"` in Lean; with the profiler on they call Lean's (`ematchCore`,
//! `ematchOnly.go`, which stay Lean's for that), so the profile keeps its category.
//!
//! Safe code over the `GoalM` / `EMatchM` handles and lean-types views; entries from export!.

use crate::grind::handles::{Res, config};
use lean_obj::monad::{MonadHandle, ReaderLayer, StateLayer};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::grind::config::ConfigApi;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::meta::tactic::grind::e_match::{
    Context, ContextApi, SearchState, SearchStateApi,
};
use lean_types::lean::meta::tactic::grind::extension::{EMatchTheorem, EMatchTheoremApi};
use lean_types::lean::meta::tactic::grind::types::{
    EMatchStateApi, GoalApi, GoalStateApi, GrindStateApi,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{Boxed, List, Prod, ProdApi};
use slean_rt::containers::HashMapExt;
use slean_rt::containers::persistent_array::PersistentArrayExt;

type InstanceMap = HashMap<Name, EMatchTheorem>;

/// `profiler.get (← getOptions)`.
fn profiler_on(g: &mut GoalM<'_>) -> bool {
    let (name, default) = crate::core::rt::imports::bool_option(
        crate::lean_globals::lean::util::profile::PROFILER.get(),
    );
    let opts = crate::grind::handles::meta(g)
        .inner()
        .ctx()
        .to_cold()
        .options()
        .clone();
    crate::core::rt::options::get_bool(&opts, &name, default)
}

/// `EMatch.M.run`'s initial context (`{}`).
fn default_ctx() -> Context {
    Context::mk(
        true,
        crate::lean_globals::lean::meta::tactic::grind::extension::INST_INHABITED_E_MATCH_THEOREM
            .get()
            .default()
            .clone(),
        crate::lean_globals::lean::expr::INST_INHABITED_EXPR
            .get()
            .default()
            .clone(),
    )
}

/// `EMatch.M.run`'s initial state (`{}`).
fn default_search_state() -> SearchState {
    SearchState::mk(
        List::nil(),
        <InstanceMap as HashMapExt<Name, EMatchTheorem>>::empty(),
    )
}

/// `checkMaxInstancesExceeded <||> checkMaxEmatchExceeded`.
fn limits_exceeded(g: &mut GoalM<'_>) -> Res<bool> {
    Ok(crate::grind::goal_limits::check_max_instances_exceeded(g)?
        || crate::grind::goal_limits::check_max_ematch_exceeded(g)?)
}

fn pa(o: &Obj) -> &PersistentArray<EMatchTheorem> {
    PersistentArray::<EMatchTheorem>::cast_ref(o)
}

/// `ematchCore extraThms` (private): one round of E-matching, its new instances, under the
/// profiler's `grind ematch` category.
pub fn ematch_core(g: &mut GoalM<'_>, extra: &LArray<EMatchTheorem>) -> Res<InstanceMap> {
    if profiler_on(g) {
        let opts = goal_options(g);
        let extra = extra.clone();
        let r = profileit_goal(g, "grind ematch", &opts, move |g| {
            ematch_core_body(g, &extra).map(Some)
        })?;
        return Ok(r.expect("profileit_goal returns its action's result"));
    }
    ematch_core_body(g, extra)
}

/// `ematchCore`'s body: nothing when a limit is reached; otherwise the active theorems matched
/// (modulo the term order), then the new and extra ones, the new theorems with parameters kept.
fn ematch_core_body(g: &mut GoalM<'_>, extra: &LArray<EMatchTheorem>) -> Res<InstanceMap> {
    if limits_exceeded(g)? {
        return Ok(<InstanceMap as HashMapExt<Name, EMatchTheorem>>::empty());
    }
    let (thms, new_thms) = g.with_state(|s| {
        let em = s.to_goal_state().ematch();
        (em.thms().clone(), em.new_thms().clone())
    });
    let ctx = default_ctx();
    let (r, s) = StateLayer::run(default_search_state(), g.reborrow(), |sl| -> Res<()> {
        let mut em = ReaderLayer::new(&ctx, sl.reborrow());
        let c1 = ctx.clone().with_use_mt(true);
        em.with_ctx(&c1, |em| crate::grind::e_match::ematch_theorems(em, &thms))?;
        let c2 = ctx.clone().with_use_mt(false);
        em.with_ctx(&c2, |em| {
            crate::grind::e_match::ematch_theorems(em, &new_thms)?;
            for thm in extra.iter() {
                crate::grind::e_match::ematch_theorem(em, thm.clone())?;
            }
            Ok(())
        })
    });
    r?;
    // Ground theorems are instantiated once: only the new theorems with parameters stay active.
    // The E-matching state taken out of the goal state and its theorem array out of it, so the
    // pushes update the array in place.
    crate::grind::goal_types::modify_ematch(g, |em| {
        let mut thms = pa(em.thms()).clone();
        let em = em.with_thms(Obj::boxed(0));
        let news = pa(em.new_thms());
        for i in 0..PersistentArrayExt::size(news) {
            if let Some(t) = news.get(i) {
                if *t.num_params() > Nat::small(0) {
                    thms = thms.push(t.clone());
                }
            }
        }
        let gmt = em.gmt().add(&Nat::small(1));
        let num = em.num().add(&Nat::small(1));
        em.with_thms(thms.into_obj())
            .with_new_thms(
                <PersistentArray<EMatchTheorem> as PersistentArrayExt<EMatchTheorem>>::empty()
                    .into_obj(),
            )
            .with_gmt(gmt)
            .with_num(num)
    });
    Ok(s.instance_map().clone())
}

/// `modifyThe Grind.State fun s => { s with instanceMap := s.instanceMap.insertMany map.toArray }`.
fn insert_instances(g: &mut GoalM<'_>, map: &InstanceMap) {
    let entries: Vec<(Name, EMatchTheorem)> = map.fold(Vec::new(), |mut acc, k, v| {
        acc.push((k.clone(), v.clone()));
        acc
    });
    g.inner_mut().inner_mut().state().update(|s| {
        let mut m = s.instance_map().clone();
        let s = s.with_instance_map(<InstanceMap as HashMapExt<Name, EMatchTheorem>>::empty());
        for (k, v) in entries {
            m = m.insert(k, v);
        }
        s.with_instance_map(m)
    });
}

/// `ematch' extraThms`: one round of E-matching; whether it produced instances, and the new
/// instances.
#[lean_obj::lean_export("Lean.Meta.Grind.ematch'", boxed)]
pub fn ematch_prime(
    g: &mut GoalM<'_>,
    extra: LArray<EMatchTheorem>,
) -> Res<Prod<Boxed<bool>, InstanceMap>> {
    let (num_instances, num_delayed) = g.with_state(|s| {
        let em = s.to_goal_state().ematch();
        (
            em.num_instances().clone(),
            em.num_delayed_instances().clone(),
        )
    });
    let map = ematch_core(g, &extra)?;
    let (progress, delayed) = g.with_state(|s| {
        let em = s.to_goal_state().ematch();
        let delayed = *em.num_delayed_instances() != num_delayed;
        (*em.num_instances() != num_instances || delayed, delayed)
    });
    // New guards may have been internalized when delayed instances were produced.
    if delayed {
        crate::grind::core::process_new_facts(g)?;
    }
    if config(g).mark_instances() {
        insert_instances(g, &map);
    }
    Ok(Prod::new(Boxed::new(progress), map))
}

/// `ematch extraThms`: one round of E-matching, whether it produced instances.
#[lean_obj::lean_export("Lean.Meta.Grind.ematch", boxed)]
pub fn ematch(g: &mut GoalM<'_>, extra: LArray<EMatchTheorem>) -> Res<bool> {
    Ok(ematch_prime(g, extra)?.fst().get())
}

/// `ematchOnly thms`: one round of E-matching over `thms` only.
#[lean_obj::lean_export("Lean.Meta.Grind.ematchOnly", boxed)]
pub fn ematch_only(g: &mut GoalM<'_>, thms: LArray<EMatchTheorem>) -> Res<bool> {
    let num_instances = g.with_state(|s| s.to_goal_state().ematch().num_instances().clone());
    let s = if profiler_on(g) {
        let opts = goal_options(g);
        let thms = thms.clone();
        profileit_goal(g, "grind ematch", &opts, move |g| {
            ematch_only_run(g, &thms).map(Some)
        })?
        .expect("profileit_goal returns its action's result")
    } else {
        ematch_only_run(g, &thms)?
    };
    // v4.37: activating guards internalizes terms, which queues work (see `ematch'`).

    if config(g).mark_instances() {
        insert_instances(g, s.instance_map());
    }
    Ok(g.with_state(|st| *st.to_goal_state().ematch().num_instances() != num_instances))
}

/// `ematchOnly.go |>.run`: `thms` matched (not modulo the term order) unless a limit is
/// reached, from the default context and search state; the final search state.
fn ematch_only_run(g: &mut GoalM<'_>, thms: &LArray<EMatchTheorem>) -> Res<SearchState> {
    let ctx = default_ctx();
    let (r, s) = StateLayer::run(default_search_state(), g.reborrow(), |sl| -> Res<()> {
        let mut em = ReaderLayer::new(&ctx, sl.reborrow());
        let c = ctx.clone().with_use_mt(false);
        em.with_ctx(&c, |em| {
            if limits_exceeded(em.inner_mut().inner_mut())? {
                return Ok(());
            }
            for thm in thms.iter() {
                crate::grind::e_match::ematch_theorem(em, thm.clone())?;
            }
            Ok(())
        })
    });
    r?;
    Ok(s)
}

/// `EMatch.M.run x` (`EMatch.lean`): `x` with the default context and search state, its result
/// and final search state.
#[lean_obj::lean_export("Lean.Meta.Grind.EMatch.M.run", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_m_run(g: &mut GoalM<'_>, x: Obj) -> Res<lean_types::Prod<Obj, SearchState>> {
    let ctx = default_ctx();
    let (r, s) = StateLayer::run(default_search_state(), g.reborrow(), |sl| -> Res<Obj> {
        let mut em = ReaderLayer::new(&ctx, sl.reborrow());
        lean_obj::closure::Closure::cast_ref(&x)
            .call(&mut em, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    });
    Ok(<lean_types::Prod<Obj, SearchState> as lean_types::ProdApi<Obj, SearchState>>::new(r?, s))
}

/// `EMatch.M.run' x` (`EMatch.lean`): `x`'s result with the default context and search state.
#[lean_obj::lean_export("Lean.Meta.Grind.EMatch.M.run'", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_m_run_prime(g: &mut GoalM<'_>, x: Obj) -> Res<Obj> {
    use lean_types::ProdApi;
    Ok(entry_m_run(g, x)?.fst().clone())
}

/// The options of the goal's `CoreM` context (`getOptions`).
fn goal_options(g: &mut GoalM<'_>) -> lean_types::lean::data::options::Options {
    crate::env::core_m_ops::checked_options(crate::grind::handles::core(g).ctx())
}

thread_local! {
    /// The actions of this thread's `profileit_goal` calls in progress, innermost last: the Lean
    /// closure `profileitIOUnsafe` applies (on this thread, before it returns) takes its action
    /// from here, so it captures no Lean value (spec 003 FR13).
    static PROFILE_ACTIONS_GOAL: std::cell::RefCell<
        Vec<Box<dyn Fn(&mut GoalM<'_>) -> Result<Obj, Obj>>>,
    > = const { std::cell::RefCell::new(Vec::new()) };
}

/// `profileitM Exception category opts x` in `GoalM`: `x` timed under `category` (Lean's
/// `profileitIOUnsafe` over the action applied to the handle's context), as slean-meta's
/// `profileit_meta` does in `MetaM`.
fn profileit_goal<T: Value>(
    g: &mut GoalM<'_>,
    category: &str,
    opts: &lean_types::lean::data::options::Options,
    x: impl Fn(&mut GoalM<'_>) -> Res<Option<T>> + 'static,
) -> Res<Option<T>> {
    use lean_obj::closure::Closure;
    use lean_types::monad::GoalFamily;
    let depth = PROFILE_ACTIONS_GOAL.with(|s| {
        let mut s = s.borrow_mut();
        s.push(Box::new(move |g| match x(g) {
            Ok(v) => Ok(lean_types::Option::from_option(v).into_obj()),
            Err(e) => Err(e.into_obj()),
        }));
        s.len()
    });
    let action = Closure::from_monadic_fn::<GoalFamily>(0, |g, _| {
        let f = PROFILE_ACTIONS_GOAL
            .with(|s| s.borrow_mut().pop())
            .expect("profileit_goal: the action of this thread's profileitIOUnsafe call");
        f(g)
    });
    // The action applied to the handle's context arguments: an `EIO Exception (Option T)`.
    let n = <GoalM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn_with(vec![action.into_obj()], n + 1, |caps, mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(Closure::cast_ref(&caps[0]).clone().apply(args)))
    });
    let eio = bind
        .call(g, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    let r: Res<lean_types::Option<T>> =
        ::lean_obj::retype_result(crate::data::util::profile::profileit_io_unsafe(
            &lean_obj::LString::new(category),
            opts,
            eio,
            Name::anonymous(),
        ));
    // The action is gone once applied; drop it if it was not.
    PROFILE_ACTIONS_GOAL.with(|s| s.borrow_mut().truncate(depth - 1));
    r.map(|o| o.get().cloned())
}

/// `ematchCore extraThms`' C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.ematchCore",
    boxed
)]
pub fn entry_ematch_core(g: &mut GoalM<'_>, extra: LArray<EMatchTheorem>) -> Res<InstanceMap> {
    ematch_core(g, &extra)
}
