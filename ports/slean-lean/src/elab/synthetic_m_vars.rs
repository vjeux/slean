//! Port of Lean v4.37.0's `src/Lean/Elab/SyntheticMVars.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the drivers around `synthesizeSyntheticMVars` (which, with the synthesis loop's
//! mutual block, stays compiled for now).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::term::term_elab_m::SyntheticMVarKindView;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, OptionApi};

type TermResult<T> = Result<T, Exception>;

use lean_types::lean::elab::synthetic_m_vars::PostponeBehavior;

const YES: u8 = PostponeBehavior::Yes as u8;
const NO: u8 = PostponeBehavior::No as u8;

/// `PostponeBehavior.ofBool b`.
#[lean_obj::lean_export("Lean.Elab.Term.PostponeBehavior.ofBool", boxed, ret_repr = u8)]
pub fn postpone_behavior_of_bool(b: bool) -> PostponeBehavior {
    if b {
        PostponeBehavior::Yes
    } else {
        PostponeBehavior::No
    }
}

/// `synthesizeSyntheticMVarsNoPostponing ignoreStuckTC`.
#[lean_obj::lean_export("Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing", boxed)]
pub fn synthesize_synthetic_mvars_no_postponing(
    m: &mut TermM<'_>,
    ignore_stuck_tc: bool,
) -> TermResult<()> {
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
        m,
        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(NO),
        ignore_stuck_tc,
    )?;
    Ok(())
}

/// `synthesizeUsingDefaultLoop`: `synthesizeUsingDefault` and a postponing synthesis pass until
/// the former makes no progress.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeUsingDefaultLoop",
    boxed
)]
pub fn synthesize_using_default_loop(m: &mut TermM<'_>) -> TermResult<()> {
    while crate::elab::synthetic_m_vars::synthesize_using_default(m)? {
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
            m,
            lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(YES),
            false,
        )?;
    }
    Ok(())
}

/// `synthesizeSyntheticMVarsUsingDefault`.
#[lean_obj::lean_export("Lean.Elab.Term.synthesizeSyntheticMVarsUsingDefault", boxed)]
pub fn synthesize_synthetic_mvars_using_default(m: &mut TermM<'_>) -> TermResult<()> {
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
        m,
        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(YES),
        false,
    )?;
    synthesize_using_default_loop(m)
}

/// The shared part of `withSynthesizeImp` and `withSynthesizeLightImp`: `k` with no pending
/// metavariables, then `after`; the saved pending metavariables are appended back after (also on
/// error).
fn with_pending_saved<T>(
    m: &mut TermM<'_>,
    k: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
    after: impl FnOnce(&mut TermM<'_>) -> TermResult<()>,
) -> TermResult<T> {
    let saved = m.with_state(|s| s.pending_m_vars().clone());
    m.state().update(|s| s.with_pending_m_vars(List::nil()));
    let r = k(m).and_then(|a| after(m).map(|()| a));
    m.state().update(|s| {
        let mut v: Vec<MVarId> = s.pending_m_vars().iter().cloned().collect();
        v.extend(saved.iter().cloned());
        s.with_pending_m_vars(List::from_vec(v))
    });
    r
}

fn synthesize_after(postpone: u8) -> impl FnOnce(&mut TermM<'_>) -> TermResult<()> {
    move |m| {
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
            m,
            lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(postpone),
            false,
        )?;
        if postpone == YES {
            synthesize_using_default_loop(m)?;
        }
        Ok(())
    }
}

fn run(m: &mut TermM<'_>, k: &Obj) -> TermResult<Obj> {
    Closure::cast_ref(k)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// `withSynthesizeImp k postpone`: `k`, then the synthesis of the pending synthetic
/// metavariables it created.
#[lean_obj::lean_export("_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.withSynthesizeImp", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed, repr(x2 = u8))]
pub fn with_synthesize_imp(
    m: &mut TermM<'_>,
    k: Obj,
    postpone: PostponeBehavior,
) -> TermResult<Obj> {
    with_pending_saved(m, |m| run(m, &k), synthesize_after(postpone as u8))
}

/// `withSynthesizeLightImp k`: as `withSynthesizeImp k .yes`, without `synthesizeUsingDefault`.
#[lean_obj::lean_export("_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.withSynthesizeLightImp", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn with_synthesize_light_imp(m: &mut TermM<'_>, k: Obj) -> TermResult<Obj> {
    with_pending_saved(
        m,
        |m| run(m, &k),
        |m| {
            crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
                m,
                lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(YES),
                false,
            )
            .map(|_| ())
        },
    )
}

/// `elabTermAndSynthesize stx expectedType?`: `stx` elaborated, with every pending synthetic
/// metavariable it created synthesized.
#[lean_obj::lean_export("Lean.Elab.Term.elabTermAndSynthesize", boxed)]
pub fn elab_term_and_synthesize(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: lean_types::Option<Expr>,
) -> TermResult<Expr> {
    ::lean_obj::retype_result(crate::elab::term::term_elab_m::with_ref(
        m,
        &stx.clone(),
        |m| {
            let e = with_pending_saved(
                m,
                |m| crate::elab::term::term_elab_m::elab_term(m, stx, expected_type_q, true, true),
                synthesize_after(NO),
            )?;
            crate::elab::term::term_elab_m::instantiate_mvars_spec(m, e)
        },
    ))
}

/// `getSomeSyntheticMVarsRef`: the syntax of the first pending synthetic metavariable that has a
/// position, or `missing`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.getSomeSyntheticMVarsRef",
    boxed
)]
pub fn get_some_synthetic_mvars_ref(m: &mut TermM<'_>) -> TermResult<Syntax> {
    let pending = m.with_state(|s| s.pending_m_vars().clone());
    for mvar_id in pending.iter() {
        let decl = crate::elab::term::term_elab_m::get_synthetic_mvar_decl_q(m, mvar_id)?;
        if let Some(d) = decl.get() {
            if slean_init::core_data::init::prelude::syntax_get_pos_q(d.stx(), false)
                .get()
                .is_some()
            {
                return Ok(d.stx().clone());
            }
        }
    }
    Ok(lean_types::init::prelude::Syntax::missing())
}

/// The generic helpers `SyntheticMVars.lean` calls, in `TermElabM` (their compiled call-site
/// specializations are gone in the all-Rust binary; spec 040's refscan).
pub(crate) mod typed {
    use super::*;
    use crate::meta::basic::MetaOps as _;
    use lean_obj::Obj;
    use lean_obj::closure::Closure;

    fn mcmp(a: &MVarId, b: &MVarId) -> std::cmp::Ordering {
        use lean_types::lean::expr::MVarIdApi as _;
        slean_rt::containers::name::quick_cmp(a.name(), b.name())
    }

    /// `(·.erase mvarId)` on an `MVarIdMap`.
    pub(super) fn mvar_id_map_erase(k: &MVarId, t: Obj) -> Obj {
        use slean_rt::containers::tree_map::TreeMapExt as _;
        let t = lean_types::lean_std::data::tree_map::basic::TreeMap::<MVarId, Obj>::from_obj(t);
        t.erase(mcmp, k).into_obj()
    }

    /// `occursCheck mvarId e`.
    pub(super) fn occurs_check(m: &mut TermM<'_>, id: &MVarId, e: &Expr) -> bool {
        crate::meta::expr_def_eq::occurs_check(m.inner(), id, e)
    }

    /// `getDelayedMVarRoot mvarId`: through the delayed assignments' pending metavariables.
    pub(super) fn get_delayed_mvar_root(m: &mut TermM<'_>, mvar_id: MVarId) -> MVarId {
        use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi as _;
        let mut id = mvar_id;
        loop {
            let d = m.inner().with_mctx_ref(|mctx| {
                crate::data::vocab::metavar_context::get_delayed_mvar_assignment_core_q(mctx, &id)
                    .get()
                    .cloned()
            });
            match d {
                Some(d) => id = d.mvar_id_pending().clone(),
                None => return id,
            }
        }
    }

    /// `defaultInstanceExtension.getState env`.
    fn default_instances_state(
        env: &lean_types::lean::environment::LeanEnvironment,
    ) -> lean_types::lean::meta::instances::DefaultInstances {
        use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
        let ext_obj = crate::lean_globals::lean::meta::instances::DEFAULT_INSTANCE_EXTENSION.get();
        let ext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
            ext_obj,
        );
        let am = ext.to_env_extension().async_mode().clone();
        ::lean_obj::retype(crate::env::env_extension::simple_get_state(
            ::lean_obj::retype(
                crate::lean_globals::lean::meta::instances::INST_INHABITED_DEFAULT_INSTANCES
                    .get()
                    .clone(),
            ),
            ext_obj,
            env.clone(),
            &am,
            <lean_types::init::prelude::Name as lean_types::init::prelude::NameApi>::anonymous(),
        ))
    }

    fn lean_env(m: &TermM<'_>) -> lean_types::lean::environment::LeanEnvironment {
        use crate::core::rt::core_m::CoreOps as _;
        lean_types::lean::environment::LeanEnvironment::from_obj(m.inner().inner().env().into_obj())
    }

    /// `getDefaultInstancesPriorities`.
    pub(super) fn get_default_instances_priorities(m: &mut TermM<'_>) -> Obj {
        use lean_types::lean::meta::instances::DefaultInstancesApi as _;
        default_instances_state(&lean_env(m))
            .priorities()
            .clone()
            .into_obj()
    }

    /// `getDefaultInstances className`: none when absent; while exporting, only the instances in
    /// the environment.
    pub(super) fn get_default_instances(
        m: &mut TermM<'_>,
        class_name: &lean_types::init::prelude::Name,
    ) -> List<lean_types::Prod<lean_types::init::prelude::Name, lean_obj::Nat>> {
        get_default_instances_in(&lean_env(m), class_name)
    }

    /// `getDefaultInstances className` over the environment it reads.
    pub(crate) fn get_default_instances_in(
        env: &lean_types::lean::environment::LeanEnvironment,
        class_name: &lean_types::init::prelude::Name,
    ) -> List<lean_types::Prod<lean_types::init::prelude::Name, lean_obj::Nat>> {
        use lean_types::ProdApi as _;
        use lean_types::lean::environment::LeanEnvironmentApi as _;
        use lean_types::lean::meta::instances::DefaultInstancesApi as _;
        use slean_rt::containers::tree_map::TreeMapExt as _;
        type Insts = List<lean_types::Prod<lean_types::init::prelude::Name, lean_obj::Nat>>;
        let env = env.clone();
        let map: lean_types::lean_std::data::tree_map::basic::TreeMap<
            lean_types::init::prelude::Name,
            Insts,
        > = lean_obj::Value::from_obj(default_instances_state(&env).default_instances().clone());
        let insts = map
            .get(slean_rt::containers::name::quick_cmp, class_name)
            .cloned()
            .unwrap_or_else(List::nil);
        if env.is_exporting() {
            let kept: Vec<_> = insts
                .iter()
                .filter(|p| crate::env::environment::contains(env.clone(), p.fst().clone(), true))
                .cloned()
                .collect();
            List::from_vec(kept)
        } else {
            insts
        }
    }

    /// `instantiateExprMVars e`: `instantiateExprMVarsImp (← getMCtx) e`, then `setMCtx`.
    pub(super) fn instantiate_expr_mvars(m: &mut TermM<'_>, e: Expr) -> Expr {
        use lean_types::ProdApi as _;
        let mut out = None;
        m.inner_mut().modify_mctx(|mctx| {
            let r =
                lean_types::externs::lean::metavar_context::instantiate_expr_m_vars_imp(mctx, e);
            out = Some(r.snd().clone());
            r.fst().clone()
        });
        out.expect("set by the update")
    }

    /// `instantiateMVarDeclMVars mvarId` (TermElabM's `MonadMCtx` is MetaM's).
    pub(super) fn instantiate_mvar_decl_mvars(
        m: &mut TermM<'_>,
        mvar_id: MVarId,
    ) -> TermResult<()> {
        crate::meta::instantiate_mvar_decl::instantiate_mvar_decl_mvars(m.inner_mut(), &mvar_id);
        Ok(())
    }

    /// `(·.insert mvarId tree)` on the info state's `PersistentHashMap MVarId InfoTree`.
    pub(super) fn assignment_insert(
        map: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
            MVarId,
            lean_types::lean::elab::info_tree::types::InfoTree,
        >,
        k: MVarId,
        v: lean_types::lean::elab::info_tree::types::InfoTree,
    ) -> lean_types::lean::data::persistent_hash_map::PersistentHashMap<
        MVarId,
        lean_types::lean::elab::info_tree::types::InfoTree,
    > {
        use slean_rt::containers::PersistentHashMapExt as _;
        map.insert(k, v)
    }

    /// `Term.withoutTacticIncrementality cond act` in `TacticM`: `tacSnap?` dropped when `cond`
    /// (with Lean's `dbg_trace` under `trace.Elab.reuse` when there was an old snapshot).
    pub(super) fn without_tactic_incrementality(
        t: &mut lean_types::monad::TacticM<'_>,
        cond: bool,
        act: Obj,
    ) -> Result<Obj, lean_types::lean::exception::Exception> {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
        use lean_types::lean::language::basic::{SnapshotBundleApi as _, SyntaxGuardedApi as _};
        let run = |t: &mut lean_types::monad::TacticM<'_>| {
            Closure::cast_ref(&act)
                .call(t, vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        };
        let ctx = t.inner().ctx().clone();
        let Some(snap) = ctx.tac_snap_q().get().cloned() else {
            return run(t);
        };
        if !cond {
            return run(t);
        }
        if let Some(old) = snap.old_q().get() {
            let opts = t.inner().inner().inner().ctx().to_cold().options().clone();
            let reuse = crate::elab::quot::name(&["trace", "Elab", "reuse"]);
            if crate::data::data::options::get_bool(&opts, &reuse, false) {
                let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                    old.stx().clone(),
                    lean_types::Option::none(),
                    false,
                );
                let s = slean_init::core_data::init::data::format::basic::pretty(
                    f,
                    slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
                    lean_obj::Nat::from_u64(0),
                    lean_obj::Nat::from_u64(0),
                );
                let msg = lean_obj::LString::new(&format!(
                    "reuse stopped: guard failed at {}",
                    s.as_str()
                ));
                let k = Closure::from_fn_local(1, |_| Obj::boxed(0));
                let _: Obj = lean_types::externs::init::util::dbg_trace(msg, k.into_obj());
            }
        }
        let ctx = ctx.with_tac_snap_q(lean_types::Option::none());
        t.with_inner(|term| term.rebind(&ctx), run)
    }

    /// `withExporting (isExporting := e) x`: outside a module, or with the flag already `e`, `x`
    /// alone; otherwise the flag set for `x` and restored after it, error or not.
    pub(super) fn with_exporting(m: &mut TermM<'_>, x: Obj, is_exporting: bool) -> TermResult<Obj> {
        use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
        let run = |m: &mut TermM<'_>| {
            Closure::cast_ref(&x)
                .call(m, vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        };
        let env = lean_env(m);
        let (is_module, old) = (
            crate::env::environment::header(&env).is_module(),
            env.is_exporting(),
        );
        if !is_module || old == is_exporting {
            return run(m);
        }
        crate::meta::imports::meta_modify_env(m.inner_mut(), |env| {
            crate::env::environment::set_exporting(env, is_exporting)
        });
        let r = run(m);
        crate::meta::imports::meta_modify_env(m.inner_mut(), |env| {
            crate::env::environment::set_exporting(env, old)
        });
        r
    }
}

/// `isStuckTCUnchanged instMVar` (private): `instMVar` got stuck before (`stuckTCMVars`) and none
/// of the metavariables its goal was blocked on, nor itself, has been assigned since.
fn is_stuck_tc_unchanged(m: &mut TermM<'_>, inst_mvar: &MVarId) -> TermResult<bool> {
    use lean_types::lean::elab::term::term_elab_m::TermStateApi as _;
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use lean_types::{Prod, ProdApi as _};
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let Some(entry) = m.with_state(|s| {
        crate::elab::term::term_elab_m::tree_get(s.stuck_tcm_vars(), inst_mvar.as_obj(), |a, b| {
            slean_rt::containers::name::quick_cmp(
                lean_types::init::prelude::Name::cast_ref(a),
                lean_types::init::prelude::Name::cast_ref(b),
            )
        })
        .cloned()
    }) else {
        return Ok(false);
    };
    let entry = Prod::<
        lean_obj::LArray<MVarId>,
        lean_obj::LArray<lean_types::lean::level::LevelMVarId>,
    >::from_obj(entry);
    let (mvar_ids, level_mvar_ids) = (entry.fst().clone(), entry.snd().clone());
    let assigned = |m: &TermM<'_>, id: &MVarId| {
        m.inner()
            .with_state(|s| crate::meta::meta_basic::mctx_expr_assignment(s.mctx(), id).is_some())
    };
    if assigned(m, inst_mvar) {
        return Ok(false);
    }
    for id in mvar_ids.iter() {
        let delayed = m
            .inner()
            .with_state(|s| s.mctx().d_assignment().contains(id));
        if assigned(m, id) || delayed {
            return Ok(false);
        }
    }
    for l in level_mvar_ids.iter() {
        if m.inner()
            .with_state(|s| s.mctx().l_assignment().contains(l))
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `recordStuckTC instMVar` (private), in `instMVar`'s context: the metavariables its goal is
/// blocked on, recorded in `stuckTCMVars` when they are the only input that can change (the
/// instance metavariable unassigned, failures not ignored, no local instance type with
/// metavariables).
fn record_stuck_tc(m: &mut TermM<'_>, inst_mvar: &MVarId) -> TermResult<()> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::elab::term::term_elab_m::{ContextApi as _, TermStateApi as _};
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    let id = inst_mvar.clone();
    crate::elab::term::term_elab_m::with_mvar_context(m, &id.clone(), move |m| {
        let assigned = m
            .inner()
            .with_state(|s| crate::meta::meta_basic::mctx_expr_assignment(s.mctx(), &id).is_some());
        if assigned || m.ctx().ignore_tc_failures() {
            return Ok(());
        }
        let local_insts = m.inner().context().local_instances().clone();
        for li in local_insts.iter() {
            let ty =
                crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), li.fvar().clone())?;
            if crate::data::vocab::expr::has_mvar(&m.inner_mut().instantiate_mvars(ty)) {
                return Ok(());
            }
        }
        let ty = crate::meta::tactic_util::exports::get_type(m.inner_mut(), id.clone())?;
        let ty = m.inner_mut().instantiate_mvars(ty);
        let mvar_ids = crate::meta::collect_mvars::get_mvars(m.inner_mut(), &ty)?;
        let level_mvar_ids = {
            use lean_types::lean::util::collect_level_m_vars::StateApi as _;
            // `collectLevelMVars {} type`
            crate::data::util::collect_level_mvars::collect_level_mvars(
                lean_types::lean::util::collect_level_m_vars::State::from_obj(
                    crate::data::util::collect_level_mvars::inst_inhabited_state(),
                ),
                ty,
            )
            .result()
            .clone()
        };
        let value =
            lean_types::Prod::new(lean_obj::LArray::from_vec(mvar_ids), level_mvar_ids).into_obj();
        m.state().update(|s| {
            let map = crate::data::vocab::expr_odb::spec_entries::dtree_insert_mvar_id(
                id.clone().into_obj(),
                value,
                s.stuck_tcm_vars().clone(),
            );
            s.with_stuck_tcm_vars(map)
        });
        Ok(())
    })
}

/// `markAsResolved mvarId`: `mvarId` removed from the synthetic metavariables.
#[lean_obj::lean_export("_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.markAsResolved", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn mark_as_resolved(m: &mut TermM<'_>, mvar_id: &MVarId) -> TermResult<()> {
    m.state().update(|s| {
        let map = typed::mvar_id_map_erase(mvar_id, s.synthetic_m_vars().clone());
        s.with_synthetic_m_vars(map)
    });
    Ok(())
}

/// `runPendingTacticsAt e`: the tactic blocks of the unassigned metavariables in `e`, run now.
#[lean_obj::lean_export("Lean.Elab.Term.runPendingTacticsAt", boxed)]
pub fn run_pending_tactics_at(m: &mut TermM<'_>, e: Expr) -> TermResult<()> {
    let mvars = crate::meta::collect_mvars::exports::get_mvars(m.inner_mut(), e)?;
    for mvar_id in mvars.iter() {
        let mvar_id = typed::get_delayed_mvar_root(m, mvar_id.clone());
        let decl = crate::elab::term::term_elab_m::get_synthetic_mvar_decl_q(m, &mvar_id)?;
        let Some(d) = decl.get().cloned() else {
            continue;
        };
        if let SyntheticMVarKindView::Tactic {
            tactic_code,
            ctx,
            kind,
            ..
        } = d.kind().view()
        {
            let (code, kind) = (tactic_code.clone(), kind.clone());
            crate::elab::term::term_elab_m::with_saved_context_r(m, ctx, |m| {
                run_tactic(m, mvar_id.clone(), code, kind, true)?;
                mark_as_resolved(m, &mvar_id)
            })?;
        }
    }
    Ok(())
}

/// The keys of a `Std.TreeMap`/`TreeSet` tree (`inner size k v l r` or `leaf`), in its order.
fn tree_keys(t: &Obj, out: &mut Vec<Obj>) {
    if let Some(c) = t.ctor().filter(|c| c.tag() == 0) {
        tree_keys(c.field(3), out);
        out.push(c.field(1).clone());
        tree_keys(c.field(4), out);
    }
}

/// `getDefaultInstancesPriorities`, highest first.
fn default_instances_priorities(m: &mut TermM<'_>) -> TermResult<Vec<lean_obj::Nat>> {
    let set = typed::get_default_instances_priorities(m);
    let mut keys = Vec::new();
    tree_keys(&set, &mut keys);
    Ok(keys.into_iter().map(lean_obj::Nat::from_obj).collect())
}

/// `synthesizeUsingDefaultPrio.synthesizeUsingDefault mvarId`: `mvarId` synthesized with a
/// default instance, trying the priorities from the highest.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeUsingDefaultPrio.synthesizeUsingDefault",
    boxed
)]
pub fn synthesize_using_default_prio_synthesize_using_default(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
) -> TermResult<bool> {
    for prio in default_instances_priorities(m)? {
        if crate::elab::synthetic_m_vars::synthesize_using_default_prio(m, mvar_id.clone(), prio)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `synthesizeSomeUsingDefaultPrio prio`: the first pending type class problem (in creation
/// order) a default instance of priority `prio` solves, removed from the pending list.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeSomeUsingDefaultPrio",
    boxed
)]
pub fn synthesize_some_using_default_prio(
    m: &mut TermM<'_>,
    prio: lean_obj::Nat,
) -> TermResult<bool> {
    let mut pending: Vec<MVarId> = m.with_state(|s| s.pending_m_vars().iter().cloned().collect());
    pending.reverse();
    let mut new: List<MVarId> = List::nil();
    for (i, mvar_id) in pending.iter().enumerate() {
        let decl = crate::elab::term::term_elab_m::get_synthetic_mvar_decl_q(m, mvar_id)?;
        if let Some(d) = decl.get().cloned() {
            if matches!(d.kind().view(), SyntheticMVarKindView::TypeClass { .. }) {
                let solved = crate::elab::term::term_elab_m::with_ref(m, d.stx(), |m| {
                    crate::elab::synthetic_m_vars::synthesize_using_default_prio(
                        m,
                        mvar_id.clone(),
                        prio.clone(),
                    )
                })?;
                if solved {
                    // `pendingMVars.reverse ++ pendingMVarsNew`, `pendingMVars` the rest.
                    let mut v: Vec<MVarId> = pending[i + 1..].iter().rev().cloned().collect();
                    v.extend(new.iter().cloned());
                    m.state()
                        .update(|s| s.with_pending_m_vars(List::from_vec(v)));
                    return Ok(true);
                }
            }
        }
        new = List::cons(mvar_id.clone(), new);
    }
    Ok(false)
}

/// `synthesizeUsingDefault`: some pending type class problem solved with a default instance,
/// trying the priorities from the highest.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeUsingDefault",
    boxed
)]
pub fn synthesize_using_default(m: &mut TermM<'_>) -> TermResult<bool> {
    for prio in default_instances_priorities(m)? {
        if synthesize_some_using_default_prio(m, prio)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `resumeElabTerm stx expectedType? errToSorry`: `stx` elaborated again (without catching
/// postponement), turning errors into `sorry` only if both the context and `errToSorry` allow it.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.resumeElabTerm",
    boxed
)]
pub fn resume_elab_term(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: lean_types::Option<Expr>,
    err_to_sorry: bool,
) -> TermResult<Expr> {
    let ctx = m.ctx().clone();
    let e2s = ctx.err_to_sorry() && err_to_sorry;
    let ctx = ctx.with_err_to_sorry(e2s);
    m.with_ctx(&ctx, |m| {
        crate::elab::term::term_elab_m::elab_term(m, stx, expected_type_q, false, true)
    })
}

/// `synthesizeUsingDefaultPrio.synthesizePendingInstMVar' mvarId`: whether type class resolution
/// solves `mvarId` (in its context; the state is kept only when it does).
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeUsingDefaultPrio.synthesizePendingInstMVar'",
    boxed
)]
pub fn synthesize_pending_inst_mvar_prime(m: &mut TermM<'_>, mvar_id: MVarId) -> TermResult<bool> {
    use crate::elab::term::term_elab_m::{commit_when, try_catch, with_mvar_context};
    commit_when(m, |m| {
        with_mvar_context(m, &mvar_id, |m| {
            try_catch(
                m,
                |m| {
                    crate::elab::term::term_elab_m::synthesize_inst_mvar_core(
                        m,
                        mvar_id.clone(),
                        lean_types::Option::none(),
                        &lean_types::Option::none(),
                    )
                },
                |_, _| Ok(false),
            )
        })
    })
}

/// `synthesizeUsingDefaultPrio.synthesizeUsingInstancesStep mvarIds`: the metavariables type
/// class resolution does not solve.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeUsingDefaultPrio.synthesizeUsingInstancesStep",
    boxed
)]
pub fn synthesize_using_instances_step(
    m: &mut TermM<'_>,
    mvar_ids: List<MVarId>,
) -> TermResult<List<MVarId>> {
    let mut kept = Vec::new();
    for mvar_id in mvar_ids.iter() {
        if !synthesize_pending_inst_mvar_prime(m, mvar_id.clone())? {
            kept.push(mvar_id.clone());
        }
    }
    Ok(List::from_vec(kept))
}

/// `synthesizeUsingDefaultPrio.synthesizeUsingInstances mvarIds`: steps while they make progress.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeUsingDefaultPrio.synthesizeUsingInstances",
    boxed
)]
pub fn synthesize_using_instances(
    m: &mut TermM<'_>,
    mvar_ids: List<MVarId>,
) -> TermResult<List<MVarId>> {
    let mut mvar_ids = mvar_ids;
    loop {
        let before = mvar_ids.iter().count();
        let next = synthesize_using_instances_step(m, mvar_ids)?;
        if next.iter().count() < before {
            mvar_ids = next;
        } else {
            return Ok(next);
        }
    }
}

/// `synthesizeUsingDefaultPrio.synthesizeSomeUsingDefault? mvarIds`: the list without the first
/// metavariable a default instance solves, or `none`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeUsingDefaultPrio.synthesizeSomeUsingDefault?",
    boxed
)]
pub fn synthesize_some_using_default_q(
    m: &mut TermM<'_>,
    mvar_ids: List<MVarId>,
) -> TermResult<lean_types::Option<List<MVarId>>> {
    let ids: Vec<MVarId> = mvar_ids.iter().cloned().collect();
    for (i, mvar_id) in ids.iter().enumerate() {
        if synthesize_using_default_prio_synthesize_using_default(m, mvar_id.clone())? {
            // The ones before it, then the ones after it.
            let mut v: Vec<MVarId> = ids[..i].to_vec();
            v.extend(ids[i + 1..].iter().cloned());
            return Ok(lean_types::Option::some(List::from_vec(v)));
        }
    }
    Ok(lean_types::Option::none())
}

/// `synthesizeUsingDefaultPrio.synthesizePending mvarIds`: whether instances and default
/// instances solve them all.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeUsingDefaultPrio.synthesizePending",
    boxed
)]
pub fn synthesize_pending(m: &mut TermM<'_>, mvar_ids: List<MVarId>) -> TermResult<bool> {
    let mut mvar_ids = mvar_ids;
    loop {
        let rest = synthesize_using_instances(m, mvar_ids)?;
        if rest.is_nil() {
            return Ok(true);
        }
        match synthesize_some_using_default_q(m, rest)?.get().cloned() {
            Some(ids) => mvar_ids = ids,
            None => return Ok(false),
        }
    }
}

/// `synthesizeUsingDefaultPrio mvarId prio`: whether one of the default instances of priority
/// `prio` for `mvarId`'s class fully synthesizes it.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeUsingDefaultPrio",
    boxed
)]
pub fn synthesize_using_default_prio(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    prio: lean_obj::Nat,
) -> TermResult<bool> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    crate::elab::term::term_elab_m::with_mvar_context(m, &mvar_id.clone(), |m| {
        let decl =
            crate::meta::meta_basic::exports::mvar_id_get_decl(m.inner_mut(), mvar_id.clone())?;
        let class =
            crate::meta::basic_misc::exports::is_class_q(m.inner_mut(), decl.r#type().clone())?;
        let Some(class_name) = class.get().cloned() else {
            return Ok(false);
        };
        let instances = typed::get_default_instances(m, &class_name);
        for p in instances.iter() {
            if p.snd() == &prio
                && crate::elab::synthetic_m_vars::synthesize_using_default_prio_synthesize_using_default_instance(
                    m,
                    mvar_id.clone(),
                    p.fst().clone(),
                )?
            {
                return Ok(true);
            }
        }
        Ok(false)
    })
}

/// `TacticMVarKind.logError tacticCode kind`: the error for an auto-param tactic block that did
/// not synthesize its value.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.TacticMVarKind.logError",
    boxed
)]
pub fn tactic_mvar_kind_log_error(
    m: &mut TermM<'_>,
    tactic_code: &Syntax,
    kind: lean_types::lean::elab::term::term_elab_m::TacticMVarKind,
) -> TermResult<()> {
    use lean_types::lean::elab::term::term_elab_m::TacticMVarKindView;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let text = |s: &str| {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
    };
    let msg = match kind.view() {
        TacticMVarKindView::AutoParam { arg_name } => MessageData::compose(
            MessageData::compose(
                text("could not synthesize default value for parameter '"),
                crate::data::vocab::message::message_of_name(arg_name.clone()),
            ),
            text("' using tactics"),
        ),
        TacticMVarKindView::FieldAutoParam {
            field_name,
            struct_name,
        } => MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        text("could not synthesize default value for field '"),
                        crate::data::vocab::message::message_of_name(field_name.clone()),
                    ),
                    text("' of '"),
                ),
                crate::data::vocab::message::message_of_name(struct_name.clone()),
            ),
            text("' using tactics"),
        ),
        _ => return Ok(()),
    };
    crate::core::rt::log::log_error_at(m, &tactic_code, msg)?;
    Ok(())
}

/// `synthesizePendingInstMVar instMVar extraErrorMsg?`: type class resolution for `instMVar` in
/// its own context; an error is logged (and counts as done).
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizePendingInstMVar",
    boxed
)]
pub fn synthesize_pending_inst_mvar(
    m: &mut TermM<'_>,
    inst_mvar: MVarId,
    extra_error_msg_q: lean_types::Option<lean_types::lean::message::MessageData>,
) -> TermResult<bool> {
    use lean_types::lean::exception::ExceptionView;
    crate::elab::term::term_elab_m::with_mvar_context(m, &inst_mvar.clone(), |m| {
        let r = crate::elab::term::term_elab_m::synthesize_inst_mvar_core(
            m,
            inst_mvar,
            lean_types::Option::none(),
            &extra_error_msg_q,
        );
        lean_obj::except::try_catch(
            m,
            |_| r,
            |m, ex| {
                if matches!(ex.view(), ExceptionView::Error { .. }) {
                    crate::core::rt::log::log_exception(m, &ex)?;
                    return Ok(true);
                }
                // `unreachable!`, as Lean reports it.
                let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                    &lean_obj::LString::new("Lean.Elab.SyntheticMVars"),
                    &lean_obj::LString::new(
                        "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizePendingInstMVar",
                    ),
                    lean_obj::Nat::from_u64(86),
                    lean_obj::Nat::from_u64(26),
                    &lean_obj::LString::new("unreachable code has been reached"),
                );
                crate::core::rt::monad_env::panic_throw_default(msg)
            },
        )
    })
}

/// `List.toOxford` on strings (`HasOxfordStrings String`).
fn oxford(xs: &[String]) -> String {
    match xs {
        [] => String::new(),
        [a] => a.clone(),
        [a, b] => format!("{a} and {b}"),
        [a, b, c] => format!("{a}, {b}, and {c}"),
        [a, rest @ ..] => format!("{a}, {}", oxford(rest)),
    }
}

/// `explainStuckTypeclassProblem typeclassProblem`: a note on the class's input arguments that
/// still hold metavariables, when that is why resolution is stuck.
#[lean_obj::lean_export("Lean.Elab.Term.explainStuckTypeclassProblem", boxed)]
pub fn explain_stuck_typeclass_problem(
    m: &mut TermM<'_>,
    typeclass_problem: Expr,
) -> TermResult<lean_types::Option<lean_types::lean::message::MessageData>> {
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let none = || Ok(lean_types::Option::none());
    let mut args: Vec<Expr> = Vec::new();
    let mut ty = typeclass_problem;
    while let ExprView::App { r#fn: f, arg: a } = ty.view() {
        let (f, a) = (f.clone(), a.clone());
        args.insert(0, a);
        ty = f;
    }
    let ExprView::Const { decl_name, .. } = ty.view() else {
        return none();
    };
    let name = decl_name.clone();
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let Some(defn) = crate::env::environment::find_const_val_q(env, name.clone(), false)
        .get()
        .cloned()
    else {
        return none();
    };
    let mut kind = defn.r#type().clone();
    let mut stuck: Vec<u64> = Vec::new();
    let mut simple_mvars = true;
    for (ord, arg) in args.iter().enumerate() {
        let ExprView::ForallE {
            binder_type, body, ..
        } = kind.view()
        else {
            return none();
        };
        let (arg_type, rest) = (binder_type.clone(), body.clone());
        kind = rest;
        if !(crate::data::vocab::expr2::is_out_param(&arg_type)
            || crate::data::vocab::expr2::is_semi_out_param(&arg_type))
        {
            let arg = typed::instantiate_expr_mvars(m, arg.clone());
            if matches!(arg.view(), ExprView::Mvar { .. }) {
                stuck.push(ord as u64);
            } else if arg.has_expr_mvar() {
                // `(arg.collectMVars {}).result.size > 0`.
                stuck.push(ord as u64);
                simple_mvars = false;
            }
        }
    }
    if !matches!(kind.view(), ExprView::Sort { .. }) {
        return none();
    }
    let n = stuck.len();
    if n == 0 {
        return none();
    }
    let plural = |s: &'static str, p: &'static str| if n == 1 { s } else { p };
    let contain_mvars = if simple_mvars {
        plural("is a metavariable", "are metavariables")
    } else {
        plural("contains metavariables", "contain metavariables")
    };
    let the_type_arguments = if args.len() == 1 {
        "the type argument".to_string()
    } else {
        let ords: Vec<String> = stuck
            .iter()
            .map(|i| {
                crate::elab::error_utils::to_ordinal(&lean_obj::Nat::from_u64(i + 1))
                    .as_str()
                    .to_string()
            })
            .collect();
        format!(
            "the {} type {}",
            oxford(&ords),
            plural("argument", "arguments")
        )
    };
    let text = |s: &str| {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
    };
    let c = MessageData::compose;
    let body = c(
        c(
            c(
                c(
                    c(
                        c(
                            c(
                                c(
                                    text(
                                        "Lean will not try to resolve this typeclass instance problem because ",
                                    ),
                                    text(&the_type_arguments),
                                ),
                                text(" to `"),
                            ),
                            crate::data::vocab::message_format::of_const_name_port(name, false),
                        ),
                        text("` "),
                    ),
                    text(contain_mvars),
                ),
                text(". "),
            ),
            text(plural("This argument", "These arguments")),
        ),
        text(" must be fully determined before Lean will try to resolve the typeclass."),
    );
    let nat = lean_types::init::prelude::Name::str(
        lean_types::init::prelude::Name::anonymous(),
        lean_obj::LString::new("Nat"),
    );
    let hint = c(
        c(
            text(
                "Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `",
            ),
            crate::data::vocab::message_format::of_const_name_port(nat, false),
        ),
        text(
            "`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.",
        ),
    );
    Ok(lean_types::Option::some(c(
        crate::data::vocab::message::message_note(body),
        crate::data::vocab::message::message_hint_prime(hint),
    )))
}

/// `withoutPostponing x` for a Rust action `x`.
fn without_postponing_r<T>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
) -> TermResult<T> {
    let ctx = m.ctx().clone().with_may_postpone(false);
    m.with_ctx(&ctx, x)
}

/// `processPostponedUniverseConstraints`: the postponed universe constraints solved, or Lean's
/// "stuck" errors.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.processPostponedUniverseConstraints",
    boxed
)]
pub fn process_postponed_universe_constraints(m: &mut TermM<'_>) -> TermResult<()> {
    if !crate::meta::meta_basic::exports::process_postponed(m.inner_mut(), false, true)? {
        crate::elab::synthetic_m_vars::throw_stuck_at_universe_cnstr(m)?;
    }
    Ok(())
}

/// `synthesizeSyntheticMVars.loop`: synthesis steps while they make progress, then (unless
/// `postpone` is `.yes`) the fallbacks: no postponing, default instances, errors, tactic blocks,
/// and finally the stuck errors when `postpone` is `.no`. Each round is one recursion level.
pub fn synthesize_synthetic_mvars_loop(
    m: &mut TermM<'_>,
    postpone: PostponeBehavior,
    ignore_stuck_tc: bool,
) -> TermResult<()> {
    let r = get_some_synthetic_mvars_ref(m)?;
    crate::elab::term::term_elab_m::with_ref(m, &r, |m| {
        crate::elab::term::term_elab_m::with_inc_rec_depth(m, |m| {
            if m.with_state(|s| s.pending_m_vars().is_nil()) {
                return Ok(());
            }
            let again =
                |m: &mut TermM<'_>| synthesize_synthetic_mvars_loop(m, postpone, ignore_stuck_tc);
            if crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_step(m, false, false)? {
                return again(m);
            }
            if postpone != PostponeBehavior::Yes {
                if without_postponing_r(m, |m| {
                    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_step(m, true, false)
                })? {
                    return again(m);
                }
                if synthesize_using_default(m)? {
                    return again(m);
                }
                if without_postponing_r(m, |m| {
                    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_step(m, false, false)
                })? {
                    return again(m);
                }
                if crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_step(m, false, true)? {
                    return again(m);
                }
                if postpone == PostponeBehavior::No {
                    crate::elab::synthetic_m_vars::report_stuck_synthetic_mvars(
                        m,
                        ignore_stuck_tc,
                    )?;
                }
            }
            Ok(())
        })
    })
}

/// `synthesizeSyntheticMVars.loop ()` as compiled code calls it.
#[lean_obj::lean_export("_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeSyntheticMVars.loop", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7, x8 borrowed, void), red_arg_boxed, repr(x0 = u8))]
pub fn synthesize_synthetic_mvars_loop_entry(
    m: &mut TermM<'_>,
    postpone: PostponeBehavior,
    ignore_stuck_tc: bool,
    _unit: Obj,
) -> TermResult<()> {
    synthesize_synthetic_mvars_loop(m, postpone, ignore_stuck_tc)
}

/// `synthesizeSyntheticMVars postpone ignoreStuckTC`: the pending synthetic metavariables
/// synthesized as far as `postpone` allows; with `.no`, the postponed universe constraints too.
#[lean_obj::lean_export("Lean.Elab.Term.synthesizeSyntheticMVars", boxed, repr(x0 = u8))]
pub fn synthesize_synthetic_mvars(
    m: &mut TermM<'_>,
    postpone: PostponeBehavior,
    ignore_stuck_tc: bool,
) -> TermResult<()> {
    synthesize_synthetic_mvars_loop(m, postpone, ignore_stuck_tc)?;
    if postpone == PostponeBehavior::No {
        process_postponed_universe_constraints(m)?;
    }
    Ok(())
}

/// `List.mergeSort xs le`: Lean's definition (stable; its tail-recursive implementation is proved
/// equal for every `le`), including the split `splitAt ((n+1)/2)`.
fn merge_sort<T: Clone>(xs: Vec<T>, le: &impl Fn(&T, &T) -> bool) -> Vec<T> {
    if xs.len() <= 1 {
        return xs;
    }
    let k = xs.len().div_ceil(2);
    let r = merge_sort(xs[k..].to_vec(), le);
    let l = merge_sort(xs[..k].to_vec(), le);
    let mut out = Vec::with_capacity(l.len() + r.len());
    let (mut i, mut j) = (0, 0);
    while i < l.len() && j < r.len() {
        if le(&l[i], &r[j]) {
            out.push(l[i].clone());
            i += 1;
        } else {
            out.push(r[j].clone());
            j += 1;
        }
    }
    out.extend_from_slice(&l[i..]);
    out.extend_from_slice(&r[j..]);
    out
}

/// `reportStuckSyntheticMVars ignoreStuckTC`: the stuck errors of the pending synthetic
/// metavariables (which are cleared), non-instance problems first, then instance problems by
/// increasing syntactic range.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.reportStuckSyntheticMVars",
    boxed
)]
pub fn report_stuck_synthetic_mvars(m: &mut TermM<'_>, ignore_stuck_tc: bool) -> TermResult<()> {
    use lean_types::lean::elab::term::term_elab_m::SyntheticMVarDecl;
    let pending = m.with_state(|s| s.pending_m_vars().clone());
    m.state().update(|s| s.with_pending_m_vars(List::nil()));
    let mut with_decls: Vec<(MVarId, SyntheticMVarDecl)> = Vec::new();
    for mvar_id in pending.iter() {
        if let Some(d) = crate::elab::term::term_elab_m::get_synthetic_mvar_decl_q(m, mvar_id)?
            .get()
            .cloned()
        {
            with_decls.push((mvar_id.clone(), d));
        }
    }
    let range = |d: &SyntheticMVarDecl| {
        crate::data::vocab::syntax::get_range_q(d.stx(), false)
            .get()
            .map(|r| (r.start().view().clone(), r.stop().view().clone()))
    };
    let is_tc =
        |d: &SyntheticMVarDecl| matches!(d.kind().view(), SyntheticMVarKindView::TypeClass { .. });
    let le = |a: &(MVarId, SyntheticMVarDecl), b: &(MVarId, SyntheticMVarDecl)| -> bool {
        match (is_tc(&a.1), is_tc(&b.1)) {
            (true, true) => match (range(&a.1), range(&b.1)) {
                (Some((s1, e1)), Some((s2, e2))) => {
                    let (b1, b2) = (e1.sub(&s1), e2.sub(&s2));
                    if b1 != b2 { b1 <= b2 } else { s1 <= s2 }
                }
                (None, _) => false,
                _ => true,
            },
            (true, false) => false,
            _ => true,
        }
    };
    for (mvar_id, decl) in merge_sort(with_decls, &le) {
        crate::elab::synthetic_m_vars::report_stuck_synthetic_mvar(
            m,
            mvar_id,
            decl,
            ignore_stuck_tc,
        )?;
    }
    Ok(())
}

static ELAB_RESUME: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| crate::elab::options::name_of(&["Elab", "resume"]));
static ELAB_POSTPONE: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| crate::elab::options::name_of(&["Elab", "postpone"]));

fn fmt_msg(s: &str) -> lean_types::lean::message::MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::new(s)))
}

/// `synthesizeSyntheticMVarsStep postponeOnError runTactics`: one pass over the pending synthetic
/// metavariables, oldest first; whether at least one was synthesized.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeSyntheticMVarsStep",
    boxed
)]
pub fn synthesize_synthetic_mvars_step(
    m: &mut TermM<'_>,
    postpone_on_error: bool,
    run_tactics: bool,
) -> TermResult<bool> {
    use lean_types::lean::elab::term::term_elab_m::{ContextApi as _, TermStateApi as _};
    use lean_types::lean::expr::ExprApi as _;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let may_postpone = m.ctx().may_postpone();
    let msg = Closure::from_fn(1, move |_args| {
        let text = |s: &str| {
            crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
                s,
            ))
        };
        let b = |v: bool| fmt_msg(if v { "true" } else { "false" });
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    text("resuming synthetic metavariables, mayPostpone: "),
                    b(may_postpone),
                ),
                text(", postponeOnError: "),
            ),
            b(postpone_on_error),
        )
        .into_obj()
    });
    crate::elab::term::term_elab_m::trace_at_cmd_pos(m, ELAB_RESUME.get().clone(), msg.into_obj())?;
    let pending = m.with_state(|s| s.pending_m_vars().clone());
    let items: Vec<MVarId> = pending.iter().cloned().collect();
    m.state().update(|s| s.with_pending_m_vars(List::nil()));
    // `filterRevM`: oldest first; the kept ones keep the list's order.
    let mut kept: Vec<MVarId> = Vec::new();
    for mvar_id in items.iter().rev() {
        crate::env::core_m_ops::check_system(
            m.inner_mut().inner_mut(),
            lean_obj::LString::new("synthesize pending MVars"),
        )?;
        if crate::core::rt::trace::is_tracing_enabled_for(m.inner().inner(), ELAB_POSTPONE.get()) {
            let id = mvar_id.clone();
            let msg = crate::elab::term::term_elab_m::with_mvar_context(m, mvar_id, move |m| {
                use crate::core::rt::trace::TraceM as _;
                let text = crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new("resuming "),
                );
                m.add_message_context(MessageData::compose(
                    text,
                    crate::data::vocab::message_format::of_expr_port(Expr::mvar(id)),
                ))
            })?;
            crate::core::rt::trace::add_trace(m, ELAB_POSTPONE.get(), msg)?;
        }
        let succeeded = crate::elab::synthetic_m_vars::synthesize_synthetic_mvar(
            m,
            mvar_id.clone(),
            postpone_on_error,
            run_tactics,
        )?;
        if succeeded {
            mark_as_resolved(m, mvar_id)?;
        }
        crate::core::rt::trace::trace(m, ELAB_POSTPONE.get(), move || {
            fmt_msg(if succeeded {
                "succeeded"
            } else {
                "not ready yet"
            })
        })?;
        if !succeeded {
            kept.push(mvar_id.clone());
        }
    }
    kept.reverse();
    let remaining_len = kept.len();
    m.state().update(|s| {
        let mut all: Vec<MVarId> = s.pending_m_vars().iter().cloned().collect();
        all.extend(kept);
        s.with_pending_m_vars(List::from_vec(all))
    });
    Ok(items.len() != remaining_len)
}

/// `withSynthesize (postpone := postpone) k` for a Rust `k`.
pub fn with_synthesize<T>(
    m: &mut TermM<'_>,
    k: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
    postpone: u8,
) -> TermResult<T> {
    with_pending_saved(m, k, synthesize_after(postpone))
}

static COE_EXPANSION_TRACE: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| {
        crate::elab::options::name_of(&["Lean", "Elab", "Term", "CoeExpansionTrace"])
    });

/// `synthesizeSyntheticMVar mvarId postponeOnError runTactics`: one attempt at a pending
/// synthetic metavariable (instance, coercion, postponed term or tactic block); `true` when it is
/// now solved.

#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeSyntheticMVar",
    boxed
)]
pub fn synthesize_synthetic_mvar(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    postpone_on_error: bool,
    run_tactics: bool,
) -> TermResult<bool> {
    use lean_types::lean::elab::term::term_elab_m::SyntheticMVarDeclApi;
    let Some(decl) = crate::elab::term::term_elab_m::get_synthetic_mvar_decl_q(m, &mvar_id)?
        .get()
        .cloned()
    else {
        return Ok(true);
    };
    let stx = decl.stx().clone();
    let kind = decl.kind().clone();
    crate::elab::term::term_elab_m::with_ref(m, &stx.clone(), move |m| match kind.view() {
        SyntheticMVarKindView::TypeClass { extra_error_msg_q } => {
            if is_stuck_tc_unchanged(m, &mvar_id)? {
                return Ok(false);
            }
            if synthesize_pending_inst_mvar(m, mvar_id.clone(), extra_error_msg_q.clone())? {
                return Ok(true);
            }
            record_stuck_tc(m, &mvar_id)?;
            Ok(false)
        }
        SyntheticMVarKindView::Coe {
            expected_type, e, ..
        } => {
            let (expected_type, e) = (expected_type.clone(), e.clone());
            crate::elab::term::term_elab_m::with_mvar_context(m, &mvar_id.clone(), move |m| {
                let (e2, et2) = (e.clone(), expected_type.clone());
                let defeq = crate::elab::app::with_transparency_m(
                    m.inner_mut(),
                    lean_types::init::meta_types::TransparencyMode::Default,
                    |m| {
                        let ty = crate::meta::infer_type::exports::infer_type_imp(m, e2)?;
                        crate::meta::meta_basic::exports::is_expr_def_eq(m, ty, et2)
                    },
                )?;
                if defeq && typed::occurs_check(m, &mvar_id, &e) {
                    crate::elab::builtin_term::mvar_id_assign_spec(m, mvar_id.clone(), e)?;
                    return Ok(true);
                }
                let r = crate::meta::coe::exports::coerce_collecting_names_q(
                    m.inner_mut(),
                    e,
                    expected_type,
                )?;
                if let lean_types::lean::data::l_option::LOptionView::Some { a0: p } = r.view() {
                    use lean_types::lean::elab::info_tree::types::{
                        CustomInfo, CustomInfoApi, Info, InfoApi,
                    };
                    use lean_types::{Prod, ProdApi};
                    let p = Prod::<Expr, List<lean_types::init::prelude::Name>>::from_obj(
                        p.as_obj().clone(),
                    );
                    let (coerced, names) = (p.fst().clone(), p.snd().clone());
                    // `Dynamic.mk (CoeExpansionTrace.mk names)`: the type name paired with the value.
                    let value = Prod::<
                        lean_types::init::prelude::Name,
                        List<lean_types::init::prelude::Name>,
                    >::new(COE_EXPANSION_TRACE.get().clone(), names);
                    let info = Info::of_custom_info(CustomInfo::mk(stx.clone(), value.into_obj()));
                    crate::elab::info_tree::main::push_info_leaf(m, info);
                    if typed::occurs_check(m, &mvar_id, &coerced) {
                        crate::elab::builtin_term::mvar_id_assign_spec(
                            m,
                            mvar_id.clone(),
                            coerced,
                        )?;
                        return Ok(true);
                    }
                }
                Ok(false)
            })
        }
        SyntheticMVarKindView::Postponed { ctx } => {
            crate::elab::synthetic_m_vars::resume_postponed(
                m,
                ctx.clone(),
                stx.clone(),
                mvar_id,
                postpone_on_error,
            )
        }
        SyntheticMVarKindView::Tactic {
            tactic_code,
            ctx,
            kind,
            delay_on_m_vars,
        } => {
            let (tactic_code, kind, delay) = (tactic_code.clone(), kind.clone(), delay_on_m_vars);
            let k = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
                0,
                move |m, _args| {
                    (|| -> TermResult<bool> {
                        if !run_tactics {
                            return Ok(false);
                        }
                        if delay {
                            let ty = crate::meta::tactic_util::exports::get_type(
                                m.inner_mut(),
                                mvar_id.clone(),
                            )?;
                            let ty = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, ty)?;
                            if crate::data::vocab::expr::has_expr_mvar_ex(ty) {
                                return Ok(false);
                            }
                        }
                        run_tactic(m, mvar_id.clone(), tactic_code.clone(), kind.clone(), true)?;
                        Ok(true)
                    })()
                    .map(|b| lean_obj::Obj::boxed(b as usize))
                    .map_err(|e| e.into_obj())
                },
            );
            let r =
                crate::elab::term::term_elab_m::with_saved_context(m, ctx.clone(), k.into_obj())?;
            Ok(r.unbox().unwrap_or(0) != 0)
        }
        _ => unreachable!("SyntheticMVarKind has four constructors"),
    })
}

/// `reportStuckSyntheticMVar mvarId mvarDecl ignoreStuckTC`: the error for a synthetic
/// metavariable that could not be solved (stuck instance, coercion or tactic block).
#[lean_obj::lean_export("Lean.Elab.Term.reportStuckSyntheticMVar", boxed)]
pub fn report_stuck_synthetic_mvar(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    mvar_decl: lean_types::lean::elab::term::term_elab_m::SyntheticMVarDecl,
    ignore_stuck_tc: bool,
) -> TermResult<()> {
    use lean_obj::LString;
    use lean_types::lean::elab::term::term_elab_m::SyntheticMVarDeclApi;
    use lean_types::lean::message::MessageData;
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let stx = mvar_decl.stx().clone();
    let kind = mvar_decl.kind().clone();
    crate::elab::term::term_elab_m::with_ref(m, &stx, move |m| match kind.view() {
        SyntheticMVarKindView::TypeClass { extra_error_msg_q } => {
            let extra = crate::elab::term::term_elab_m::extra_msg_to_msg(extra_error_msg_q);
            if ignore_stuck_tc {
                return Ok(());
            }
            crate::elab::term::term_elab_m::with_mvar_context(m, &mvar_id.clone(), move |m| {
                use lean_types::lean::core_m::StateApi as _;
                let decl = crate::elab::term::term_elab_m::get_mvar_decl(m, mvar_id.clone())?;
                if m.inner()
                    .inner()
                    .with_state(|s| crate::data::vocab::message::has_errors(s.messages()))
                {
                    return Ok(());
                }
                let ty = decl.r#type().clone();
                let msg = match crate::elab::synthetic_m_vars::explain_stuck_typeclass_problem(
                    m,
                    ty.clone(),
                )?
                .get()
                .cloned()
                {
                    None => [
                        text(
                            "typeclass instance problem is stuck, it is often due to metavariables",
                        ),
                        crate::data::vocab::message_format::indent_expr_port(ty),
                        extra,
                    ]
                    .into_iter()
                    .reduce(MessageData::compose),
                    Some(note) => [
                        text("typeclass instance problem is stuck"),
                        crate::data::vocab::message_format::indent_expr_port(ty),
                        note,
                        extra,
                    ]
                    .into_iter()
                    .reduce(MessageData::compose),
                }
                .expect("nonempty");
                crate::core::rt::monad_env::throw_error::<_, Obj>(m, msg)?;
                unreachable!("throwError returns no value")
            })
        }
        SyntheticMVarKindView::Coe {
            header_q,
            expected_type,
            e,
            f_q,
            mk_error_msg_q,
        } => {
            let (header_q, expected_type, e, f_q, mk) = (
                header_q.clone(),
                expected_type.clone(),
                e.clone(),
                f_q.clone(),
                mk_error_msg_q.clone(),
            );
            crate::elab::term::term_elab_m::with_mvar_context(m, &mvar_id.clone(), move |m| {
                if let Some(mk) = mk.get().cloned() {
                    let msg = Closure::cast_ref(&mk)
                        .call(
                            m.inner_mut(),
                            vec![
                                mvar_id.clone().into_obj(),
                                expected_type.into_obj(),
                                e.into_obj(),
                            ],
                        )
                        .map_err(Exception::from_obj)?;
                    crate::core::rt::monad_env::throw_error::<_, Obj>(
                        m,
                        MessageData::from_obj(msg),
                    )?;
                    unreachable!("throwError returns no value");
                }
                use lean_types::init::data::format::basic::{Format, FormatApi};
                let header = match header_q.get() {
                    Some(h) => lean_types::Option::some(
                        crate::data::vocab::message::message_of_format(Format::text(h.clone())),
                    ),
                    None => lean_types::Option::none(),
                };
                let ety =
                    crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
                crate::elab::term::term_elab_m::throw_type_mismatch_error(
                    m.inner_mut(),
                    &header,
                    expected_type,
                    ety,
                    e,
                    f_q,
                    &lean_types::Option::none(),
                )?;
                unreachable!("throwTypeMismatchError returns no value")
            })
        }
        SyntheticMVarKindView::Tactic {
            ctx,
            delay_on_m_vars: true,
            ..
        } => {
            let mv = mvar_id.clone();
            let k = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
                0,
                move |m, _args| {
                    crate::elab::term::term_elab_m::with_mvar_context(m, &mv.clone(), |m| {
                        let decl = crate::elab::term::term_elab_m::get_mvar_decl(m, mv.clone())?;
                        let msg = MessageData::compose(
                            text("tactic execution is stuck, goal contains metavariables"),
                            crate::data::vocab::message_format::indent_expr_port(
                                decl.r#type().clone(),
                            ),
                        );
                        crate::core::rt::monad_env::throw_error::<_, Obj>(m, msg)
                    })
                    .map_err(|e| e.into_obj())
                },
            );
            crate::elab::term::term_elab_m::with_saved_context(m, ctx.clone(), k.into_obj())?;
            Ok(())
        }
        _ => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Elab.SyntheticMVars"),
                &LString::new("Lean.Elab.Term.reportStuckSyntheticMVar"),
                lean_obj::Nat::from_u64(339),
                lean_obj::Nat::from_u64(11),
                &LString::new("unreachable code has been reached"),
            );
            crate::core::rt::monad_env::panic_throw_default::<Obj>(msg)?;
            Ok(())
        }
    })
}

/// `throwStuckAtUniverseCnstr`: errors for the stuck universe constraints (one per constraint up
/// to orientation; the first one thrown).
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.throwStuckAtUniverseCnstr",
    boxed
)]
pub fn throw_stuck_at_universe_cnstr(m: &mut TermM<'_>) -> TermResult<()> {
    use lean_types::lean::meta::basic::{PostponedEntry, PostponedEntryApi, StateApi as _};
    let entries = m.inner().with_state(|s| s.postponed().clone());
    let entries = crate::data::data::persistent_array::to_array(&entries);
    let mut found: std::collections::HashSet<(
        lean_types::lean::level::Level,
        lean_types::lean::level::Level,
    )> = std::collections::HashSet::new();
    let mut unique: Vec<PostponedEntry> = Vec::new();
    for entry in entries.iter() {
        let (mut lhs, mut rhs) = (entry.lhs().clone(), entry.rhs().clone());
        if crate::data::vocab::level::norm_lt(&rhs, &lhs) {
            std::mem::swap(&mut lhs, &mut rhs);
        }
        if found.insert((lhs, rhs)) {
            unique.push(entry.clone());
        }
    }
    for entry in unique.iter().skip(1) {
        let msg = crate::meta::meta_basic::exports::mk_level_stuck_error_message(
            m.inner_mut(),
            entry.clone(),
        )?;
        crate::core::rt::log::log_error_at(m, entry.r#ref(), msg)?;
    }
    let first = unique.first().cloned().unwrap_or_else(|| {
        crate::lean_globals::lean::meta::basic::INST_INHABITED_POSTPONED_ENTRY_DEFAULT
            .get()
            .clone()
    });
    let msg = crate::meta::meta_basic::exports::mk_level_stuck_error_message(
        m.inner_mut(),
        first.clone(),
    )?;
    crate::elab::log::term_throw_error_at::<lean_obj::Obj>(m, first.r#ref(), msg)?;
    unreachable!("throwErrorAt returns no value")
}

/// `withInfoHole mvarId x` in `TermElabM`: the info trees `x` pushes are kept aside, its last one
/// recorded as the hole's assignment.
fn with_info_hole_term<A>(
    m: &mut TermM<'_>,
    mvar_id: &MVarId,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<A>,
) -> TermResult<A> {
    use crate::elab::info_tree::main::InfoTreeM;
    use lean_types::lean::elab::info_tree::types::InfoStateApi;
    if !m.get_info_state().enabled() {
        return x(m);
    }
    let saved = crate::elab::info_tree::main::get_reset_info_trees(m);
    let r = x(m);
    let mvar_id = mvar_id.clone();
    m.modify_info_state(move |s| {
        // The trees `x` pushed (usually one or two).
        let trees = crate::data::data::persistent_array::to_array(s.trees());
        if let Some(last) = trees.iter().last().cloned() {
            let assignment = typed::assignment_insert(s.assignment().clone(), mvar_id, last);
            s.with_trees(saved).with_assignment(assignment)
        } else {
            s.with_trees(saved)
        }
    });
    r
}

/// `resumePostponed savedContext stx mvarId postponeOnError`: the postponed term elaborated again
/// in its saved context; `false` when it is postponed again (or fails with `postponeOnError`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.resumePostponed",
    boxed
)]
pub fn resume_postponed(
    m: &mut TermM<'_>,
    saved_context: lean_types::lean::elab::term::term_elab_m::SavedContext,
    stx: Syntax,
    mvar_id: MVarId,
    postpone_on_error: bool,
) -> TermResult<bool> {
    use lean_types::lean::exception::ExceptionView;
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    let stx2 = stx.clone();
    crate::elab::term::term_elab_m::with_ref(m, &stx2, move |m| {
        crate::elab::term::term_elab_m::with_mvar_context(m, &mvar_id.clone(), move |m| {
            let s = crate::elab::term::term_elab_m::save_state(m)?;
            let (stx3, mv) = (stx.clone(), mvar_id.clone());
            let body = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
                0,
                move |m, _args| {
                    (|| -> TermResult<bool> {
                    let decl = crate::elab::term::term_elab_m::get_mvar_decl(m, mv.clone())?;
                    let expected_type = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, decl.r#type().clone())?;
                    let (stx4, mv2) = (stx3.clone(), mv.clone());
                    with_info_hole_term(m, &mv.clone(), move |m| {
                        let (stx5, et) = (stx4.clone(), expected_type.clone());
                        let x = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(0, move |m, _args| {
                            (|| -> TermResult<Expr> {
                                let result = crate::elab::synthetic_m_vars::resume_elab_term(
                                    m,
                                    stx5.clone(),
                                    lean_types::Option::some(et.clone()),
                                    !postpone_on_error,
                                )?;
                                crate::elab::term::term_elab_m::with_ref(m, &stx5.clone(), |m| {
                                    crate::elab::term::term_elab_m::ensure_has_type(m, lean_types::Option::some(et.clone()), result, lean_types::Option::none(), lean_types::Option::none())
                                })
                            })()
                            .map(Value::into_obj)
                            .map_err(|e| e.into_obj())
                        });
                        let result = crate::elab::term::term_elab_m::with_term_info_context_prime(
                            m,
                            <lean_types::init::prelude::Name as lean_types::init::prelude::NameApi>::anonymous(),
                            stx4.clone(),
                            x.into_obj(),
                            lean_types::Option::none(),
                            lean_types::Option::none(),
                            false,
                            false,
                        )?;
                        if typed::occurs_check(m, &mv2, &result) {
                            crate::elab::builtin_term::mvar_id_assign_spec(m, mv2.clone(), result)?;
                            Ok(true)
                        } else {
                            Ok(false)
                        }
                    })
                })()
                .map(|b| lean_obj::Obj::boxed(b as usize))
                .map_err(|e| e.into_obj())
                },
            );
            match crate::elab::term::term_elab_m::with_saved_context(
                m,
                saved_context.clone(),
                body.into_obj(),
            ) {
                Ok(r) => Ok(r.unbox().unwrap_or(0) != 0),
                Err(ex)
                    if crate::env::exception::is_interrupt(&ex)
                        || crate::env::core_m::is_runtime(ex.clone()) =>
                {
                    Err(ex)
                }
                Err(ex) => match ex.view() {
                    ExceptionView::Internal { id, .. } => {
                        if id.as_obj().unbox()
                            == crate::lean_globals::lean::elab::exception::POSTPONE_EXCEPTION_ID
                                .get()
                                .as_obj()
                                .unbox()
                        {
                            crate::elab::term::term_elab_m::saved_state_restore(m, s, true)?;
                            Ok(false)
                        } else {
                            Err(ex)
                        }
                    }
                    _ => {
                        if postpone_on_error {
                            crate::elab::term::term_elab_m::saved_state_restore(m, s, true)?;
                            Ok(false)
                        } else {
                            crate::core::rt::log::log_exception(m, &ex)?;
                            Ok(true)
                        }
                    }
                },
            }
        })
    })
}

/// `synthesizeSomeUsingDefaultPrio.visit prio pendingMVars pendingMVarsNew`: the first pending
/// instance problem (oldest first) solved by a default instance of priority `prio`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeSomeUsingDefaultPrio.visit",
    boxed
)]
pub fn synthesize_some_using_default_prio_visit(
    m: &mut TermM<'_>,
    prio: lean_obj::Nat,
    pending_mvars: lean_types::List<MVarId>,
    pending_mvars_new: lean_types::List<MVarId>,
) -> TermResult<bool> {
    use lean_types::ListApi as _;
    use lean_types::lean::elab::term::term_elab_m::{SyntheticMVarDeclApi as _, TermStateApi as _};
    let mut pending: Vec<MVarId> = pending_mvars.iter().cloned().collect();
    pending.reverse();
    let mut new = pending_mvars_new;
    while let Some(mvar_id) = pending.pop() {
        let Some(decl) = crate::elab::term::term_elab_m::get_synthetic_mvar_decl_q(m, &mvar_id)?
            .get()
            .cloned()
        else {
            new = lean_types::List::cons(mvar_id, new);
            continue;
        };
        if matches!(decl.kind().view(), SyntheticMVarKindView::TypeClass { .. }) {
            let (mv, p) = (mvar_id.clone(), prio.clone());
            let ok = crate::elab::term::term_elab_m::with_ref(m, &decl.stx().clone(), move |m| {
                synthesize_using_default_prio(m, mv, p)
            })?;
            if ok {
                // `pendingMVars.reverse ++ pendingMVarsNew`: the rest, newest first, then the visited.
                let mut rest = new;
                for mv in pending.iter().rev() {
                    rest = lean_types::List::cons(mv.clone(), rest);
                }
                m.state().update(|s| s.with_pending_m_vars(rest));
                return Ok(true);
            }
        }
        new = lean_types::List::cons(mvar_id, new);
    }
    Ok(false)
}

/// `synthesizeUsingDefaultPrio.synthesizeUsingDefaultInstance mvarId defaultInstance` (private in
/// Lean): `mvarId` assigned the default instance (its instance-implicit arguments then
/// synthesized), committed only on success.
#[lean_obj::lean_export(
    "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeUsingDefaultPrio.synthesizeUsingDefaultInstance",
    boxed
)]
pub fn synthesize_using_default_prio_synthesize_using_default_instance(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    default_instance: lean_types::init::prelude::Name,
) -> TermResult<bool> {
    use lean_types::ProdApi as _;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let cls = crate::elab::options::name_of(&["Elab", "defaultInstance"]);
    crate::elab::term::term_elab_m::commit_when(m, |m| {
        let candidate = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(
            m.inner_mut(),
            default_instance.clone(),
        )?;
        let cty =
            crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), candidate.clone())?;
        // `MetavarKind.natural` = 0.
        let tele = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
            m.inner_mut(),
            cty,
            lean_types::Option::none(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        )?;
        let mvars = tele.fst().clone();
        let bis = tele.snd().fst().clone();
        let candidate = crate::data::vocab::expr::mk_app_n(candidate, &mvars);
        let mv = crate::data::vocab::expr::mk_mvar(mvar_id.clone());
        let trace_eq = |m: &mut TermM<'_>, head: Vec<MessageData>| -> TermResult<()> {
            if !crate::core::rt::trace::is_tracing_enabled_for(m.inner().inner(), &cls) {
                return Ok(());
            }
            let mv_ty =
                crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), mv.clone())?;
            let c_ty =
                crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), candidate.clone())?;
            let text = |s: &str| {
                crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new(s),
                )
            };
            let mut parts = head;
            parts.extend([
                crate::data::vocab::message_format::of_expr_port(mv.clone()),
                text(" : "),
                crate::data::vocab::message_format::of_expr_port(mv_ty),
                text(" =?= "),
                crate::data::vocab::message_format::of_expr_port(candidate.clone()),
                text(" : "),
                crate::data::vocab::message_format::of_expr_port(c_ty),
            ]);
            let msg = parts
                .into_iter()
                .reduce(MessageData::compose)
                .expect("nonempty");
            crate::core::rt::trace::add_trace(m, &cls, msg)
        };
        let dbg = slean_leanobj::print::dbg_to_string(&mv);
        trace_eq(
            m,
            vec![
                crate::data::vocab::message_format::string_to_message_data_port(dbg),
                crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new(", "),
                ),
            ],
        )?;
        let ctx = m.inner().ctx().clone();
        let cfg = {
            use lean_types::lean::meta::basic::{
                ConfigApi as _, ConfigWithKeyApi as _, ContextApi as _,
            };
            let cfg = ctx
                .keyed_config()
                .config()
                .clone()
                .with_assign_synthetic_opaque(true);
            ctx.clone().with_keyed_config(
                crate::meta::basic_state::exports::config_to_config_with_key(cfg),
            )
        };
        let (mv2, c2) = (mv.clone(), candidate.clone());
        let ok = m.inner_mut().with_ctx(&cfg, |m| {
            crate::meta::meta_basic::exports::is_expr_def_eq_guarded(m, mv2, c2)
        })?;
        if !ok {
            return Ok(false);
        }
        trace_eq(
            m,
            vec![
                crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new("isDefEq worked "),
                ),
            ],
        )?;
        let mut pending = Vec::new();
        for (i, bi) in bis.iter().enumerate() {
            // `BinderInfo.instImplicit` = 3.
            if lean_types::BoxedApi::get(bi) as u8 == 3 {
                if let Some(x) = mvars.iter().nth(i) {
                    pending.push(crate::data::vocab::expr::mvar_id_bang(x));
                }
            }
        }
        pending.reverse();
        crate::elab::synthetic_m_vars::synthesize_pending(m, List::from_vec(pending))
    })
}

/// `TacticMVarKind.maybeWithoutRecovery kind x`: `x` without error recovery (`errToSorry` and the
/// tactic framework's `recover` off) for auto-param tactic blocks, else `x` itself.
fn maybe_without_recovery_r<R>(
    t: &mut lean_types::monad::TacticM<'_>,
    kind: &lean_types::lean::elab::term::term_elab_m::TacticMVarKind,
    x: impl FnOnce(&mut lean_types::monad::TacticM<'_>) -> R,
) -> R {
    use lean_types::lean::elab::tactic::basic::ContextApi as TacticContextApi;
    use lean_types::lean::elab::term::term_elab_m::{
        ContextApi as TermContextApi, TacticMVarKindView,
    };
    match kind.view() {
        TacticMVarKindView::AutoParam { .. } | TacticMVarKindView::FieldAutoParam { .. } => {
            // `withoutErrToSorry <| Tactic.withoutRecover <| x`.
            let term_ctx = t.inner().ctx().clone().with_err_to_sorry(false);
            t.with_inner(
                |term| term.rebind(&term_ctx),
                |t| {
                    let tctx = t.ctx().clone().with_recover(false);
                    t.with_ctx(&tctx, x)
                },
            )
        }
        _ => x(t),
    }
}

/// `TacticMVarKind.maybeWithoutRecovery kind x` (`x` a `TacticM` action).
#[lean_obj::lean_export("_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.TacticMVarKind.maybeWithoutRecovery", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn maybe_without_recovery(
    t: &mut lean_types::monad::TacticM<'_>,
    kind: &lean_types::lean::elab::term::term_elab_m::TacticMVarKind,
    x: Obj,
) -> TermResult<Obj> {
    maybe_without_recovery_r(t, kind, |t| {
        Closure::cast_ref(&x)
            .call(t, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// A `TacticM` closure over a Rust action (transient: passed to a compiled callee that runs it
/// synchronously).
fn tactic_closure(
    f: impl Fn(&mut lean_types::monad::TacticM<'_>) -> TermResult<Obj> + 'static,
) -> Obj {
    Closure::from_monadic_fn_local::<lean_types::monad::TacticFamily>(0, move |t, _args| {
        f(t).map_err(|e| e.into_obj())
    })
    .into_obj()
}

/// A `TermElabM` closure over a Rust action (transient, as `tactic_closure`).
fn term_closure(f: impl Fn(&mut TermM<'_>) -> TermResult<Obj> + 'static) -> Obj {
    Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(0, move |m, _args| {
        f(m).map_err(|e| e.into_obj())
    })
    .into_obj()
}

/// `runTactic mvarId tacticCode kind report`: the `by` block `tacticCode` run on `mvarId`, which
/// is then assigned. Leaving an exporting context for a proposition, the tactics run on a fresh
/// metavariable whose value is abstracted into an auxiliary theorem. With `report`, unsolved goals
/// and exceptions are reported (the goals admitted under `errToSorry`); otherwise they are thrown.
#[lean_obj::lean_export("Lean.Elab.Term.runTactic", boxed)]
pub fn run_tactic(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    tactic_code: Syntax,
    kind: lean_types::lean::elab::term::term_elab_m::TacticMVarKind,
    report: bool,
) -> TermResult<()> {
    let k = term_closure(move |m| {
        run_tactic_core(
            m,
            mvar_id.clone(),
            tactic_code.clone(),
            kind.clone(),
            report,
        )
        .map(|()| Obj::boxed(0))
    });
    crate::elab::term::term_elab_m::without_auto_bound_implicit(m, k)?;
    Ok(())
}

/// `runTactic`'s body under `withoutAutoBoundImplicit`.
fn run_tactic_core(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    tactic_code: Syntax,
    kind: lean_types::lean::elab::term::term_elab_m::TacticMVarKind,
    report: bool,
) -> TermResult<()> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::data::options::OptionApi as _;
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    let was_exporting = m.inner().inner().with_state(|s| s.env().is_exporting());
    // Exit the exporting context when entering a proof.
    let is_no_longer_exporting = was_exporting
        && {
            let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
            let decl = crate::lean_globals::lean::elab::synthetic_m_vars::PROOFS_IN_PUBLIC.get();
            !crate::elab::options::get_bool_option(&opts, decl.name(), decl.def_value().get())
        }
        && {
            let mv = mvar_id.clone();
            crate::elab::term::term_elab_m::with_mvar_context(m, &mvar_id, move |m| {
                let ty = crate::meta::tactic_util::exports::get_type(m.inner_mut(), mv.clone())?;
                crate::meta::infer_type::exports::is_prop(m.inner_mut(), ty)
            })?
        };
    typed::instantiate_mvar_decl_mvars(m, mvar_id.clone())?;
    // Leaving the exporting context, the tactics run on a fresh metavariable that is abstracted
    // into an auxiliary theorem at the end, so that no reference to a private declaration leaks
    // into the exporting context.
    let mvar_id2 = if is_no_longer_exporting {
        let decl = crate::elab::term::term_elab_m::get_mvar_decl(m, mvar_id.clone())?;
        let e = crate::meta::meta_basic::exports::mk_fresh_expr_mvar_at(
            m.inner_mut(),
            decl.lctx().clone(),
            decl.local_instances().clone(),
            decl.r#type().clone(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(decl.kind() as u8),
            <lean_types::init::prelude::Name as lean_types::init::prelude::NameApi>::anonymous(),
            lean_obj::Nat::small(0),
        )?;
        crate::data::vocab::expr::mvar_id_bang(&e)
    } else {
        mvar_id.clone()
    };
    let body = term_closure(move |m| {
        run_tactic_exporting(
            m,
            &mvar_id,
            &mvar_id2,
            &tactic_code,
            &kind,
            report,
            was_exporting,
            is_no_longer_exporting,
        )
        .map(|()| Obj::boxed(0))
    });
    typed::with_exporting(m, body, was_exporting && !is_no_longer_exporting)?;
    Ok(())
}

/// `runTactic`'s `tryCatchRuntimeEx` block, in the exporting context it selected.
#[allow(clippy::too_many_arguments)]
fn run_tactic_exporting(
    m: &mut TermM<'_>,
    mvar_id: &MVarId,
    mvar_id2: &MVarId,
    tactic_code: &Syntax,
    kind: &lean_types::lean::elab::term::term_elab_m::TacticMVarKind,
    report: bool,
    was_exporting: bool,
    is_no_longer_exporting: bool,
) -> TermResult<()> {
    // `tryCatchRuntimeEx`: runtime exceptions (deep recursion, heartbeats) are caught too.
    let r = lean_obj::except::try_catch_runtime(
        m,
        |m| -> TermResult<()> {
            let (code, kind2, mv2) = (tactic_code.clone(), kind.clone(), mvar_id2.clone());
            let remaining_goals = with_info_hole_term(m, mvar_id, move |m| {
                let (code, kind2) = (code.clone(), kind2.clone());
                let x = tactic_closure(move |t| {
                    let code = code.clone();
                    maybe_without_recovery_r(t, &kind2, move |t| {
                        let code2 = code.clone();
                        let inner = tactic_closure(move |t| {
                            // Also an info node on the `by` keyword itself: the token may be
                            // canonical and thus shown in the info view (#1990).
                            let code3 = code2.clone();
                            let by_kw = tactic_closure(move |t| {
                                let eval = Closure::from_monadic_fn::<
                                    lean_types::monad::TacticFamily,
                                >(1, |t, mut args| {
                                    let stx = Syntax::from_obj(args.pop().expect("one argument"));
                                    crate::tactic::elab::tactic::basic::exports::eval_tactic_export(
                                        t, stx,
                                    )
                                    .map(|()| lean_obj::Obj::boxed(0))
                                    .map_err(|e| e.into_obj())
                                });
                                crate::tactic::elab::tactic::builtin_tactic::exports::with_narrowed_arg_tactic_reuse_spec(
                                    t,
                                    ::lean_obj::retype(lean_obj::Nat::small(1)),
                                    eval.into_obj(),
                                    ::lean_obj::retype(code3.clone()),
                                )
                            });
                            crate::tactic::elab::tactic::basic::exports::with_tactic_info_context(
                                t,
                                slean_init::core_data::init::prelude::syntax_get_arg(
                                    &code2,
                                    &lean_obj::Nat::small(0),
                                ),
                                by_kw,
                            )
                        });
                        crate::tactic::elab::tactic::basic::exports::with_tactic_info_context(
                            t,
                            code.clone(),
                            inner,
                        )?;
                        // Pending tactic metavariables may escape `evalTactic` (#4436): no
                        // incrementality, so that they cannot be confused for top-level blocks.
                        let synth = tactic_closure(|t| {
                            synthesize_synthetic_mvars(t.inner_mut(), PostponeBehavior::No, false)?;
                            Ok(Obj::boxed(0))
                        });
                        typed::without_tactic_incrementality(t, true, synth)?;
                        Ok(Obj::boxed(0))
                    })
                });
                crate::tactic::elab::tactic::basic::exports::tactic_run(m, mv2.clone(), x)
            })?;
            if remaining_goals.iter().next().is_some() {
                if report {
                    tactic_mvar_kind_log_error(m, tactic_code, kind.clone())?;
                    crate::tactic::elab::tactic::basic::exports::report_unsolved_goals(
                        m.inner_mut(),
                        remaining_goals,
                    )?;
                } else {
                    let msg = lean_types::lean::message::MessageData::compose(
                        crate::data::vocab::message_format::string_to_message_data_port(
                            lean_obj::LString::new("unsolved goals\n"),
                        ),
                        crate::tactic::elab::tactic::basic::exports::goals_to_message_data(
                            remaining_goals,
                        ),
                    );
                    crate::core::rt::monad_env::throw_error::<_, Obj>(m, msg)?;
                    unreachable!("throwError returns no value");
                }
            }
            if is_no_longer_exporting {
                let mut e = typed::instantiate_expr_mvars(
                    m,
                    crate::data::vocab::expr::mk_mvar(mvar_id2.clone()),
                );
                if !crate::data::vocab::expr::is_fvar(&e) {
                    let (mv, e2) = (mvar_id.clone(), e.clone());
                    e = crate::elab::term::term_elab_m::with_mvar_context(m, mvar_id2, move |m| {
                        let (mv, e3) = (mv.clone(), e2.clone());
                        let abs = term_closure(move |m| {
                            // Like `abstractProof`, but with the expected rather than the given
                            // type, which might not make sense outside the module (#11672).
                            let ty = crate::meta::tactic_util::exports::get_type(
                                m.inner_mut(),
                                mv.clone(),
                            )?;
                            let cache = !crate::data::util::sorry::has_sorry(&e3);
                            crate::meta::closure::exports::mk_aux_theorem(
                                m.inner_mut(),
                                ty,
                                e3.clone(),
                                true,
                                lean_types::Option::none(),
                                cache,
                            )
                            .map(Value::into_obj)
                        });
                        typed::with_exporting(m, abs, was_exporting).map(Expr::from_obj)
                    })?;
                }
                crate::elab::builtin_term::mvar_id_assign_spec(m, mvar_id.clone(), e)?;
            }
            Ok(())
        },
        |m, ex| -> TermResult<()> {
            if report {
                tactic_mvar_kind_log_error(m, tactic_code, kind.clone())?;
            }
            if report && m.ctx().err_to_sorry() {
                let mvars = crate::meta::collect_mvars::exports::get_mvars(
                    m.inner_mut(),
                    crate::data::vocab::expr::mk_mvar(mvar_id2.clone()),
                )?;
                for mv in mvars.iter() {
                    crate::meta::tactic_util::exports::admit(m.inner_mut(), mv.clone(), true)?;
                }
                crate::core::rt::log::log_exception(m, &ex)?;
                Ok(())
            } else {
                Err(ex)
            }
        },
    );
    r
}

/// `withSynthesize`'s functor argument `fun x => withSynthesizeImp x postpone` (its `_lam_0`, as
/// compiled; `β` erased).
#[lean_obj::lean_export("Lean.Elab.Term.withSynthesize._redArg._lam_0", erased = [1], via = "Lean.Elab.Term.TermElabM", boxed)]
pub fn with_synthesize_lam_0(m: &mut TermM<'_>, postpone: u8, k: Obj) -> TermResult<Obj> {
    let postpone = match postpone {
        0 => PostponeBehavior::Yes,
        1 => PostponeBehavior::No,
        _ => PostponeBehavior::Partial,
    };
    with_synthesize_imp(m, k, postpone)
}

/// `withSynthesizeLight`'s functor argument `fun x => withSynthesizeLightImp x` (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.Term.withSynthesizeLight._redArg._lam_0", erased = [0], via = "Lean.Elab.Term.TermElabM", boxed)]
pub fn with_synthesize_light_lam_0(m: &mut TermM<'_>, k: Obj) -> TermResult<Obj> {
    with_synthesize_light_imp(m, k)
}

mod with_synthesize_imports {
    lean_obj::import! {
        /// `withSynthesize`'s functor argument with `postpone` fixed.
        pub pap fn with_synthesize_lam_0_pap(postpone: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Elab_Term_withSynthesize___redArg___lam__0___boxed" / 10;
        /// `withSynthesizeLight`'s functor argument.
        pub pap fn with_synthesize_light_lam_0_pap() -> lean_obj::closure::Closure =
            "l_Lean_Elab_Term_withSynthesizeLight___redArg___lam__0___boxed" / 9;
    }
}

/// `withSynthesize k postpone` (`[MonadFunctorT TermElabM m]`; the instance is its `monadMap`):
/// `k` with `withSynthesizeImp · postpone` mapped over it.
#[lean_obj::lean_export("Lean.Elab.Term.withSynthesize", erased = [0, 1], boxed, red_arg(x2, x3, x4), red_arg_boxed, repr(x4 = u8))]
pub fn with_synthesize_entry(
    inst: lean_types::init::prelude::MonadFunctorT<Obj, Obj>,
    k: Obj,
    postpone: PostponeBehavior,
) -> Obj {
    let f = with_synthesize_imports::with_synthesize_lam_0_pap(Obj::boxed(postpone as usize));
    Closure::cast_ref(inst.as_obj()).apply3(Obj::boxed(0), f.into_obj(), k)
}

/// `withSynthesizeLight k` (`[MonadFunctorT TermElabM m]`): `k` with `withSynthesizeLightImp`
/// mapped over it.
#[lean_obj::lean_export("Lean.Elab.Term.withSynthesizeLight", erased = [0, 1], red_arg(x2, x3))]
pub fn with_synthesize_light_entry(
    inst: lean_types::init::prelude::MonadFunctorT<Obj, Obj>,
    k: Obj,
) -> Obj {
    let f = with_synthesize_imports::with_synthesize_light_lam_0_pap();
    Closure::cast_ref(inst.as_obj()).apply3(Obj::boxed(0), f.into_obj(), k)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "synthetic_m_vars/derived.rs"]
pub mod derived;
