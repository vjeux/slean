//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, the E-matching bookkeeping:
//! the pre-instance set (`markTheoremInstance`, under `PreInstance`'s `Hashable`/`BEq`), the
//! guards of theorem instances (`activateNextGuard`), theorem instances
//! (`addTheoremInstance`, `DelayedTheoremInstance.check`), and the case counter (`saveCases`).
//! `saveEMatchTheorem` and the diagnostics records stay Lean's.
//!
//! Safe code over lean-types handles and lean-containers; entries from export!.

use crate::goal_limits::add_new_raw_fact;
use crate::goal_types::is_eq_true;
use crate::handles::{Res, grind, grind_ctx, trace_goal};
use crate::split_info::add_split_candidate;
use lean_containers::key::KeyOps;
use lean_containers::{Key, PersistentHashMapExt};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::extension::{EMatchTheorem, EMatchTheoremApi};
use lean_types::lean::meta::tactic::grind::types::{
    ActivateNextGuardResult, ActivateNextGuardResultApi, ActivateNextGuardResultView,
    DelayedTheoremInstance, DelayedTheoremInstanceApi, EMatchDiagNode, EMatchDiagNodeApi,
    EMatchDiagSource, EMatchDiagSourceApi, PreInstance, PreInstanceApi, SplitInfo, SplitInfoApi,
    SplitSource, SplitSourceApi, TheoremGuard, TheoremGuardApi,
};
use lean_types::monad::{GoalM, GrindM};
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::message::indent_expr;
use slean_sym::name;

name! {
    CLS_EMATCH_INSTANCE = "grind.ematch.instance",
    CLS_EMATCH_INSTANCE_DELAYED = "grind.ematch.instance.delayed",
}

/// `mixHash` (`lean_uint64_mix_hash`, lean.h).
pub(crate) fn mix_hash(h: u64, k: u64) -> u64 {
    let m: u64 = 0xc6a4_a793_5bd1_e995;
    let mut k = k.wrapping_mul(m);
    k ^= k >> 47;
    k ^= m;
    let h = h ^ k;
    h.wrapping_mul(m)
}

/// `PreInstance`'s `Hashable` and `BEq`: the proof by structure, the assignment by address.
pub(crate) struct PreInstanceOps;

impl KeyOps for PreInstanceOps {
    fn hash(&self, k: &Obj) -> u64 {
        let i = PreInstance::cast_ref(k);
        i.assignment().iter().fold(i.proof().key_hash(), |r, v| {
            mix_hash(r, slean_sym::expr_ptr::hash_ptr_expr(v))
        })
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        let (a, b) = (PreInstance::cast_ref(a), PreInstance::cast_ref(b));
        if !lean_glue::instances::lean_expr_eqv(a.proof().obj(), b.proof().obj()) {
            return false;
        }
        if a.assignment().len() != b.assignment().len() {
            return false;
        }
        a.assignment()
            .iter()
            .zip(b.assignment().iter())
            .all(|(x, y)| x.ptr_eq(y))
    }
}

/// `markTheoremInstance proof assignment`: whether this instance is new (and now recorded).
pub fn mark_theorem_instance(
    g: &mut GoalM<'_>,
    proof: Expr,
    assignment: LArray<Expr>,
) -> Res<bool> {
    let k = PreInstance::mk(proof, assignment);
    let h = PreInstanceOps.hash(k.obj());
    let found = g.with_state(|goal| {
        lean_containers::phash_map::raw::find_entry_aux(
            &PreInstanceOps,
            goal.to_goal_state().ematch().pre_instances(),
            h,
            k.obj(),
        )
        .is_some()
    });
    if found {
        return Ok(false);
    }
    crate::goal_types::modify_goal_state(g, |gsm| {
        gsm.update(|gs| {
            let em = gs.ematch().clone();
            let set = em.pre_instances().clone();
            let em = em.with_pre_instances(Obj::boxed(0));
            let set = lean_containers::phash_map::raw::insert_aux(
                &PreInstanceOps,
                set,
                h,
                1,
                k.into_obj(),
                Obj::boxed(0),
            );
            gs.with_ematch(em.with_pre_instances(set))
        })
    });
    Ok(true)
}

/// `activateNextGuard thm guards generation`: the guards internalized in turn until one is not
/// known true (a split candidate when it is a check).
pub fn activate_next_guard(
    g: &mut GoalM<'_>,
    thm: &EMatchTheorem,
    guards: &List<TheoremGuard>,
    generation: &Nat,
) -> Res<ActivateNextGuardResult> {
    let gs: Vec<TheoremGuard> = guards.iter().cloned().collect();
    for (i, guard) in gs.iter().enumerate() {
        let r = lean_calls::lean::meta::tactic::grind::types::preprocess(g, guard.e().clone())?;
        let e = r.expr().clone();
        lean_calls::lean::meta::tactic::grind::types::grind_internalize(
            g,
            e.clone(),
            generation.clone(),
            lean_types::Option::none(),
        )?;
        if is_eq_true(g, &e)? {
            continue;
        }
        if guard.check() {
            let source = SplitSource::guard(thm.origin().clone());
            add_split_candidate(g, <SplitInfo as SplitInfoApi>::default(e.clone(), source))?;
        }
        let rest = List::from_vec(gs[i + 1..].to_vec());
        return Ok(ActivateNextGuardResult::next(e, rest));
    }
    Ok(ActivateNextGuardResult::ready())
}

fn delayed_map(g: &mut GoalM<'_>) -> PersistentHashMap<ExprPtr, List<DelayedTheoremInstance>> {
    g.with_state(|goal| {
        PersistentHashMap::cast_ref(goal.to_goal_state().ematch().delayed_thm_insts()).clone()
    })
}

/// `addTheoremInstance thm proof prop generation guards sources`: the instance asserted, or
/// delayed until its next guard is known true.
pub fn add_theorem_instance(
    g: &mut GoalM<'_>,
    thm: EMatchTheorem,
    proof: Expr,
    prop: Expr,
    generation: Nat,
    guards: List<TheoremGuard>,
    sources: List<EMatchDiagNode>,
) -> Res<()> {
    let r = activate_next_guard(g, &thm, &guards, &generation)?;
    match r.view() {
        ActivateNextGuardResultView::Ready => {
            {
                let (o, p) = (crate::theorems::pp(thm.origin().clone()), prop.clone());
                trace_goal(g, CLS_EMATCH_INSTANCE.get(), |_| {
                    Ok(m!(o.clone(), ": ", p.clone()))
                })?;
            }
            lean_calls::lean::meta::tactic::grind::types::save_e_match_theorem(
                grind(g),
                thm.clone(),
            )?;
            let source = if grind_ctx(g).ematch_diag() {
                let target = EMatchDiagNode::mk(thm.origin().clone(), proof.clone());
                lean_calls::lean::meta::tactic::grind::types::save_e_match_diag_info(
                    grind(g),
                    sources,
                    target,
                )?;
                EMatchDiagSource::ematch(thm.origin().clone(), proof.clone())
            } else {
                EMatchDiagSource::other()
            };
            add_new_raw_fact(
                g,
                proof,
                prop,
                generation,
                SplitSource::ematch(thm.origin().clone()),
                source,
            )?;
            crate::goal_types::modify_goal_state(g, |gsm| {
                gsm.update(|gs| {
                    let em = gs.ematch().clone();
                    let n = em.num_instances().add(&Nat::small(1));
                    gs.with_ematch(em.with_num_instances(n))
                })
            });
            Ok(())
        }
        ActivateNextGuardResultView::Next { guard, pending } => {
            let (guard, pending) = (guard.clone(), pending.clone());
            let key = ExprPtr::mk(guard.clone());
            let thms = delayed_map(g).find(&key).cloned().unwrap_or_else(List::nil);
            let d =
                DelayedTheoremInstance::mk(thm.clone(), proof, prop, generation, pending, sources);
            let thms = List::cons(d, thms);
            {
                let (o, gd) = (crate::theorems::pp(thm.origin().clone()), guard.clone());
                trace_goal(g, CLS_EMATCH_INSTANCE_DELAYED.get(), |_| {
                    Ok(m!("`", o.clone(), "` waiting", indent_expr(&gd)))
                })?;
            }
            crate::goal_types::modify_goal_state(g, |gsm| {
                gsm.update(|gs| {
                    let em = gs.ematch().clone();
                    let map = PersistentHashMap::<ExprPtr, List<DelayedTheoremInstance>>::cast_ref(
                        em.delayed_thm_insts(),
                    )
                    .clone();
                    let em = em.with_delayed_thm_insts(Obj::boxed(0));
                    let map = map.insert(key, thms);
                    let nd = em.num_delayed_instances().add(&Nat::small(1));
                    let ni = em.num_instances().add(&Nat::small(1));
                    let em = em
                        .with_delayed_thm_insts(map.into_obj())
                        .with_num_delayed_instances(nd)
                        .with_num_instances(ni);
                    gs.with_ematch(em)
                })
            });
            Ok(())
        }
        _ => Ok(()),
    }
}

/// `DelayedTheoremInstance.check delayed`.
pub fn delayed_theorem_instance_check(g: &mut GoalM<'_>, d: DelayedTheoremInstance) -> Res<()> {
    add_theorem_instance(
        g,
        d.thm().clone(),
        d.proof().clone(),
        d.prop().clone(),
        d.generation().clone(),
        d.guards().clone(),
        d.sources().clone(),
    )
}

/// `saveCases declName`: the `cases` counter of `declName` incremented.
pub fn save_cases(m: &mut GrindM<'_>, decl_name: Name) -> Res<()> {
    m.inner_mut().state().update(|s| {
        let counters = s.counters().clone();
        let map = PersistentHashMap::<Name, Nat>::cast_ref(counters.case()).clone();
        let counters = counters.with_case(Obj::boxed(0));
        let n = map
            .find(&decl_name)
            .map(|n| n.add(&Nat::small(1)))
            .unwrap_or_else(|| Nat::small(1));
        let map = map.insert(decl_name, n);
        s.with_counters(counters.with_case(map.into_obj()))
    });
    Ok(())
}

/// `activateNextGuard`'s C entry signature.
pub fn entry_activate_next_guard(
    g: &mut GoalM<'_>,
    thm: &EMatchTheorem,
    guards: List<TheoremGuard>,
    generation: Nat,
) -> Res<ActivateNextGuardResult> {
    activate_next_guard(g, thm, &guards, &generation)
}

// `PreInstance`'s `Hashable` and `BEq` instances, built as Lean builds them: paps over their
// lambdas with the fixed `Id` dictionaries, which the ports below do not read (placeholders).

lean_obj::import! {
    pap fn pre_instance_hash_closure(x: Obj, f: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instHashablePreInstance___lam__1___boxed" / 3;
    pap fn pre_instance_beq_closure(x: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instBEqPreInstance___lam__1___boxed" / 3;
}

/// `instHashablePreInstance`'s `hash i` (its `Id` dictionary and loop body unused).
pub fn pre_instance_hash(_x: Obj, _f: Obj, i: Obj) -> u64 {
    PreInstanceOps.hash(&i)
}

/// `instBEqPreInstance`'s `beq i₁ i₂` (its `Id` dictionary unused).
pub fn pre_instance_beq(_x: Obj, a: Obj, b: Obj) -> u8 {
    PreInstanceOps.eq(&a, &b) as u8
}

/// `instHashablePreInstance`.
pub fn inst_hashable_pre_instance() -> Obj {
    static V: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        lean_obj::Value::into_obj(pre_instance_hash_closure(Obj::boxed(0), Obj::boxed(0)))
    });
    V.get().clone()
}

/// `instBEqPreInstance`.
pub fn inst_beq_pre_instance() -> Obj {
    static V: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        lean_obj::Value::into_obj(pre_instance_beq_closure(Obj::boxed(0)))
    });
    V.get().clone()
}
