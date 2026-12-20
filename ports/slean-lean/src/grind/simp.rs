//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Simp.lean`, the preprocessing pipeline:
//! `preprocessImpl` (Lean's `lean_grind_preprocess`), `preprocessLight`, `pushNewFact'` and
//! `pushNewFact`, and the normalizer `simpCore`/`dsimpCore` (`Simp.mainCore`/`Simp.dsimpMainCore`
//! under `profileitM`).
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::grind::goal_types::push_to_new_facts;
use crate::grind::handles::{Res, core, grind, instantiate_mvars, meta, sym, trace, trace_goal};
use crate::m;
use crate::name;
use lean_obj::Nat;
use lean_types::List;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::grind::types::{NewFact, NewFactApi as _};
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi};
use lean_types::monad::{GoalM, GrindM};
use lean_types::prelude::*;

name! {
    CLS_SIMP = "grind.simp",
    CLS_DEBUG_PUSH_NEW_FACT = "grind.debug.pushNewFact",
    EQ_MP = "Eq.mp",
}

/// `{ s with simp := {} }`'s `modifyGet`: the grind state's `Simp.State`, an empty one left in
/// its place (so the state is not shared while `simp` runs).
fn take_simp_state(m: &mut GrindM<'_>) -> lean_types::lean::meta::tactic::simp::types::State {
    use lean_types::lean::meta::tactic::grind::types::GrindStateApi;
    let simp = m.inner().with_state(|s| s.simp().clone());
    m.inner_mut()
        .state()
        .update(|s| s.with_simp(empty_simp_state()));
    simp
}

/// `Simp.State`'s `{}`: empty caches, no used theorems, no steps, no diagnostics.
fn empty_simp_state() -> lean_types::lean::meta::tactic::simp::types::State {
    use lean_types::lean::meta::tactic::simp::types::{State as SimpState, StateApi};
    use slean_rt::containers::hash_map::HashMapExt;
    use slean_rt::containers::smap::SMapExt;
    let cache: lean_types::lean::data::s_map::SMap<Expr, SimpResult> =
        lean_types::lean::data::s_map::SMap::empty();
    let congr_cache: lean_types::lean_std::data::hash_map::basic::HashMap<Expr, lean_obj::Obj> =
        lean_types::lean_std::data::hash_map::basic::HashMap::empty();
    let dsimp_cache: lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Expr> =
        lean_types::lean_std::data::hash_map::basic::HashMap::empty();
    SimpState::mk(
        cache.into_obj(),
        congr_cache.into_obj(),
        dsimp_cache.into_obj(),
        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_USED_SIMPS_DEFAULT
            .get()
            .clone(),
        Nat::small(0),
        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_DIAGNOSTICS_DEFAULT
            .get()
            .clone(),
    )
}

/// `simpCore e`: `Simp.mainCore` with the grind context's `simp` context and methods over the
/// grind state's `Simp.State`, under the profiler's "grind simp".
#[lean_obj::lean_export("Lean.Meta.Grind.simpCore", boxed)]
pub fn simp_core(m: &mut GrindM<'_>, e: Expr) -> Res<SimpResult> {
    crate::grind::handles::profileit_grind(m, "grind simp", move |m| {
        use lean_types::lean::meta::tactic::grind::types::{ContextApi, GrindStateApi};
        let simp = take_simp_state(m);
        let ctx = m.inner().ctx().clone();
        let (sctx, methods) = (ctx.simp().clone(), ctx.simp_methods().clone());
        let meta_m: &mut lean_types::monad::MetaM<'_> = m.inner_mut().inner_mut().inner_mut();
        let r = crate::simp::main::exports::main_core(meta_m, e.clone(), sctx, simp, methods)?;
        let (res, simp) = (r.fst().clone(), r.snd().clone());
        m.inner_mut().state().update(|s| s.with_simp(simp));
        Ok(res)
    })
}

/// `dsimpCore e`: as [`simp_core`], with `Simp.dsimpMainCore` under "grind dsimp".
#[lean_obj::lean_export("Lean.Meta.Grind.dsimpCore", boxed)]
pub fn dsimp_core(m: &mut GrindM<'_>, e: Expr) -> Res<Expr> {
    crate::grind::handles::profileit_grind(m, "grind dsimp", move |m| {
        use lean_types::lean::meta::tactic::grind::types::{ContextApi, GrindStateApi};
        let simp = take_simp_state(m);
        let ctx = m.inner().ctx().clone();
        let (sctx, methods) = (ctx.simp().clone(), ctx.simp_methods().clone());
        let meta_m: &mut lean_types::monad::MetaM<'_> = m.inner_mut().inner_mut().inner_mut();
        let r =
            crate::simp::main::exports::dsimp_main_core(meta_m, e.clone(), sctx, simp, methods)?;
        let (res, simp) = (r.fst().clone(), r.snd().clone());
        m.inner_mut().state().update(|s| s.with_simp(simp));
        Ok(res)
    })
}

/// `preprocessImpl e` (`lean_grind_preprocess`): `e` normalized, its auxiliary markers and
/// annotations erased or folded, canonicalized and shared, with the proof of the rewrite.
#[lean_obj::lean_export("Lean.Meta.Grind.preprocessImpl", symbol = "lean_grind_preprocess", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn preprocess_impl(g: &mut GoalM<'_>, e: Expr) -> Res<SimpResult> {
    let e = instantiate_mvars(meta(g), e);
    let r = simp_core(grind(g), e.clone())?;
    let e2 = instantiate_mvars(meta(g), r.expr().clone());
    let e2 = crate::sym::sym_m::entry_unfold_reducible(meta(g), e2)?;
    let e2 = crate::grind::types_misc2::grind_abstract_nested_proofs(grind(g), e2)?;
    let e2 = crate::grind::mark_nested_subsingletons::mark_nested_subsingletons(grind(g), e2)?;
    let flags = crate::grind::arena_bridge::scan_obj_preprocess_flags(&e2);
    use slean_meta_arena::grind::preprocess::{
        FLAG_MDATA_OUTSIDE_BINDER, FLAG_PRE_MATCH_COND, FLAG_PROJ, FLAG_SIMP_MATCH_DISCRS,
        FLAG_UNNORM_LEVEL,
    };
    let e2 = if flags & FLAG_MDATA_OUTSIDE_BINDER != 0 {
        crate::grind::util::erase_irrelevant_mdata(core(g), e2)?
    } else {
        e2
    };
    let e2 = if flags & FLAG_PROJ != 0 {
        crate::grind::util::fold_projs(meta(g), e2)?
    } else {
        e2
    };
    let e2 = if flags & (FLAG_UNNORM_LEVEL | FLAG_PROJ) != 0 {
        crate::sym::util::entry_normalize_levels(core(g), e2)?
    } else {
        e2
    };
    let (e2, r) = if flags & FLAG_SIMP_MATCH_DISCRS != 0 {
        let r2 = crate::grind::match_discr_only::erase_simp_match_discrs_only(meta(g), e2)?;
        let r = crate::simp::types::exports::result_mk_eq_trans(meta(g), r, r2.clone())?;
        (r2.expr().clone(), r)
    } else {
        (e2, r)
    };
    let (e2, r) = if flags & FLAG_PRE_MATCH_COND != 0 {
        let r2 = crate::grind::util::replace_pre_match_cond(meta(g), e2)?;
        let r = crate::simp::types::exports::result_mk_eq_trans(meta(g), r, r2.clone())?;
        (r2.expr().clone(), r)
    } else {
        (e2, r)
    };
    let e2 = crate::sym::canon::sym_canon(sym(g), e2)?;
    let e2 = crate::sym::sym_m::share_common(sym(g), e2)?;
    {
        let (a, b) = (e.clone(), e2.clone());
        trace_goal(g, CLS_SIMP.get(), |_| {
            Ok(m!(a.clone(), "\n===>\n", b.clone()))
        })?;
    }
    Ok(r.with_expr(e2))
}

/// `pushNewFact' prop proof generation`: the fact preprocessed (its proof cast along the
/// rewrite) and queued.
#[lean_obj::lean_export("Lean.Meta.Grind.pushNewFact'", boxed)]
pub fn push_new_fact_prime(g: &mut GoalM<'_>, prop: Expr, proof: Expr, generation: Nat) -> Res<()> {
    let r = crate::grind::simp::preprocess_impl(g, prop.clone())?;
    let prop2 = r.expr().clone();
    let proof = match r.proof_q().get() {
        Some(h) => [prop.clone(), prop2.clone(), h.clone(), proof]
            .into_iter()
            .fold(
                Expr::r#const(EQ_MP.get().clone(), List::from_vec(vec![Level::zero()])),
                Expr::app,
            ),
        None => proof,
    };
    {
        let (a, b) = (prop.clone(), prop2.clone());
        trace(g, CLS_DEBUG_PUSH_NEW_FACT.get(), |_| {
            Ok(m!(a.clone(), " ==> ", b.clone()))
        })?;
    }
    // `modify fun s => { s with newFacts := s.newFacts.push <| .fact prop' proof generation }`
    push_to_new_facts(g, NewFact::fact(prop2, proof, generation));
    Ok(())
}

/// `pushNewFact proof generation`.
#[lean_obj::lean_export("Lean.Meta.Grind.pushNewFact", boxed)]
pub fn push_new_fact(g: &mut GoalM<'_>, proof: Expr, generation: Nat) -> Res<()> {
    let prop = crate::grind::meta_calls::infer_type(meta(g), proof.clone())?;
    {
        let p = prop.clone();
        trace(g, CLS_DEBUG_PUSH_NEW_FACT.get(), |_| Ok(m!(p.clone())))?;
    }
    push_new_fact_prime(g, prop, proof, generation)
}

/// `preprocessLight e`: the light pipeline (no normalizer).
#[lean_obj::lean_export("Lean.Meta.Grind.preprocessLight", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn preprocess_light(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    let e = instantiate_mvars(meta(g), e);
    let e = crate::sym::sym_m::entry_unfold_reducible(meta(g), e)?;
    let e = crate::grind::mark_nested_subsingletons::mark_nested_subsingletons(grind(g), e)?;
    let flags = crate::grind::arena_bridge::scan_obj_preprocess_flags(&e);
    use slean_meta_arena::grind::preprocess::{
        FLAG_MDATA_OUTSIDE_BINDER, FLAG_PROJ, FLAG_UNNORM_LEVEL,
    };
    let e = if flags & FLAG_MDATA_OUTSIDE_BINDER != 0 {
        crate::grind::util::erase_irrelevant_mdata(core(g), e)?
    } else {
        e
    };
    let e = if flags & FLAG_PROJ != 0 {
        crate::grind::util::fold_projs(meta(g), e)?
    } else {
        e
    };
    let e = if flags & (FLAG_UNNORM_LEVEL | FLAG_PROJ) != 0 {
        crate::sym::util::entry_normalize_levels(core(g), e)?
    } else {
        e
    };
    let e = crate::sym::canon::sym_canon(sym(g), e)?;
    crate::sym::sym_m::share_common(sym(g), e)
}
