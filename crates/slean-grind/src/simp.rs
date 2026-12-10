//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Simp.lean`, the preprocessing pipeline:
//! `preprocessImpl` (Lean's `lean_grind_preprocess`), `preprocessLight`, `pushNewFact'` and
//! `pushNewFact`, and the normalizer dispatch (`isLegacyNormalizer`, `simpCore`, `dsimpCore`). The
//! normalizers themselves (`symNorm`, `symSimpCore`, `legacySimpCore` and their `dsimp`s, under
//! `profileitM`) stay Lean's.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use crate::goal_types::push_new_fact_core;
use crate::handles::{Res, core, grind, instantiate_mvars, meta, sym, trace, trace_goal};
use lean_calls::lean::meta::sym::sym_m::{share_common, unfold_reducible};
use lean_calls::lean::meta::tactic::grind::simp as lean_simp;
use lean_calls::lean::meta::tactic::simp::types::mk_eq_trans as result_mk_eq_trans;
use lean_obj::Nat;
use lean_types::List;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi};
use lean_types::monad::{CoreM, GoalM, GrindM};
use lean_types::prelude::*;
use slean_core::m;
use slean_sym::name;

name! {
    CLS_SIMP = "grind.simp",
    CLS_DEBUG_PUSH_NEW_FACT = "grind.debug.pushNewFact",
    EQ_MP = "Eq.mp",
}

/// `isLegacyNormalizer`: the `backward.grind.normalizer` option (default `true`).
pub fn is_legacy_normalizer(m: &mut CoreM<'_>) -> Res<bool> {
    let opts = slean_core::rt::core_m::CoreOps::options(m);
    Ok(slean_core::rt::options::get_bool(
        &opts,
        OPT_BACKWARD_GRIND_NORMALIZER.get(),
        true,
    ))
}

/// `simpCore e`: the legacy or the `Sym` normalizer.
pub fn simp_core(m: &mut GrindM<'_>, e: Expr) -> Res<SimpResult> {
    let legacy = is_legacy_normalizer(m.inner_mut().inner_mut().inner_mut().inner_mut())?;
    if legacy {
        lean_simp::legacy_simp_core(m, e)
    } else {
        lean_simp::sym_simp_core(m, e)
    }
}

/// `dsimpCore e`.
pub fn dsimp_core(m: &mut GrindM<'_>, e: Expr) -> Res<Expr> {
    let legacy = is_legacy_normalizer(m.inner_mut().inner_mut().inner_mut().inner_mut())?;
    if legacy {
        lean_simp::legacy_d_simp_core(m, e)
    } else {
        lean_simp::sym_d_simp_core(m, e)
    }
}

/// `preprocessImpl e` (`lean_grind_preprocess`): `e` normalized, its auxiliary markers and
/// annotations erased or folded, canonicalized and shared, with the proof of the rewrite.
pub fn preprocess_impl(g: &mut GoalM<'_>, e: Expr) -> Res<SimpResult> {
    let e = instantiate_mvars(meta(g), e);
    let r = simp_core(grind(g), e.clone())?;
    let e2 = instantiate_mvars(meta(g), r.expr().clone());
    let e2 = unfold_reducible(meta(g), e2)?;
    let e2 = crate::types_misc2::grind_abstract_nested_proofs(grind(g), e2)?;
    let e2 = crate::mark_nested_subsingletons::mark_nested_subsingletons(grind(g), e2)?;
    let e2 = crate::util::erase_irrelevant_mdata(core(g), e2)?;
    let e2 = crate::util::fold_projs(meta(g), e2)?;
    let e2 = lean_calls::lean::meta::sym::util::normalize_levels(core(g), e2)?;
    let r2 = crate::match_discr_only::erase_simp_match_discrs_only(meta(g), e2)?;
    let r = result_mk_eq_trans(meta(g), r, r2.clone())?;
    let e2 = r2.expr().clone();
    let r2 = crate::util::replace_pre_match_cond(meta(g), e2)?;
    let r = result_mk_eq_trans(meta(g), r, r2.clone())?;
    let e2 = r2.expr().clone();
    let e2 = lean_calls::lean::meta::sym::canon::sym_canon(sym(g), e2)?;
    let e2 = share_common(sym(g), e2)?;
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
pub fn push_new_fact_prime(g: &mut GoalM<'_>, prop: Expr, proof: Expr, generation: Nat) -> Res<()> {
    let r = lean_calls::lean::meta::tactic::grind::types::preprocess(g, prop.clone())?;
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
    push_new_fact_core(g, prop2, proof, generation)
}

/// `pushNewFact proof generation`.
pub fn push_new_fact(g: &mut GoalM<'_>, proof: Expr, generation: Nat) -> Res<()> {
    let prop = lean_calls::lean::meta::basic::infer_type(meta(g), proof.clone())?;
    {
        let p = prop.clone();
        trace(g, CLS_DEBUG_PUSH_NEW_FACT.get(), |_| Ok(m!(p.clone())))?;
    }
    push_new_fact_prime(g, prop, proof, generation)
}

/// `preprocessLight e`: the light pipeline (no normalizer).
pub fn preprocess_light(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    let e = instantiate_mvars(meta(g), e);
    let e = unfold_reducible(meta(g), e)?;
    let e = crate::mark_nested_subsingletons::mark_nested_subsingletons(grind(g), e)?;
    let e = crate::util::erase_irrelevant_mdata(core(g), e)?;
    let e = crate::util::fold_projs(meta(g), e)?;
    let e = lean_calls::lean::meta::sym::util::normalize_levels(core(g), e)?;
    let e = lean_calls::lean::meta::sym::canon::sym_canon(sym(g), e)?;
    share_common(sym(g), e)
}

/// `normLegacy e` (`NormSym.lean`): the legacy `simp`-based normalization step, then the
/// metadata erasure `preprocess` performs after it.
pub fn norm_legacy(m: &mut GrindM<'_>, e: Expr) -> Res<SimpResult> {
    let e = slean_meta::basic::MetaOps::instantiate_mvars(m.inner_mut().inner_mut().inner_mut(), e);
    let r = simp_core(m, e)?;
    let core = m.inner_mut().inner_mut().inner_mut().inner_mut();
    let ex = crate::util::erase_irrelevant_mdata(core, r.expr().clone())?;
    Ok(r.with_expr(ex))
}

slean_sym::name! {
    OPT_BACKWARD_GRIND_NORMALIZER = "backward.grind.normalizer",
}
