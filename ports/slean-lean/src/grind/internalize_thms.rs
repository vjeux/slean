//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Internalize.lean`, the activation of
//! E-matching and injectivity theorems when their symbols occur: `activateTheorems` (with
//! `activateTheoremsCore` for both theorem kinds: `activateTheoremPatterns`,
//! `activateInjectiveTheorems`), `activateTheorem`, `preprocessTheorem`,
//! `internalizePattern`, `activateInjectiveTheorem` and `mkEMatchTheoremWithKind'?`.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::goal_limits::add_new_raw_fact;
use crate::grind::handles::{Res, config, grind, meta, sym, trace_goal};
use crate::grind::theorems::{
    array_insert, array_is_erased, array_retrieve_finds, array_retrieve_q, key as origin_key,
    pp as origin_pp,
};
use crate::m;
use crate::sym::sym_m::Repaired;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::head_index::HeadIndex;
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::grind::extension::{
    EMatchTheorem, EMatchTheoremApi, EMatchTheoremKind, EMatchTheoremKindApi, InjectiveTheorem,
    InjectiveTheoremApi,
};
use lean_types::lean::meta::tactic::grind::theorems::{Origin, OriginView};
use lean_types::lean::meta::tactic::grind::types::{
    EMatchDiagSource, EMatchDiagSourceApi, GoalStateApi, InjectiveStateApi, SplitSource,
    SplitSourceApi,
};
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

names! {
    CLS_THEOREM_ACTIVATE = "grind.debug.theorem.activate";
    CLS_EMATCH = "grind.ematch";
}

/// `internalizePattern pattern generation origin` (private): the ground subterms of a pattern
/// preprocessed and internalized (their universe parameters made fresh for a declaration's
/// theorem instead).
fn internalize_pattern(
    g: &mut GoalM<'_>,
    pattern: Expr,
    generation: &Nat,
    origin: &Origin,
) -> Res<Expr> {
    fn go(g: &mut GoalM<'_>, pattern: &Expr, generation: &Nat, origin: &Origin) -> Res<Expr> {
        if matches!(pattern.view(), ExprView::Bvar { .. })
            || crate::grind::e_match_theorem::is_pattern_dont_care(pattern)
        {
            return Ok(pattern.clone());
        }
        if let Some(e) = crate::grind::e_match_theorem::ground_pattern_q(pattern)
            .get()
            .cloned()
        {
            let e = crate::grind::simp::preprocess_light(g, e)?;
            let e = if e.has_level_param() && matches!(origin.view(), OriginView::Decl { .. }) {
                let st = crate::data::util::collect_level_params::collect_level_params(
                    <lean_types::lean::util::collect_level_params::State as lean_types::lean::util::collect_level_params::StateApi>::mk(
                        slean_rt::containers::hash_set::HashSetExt::empty(),
                        slean_rt::containers::hash_set::HashSetExt::empty(),
                        LArray::new(),
                    ),
                    e.clone(),
                );
                let ps: LArray<Name> = st.params().clone();
                let mut us: Vec<Level> = Vec::new();
                for _ in ps.iter() {
                    us.push(crate::meta::meta_basic::exports::mk_fresh_level_mvar(
                        meta(g),
                    )?);
                }
                crate::meta::level_params::exports::instantiate_level_params_array(
                    &e,
                    ps,
                    LArray::from_vec(us),
                )
            } else {
                crate::grind::internalize::internalize_impl(
                    g,
                    e.clone(),
                    generation.clone(),
                    LOption::none(),
                )?;
                e
            };
            return Ok(crate::grind::e_match_theorem::mk_ground_pattern(e));
        }
        let mut f = pattern;
        let mut args: Vec<Expr> = Vec::new();
        while let ExprView::App { r#fn, arg } = f.view() {
            args.push(arg.clone());
            f = r#fn;
        }
        args.reverse();
        let f = f.clone();
        let mut out = Vec::with_capacity(args.len());
        for a in args.iter() {
            out.push(go(g, a, generation, origin)?);
        }
        Ok(out.into_iter().fold(f, Expr::app))
    }
    let p = crate::sym::sym_m::share_common_without_checks(
        sym(g),
        pattern,
        slean_rt::containers::hash_map::HashMapExt::empty(),
    )?;
    go(g, &p, generation, origin)
}

/// `preprocessTheorem thm generation`: the proof shared, the patterns internalized.
#[lean_obj::lean_export("Lean.Meta.Grind.preprocessTheorem", boxed)]
pub fn preprocess_theorem(
    g: &mut GoalM<'_>,
    thm: EMatchTheorem,
    generation: Nat,
) -> Res<EMatchTheorem> {
    preprocess_theorem_again(g, thm, generation, &mut Repaired::default())
}

/// [`preprocess_theorem`], for theorems with one proof.
fn preprocess_theorem_again(
    g: &mut GoalM<'_>,
    thm: EMatchTheorem,
    generation: Nat,
    last: &mut Repaired,
) -> Res<EMatchTheorem> {
    let proof = crate::sym::sym_m::share_common_again(sym(g), thm.proof().clone(), last)?;
    let origin = thm.origin().clone();
    let pats: Vec<Expr> = thm.patterns().iter().cloned().collect();
    let mut out = Vec::with_capacity(pats.len());
    for p in pats {
        out.push(internalize_pattern(g, p, &generation, &origin)?);
    }
    Ok(thm.with_proof(proof).with_patterns(List::from_vec(out)))
}

/// `activateTheorem thm generation`: the theorem preprocessed and queued as new.
#[lean_obj::lean_export("Lean.Meta.Grind.activateTheorem", boxed)]
pub fn activate_theorem(g: &mut GoalM<'_>, thm: EMatchTheorem, generation: Nat) -> Res<()> {
    activate_theorem_again(g, thm, generation, &mut Repaired::default())
}

/// [`activate_theorem`], for theorems with one proof, `last` its repair.
pub(crate) fn activate_theorem_again(
    g: &mut GoalM<'_>,
    thm: EMatchTheorem,
    generation: Nat,
    last: &mut Repaired,
) -> Res<()> {
    let thm = preprocess_theorem_again(g, thm, generation, last)?;
    {
        let (o, pats) = (origin_pp(thm.origin().clone()), thm.patterns().clone());
        trace_goal(g, CLS_EMATCH.get(), |_| {
            let pps: Vec<lean_types::lean::message::MessageData> = pats
                .iter()
                .map(|p| crate::grind::emt_misc::entry_pp_pattern(p.clone()))
                .collect();
            Ok(m!(
                "activated `",
                o.clone(),
                "`, ",
                crate::core::rt::message::of_list(List::from_vec(pps))
            ))
        })?;
    }
    crate::grind::goal_types::modify_ematch_field(
        g,
        crate::grind::goal_types::em_field::NEW_THMS,
        <lean_types::lean::meta::tactic::grind::types::EMatchState as lean_types::lean::meta::tactic::grind::types::EMatchStateApi>::new_thms,
        |arr| {
            let arr = slean_rt::containers::PersistentArrayExt::push(
                lean_types::lean::data::persistent_array::PersistentArray::<EMatchTheorem>::from_obj(
                    arr,
                ),
                thm,
            );
            (arr.into_obj(), ())
        },
    );
    Ok(())
}

/// `activateTheoremPatterns fName generation` (private, `activateTheoremsCore` on the
/// E-matching theorems).
fn activate_theorem_patterns(g: &mut GoalM<'_>, decl_name: &Name, generation: &Nat) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::types::{EMatchState, EMatchStateApi};
    // `if let some (thms, s) := (← getThms).retrieve? declName then setThms s`, with the map taken
    // out of the goal state so the retrieval updates it in place. `s.isErased` is read on that
    // snapshot (before any reinsertion), so it is computed up front.
    if !g
        .with_state(|goal| array_retrieve_finds(goal.to_goal_state().ematch().thm_map(), decl_name))
    {
        return Ok(());
    }
    let (thms, erased_flags): (List<Obj>, Vec<bool>) =
        crate::grind::goal_types::modify_ematch_field(
            g,
            crate::grind::goal_types::em_field::THM_MAP,
            <EMatchState as EMatchStateApi>::thm_map,
            |map| {
                let r = array_retrieve_q(map, decl_name.clone())
                    .get()
                    .cloned()
                    .expect("retrieve? finds theorems");
                let (thms, s) = (r.fst().clone(), r.snd().clone());
                drop(r);
                let flags = thms
                    .iter()
                    .map(|t| array_is_erased(&s, EMatchTheorem::cast_ref(t).origin()))
                    .collect();
                (s, (thms, flags))
            },
        );
    for (thm, erased) in thms.iter().zip(erased_flags) {
        let thm = EMatchTheorem::cast_ref(thm).clone();
        let origin = thm.origin().clone();
        {
            let (d, k) = (decl_name.clone(), origin_key(&origin));
            trace_goal(g, CLS_THEOREM_ACTIVATE.get(), |_| {
                Ok(m!("`", d.clone(), "` => `", k.clone(), "`"))
            })?;
        }
        if erased {
            continue;
        }
        let syms: Vec<HeadIndex> = thm.symbols().iter().cloned().collect();
        let mut kept = Vec::new();
        for sym in syms {
            if !crate::grind::egraph_store::indices_found_contains(g, &sym) {
                kept.push(sym);
            }
        }
        let empty = kept.is_empty();
        let thm = thm.with_symbols(List::from_vec(kept));
        let k = origin_key(&origin);
        if empty {
            trace_goal(g, CLS_THEOREM_ACTIVATE.get(), |_| {
                Ok(m!("`", k.clone(), "`"))
            })?;
            activate_theorem(g, thm, generation.clone())?;
        } else {
            trace_goal(g, CLS_THEOREM_ACTIVATE.get(), |_| {
                Ok(m!("reinsert `", k.clone(), "`"))
            })?;
            crate::grind::goal_types::modify_ematch_field(
                g,
                crate::grind::goal_types::em_field::THM_MAP,
                <EMatchState as EMatchStateApi>::thm_map,
                |map| {
                    let inst = crate::lean_globals::lean::meta::tactic::grind::extension::INST_THEOREM_LIKE_E_MATCH_THEOREM.get().clone().into_obj();
                    let map = array_insert(
                        lean_types::lean::meta::tactic::grind::theorems::TheoremLike::from_obj(
                            inst,
                        ),
                        map,
                        thm.into_obj(),
                    );
                    (map, ())
                },
            );
        }
    }
    Ok(())
}

/// `mkEMatchTheoremWithKind'? origin levelParams proof kind symPrios` (private): `none` on any
/// exception.
fn mk_ematch_theorem_with_kind_prime_q(
    m: &mut MetaM<'_>,
    origin: Origin,
    level_params: LArray<Name>,
    proof: Expr,
    kind: EMatchTheoremKind,
    sym_prios: lean_types::lean::meta::tactic::grind::extension::SymbolPriorities,
) -> Res<LOption<EMatchTheorem>> {
    match crate::grind::emt_collect::mk_ematch_theorem_with_kind_q(
        m,
        origin,
        level_params,
        proof,
        kind,
        sym_prios,
        true,
        false,
        true,
    ) {
        Ok(r) => Ok(r),
        Err(e) => {
            if crate::env::core_m::is_runtime(e.clone()) {
                return Err(e);
            }
            Ok(LOption::none())
        }
    }
}

/// `activateInjectiveTheorem injThm generation`.
#[lean_obj::lean_export("Lean.Meta.Grind.activateInjectiveTheorem", boxed)]
pub fn activate_injective_theorem(
    g: &mut GoalM<'_>,
    inj: InjectiveTheorem,
    generation: Nat,
) -> Res<()> {
    let ty = crate::grind::meta_calls::infer_type(meta(g), inj.proof().clone())?;
    if matches!(ty.view(), ExprView::ForallE { .. }) {
        let prios = crate::grind::grind_m::get_symbol_priorities(grind(g))?;
        let mut thm = mk_ematch_theorem_with_kind_prime_q(
            meta(g),
            inj.origin().clone(),
            inj.level_params().clone(),
            inj.proof().clone(),
            EMatchTheoremKind::fwd(),
            prios.clone(),
        )?;
        if thm.get().is_none() {
            thm = mk_ematch_theorem_with_kind_prime_q(
                meta(g),
                inj.origin().clone(),
                inj.level_params().clone(),
                inj.proof().clone(),
                EMatchTheoremKind::default(false),
                prios,
            )?;
        }
        let Some(thm) = thm.get().cloned() else {
            let o = origin_pp(inj.origin().clone());
            crate::grind::handles::report_issue(
                g,
                m!("failed to assert injectivity theorem `", o, "`"),
            )?;
            return Ok(());
        };
        activate_theorem(g, thm, generation)
    } else {
        add_new_raw_fact(
            g,
            inj.proof().clone(),
            ty,
            generation,
            SplitSource::inj(inj.origin().clone()),
            EMatchDiagSource::other(),
        )
    }
}

/// `activateInjectiveTheorems declName generation` (private).
fn activate_injective_theorems(g: &mut GoalM<'_>, decl_name: &Name, generation: &Nat) -> Res<()> {
    if !config(g).inj() {
        return Ok(());
    }
    let map = g.with_state(|goal| goal.to_goal_state().inj().thms().clone());
    let Some(r) = array_retrieve_q(map, decl_name.clone()).get().cloned() else {
        return Ok(());
    };
    let (thms, s) = (r.fst().clone(), r.snd().clone());
    {
        let s = s.clone();
        crate::grind::goal_types::modify_goal_state(g, |gsm| {
            gsm.modify_struct(
                crate::grind::goal_types::gs_field::INJ,
                |st: &lean_types::lean::meta::tactic::grind::types::GoalState| st.inj(),
                |inj| inj.with_thms(s),
            )
        });
    }
    for thm in thms.iter() {
        let thm = InjectiveTheorem::cast_ref(thm).clone();
        let origin = thm.origin().clone();
        {
            let (d, k) = (decl_name.clone(), origin_key(&origin));
            trace_goal(g, CLS_THEOREM_ACTIVATE.get(), |_| {
                Ok(m!("`", d.clone(), "` => `", k.clone(), "`"))
            })?;
        }
        if array_is_erased(&s, &origin) {
            continue;
        }
        let syms: Vec<HeadIndex> = thm.symbols().iter().cloned().collect();
        let mut kept = Vec::new();
        for sym in syms {
            if !crate::grind::egraph_store::indices_found_contains(g, &sym) {
                kept.push(sym);
            }
        }
        let empty = kept.is_empty();
        let thm = thm.with_symbols(List::from_vec(kept));
        let k = origin_key(&origin);
        if empty {
            trace_goal(g, CLS_THEOREM_ACTIVATE.get(), |_| {
                Ok(m!("`", k.clone(), "`"))
            })?;
            activate_injective_theorem(g, thm, generation.clone())?;
        } else {
            trace_goal(g, CLS_THEOREM_ACTIVATE.get(), |_| {
                Ok(m!("reinsert `", k.clone(), "`"))
            })?;
            crate::grind::goal_types::modify_goal_state(g, |gsm| {
                gsm.modify_struct(
                    crate::grind::goal_types::gs_field::INJ,
                    |st: &lean_types::lean::meta::tactic::grind::types::GoalState| st.inj(),
                    |inj| {
                        let map = inj.thms().clone();
                        let inj = inj.with_thms(Obj::boxed(0));
                        let inst = crate::lean_globals::lean::meta::tactic::grind::extension::INST_THEOREM_LIKE_INJECTIVE_THEOREM.get().clone().into_obj();
                        let map = array_insert(
                            lean_types::lean::meta::tactic::grind::theorems::TheoremLike::from_obj(
                                inst,
                            ),
                            map,
                            thm.into_obj(),
                        );
                        inj.with_thms(map)
                    },
                )
            });
        }
    }
    Ok(())
}

/// `activateTheorems declName generation` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.activateTheorems",
    boxed
)]
pub fn activate_theorems(g: &mut GoalM<'_>, decl_name: Name, generation: Nat) -> Res<()> {
    activate_theorem_patterns(g, &decl_name, &generation)?;
    activate_injective_theorems(g, &decl_name, &generation)
}
