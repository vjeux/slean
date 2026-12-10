//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/EMatch.lean`, the last step of an
//! E-matching instance: `addNewInstance` (with its `go`), which marks the instance proof when
//! instances are traced, annotates equation theorems' conditions (`annotateEqnTypeConds`,
//! `annotateMatchEqnType`) and hands the instance to `addTheoremInstance`. The universe
//! search for leftover level metavariables (`getUnassignedLevelMVars`,
//! `assignUnassignedLevelMVars`) stays Lean's.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::handles::{Res, config, core, grind, meta, sym};
use lean_containers::hash_map::HashMapExt;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::e_match::{ContextApi, SearchStateApi};
use lean_types::lean::meta::tactic::grind::extension::{EMatchTheorem, EMatchTheoremApi};
use lean_types::lean::meta::tactic::grind::types::{EMatchDiagNode, TheoremGuard};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{EMatchM, GoalM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_core::m;
use slean_core::rt::message::indent_expr;
use slean_meta::basic::MetaOps;
use slean_meta::expr_match::safe::{app_of, spine};
use slean_sym::name;

name! {
    EQ = "Eq",
    EQ_MATCH = "Lean.Grind.EqMatch",
    GRIND_INST = "_grind_inst",
}

fn goal<'b, 'a>(m: &'b mut EMatchM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut().inner_mut()
}

fn meta_m<'b, 'a>(m: &'b mut EMatchM<'a>) -> &'b mut MetaM<'a> {
    meta(goal(m))
}

/// `x` with the meta context replaced by `ctx`, seen from `EMatch.M`.
fn with_meta_ctx_m<R>(
    m: &mut EMatchM<'_>,
    ctx: &lean_types::lean::meta::basic::Context,
    x: impl FnOnce(&mut EMatchM<'_>) -> R,
) -> R {
    let mut m2 = m.map_inner(|st| {
        st.map_inner(|g| {
            g.map_inner(|grind| {
                grind.map_inner(|gc| gc.map_inner(|s| s.map_inner(|mm| mm.rebind(ctx))))
            })
        })
    });
    x(&mut m2)
}

/// `annotateEqnTypeConds prop k` (private): each hypothesis that is a `match` condition
/// candidate marked as one, `k` on the conclusion.
fn annotate_eqn_type_conds(
    m: &mut EMatchM<'_>,
    prop: Expr,
    k: &mut dyn FnMut(&mut EMatchM<'_>, Expr) -> Res<Expr>,
) -> Res<Expr> {
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = prop.view()
    else {
        return k(m, prop);
    };
    let (n, d, b, bi) = (
        binder_name.clone(),
        binder_type.clone(),
        body.clone(),
        binder_info,
    );
    let d = if crate::cases_match::is_match_cond_candidate(&d) {
        crate::util::mark_as_pre_match_cond(d)
    } else {
        d
    };
    let (ctx, x) = meta_m(m).with_local_decl(n, bi, d, |mm, x| Ok((mm.ctx().clone(), x)))?;
    with_meta_ctx_m(m, &ctx, |m| {
        let inner = lean_calls::lean::expr::instantiate1(&b, &x);
        let r = annotate_eqn_type_conds(m, inner, k)?;
        lean_calls::lean::meta::basic::mk_forall_f_vars(
            meta_m(m),
            &LArray::from_vec(vec![x.clone()]),
            r,
            false,
            true,
            true,
            1,
        )
    })
}

/// `annotateMatchEqnType prop initApp` (private): a `match` equation's conclusion as
/// `Grind.EqMatch` with its discriminants marked.
fn annotate_match_eqn_type(m: &mut EMatchM<'_>, prop: Expr, init_app: Expr) -> Res<Expr> {
    let mut k = |m: &mut EMatchM<'_>, prop: Expr| -> Res<Expr> {
        let (h, a) = spine(&prop);
        let Some([alpha, lhs, rhs]) = app_of(&h, &a, EQ.get(), 3) else {
            return Ok(prop);
        };
        let (alpha, lhs, rhs) = (alpha.clone(), lhs.clone(), rhs.clone());
        let us = match h.view() {
            ExprView::Const { us, .. } => us.clone(),
            _ => List::nil(),
        };
        let lhs = lean_calls::lean::meta::tactic::grind::match_discr_only::mark_as_simp_match_discrs_only(meta_m(m), lhs)?;
        Ok([alpha, lhs, rhs, init_app.clone()]
            .into_iter()
            .fold(Expr::r#const(EQ_MATCH.get().clone(), us), Expr::app))
    };
    annotate_eqn_type_conds(m, prop, &mut k)
}

/// `addNewInstance.go proof prop` (private).
fn add_new_instance_go(
    m: &mut EMatchM<'_>,
    thm: &EMatchTheorem,
    proof: Expr,
    prop: Expr,
    generation: &Nat,
    guards: &List<TheoremGuard>,
    sources: &List<EMatchDiagNode>,
) -> Res<()> {
    let mut proof = proof;
    let mut prop = prop;
    if config(goal(m)).trace() || config(goal(m)).mark_instances() {
        let n = lean_calls::lean::meta::tactic::grind::types::get_num_theorem_instances(goal(m))?;
        let unique_id = Name::num(GRIND_INST.get().clone(), n);
        proof = crate::e_match::mark_theorem_instance_proof(proof, unique_id.clone());
        let thm2 = thm.clone();
        m.inner_mut().state().update(|s| {
            let map = s.instance_map().clone();
            let s = s.with_instance_map(<HashMap<Name, EMatchTheorem> as HashMapExt<
                Name,
                EMatchTheorem,
            >>::empty());
            let map = map.insert(unique_id, thm2);
            s.with_instance_map(map)
        });
    }
    let key = crate::theorems::key(thm.origin());
    if lean_calls::lean::meta::tactic::grind::types::is_match_eq_like_decl_name(
        core(goal(m)),
        key.clone(),
    )? {
        let init_app = m.ctx().init_app().clone();
        prop = annotate_match_eqn_type(m, prop, init_app)?;
        proof = lean_calls::lean::meta::app_builder::mk_expected_prop_hint(proof, prop.clone());
    } else if lean_calls::lean::meta::eqns::is_eqn_thm(core(goal(m)), &key)? {
        let mut k = |_: &mut EMatchM<'_>, p: Expr| -> Res<Expr> { Ok(p) };
        prop = annotate_eqn_type_conds(m, prop, &mut k)?;
        proof = lean_calls::lean::meta::app_builder::mk_expected_prop_hint(proof, prop.clone());
    }
    // `withGTransparency do addTheoremInstance …`
    let mode = if config(goal(m)).reducible() {
        lean_types::init::meta_types::TransparencyMode::Reducible
    } else {
        lean_types::init::meta_types::TransparencyMode::Default
    };
    let ctx2 = meta_m(m).with_transparency(mode, |mm| Ok(mm.ctx().clone()))?;
    let generation = generation.add(&Nat::small(1));
    with_meta_ctx_m(m, &ctx2, |m| {
        crate::types_ematch::add_theorem_instance(
            goal(m),
            thm.clone(),
            proof,
            prop,
            generation,
            guards.clone(),
            sources.clone(),
        )
    })
}

/// `PersistentHashSet.toList s` (the set's fold, each element consed on).
fn phash_set_to_list(s: &Obj) -> List<EMatchDiagNode> {
    let v = lean_containers::phash_map::raw::foldl(s, Vec::new(), |mut acc, k, _| {
        acc.push(EMatchDiagNode::cast_ref(k).clone());
        acc
    });
    v.into_iter().fold(List::nil(), |acc, x| List::cons(x, acc))
}

/// `addNewInstance thm proof generation guards sources` (private).
pub fn add_new_instance(
    m: &mut EMatchM<'_>,
    thm: EMatchTheorem,
    proof: Expr,
    generation: &Nat,
    guards: List<TheoremGuard>,
    sources: &Obj,
) -> Res<()> {
    let proof = meta_m(m).instantiate_mvars(proof);
    let opts = core(goal(m)).ctx().to_cold().options().clone();
    let (pname, pdef) = slean_core::rt::imports::bool_option(
        lean_calls::lean::meta::tactic::grind::types::PROOFS.get(),
    );
    if slean_core::rt::options::get_bool(&opts, &pname, pdef) {
        lean_calls::lean::meta::check::meta_check(meta_m(m), proof.clone(), 0)?;
    }
    let prop = lean_calls::lean::meta::basic::infer_type(meta_m(m), proof.clone())?;
    let sources_list = phash_set_to_list(sources);
    let us = LArray::from_vec(get_unassigned_level_mvars(meta_m(m), &prop)?);
    if !us.is_empty() {
        let pps = lean_calls::lean::meta::tactic::grind::e_match::assign_unassigned_level_m_vars(
            goal(m),
            us,
            proof,
            prop.clone(),
        )?;
        if pps.is_empty() {
            let o = crate::theorems::pp(thm.origin().clone());
            lean_calls::lean::meta::sym::sym_m::report_dbg_issue(
                sym(goal(m)),
                m!(
                    "failed to instantiate `",
                    o,
                    "`, proposition contains universe metavariables",
                    indent_expr(&prop)
                ),
            )?;
            return Ok(());
        }
        for pp in pps.iter() {
            add_new_instance_go(
                m,
                &thm,
                pp.fst().clone(),
                pp.snd().clone(),
                generation,
                &guards,
                &sources_list,
            )?;
        }
        Ok(())
    } else {
        add_new_instance_go(m, &thm, proof, prop, generation, &guards, &sources_list)
    }
}

#[allow(dead_code)]
fn _unused(_: LOption<Expr>, _: &dyn Fn(&mut MetaM<'_>)) {
    let _ = grind;
}

/// `collectLevelMVars {} e |>.result` (`Lean/Util/CollectLevelMVars.lean`): the universe
/// metavariables of `e` in first-visit order (applications function first, binders domain first,
/// `let` type/value/body, constant levels left to right, `max`/`imax` left first).
fn collect_level_mvars(e: &Expr) -> Vec<lean_types::lean::level::LevelMVarId> {
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::level::{Level, LevelView};
    use slean_core::rt::views::LevelExt as _;
    fn level(u: &Level, out: &mut Vec<lean_types::lean::level::LevelMVarId>) {
        if !u.has_mvar() {
            return;
        }
        match u.view() {
            LevelView::Succ { a0 } => level(a0, out),
            LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
                level(a0, out);
                level(a1, out);
            }
            LevelView::Mvar { a0 } => {
                // `visitedLevel` (structural): each metavariable is pushed once.
                if !out.iter().any(|x| x == a0) {
                    out.push(a0.clone());
                }
            }
            _ => {}
        }
    }
    fn expr(
        e: &Expr,
        top: bool,
        seen: &mut std::collections::HashSet<usize>,
        out: &mut Vec<lean_types::lean::level::LevelMVarId>,
    ) {
        if !top {
            // `visitExpr`: skipped without metavariables or when visited (a skip that loses
            // nothing, so pointer identity serves for the structural set).
            if !(e.has_expr_mvar() || e.has_level_mvar()) || !seen.insert(e.obj().addr()) {
                return;
            }
        }
        match e.view() {
            ExprView::Proj { r#struct, .. } => expr(r#struct, false, seen, out),
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                expr(binder_type, false, seen, out);
                expr(body, false, seen, out);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                expr(r#type, false, seen, out);
                expr(value, false, seen, out);
                expr(body, false, seen, out);
            }
            ExprView::App { r#fn, arg } => {
                expr(r#fn, false, seen, out);
                expr(arg, false, seen, out);
            }
            ExprView::Mdata { expr: b, .. } => expr(b, false, seen, out),
            ExprView::Const { us, .. } => {
                for u in us.iter() {
                    level(u, out);
                }
            }
            ExprView::Sort { u } => level(u, out),
            _ => {}
        }
    }
    let mut out = Vec::new();
    expr(e, true, &mut std::collections::HashSet::new(), &mut out);
    out
}

/// `getUnassignedLevelMVars e` (private, `EMatch.lean`): `e`'s assignable universe
/// metavariables.
pub fn get_unassigned_level_mvars(
    m: &mut lean_types::monad::MetaM<'_>,
    e: &Expr,
) -> Res<Vec<lean_types::lean::level::LevelMVarId>> {
    use lean_types::lean::metavar_context::{LevelMetavarDeclApi, MetavarContextApi};
    use slean_meta::basic::MetaOps;
    if !e.has_level_mvar() {
        return Ok(Vec::new());
    }
    let us = collect_level_mvars(e);
    let mctx = m.mctx();
    Ok(us
        .into_iter()
        .filter(|u| {
            let d = lean_calls::lean::metavar_context::get_level_decl(&mctx, u.clone());
            d.depth() >= mctx.level_assign_depth()
        })
        .collect())
}

/// `getUnassignedLevelMVars`'s C entry signature.
pub fn entry_get_unassigned_level_mvars(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
) -> Res<LArray<lean_types::lean::level::LevelMVarId>> {
    let e = &e;
    Ok(LArray::from_vec(get_unassigned_level_mvars(m, e)?))
}
