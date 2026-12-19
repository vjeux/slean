//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/EMatch.lean`, the last step of an
//! E-matching instance: `addNewInstance` (with its `go`), which marks the instance proof when
//! instances are traced, annotates equation theorems' conditions (`annotateEqnTypeConds`,
//! `annotateMatchEqnType`) and hands the instance to `addTheoremInstance`. The universe
//! search for leftover level metavariables (`getUnassignedLevelMVars`,
//! `assignUnassignedLevelMVars`) stays Lean's.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::core::rt::message::indent_expr;
use crate::grind::handles::{Res, config, core, grind, meta, sym};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::expr_match::safe::{app_of, spine};
use crate::name;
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
use slean_rt::containers::hash_map::HashMapExt;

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
    let d = if crate::grind::cases_match::is_match_cond_candidate(&d) {
        crate::grind::util::mark_as_pre_match_cond(d)
    } else {
        d
    };
    let (ctx, x) = meta_m(m).with_local_decl(n, bi, d, |mm, x| Ok((mm.ctx().clone(), x)))?;
    with_meta_ctx_m(m, &ctx, |m| {
        let inner = slean_leanobj::instantiate::instantiate1(&b, &x);
        let r = annotate_eqn_type_conds(m, inner, k)?;
        crate::meta::binding::exports::mk_forall_fvars(
            meta_m(m),
            &LArray::from_vec(vec![x.clone()]),
            r,
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(1),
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
        let lhs =
            crate::grind::match_discr_only::entry_mark_as_simp_match_discrs_only(meta_m(m), lhs)?;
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
        let n = crate::grind::goal_limits::get_num_theorem_instances(goal(m))?;
        let unique_id = Name::num(GRIND_INST.get().clone(), n);
        proof = crate::grind::e_match::mark_theorem_instance_proof(proof, unique_id.clone());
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
    let key = crate::grind::theorems::key(thm.origin());
    if crate::grind::types_misc2::is_match_eq_like_decl_name(core(goal(m)), key.clone())? {
        let init_app = m.ctx().init_app().clone();
        prop = annotate_match_eqn_type(m, prop, init_app)?;
        proof = crate::grind::meta_calls::mk_expected_prop_hint(proof, prop.clone());
    } else if crate::meta::eqns::exports::is_eqn_thm(core(goal(m)), &key)? {
        let mut k = |_: &mut EMatchM<'_>, p: Expr| -> Res<Expr> { Ok(p) };
        prop = annotate_eqn_type_conds(m, prop, &mut k)?;
        proof = crate::grind::meta_calls::mk_expected_prop_hint(proof, prop.clone());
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
        crate::grind::types_ematch::add_theorem_instance(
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
    let v = slean_rt::containers::phash_map::raw::foldl(s, Vec::new(), |mut acc, k, _| {
        acc.push(EMatchDiagNode::cast_ref(k).clone());
        acc
    });
    v.into_iter().fold(List::nil(), |acc, x| List::cons(x, acc))
}

/// `addNewInstance thm proof generation guards sources` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.addNewInstance",
    boxed
)]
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
    let (pname, pdef) = crate::core::rt::imports::bool_option(
        crate::lean_globals::lean::meta::tactic::grind::types::PROOFS.get(),
    );
    if crate::core::rt::options::get_bool(&opts, &pname, pdef) {
        crate::meta::check::exports::check(
            meta_m(m),
            proof.clone(),
            lean_types::init::meta_types::TransparencyMode::from_repr(0),
        )?;
    }
    let prop = crate::grind::meta_calls::infer_type(meta_m(m), proof.clone())?;
    let sources_list = phash_set_to_list(sources);
    let us = LArray::from_vec(get_unassigned_level_mvars(meta_m(m), &prop)?);
    if !us.is_empty() {
        let pps = assign_unassigned_level_mvars(goal(m), us, proof, prop.clone())?;
        if pps.is_empty() {
            let o = crate::grind::theorems::pp(thm.origin().clone());
            crate::sym::sym_m::report_dbg_issue(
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
    use crate::core::rt::views::LevelExt as _;
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::level::{Level, LevelView};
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
    use crate::meta::basic::MetaOps;
    use lean_types::lean::metavar_context::{LevelMetavarDeclApi, MetavarContextApi};
    if !e.has_level_mvar() {
        return Ok(Vec::new());
    }
    let us = collect_level_mvars(e);
    let mctx = m.mctx();
    Ok(us
        .into_iter()
        .filter(|u| {
            let d = crate::data::vocab::metavar_context::get_level_decl(&mctx, u.clone());
            d.depth() >= mctx.level_assign_depth()
        })
        .collect())
}

/// `getUnassignedLevelMVars`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.getUnassignedLevelMVars",
    boxed
)]
pub fn entry_get_unassigned_level_mvars(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
) -> Res<LArray<lean_types::lean::level::LevelMVarId>> {
    let e = &e;
    Ok(LArray::from_vec(get_unassigned_level_mvars(m, e)?))
}

/// `assignUnassignedLevelMVars us proof prop` (private): the universe metavariables `us` of a
/// theorem instance assigned by unifying its constants with level metavariables against the
/// heads of the goal's applications of the same constants (fewest candidates first, then
/// `quickLt`), every complete assignment's instantiated `(proof, prop)`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.assignUnassignedLevelMVars",
    boxed
)]
pub fn assign_unassigned_level_mvars(
    g: &mut GoalM<'_>,
    us: LArray<lean_types::lean::level::LevelMVarId>,
    proof: Expr,
    prop: Expr,
) -> Res<LArray<lean_types::Prod<Expr, Expr>>> {
    use lean_types::lean::meta::tactic::grind::types::{GoalApi as _, GoalStateApi as _};
    use slean_rt::containers::{HashSetExt as _, PersistentHashMapExt as _};
    let us: Vec<lean_types::lean::level::Level> = us
        .iter()
        .map(|u| lean_types::lean::level::Level::mvar(u.clone()))
        .collect();
    let cs = crate::grind::e_match_inst::collect_consts_with_level_mvars(
        crate::grind::handles::core(g),
        prop.clone(),
    )?;
    let mut candidates: Vec<(Expr, Vec<Expr>)> = Vec::new();
    for c in cs.iter() {
        let decl_name = match c.view() {
            ExprView::Const { decl_name, .. } => decl_name.clone(),
            _ => ::lean_obj::retype(slean_init::core_data::init::prelude::panic(
                &lean_types::init::prelude::Inhabited::mk(::lean_obj::retype(
                    lean_types::init::prelude::Name::anonymous(),
                )),
                lean_obj::LString::new(
                    "PANIC at Lean.Expr.constName! Lean.Expr:985:17: constant expected",
                ),
            )),
        };
        let apps_vec = crate::grind::egraph_store::app_map_exprs(
            g,
            &lean_types::lean::head_index::HeadIndex::r#const(decl_name.clone()),
        );
        let apps: Option<Vec<Expr>> = match apps_vec {
            Some(v) => (!v.is_empty()).then_some(v),
            None => g.with_state(|goal| {
                lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
                    lean_types::lean::head_index::HeadIndex,
                    lean_types::List<Expr>,
                >::cast_ref(goal.to_goal_state().app_map())
                .find(&lean_types::lean::head_index::HeadIndex::r#const(decl_name))
                .map(|l| l.iter().cloned().collect())
            }),
        };
        if let Some(apps) = apps {
            let mut set = lean_types::lean_std::data::hash_set::basic::HashSet::<Expr>::empty();
            for a in apps.iter() {
                set = set.insert(crate::data::vocab::expr::get_app_fn(a));
            }
            let consts: Vec<Expr> = set.fold(Vec::new(), |mut v, k| {
                v.push(k.clone());
                v
            });
            candidates.push((c.clone(), consts));
        }
    }
    candidates.sort_by(|(c1, cs1), (c2, cs2)| {
        if cs1.len() == cs2.len() {
            if slean_leanobj::expr_lt::quick_lt(c1, c2) {
                std::cmp::Ordering::Less
            } else if slean_leanobj::expr_lt::quick_lt(c2, c1) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        } else {
            cs1.len().cmp(&cs2.len())
        }
    });
    let mut out: Vec<lean_types::Prod<Expr, Expr>> = Vec::new();
    assign_level_mvars_search(meta(g), &candidates, us, 0, &proof, &prop, &mut out)?;
    Ok(LArray::from_vec(out))
}

/// `assignUnassignedLevelMVars.search us i`: the `i`-th candidate constant unified with each of
/// its heads in turn (the metavariable context restored after each), the remaining universe
/// metavariables searched further; a complete assignment records the instance.
fn assign_level_mvars_search(
    m: &mut MetaM<'_>,
    candidates: &[(Expr, Vec<Expr>)],
    us: Vec<lean_types::lean::level::Level>,
    i: usize,
    proof: &Expr,
    prop: &Expr,
    out: &mut Vec<lean_types::Prod<Expr, Expr>>,
) -> Res<()> {
    use crate::meta::basic::MetaOps as _;
    m.check_system("grind")?;
    let Some((c, cs)) = candidates.get(i) else {
        return Ok(());
    };
    for c2 in cs {
        let saved = m.mctx();
        let r = (|| -> Res<bool> {
            if m.is_def_eq(c.clone(), c2.clone())? {
                let mut us2 = Vec::new();
                for u in &us {
                    let u = crate::meta::imports::instantiate_level_mvars(m, u.clone());
                    if crate::meta::has_assignable_mvar::has_assignable_level_mvar(m, &u)? {
                        us2.push(u);
                    }
                }
                if us2.is_empty() {
                    let prop = m.instantiate_mvars(prop.clone());
                    let proof = m.instantiate_mvars(proof.clone());
                    out.push(lean_types::Prod::new(proof, prop));
                    return Ok(true);
                }
                assign_level_mvars_search(m, candidates, us2, i + 1, proof, prop, out)?;
            }
            Ok(false)
        })();
        m.set_mctx(saved);
        if r? {
            return Ok(());
        }
    }
    Ok(())
}
