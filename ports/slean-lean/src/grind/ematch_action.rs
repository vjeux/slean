//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/EMatchAction.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the `instantiate` action, one E-matching
//! round, and when tracing the `instantiate only [...]` tactic replaying it, its parameters
//! minimized as `Util.ParamMinimizer.search` does (written here in `GrindM`).
//!
//! Safe code over the `GrindM` / `GoalM` handles and lean-types views.

use crate::grind::action::{assert_all, check_seq_at, cont, goal_m_run, save_state_if_tracing};
use crate::grind::handles::Res;
use crate::meta::basic::MetaOps;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Name, SourceInfo, Syntax, SyntaxApi, TSyntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::anchor::ExprWithAnchorApi;
use lean_types::lean::meta::tactic::grind::extension::{
    EMatchTheorem, EMatchTheoremApi, EMatchTheoremKind, EMatchTheoremKindView,
};
use lean_types::lean::meta::tactic::grind::theorems::{Origin, OriginView};
use lean_types::lean::meta::tactic::grind::types::{
    ActionResult, ActionResultView, Goal, GoalApi, SavedState,
};
use lean_types::lean_std::data::hash_map::basic::HashMap as LeanHashMap;
use lean_types::monad::{CoreM, GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, ListApi};
use slean_rt::containers::HashMapExt;
use std::collections::HashMap;

/// `EMatch.InstanceMap`: the instantiated theorems by their instances' unique ids.
type InstanceMap = LeanHashMap<Name, EMatchTheorem>;

crate::name! {
    K_INSTANTIATE = "Lean.Parser.Tactic.Grind.instantiate",
    K_THM = "Lean.Parser.Tactic.Grind.thm",
    K_NULL = "null",
}

fn grind_meta<'b, 'a>(m: &'b mut GrindM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

fn grind_core<'b, 'a>(m: &'b mut GrindM<'a>) -> &'b mut CoreM<'a> {
    grind_meta(m).inner_mut()
}

/// `EMatchTheoremKind`'s derived `BEq`.
fn kind_key(k: &EMatchTheoremKind) -> (u8, bool) {
    match k.view() {
        EMatchTheoremKindView::EqLhs { r#gen } => (0, r#gen),
        EMatchTheoremKindView::EqRhs { r#gen } => (1, r#gen),
        EMatchTheoremKindView::EqBoth { r#gen } => (2, r#gen),
        EMatchTheoremKindView::EqBwd => (3, false),
        EMatchTheoremKindView::Fwd => (4, false),
        EMatchTheoremKindView::Bwd { r#gen } => (5, r#gen),
        EMatchTheoremKindView::LeftRight => (6, false),
        EMatchTheoremKindView::RightLeft => (7, false),
        EMatchTheoremKindView::Default { r#gen } => (8, r#gen),
        _ => (9, false),
    }
}

/// `collect e map`: the theorems whose instances `e` uses, each `(origin, kind)` once, in the
/// order the traversal meets them.
fn collect(e: &Expr, map: &InstanceMap) -> Vec<EMatchTheorem> {
    let mut visited: std::collections::HashSet<usize> = std::collections::HashSet::new();
    let mut collected: Vec<(Name, (u8, bool))> = Vec::new();
    let mut thms = Vec::new();
    // `go`'s pre-order, the children pushed in reverse so that they run first to last.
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
                let key = (
                    crate::grind::theorems::key(thm.origin()),
                    kind_key(thm.kind()),
                );
                if !collected.contains(&key) {
                    collected.push(key);
                    thms.push(thm.clone());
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
    thms
}

/// `mkInstantiateTactic goal usedThms approx`: `instantiate only [...]` over `usedThms` (`approx`
/// when the parameters could not be made to replay the step).
fn mk_instantiate_tactic(
    m: &mut GrindM<'_>,
    goal: &Goal,
    used_thms: &[EMatchTheorem],
    approx: bool,
) -> Res<TSyntax> {
    let id = goal.mvar_id().clone();
    let ctx = grind_meta(m).with_mvar_context(&id, |mm| Ok(mm.ctx().clone()))?;
    let mut m2 = m.map_inner(|gctx| gctx.map_inner(|sym| sym.map_inner(|meta| meta.rebind(&ctx))));
    let m = &mut m2;
    let entries = crate::grind::split_anchor::get_local_theorem_anchors(m, goal)?;
    let anchors: Vec<u64> = entries.iter().map(|e| e.anchor()).collect();
    let num_digits = Nat::small(crate::grind::split_anchor::num_digits_for_anchors(&anchors));
    let mut params: Vec<Syntax> = Vec::new();
    let mut found_fns: Vec<Name> = Vec::new();
    let mut found_locals: Vec<Name> = Vec::new();
    for thm in used_thms {
        let origin: &Origin = thm.origin();
        let key = crate::grind::theorems::key(origin);
        if crate::grind::types_misc2::is_match_eq_like_decl_name(grind_core(m), key.clone())? {
            continue;
        }
        match origin.view() {
            OriginView::Decl { decl_name } => {
                let env = crate::core::rt::core_m::CoreOps::env(grind_core(m)).clone();
                if let Some(fn_name) = crate::meta::eqns::is_eqn_thm_q(&env, decl_name) {
                    if !found_fns.contains(&fn_name) {
                        found_fns.push(fn_name);
                        params.push(global_param(m, decl_name, thm)?);
                    }
                } else {
                    params.push(global_param(m, decl_name, thm)?);
                }
            }
            _ => {
                if found_locals.contains(&key) {
                    continue;
                }
                found_locals.push(key);
                let ty = grind_meta(m).infer_type(thm.proof().clone())?;
                let anchor = crate::grind::anchor::get_anchor(m, ty.clone())?;
                if entries.iter().any(|entry| {
                    entry.anchor() == anchor && !slean_leanobj::expr_eq::expr_eqv(entry.e(), &ty)
                }) {
                    let msg = crate::m!(
                        "anchor `#",
                        crate::core::rt::imports::string_to_message_data(
                            crate::grind::types_misc2::anchor_to_string(&num_digits, anchor)
                        ),
                        "` is ambiguous, distinct local theorems have the same anchor",
                        crate::core::rt::message::indent_expr(&ty),
                        "\nall of them are instantiated by the generated `instantiate` tactic"
                    );
                    let sym = m.inner_mut().inner_mut();
                    crate::sym::sym_m::report_issue_if_verbose(sym, msg)?;
                }
                let a = crate::grind::split_anchor::mk_anchor_syntax(
                    grind_core(m),
                    &num_digits,
                    anchor,
                );
                let info = ref_info(grind_core(m));
                params.push(node(&info, K_THM.get(), vec![a]));
            }
        }
    }
    let info = ref_info(grind_core(m));
    let null = |args: Vec<Syntax>| node(&info, K_NULL.get(), args);
    let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
    let only = if params.is_empty() && approx {
        null(Vec::new())
    } else {
        null(vec![atom("only")])
    };
    let approx_node = if approx {
        null(vec![atom("approx")])
    } else {
        null(Vec::new())
    };
    let brackets = if params.is_empty() {
        null(Vec::new())
    } else {
        // `Syntax.SepArray.ofElems ","`: the separators are `mkAtom ","` (no source info).
        let mut elems = Vec::with_capacity(2 * params.len());
        for (i, p) in params.into_iter().enumerate() {
            if i > 0 {
                elems.push(Syntax::atom(
                    SourceInfo::none(),
                    lean_obj::LString::new(","),
                ));
            }
            elems.push(p);
        }
        null(vec![atom("["), null(elems), atom("]")])
    };
    let stx = node(
        &info,
        K_INSTANTIATE.get(),
        vec![atom("instantiate"), only, approx_node, brackets],
    );
    Ok(TSyntax::from_obj(stx.into_obj()))
}

fn global_param(m: &mut GrindM<'_>, decl_name: &Name, thm: &EMatchTheorem) -> Res<Syntax> {
    let p = crate::grind::e_match_theorem_param::global_decl_to_instantiate_param_syntax(
        grind_meta(m),
        decl_name.clone(),
        thm.kind(),
        thm.min_indexable(),
    )?;
    Ok(Syntax::from_obj(p.into_obj()))
}

fn ref_info(m: &mut CoreM<'_>) -> SourceInfo {
    let r = crate::core::rt::core_m::CoreOps::ref_(m);
    slean_init::core_data::init::prelude::source_info_from_ref(&r, false)
}

fn node(info: &SourceInfo, kind: &Name, args: Vec<Syntax>) -> Syntax {
    Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args))
}

/// `mkNewSeq goal thms seq approx`: `seq` behind the `instantiate` step replaying the round.
fn mk_new_seq(
    m: &mut GrindM<'_>,
    goal: &Goal,
    thms: &[EMatchTheorem],
    seq: &List<TSyntax>,
    approx: bool,
) -> Res<List<TSyntax>> {
    if thms.is_empty() && !approx {
        Ok(seq.clone())
    } else {
        let tac = mk_instantiate_tactic(m, goal, thms, approx)?;
        Ok(List::cons(tac, seq.clone()))
    }
}

/// `getAllTheorems map`: the round's theorems, each once, in their instances' order, with their
/// indices by pointer.
fn get_all_theorems(map: &InstanceMap) -> (Vec<EMatchTheorem>, HashMap<usize, usize>) {
    let mut id_and_thms: Vec<(Name, EMatchTheorem)> = map.fold(Vec::new(), |mut v, k, t| {
        v.push((k.clone(), t.clone()));
        v
    });
    // The unique ids are distinct, so `Name.lt` orders them totally.
    id_and_thms.sort_by(|a, b| {
        if crate::data::data::name::lt(&a.0, &b.0) {
            std::cmp::Ordering::Less
        } else if crate::data::data::name::lt(&b.0, &a.0) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    let mut ids = HashMap::new();
    let mut thms = Vec::new();
    for (_, thm) in id_and_thms {
        let p = thm.as_obj().addr();
        if let std::collections::hash_map::Entry::Vacant(e) = ids.entry(p) {
            e.insert(thms.len());
            thms.push(thm);
        }
    }
    (thms, ids)
}

/// `mkMask map thms`.
fn mk_mask(
    m: &mut GrindM<'_>,
    ids: &HashMap<usize, usize>,
    thms: &[EMatchTheorem],
) -> Res<Vec<bool>> {
    let mut result = vec![false; ids.len()];
    for thm in thms {
        let Some(&i) = ids.get(&thm.as_obj().addr()) else {
            return throw_core(
                grind_core(m),
                crate::m!("`grind` internal error, theorem index not found"),
            );
        };
        if let Some(b) = result.get_mut(i) {
            *b = true;
        }
    }
    Ok(result)
}

/// `maskToThms thms mask`.
fn mask_to_thms(thms: &[EMatchTheorem], mask: &[bool]) -> Vec<EMatchTheorem> {
    mask.iter()
        .enumerate()
        .filter(|(_, b)| **b)
        .filter_map(|(i, _)| thms.get(i).cloned())
        .collect()
}

/// `ParamMinimizer.Status` (without a call budget the search never stops early, so it is never
/// `.approx`).
#[derive(PartialEq)]
enum Status {
    Missing,
    Precise,
}

/// `Util.ParamMinimizer.search initialMask test` (no call budget, `maxCalls := 0`): the
/// 1-minimal superset of `initialMask` passing `test`, by `init` then `prune`.
fn param_minimizer_search(
    m: &mut GrindM<'_>,
    initial_mask: Vec<bool>,
    test: &mut dyn FnMut(&mut GrindM<'_>, &[bool]) -> Res<bool>,
) -> Res<(Status, Vec<bool>)> {
    if test(m, &initial_mask)? {
        return Ok((Status::Precise, initial_mask));
    }
    let mut cur = initial_mask.clone();
    let mut added: Vec<usize> = Vec::new();
    let mut found = false;
    // `init`: activate parameters until `test` first passes.
    for (i, &on) in initial_mask.iter().enumerate() {
        if !on {
            added.push(i);
            cur[i] = true;
        }
        if test(m, &cur)? {
            found = true;
            break;
        }
    }
    if found {
        // `prune`: drop the added parameters (but the last) `test` does not need.
        let mut k = added.len().saturating_sub(1);
        while k > 0 {
            k -= 1;
            let i = added[k];
            cur[i] = false;
            if !test(m, &cur)? {
                cur[i] = true;
            }
        }
        Ok((Status::Precise, cur))
    } else {
        Ok((Status::Missing, cur))
    }
}

/// `Action.instantiate' goal kna kp`: one E-matching round; when it instantiated something, `kp`
/// on the new goal (its script, when tracing, behind the minimized `instantiate` step), else
/// `kna` on the goal.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.instantiate'", boxed)]
pub fn instantiate_prime(m: &mut GrindM<'_>, goal: Goal, kna: Obj, kp: Obj) -> Res<ActionResult> {
    use lean_types::init::grind::config::ConfigApi;
    let saved = save_state_if_tracing(m)?;
    let (r, goal2) = goal_m_run(m, goal.clone(), |g| {
        crate::grind::ematch_round::ematch_prime(g, LArray::new())
    })?;
    let (progress, map) = (r.fst().get(), r.snd().clone());
    if !progress {
        return call(m, &kna, goal);
    }
    if saved.is_none() {
        // Not tracing: drop the pre-round `goal` before invoking `kp` so `goal2` stays exclusive.
        drop(goal);
        let r = call(m, &kp, goal2)?;
        return match r.view() {
            ActionResultView::Closed { .. } => Ok(ActionResult::closed(List::nil())),
            _ => Ok(r),
        };
    }
    let r = call(m, &kp, goal2)?;
    let ActionResultView::Closed { seq } = r.view() else {
        return Ok(r);
    };
    if !crate::grind::grind_m::get_config(m)?.trace() {
        return Ok(ActionResult::closed(List::nil()));
    }
    let seq = seq.clone();
    let proof =
        crate::grind::handles::instantiate_mvars(grind_meta(m), Expr::mvar(goal.mvar_id().clone()));
    let used = collect(&proof, &map);
    let (all_thms, ids) = get_all_theorems(&map);
    let init_mask = mk_mask(m, &ids, &used)?;
    let mut test = |m: &mut GrindM<'_>, mask: &[bool]| -> Res<bool> {
        crate::env::core_m_ops::check_system(
            grind_core(m),
            lean_obj::LString::new("`grind` `instantiate` tactic parameter optimizer"),
        )?;
        let thms = mask_to_thms(&all_thms, mask);
        let new_seq = mk_new_seq(m, &goal, &thms, &seq, false)?;
        check_seq_at(m, &saved, goal.clone(), new_seq)
    };
    let (status, mask) = param_minimizer_search(m, init_mask, &mut test)?;
    let new_seq = match status {
        Status::Missing => mk_new_seq(m, &goal, &[], &seq, true)?,
        Status::Precise => mk_new_seq(m, &goal, &mask_to_thms(&all_thms, &mask), &seq, false)?,
    };
    Ok(ActionResult::closed(new_seq))
}

/// `Action.instantiate goal kna kp`: `instantiate' >> assertAll`.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.instantiate", boxed)]
pub fn instantiate(m: &mut GrindM<'_>, goal: Goal, kna: Obj, kp: Obj) -> Res<ActionResult> {
    let k = cont(vec![kp], |m, c, g| assert_all(m, g, &c[0]));
    instantiate_prime(m, goal, kna, k)
}

fn call(m: &mut GrindM<'_>, k: &Obj, goal: Goal) -> Res<ActionResult> {
    let r = Closure::cast_ref(k)
        .call(m, vec![goal.into_obj()])
        .map_err(Exception::from_obj)?;
    Ok(ActionResult::from_obj(r))
}

#[allow(dead_code)]
fn _saved(_: SavedState) {}

/// `throwError msg` in `CoreM`.
fn throw_core<T>(m: &mut CoreM<'_>, msg: lean_types::lean::message::MessageData) -> Res<T> {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
    let r = m.ref_();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `collect`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchAction.0.Lean.Meta.Grind.Action.collect",
    boxed
)]
pub fn entry_collect(e: Expr, map: &InstanceMap) -> LArray<EMatchTheorem> {
    LArray::from_vec(collect(&e, map))
}

/// `maskToThms`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchAction.0.Lean.Meta.Grind.Action.maskToThms",
    boxed
)]
pub fn entry_mask_to_thms(
    thms: &LArray<EMatchTheorem>,
    mask: &LArray<lean_types::Boxed<bool>>,
) -> LArray<EMatchTheorem> {
    let thms: Vec<EMatchTheorem> = thms.iter().cloned().collect();
    let mask: Vec<bool> = mask.iter().map(|b| b.get()).collect();
    LArray::from_vec(mask_to_thms(&thms, &mask))
}

/// `mkNewSeq`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchAction.0.Lean.Meta.Grind.Action.mkNewSeq",
    boxed
)]
pub fn entry_mk_new_seq(
    m: &mut GrindM<'_>,
    goal: Goal,
    thms: LArray<EMatchTheorem>,
    seq: List<TSyntax>,
    approx: bool,
) -> Res<List<TSyntax>> {
    let thms: Vec<EMatchTheorem> = thms.iter().cloned().collect();
    mk_new_seq(m, &goal, &thms, &seq, approx)
}

/// `mkInstantiateTactic`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchAction.0.Lean.Meta.Grind.Action.mkInstantiateTactic",
    boxed
)]
pub fn entry_mk_instantiate_tactic(
    m: &mut GrindM<'_>,
    goal: Goal,
    used_thms: LArray<EMatchTheorem>,
    approx: bool,
) -> Res<TSyntax> {
    let thms: Vec<EMatchTheorem> = used_thms.iter().cloned().collect();
    mk_instantiate_tactic(m, &goal, &thms, approx)
}
