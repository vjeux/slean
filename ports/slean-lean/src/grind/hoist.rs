//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Types.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0), the goal stack and the declarations hoisted to the goals of the case splits in
//! progress: `getGoalStackDepth`, `getGoalAtDepth`, `findHoistedDecl?`, `hoistDecl`,
//! `reserveHoistedDecl`, `setHoistedDeclValue`, `withHoistedDecls`, `getHoistedDecls`,
//! `instantiateMVarsResolvingDelayed`, `ProofInfo.union`, `getProofInfo` and `mkHoistedDecls`;
//! and the local variable anchors (`Goal.setIntroBase`, `registerFVarAnchor`,
//! `registerInitialFVarAnchors`).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::handles::{Res, get_goal, meta, throw_error};
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, FVarIdApi, MVarId};
use lean_types::lean::meta::tactic::grind::types::{
    ContextApi, Goal, GoalApi, GoalState, GoalStateApi, GrindState, GrindStateApi, HoistKey,
    HoistedDecl, HoistedDeclApi, HoistedDecls, HoistedDeclsApi, ProofInfo, ProofInfoApi,
};
use lean_types::lean::metavar_context::{
    DelayedMetavarAssignment, DelayedMetavarAssignmentApi, MetavarContextApi, MetavarDeclApi,
    MetavarKind,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, Option as LOption, Prod, ProdApi};
use slean_rt::containers::{HashMapExt, Key, PersistentHashMapExt, TreeSetExt};
use std::cmp::Ordering;

type HoistedDeclMap = HashMap<MVarId, HoistedDecls>;
type ProofInfoMap = HashMap<MVarId, Prod<Expr, ProofInfo>>;
type FVarIdSet = TreeSet<FVarId>;
type FVarAnchors =
    lean_types::lean::data::persistent_hash_map::PersistentHashMap<FVarId, Boxed<u64>>;

/// `instBEqHoistKey.beq` (Types.lean, `deriving BEq`): the same constructor's fields equal
/// (lean-types' `HashEq` for `HoistKey`, which `Std.HashMap HoistKey _` uses).
#[lean_obj::lean_export("Lean.Meta.Grind.instBEqHoistKey.beq", boxed)]
pub fn hoist_key_beq(a: &HoistKey, b: &HoistKey) -> bool {
    a.key_eq(b)
}

/// `instHashableHoistKey.hash` (Types.lean, `deriving Hashable`), as lean-types' `HashEq`.
#[lean_obj::lean_export("Lean.Meta.Grind.instHashableHoistKey.hash", boxed)]
pub fn hoist_key_hash(k: &HoistKey) -> u64 {
    k.key_hash()
}

/// `Name.quickCmp ·.name ·.name`, `FVarIdSet`'s order.
fn fvar_cmp(a: &FVarId, b: &FVarId) -> Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

/// `({} : HoistedDecls)`.
fn empty_hoisted_decls() -> HoistedDecls {
    HoistedDecls::mk(LArray::new(), LArray::new(), HashMap::empty())
}

fn nat_of(n: usize) -> Nat {
    Nat::from_u64(n as u64)
}

fn index_of(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |v| v as usize)
}

/// `get` of `Grind.State` from a `GrindM` handle.
fn grind_state(m: &mut GrindM<'_>) -> GrindState {
    m.inner_mut().with_state(|s| s.clone())
}

/// `modifyThe Grind.State f` from a `GrindM` handle.
pub(crate) fn modify_grind_state(m: &mut GrindM<'_>, f: impl FnOnce(GrindState) -> GrindState) {
    m.inner_mut().state().update(f);
}

fn grind_meta<'b, 'a>(m: &'b mut GrindM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

/// `getGoalStackDepth`: the number of enclosing case splits.
#[lean_obj::lean_export("Lean.Meta.Grind.getGoalStackDepth", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_goal_stack_depth(g: &mut GoalM<'_>) -> Res<Nat> {
    Ok(g.with_state(|goal| nat_of(goal.to_goal_state().goal_stack().len())))
}

/// `getGoalAtDepth depth`: the goal of the enclosing case split at `depth`, or the current goal
/// if `depth` is its split depth.
pub fn get_goal_at_depth(g: &mut GoalM<'_>, depth: &Nat) -> Res<Goal> {
    let goal = get_goal(g);
    let stack = goal.to_goal_state().goal_stack().clone();
    if index_of(depth) == stack.len() && *depth == nat_of(stack.len()) {
        return Ok(goal);
    }
    match stack.get(index_of(depth)) {
        Some(p) => Ok(Goal::mk(p.snd().clone(), p.fst().clone())),
        None => throw_error(
            g,
            crate::m!(
                "`grind` internal error, no case split at depth ",
                depth.to_string()
            ),
        ),
    }
}

/// The declarations hoisted to `goal`'s case split, or the "not in progress" error.
fn hoisted_decls_of(g: &mut GoalM<'_>, goal: &Goal, depth: &Nat) -> Res<HoistedDecls> {
    let found = g
        .inner_mut()
        .inner_mut()
        .with_state(|s| s.hoisted_decls().get(goal.mvar_id()).cloned());
    match found {
        Some(d) => Ok(d),
        None => throw_error(
            g,
            crate::m!(
                "`grind` internal error, case split at depth ",
                depth.to_string(),
                " is not in progress"
            ),
        ),
    }
}

/// `s.hoistedDecls.modify mvarId f` (no change when `mvarId` has no entry).
fn modify_hoisted_decls(
    g: &mut GoalM<'_>,
    mvar_id: &MVarId,
    f: impl FnOnce(HoistedDecls) -> HoistedDecls,
) {
    g.inner_mut().inner_mut().state().update(|s| {
        let map = s.hoisted_decls().clone();
        let Some(decls) = map.get(mvar_id).cloned() else {
            return s;
        };
        let s = s.with_hoisted_decls(HoistedDeclMap::empty());
        s.with_hoisted_decls(map.insert(mvar_id.clone(), f(decls)))
    });
}

/// `findHoistedDecl? depth key`: the free variable registered for `key` in the goal of the
/// enclosing case split at `depth`, if any.
pub fn find_hoisted_decl_q(g: &mut GoalM<'_>, depth: &Nat, key: &HoistKey) -> Res<LOption<FVarId>> {
    let goal = get_goal_at_depth(g, depth)?;
    let decls = hoisted_decls_of(g, &goal, depth)?;
    let keys = decls.keys();
    Ok(LOption::from_option(keys.get(key).cloned()))
}

/// `hoistDecl depth key name type value nondep front`: the free variable of the declaration
/// `name : type := value` hoisted to the goal of the enclosing case split at `depth`. `value` runs
/// only when no declaration is registered for `key` yet; `front := true` puts the declaration
/// before the existing ones.
#[allow(clippy::too_many_arguments)]
pub fn hoist_decl(
    g: &mut GoalM<'_>,
    depth: &Nat,
    key: HoistKey,
    name: Name,
    ty: Expr,
    value: impl FnOnce(&mut GoalM<'_>) -> Res<Expr>,
    nondep: bool,
    front: bool,
) -> Res<FVarId> {
    let goal = get_goal_at_depth(g, depth)?;
    let decls = hoisted_decls_of(g, &goal, depth)?;
    if let Some(fvar_id) = decls.keys().get(&key) {
        return Ok(fvar_id.clone());
    }
    let fvar_id = meta(g).mk_fresh_fvar_id();
    let value = value(g)?;
    let decl = HoistedDecl::mk(fvar_id.clone(), name, ty, LOption::some(value), nondep);
    let fid = fvar_id.clone();
    modify_hoisted_decls(g, goal.mvar_id(), move |decls| {
        let decls = if front {
            let front_decls = decls.front().clone().push(decl);
            decls.with_front(front_decls)
        } else {
            let ds = decls.decls().clone().push(decl);
            decls.with_decls(ds)
        };
        let keys = decls.keys().clone().insert(key, fid);
        decls.with_keys(keys)
    });
    Ok(fvar_id)
}

/// `hoistDecl`'s C entry signature (`value` a `GoalM Expr` closure).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Grind.hoistDecl", boxed)]
pub fn entry_hoist_decl(
    g: &mut GoalM<'_>,
    depth: &Nat,
    key: HoistKey,
    name: Name,
    ty: Expr,
    value: lean_obj::Obj,
    nondep: bool,
    front: bool,
) -> Res<FVarId> {
    let depth = depth.clone();
    hoist_decl(
        g,
        &depth,
        key,
        name,
        ty,
        |g| {
            lean_obj::closure::Closure::cast_ref(&value)
                .call(g, Vec::new())
                .map(Expr::from_obj)
                .map_err(lean_types::lean::exception::Exception::from_obj)
        },
        nondep,
        front,
    )
}

/// `reserveHoistedDecl`'s C entry signature (the pair a `Prod`).
#[lean_obj::lean_export("Lean.Meta.Grind.reserveHoistedDecl", boxed)]
pub fn entry_reserve_hoisted_decl(
    g: &mut GoalM<'_>,
    depth: &Nat,
    key: HoistKey,
    ty: Expr,
) -> Res<Prod<FVarId, Nat>> {
    let depth = depth.clone();
    let (fvar_id, idx) = reserve_hoisted_decl(g, &depth, key, ty)?;
    Ok(Prod::new(fvar_id, idx))
}

/// `reserveHoistedDecl depth key type`: a new declaration of type `type` hoisted to the goal of the
/// enclosing case split at `depth`, its value postponed (see `setHoistedDeclValue`); its free
/// variable and its index in `HoistedDecls.decls`.
pub fn reserve_hoisted_decl(
    g: &mut GoalM<'_>,
    depth: &Nat,
    key: HoistKey,
    ty: Expr,
) -> Res<(FVarId, Nat)> {
    let goal = get_goal_at_depth(g, depth)?;
    let decls = hoisted_decls_of(g, &goal, depth)?;
    let fvar_id = meta(g).mk_fresh_fvar_id();
    // `{ fvarId, type, value? := none }`: `name := `h`, `nondep := true`.
    let decl = HoistedDecl::mk(
        fvar_id.clone(),
        Name::str(Name::anonymous(), lean_obj::LString::new("h")),
        ty,
        LOption::none(),
        true,
    );
    let fid = fvar_id.clone();
    modify_hoisted_decls(g, goal.mvar_id(), move |decls| {
        let ds = decls.decls().clone().push(decl);
        let decls = decls.with_decls(ds);
        let keys = decls.keys().clone().insert(key, fid);
        decls.with_keys(keys)
    });
    Ok((fvar_id, nat_of(decls.decls().len())))
}

/// `setHoistedDeclValue depth idx value`: the value of the postponed declaration at index `idx` of
/// `HoistedDecls.decls` in the goal of the enclosing case split at `depth`.
pub fn set_hoisted_decl_value(g: &mut GoalM<'_>, depth: &Nat, idx: &Nat, value: Expr) -> Res<()> {
    let goal = get_goal_at_depth(g, depth)?;
    let i = index_of(idx);
    modify_hoisted_decls(g, goal.mvar_id(), move |decls| {
        let mut ds = decls.decls().clone();
        if let Some(d) = ds.get(i).cloned() {
            ds = ds.set(i, d.with_value_q(LOption::some(value)));
        }
        decls.with_decls(ds)
    });
    Ok(())
}

/// `withHoistedDecls goal k`: `k`, which proves `goal` using case splits, while declarations can be
/// hoisted to `goal`; the entry is erased afterwards, also when `k` fails.
pub fn with_hoisted_decls<T>(
    m: &mut GrindM<'_>,
    goal: &Goal,
    k: impl FnOnce(&mut GrindM<'_>) -> Res<T>,
) -> Res<T> {
    let mvar_id = goal.mvar_id().clone();
    let key = mvar_id.clone();
    modify_grind_state(m, move |s| {
        let map = s.hoisted_decls().clone();
        let s = s.with_hoisted_decls(HoistedDeclMap::empty());
        s.with_hoisted_decls(map.insert(key, empty_hoisted_decls()))
    });
    let r = k(m);
    modify_grind_state(m, move |s| {
        let map = s.hoisted_decls().clone();
        let s = s.with_hoisted_decls(HoistedDeclMap::empty());
        s.with_hoisted_decls(map.erase(&mvar_id))
    });
    r
}

/// `getHoistedDecls goal`: the declarations hoisted to `goal` (see `withHoistedDecls`).
#[lean_obj::lean_export("Lean.Meta.Grind.getHoistedDecls", boxed, red_arg(x0 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn get_hoisted_decls(m: &mut GrindM<'_>, goal: &Goal) -> Res<HoistedDecls> {
    let s = grind_state(m);
    Ok(s.hoisted_decls()
        .get(goal.mvar_id())
        .cloned()
        .unwrap_or_else(empty_hoisted_decls))
}

/// `instantiateMVarsResolvingDelayed e`: `instantiateMVars e`, also resolving the delayed
/// assignments created inside `grind`'s `withNewMCtxDepth` block (those of the current depth whose
/// pending metavariable is assigned).
#[lean_obj::lean_export("Lean.Meta.Grind.instantiateMVarsResolvingDelayed", boxed)]
pub fn instantiate_mvars_resolving_delayed(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    if !(e.has_expr_mvar() || e.has_level_mvar()) {
        return Ok(e);
    }
    let mctx = m.mctx();
    for mvar_id in crate::grind::main_hyps::collect_mvars_of(&e) {
        let Some(decl) = crate::data::vocab::metavar_context::find_decl_q(&mctx, &mvar_id)
            .get()
            .cloned()
        else {
            continue;
        };
        if decl.depth() != mctx.depth() {
            continue;
        }
        let Some(d) = m.mctx().d_assignment().find(&mvar_id).cloned() else {
            continue;
        };
        let pending = d.mvar_id_pending().clone();
        let Some(val) = m.get_expr_mvar_assignment(&pending) else {
            continue;
        };
        let pending_decl = m.get_mvar_decl(&pending)?;
        let val = crate::grind::handles::instantiate_mvars(m, val);
        let val = instantiate_mvars_resolving_delayed(m, val)?;
        let lam = crate::data::vocab::local_context::binding_entries::mk_lambda(
            pending_decl.lctx().clone(),
            d.fvars(),
            &val,
            true,
            false,
        );
        crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), lam)?;
    }
    Ok(crate::grind::handles::instantiate_mvars(m, e))
}

/// `s.contains x` of an `FVarIdSet`.
pub(crate) fn fvar_set_contains(s: &FVarIdSet, x: &FVarId) -> bool {
    s.contains(fvar_cmp, x)
}

/// `s.union t` of `FVarIdSet`s.
fn fvar_set_union(s: &FVarIdSet, t: &FVarIdSet) -> FVarIdSet {
    let (big, small) = if s.size() >= t.size() { (s, t) } else { (t, s) };
    small.foldl(big.clone(), |acc, x| acc.insert(fvar_cmp, x.clone()))
}

/// `getProofInfo`'s traversal state (`ProofInfoState`): the summary so far and the visited
/// subterms (by address: the subterms are owned by the summarized proof).
struct ProofInfoState {
    fvars: FVarIdSet,
    has_sorry: bool,
    has_unassigned: bool,
    visited: std::collections::HashSet<usize>,
}

impl ProofInfoState {
    /// `add info`.
    fn add(&mut self, info: &ProofInfo) {
        self.fvars = fvar_set_union(info.fvars(), &self.fvars);
        self.has_sorry = self.has_sorry || info.has_sorry();
        self.has_unassigned = self.has_unassigned || info.has_unassigned();
    }
}

/// `getProofInfo e`: the free variables of `e`'s instantiation and whether it contains a synthetic
/// `sorry` or an assignable metavariable, following assignments without instantiating them.
/// Summaries of assigned metavariables without unassigned ones are cached in
/// `State.proofInfos`, valid while the assignment is the same expression.
pub fn get_proof_info(m: &mut GrindM<'_>, e: &Expr) -> Res<ProofInfo> {
    let mut st = ProofInfoState {
        fvars: FVarIdSet::empty(),
        has_sorry: false,
        has_unassigned: false,
        visited: std::collections::HashSet::new(),
    };
    proof_info_go(m, &mut st, e)?;
    Ok(ProofInfo::mk(st.fvars, st.has_sorry, st.has_unassigned))
}

/// `getProofInfo.mvarInfo mvarId`.
fn proof_info_mvar(m: &mut GrindM<'_>, mvar_id: &MVarId) -> Res<ProofInfo> {
    let Some(val) = grind_meta(m).get_expr_mvar_assignment(mvar_id) else {
        // `mvarId.isAssignable`.
        let decl = grind_meta(m).get_mvar_decl(mvar_id)?;
        let assignable = decl.depth() == grind_meta(m).mctx().depth();
        return Ok(ProofInfo::mk(FVarIdSet::empty(), false, assignable));
    };
    let cached = m.inner_mut().with_state(|s| {
        s.proof_infos()
            .get(mvar_id)
            .map(|p| (p.fst().clone(), p.snd().clone()))
    });
    if let Some((val2, info)) = cached {
        if val.ptr_eq(&val2) {
            return Ok(info);
        }
    }
    let info = get_proof_info(m, &val)?;
    if !info.has_unassigned() {
        let entry = Prod::new(val, info.clone());
        let key = mvar_id.clone();
        modify_grind_state(m, move |s| {
            let map = s.proof_infos().clone();
            let s = s.with_proof_infos(ProofInfoMap::empty());
            s.with_proof_infos(map.insert(key, entry))
        });
    }
    Ok(info)
}

/// `getProofInfo.goMVarApp mvarId args`.
fn proof_info_mvar_app(
    m: &mut GrindM<'_>,
    st: &mut ProofInfoState,
    mvar_id: &MVarId,
    args: &[Expr],
) -> Res<()> {
    let delayed = grind_meta(m).mctx().d_assignment().find(mvar_id).cloned();
    if let Some(d) = delayed {
        let info = proof_info_mvar(m, d.mvar_id_pending())?;
        let fvars = d.fvars().iter().fold(info.fvars().clone(), |s, x| {
            s.erase(fvar_cmp, &crate::data::vocab::expr::fvar_id_bang(x))
        });
        st.add(&ProofInfo::mk(
            fvars,
            info.has_sorry(),
            info.has_unassigned(),
        ));
    } else {
        let info = proof_info_mvar(m, mvar_id)?;
        st.add(&info);
    }
    for a in args {
        proof_info_go(m, st, a)?;
    }
    Ok(())
}

/// `getProofInfo.go e`.
fn proof_info_go(m: &mut GrindM<'_>, st: &mut ProofInfoState, e: &Expr) -> Res<()> {
    if !st.visited.insert(e.obj().addr()) {
        return Ok(());
    }
    if !e.has_fvar() && !(e.has_expr_mvar() || e.has_level_mvar()) {
        if crate::data::util::sorry::has_synthetic_sorry(e) {
            st.has_sorry = true;
        }
        return Ok(());
    }
    match e.view() {
        ExprView::Fvar { fvar_id } => {
            st.fvars = std::mem::replace(&mut st.fvars, FVarIdSet::empty())
                .insert(fvar_cmp, fvar_id.clone());
            Ok(())
        }
        ExprView::Mvar { mvar_id } => proof_info_mvar_app(m, st, mvar_id, &[]),
        ExprView::App { .. } => {
            let mut args = Vec::new();
            let mut f = e;
            while let ExprView::App { r#fn, arg } = f.view() {
                args.push(arg.clone());
                f = r#fn;
            }
            args.reverse();
            match f.view() {
                ExprView::Mvar { mvar_id } => proof_info_mvar_app(m, st, mvar_id, &args),
                ExprView::Const { decl_name, .. } if *decl_name == *SORRY_AX.get() => {
                    if crate::data::util::sorry::is_synthetic_sorry(e) {
                        st.has_sorry = true;
                    }
                    for a in &args {
                        proof_info_go(m, st, a)?;
                    }
                    Ok(())
                }
                _ => {
                    proof_info_go(m, st, f)?;
                    for a in &args {
                        proof_info_go(m, st, a)?;
                    }
                    Ok(())
                }
            }
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => {
            proof_info_go(m, st, binder_type)?;
            proof_info_go(m, st, body)
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            proof_info_go(m, st, r#type)?;
            proof_info_go(m, st, value)?;
            proof_info_go(m, st, body)
        }
        ExprView::Mdata { expr, .. } => proof_info_go(m, st, expr),
        ExprView::Proj { r#struct, .. } => proof_info_go(m, st, r#struct),
        _ => Ok(()),
    }
}

crate::name! {
    SORRY_AX = "sorryAx",
}

/// `mkHoistedDecls decls e type`: `e : type` wrapped in `let` bindings for the hoisted
/// declarations it uses (directly, through metavariable assignments, or through the values of
/// used declarations), in the order `decls.front.reverse ++ decls.decls`. The body is an
/// application of a delayed-assigned metavariable whose pending metavariable is assigned `e`, so
/// `e` is not instantiated here.
pub fn mk_hoisted_decls(m: &mut GrindM<'_>, decls: &HoistedDecls, e: Expr, ty: Expr) -> Res<Expr> {
    let mut all: Vec<HoistedDecl> = decls.front().iter().cloned().collect();
    all.reverse();
    all.extend(decls.decls().iter().cloned());
    if all.is_empty() {
        return Ok(e);
    }
    // A declaration only uses the ones before it, so a reverse scan finds the used declarations.
    // An incomplete proof keeps every declaration before it.
    let info = get_proof_info(m, &e)?;
    let mut used = info.fvars().clone();
    let mut keep_all = info.has_unassigned();
    let mut kept: Vec<(HoistedDecl, Expr)> = Vec::new();
    for decl in all.iter().rev() {
        if keep_all || used.contains(fvar_cmp, decl.fvar_id()) {
            let Some(value) = decl.value_q().get().cloned() else {
                return crate::meta::synth_instance::throw_error(
                    grind_meta(m),
                    crate::m!("`grind` internal error, hoisted declaration has no value"),
                );
            };
            let value_info = get_proof_info(m, &value)?;
            used = fvar_set_union(value_info.fvars(), &used);
            keep_all = keep_all || value_info.has_unassigned();
            kept.push((decl.clone(), value));
        }
    }
    if kept.is_empty() {
        return Ok(e);
    }
    kept.reverse();
    let xs: Vec<Expr> = kept
        .iter()
        .map(|(decl, _)| Expr::fvar(decl.fvar_id().clone()))
        .collect();
    let xs_arr = LArray::from_vec(xs.clone());
    // As in `intro`, `?pending` is declared in a context containing `xs` as local hypotheses.
    let lctx = kept
        .iter()
        .fold(grind_meta(m).lctx().clone(), |lctx, (decl, _)| {
            crate::data::vocab::local_context::mk_local_decl(
                lctx,
                decl.fvar_id().clone(),
                decl.name().clone(),
                decl.r#type().clone(),
                lean_types::lean::expr::BinderInfo::Default,
                lean_types::lean::local_context::LocalDeclKind::Default,
            )
        });
    let local_insts = grind_meta(m).local_instances().clone();
    let pending = crate::meta::imports::mk_fresh_expr_mvar_at(
        grind_meta(m),
        lctx.clone(),
        local_insts,
        ty.clone(),
        MetavarKind::SyntheticOpaque,
        Name::anonymous(),
        0,
    )?;
    let pending_id = crate::data::vocab::expr::mvar_id_bang(&pending);
    crate::meta::imports::mvar_id_assign(grind_meta(m), pending_id.clone(), e)?;
    let d_ty = crate::data::vocab::local_context::binding_entries::mk_forall(
        lctx, &xs_arr, &ty, true, false,
    );
    let d = crate::meta::imports::mk_fresh_expr_mvar(
        grind_meta(m),
        Some(d_ty),
        MetavarKind::SyntheticOpaque,
        Name::anonymous(),
    )?;
    let d_id = crate::data::vocab::expr::mvar_id_bang(&d);
    let delayed = DelayedMetavarAssignment::mk(xs_arr.clone(), pending_id);
    grind_meta(m).modify_mctx(move |mctx| {
        let da = mctx.d_assignment().clone().insert(d_id, delayed);
        mctx.with_d_assignment(da)
    });
    let n = kept.len();
    let mut e = (0..n)
        .rev()
        .fold(d, |acc, i| Expr::app(acc, Expr::bvar(nat_of(i))));
    let mut i = n;
    for (decl, value) in kept.iter().rev() {
        i -= 1;
        let v = slean_leanobj::abstract_::abstract_range(value, &nat_of(i), &xs_arr);
        e = Expr::let_e(
            decl.name().clone(),
            decl.r#type().clone(),
            v,
            e,
            decl.nondep(),
        );
    }
    Ok(e)
}

/// `Goal.setIntroBase goal base`: the provenance of the local variables introduced next in `goal`
/// (see `GoalState.introBase`).
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.setIntroBase", boxed)]
pub fn goal_set_intro_base(goal: Goal, base: u64) -> Goal {
    let gs: GoalState = goal.to_goal_state().clone();
    let gs = gs.with_intro_base(base).with_num_intros(Nat::small(0));
    goal.with_to_goal_state(gs)
}

/// `registerFVarAnchor fvarId`: the anchor of a local variable just introduced in the current goal.
#[lean_obj::lean_export("Lean.Meta.Grind.registerFVarAnchor", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn register_fvar_anchor(g: &mut GoalM<'_>, fvar_id: FVarId) -> Res<()> {
    if !crate::grind::handles::grind_ctx(g).anchors() {
        return Ok(());
    }
    let goal = get_goal(g);
    let gs = goal.to_goal_state();
    let num_intros = gs.num_intros().clone();
    let anchor = crate::grind::anchor::mix_hash(gs.intro_base(), num_intros.key_hash());
    let gs = gs.clone().with_num_intros(num_intros.add(&Nat::small(1)));
    g.state().update(|_| goal.with_to_goal_state(gs));
    g.inner_mut().inner_mut().state().update(|s| {
        let map = FVarAnchors::cast_ref(s.fvar_anchors())
            .clone()
            .insert(fvar_id, Boxed::new(anchor));
        s.with_fvar_anchors(map.into_obj())
    });
    Ok(())
}

/// `registerInitialFVarAnchors`: the anchors of the local variables in the initial local context
/// of a goal, by base name and rank among the variables with the same base name. Variables that
/// already have an anchor keep it.
#[lean_obj::lean_export("Lean.Meta.Grind.registerInitialFVarAnchors", boxed)]
pub fn register_initial_fvar_anchors(g: &mut GoalM<'_>) -> Res<()> {
    if !crate::grind::handles::grind_ctx(g).anchors() {
        return Ok(());
    }
    let mut ranks: std::collections::HashMap<Name, u64> = std::collections::HashMap::new();
    let lctx = meta(g).lctx().clone();
    for decl in crate::data::vocab::local_context::decl_list(&lctx) {
        let base_name = slean_init::core_data::init::prelude::name_erase_macro_scopes(
            &crate::data::vocab::local_context::user_name(&decl),
        );
        let rank = *ranks.get(&base_name).unwrap_or(&0);
        ranks.insert(base_name.clone(), rank + 1);
        let fvar_id = crate::data::vocab::local_context::fvar_id(&decl);
        let known = g
            .inner_mut()
            .inner_mut()
            .with_state(|s| FVarAnchors::cast_ref(s.fvar_anchors()).contains(&fvar_id));
        if !known {
            let anchor = crate::grind::anchor::mix_hash(base_name.key_hash(), rank);
            g.inner_mut().inner_mut().state().update(|s| {
                let map = FVarAnchors::cast_ref(s.fvar_anchors())
                    .clone()
                    .insert(fvar_id, Boxed::new(anchor));
                s.with_fvar_anchors(map.into_obj())
            });
        }
    }
    Ok(())
}

// C entry signatures of the exports whose arguments the IR takes owned.

/// `getGoalAtDepth`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getGoalAtDepth", boxed)]
pub fn entry_get_goal_at_depth(g: &mut GoalM<'_>, depth: &Nat) -> Res<Goal> {
    let depth = depth.clone();
    get_goal_at_depth(g, &depth)
}

/// `findHoistedDecl?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.findHoistedDecl?", boxed)]
pub fn entry_find_hoisted_decl_q(
    g: &mut GoalM<'_>,
    depth: &Nat,
    key: &HoistKey,
) -> Res<LOption<FVarId>> {
    let depth = depth.clone();
    find_hoisted_decl_q(g, &depth, key)
}

/// `setHoistedDeclValue`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.setHoistedDeclValue", boxed)]
pub fn entry_set_hoisted_decl_value(
    g: &mut GoalM<'_>,
    depth: &Nat,
    idx: &Nat,
    value: Expr,
) -> Res<()> {
    let depth = depth.clone();
    set_hoisted_decl_value(g, &depth, idx, value)
}

/// `getProofInfo`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getProofInfo", boxed)]
pub fn entry_get_proof_info(m: &mut GrindM<'_>, e: Expr) -> Res<ProofInfo> {
    get_proof_info(m, &e)
}

/// `mkHoistedDecls`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.mkHoistedDecls", boxed)]
pub fn entry_mk_hoisted_decls(
    m: &mut GrindM<'_>,
    decls: HoistedDecls,
    e: Expr,
    ty: Expr,
) -> Res<Expr> {
    mk_hoisted_decls(m, &decls, e, ty)
}
