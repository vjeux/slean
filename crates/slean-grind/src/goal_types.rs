//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, in part: the E-graph's node
//! accessors (`getENode?`, roots, next pointers, generations, equivalence tests), the queue of
//! equalities and facts to process, parent sets, node creation and the inconsistency flag.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use crate::handles::{Res, config, core, get_goal, grind_ctx, meta, sym, throw_error, trace};
use crate::meta_calls::mk_eq;
use crate::meta_calls::{infer_type, is_def_eq, is_def_eq_d};
use lean_containers::{PersistentArrayExt, PersistentHashMapExt};
use lean_obj::{Nat, Value};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::types::{
    ENode, Goal, GoalState, GoalStateApi, ParentSet, SolverTerms, SplitInfo, SplitInfoView,
};
slean_version::if_ge_4_36! {
    use lean_types::lean::meta::tactic::grind::types::ToProcessElement;
}
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_core::m;
use slean_core::rt::message::indent_expr;
use slean_meta::basic::MetaOps;
use slean_sym::name;

name! {
    CLS_GRIND = "grind",
    CLS_GRIND_DEBUG = "grind.debug",
}

/// Object-field indices of `GoalState`'s constructor (`inconsistent`, a `Bool`, is a scalar), as
/// the generated `with_*` setters use them; [`GoalStateMut::modify_field`] checks each against
/// its accessor in debug builds.
pub(crate) mod gs_field {
    pub const ENODE_MAP: usize = 1;
    pub const EXPRS: usize = 2;
    pub const PARENTS: usize = 3;
    pub const CONGR_TABLE: usize = 4;
    pub const APP_MAP: usize = 5;
    pub const INDICES_FOUND: usize = 6;
    pub const TO_PROCESS: usize = 7;
    slean_version::if_ge_4_36! {
        pub const INTERNALIZING: usize = 8;
        pub const NEW_RAW_FACTS: usize = 10;
        pub const FACTS: usize = 11;
        pub const EMATCH: usize = 13;
        pub const INJ: usize = 14;
        pub const SPLIT: usize = 15;
        pub const CLEAN: usize = 16;
        pub const SSTATES: usize = 17;
    }
    slean_version::if_lt_4_36! {
        pub const NEW_RAW_FACTS: usize = 9;
        pub const FACTS: usize = 10;
        pub const EMATCH: usize = 12;
        pub const INJ: usize = 13;
        pub const SPLIT: usize = 14;
        pub const CLEAN: usize = 15;
        pub const SSTATES: usize = 16;
    }
}

/// The goal's `GoalState`, taken out of the goal for an update ([`modify_goal_state`]): a field
/// taken out with [`GoalStateMut::modify_field`] is updated in place when the goal holds the only
/// reference, instead of copying the state (21 fields) and path-copying the field's persistent
/// map, as `goal.toGoalState.clone()` followed by `with_*` does.
pub(crate) struct GoalStateMut {
    o: lean_obj::Obj,
}

impl GoalStateMut {
    /// The state, read-only.
    pub(crate) fn get(&self) -> &GoalState {
        GoalState::cast_ref(&self.o)
    }

    /// `f` over object field `i` (`accessor` reads the same field), taken out and put back.
    pub(crate) fn modify_field(
        &mut self,
        i: usize,
        accessor: fn(&GoalState) -> &lean_obj::Obj,
        f: impl FnOnce(lean_obj::Obj) -> lean_obj::Obj,
    ) {
        debug_assert!(
            accessor(self.get()).ptr_eq(self.o.ctor().expect("GoalState").field(i)),
            "GoalState field {i}"
        );
        let v = self.o.make_mut().expect("GoalState").take(i);
        let v = f(v);
        self.o.make_mut().expect("GoalState").set(i, v);
    }

    /// `f` over the structure-valued field `i` (`accessor` reads it), taken out of the state: the
    /// field is then exclusive when the goal holds the only reference, so `f`'s own `with_*`
    /// setters update it in place, and a map taken out of it the same way (`clone`, then
    /// `with_*(Obj::boxed(0))`) updates in place too, instead of being path-copied.
    pub(crate) fn modify_struct<T: lean_obj::Value>(
        &mut self,
        i: usize,
        accessor: fn(&GoalState) -> &T,
        f: impl FnOnce(T) -> T,
    ) {
        debug_assert!(
            accessor(self.get())
                .as_obj()
                .ptr_eq(self.o.ctor().expect("GoalState").field(i)),
            "GoalState field {i}"
        );
        let v = self.o.make_mut().expect("GoalState").take(i);
        let v = f(T::from_obj(v)).into_obj();
        self.o.make_mut().expect("GoalState").set(i, v);
    }

    /// `f` over the whole state (its other fields, scalars included), in place when exclusive.
    pub(crate) fn update(&mut self, f: impl FnOnce(GoalState) -> GoalState) {
        let o = std::mem::replace(&mut self.o, lean_obj::Obj::boxed(0));
        self.o = f(GoalState::from_obj(o)).into_obj();
    }
}

/// `modify fun goal => { goal with toGoalState := … }`, with the state taken out of the goal so
/// that `f`'s updates happen in place (see [`GoalStateMut`]).
pub(crate) fn modify_goal_state<R>(g: &mut GoalM<'_>, f: impl FnOnce(&mut GoalStateMut) -> R) -> R {
    let mut out = None;
    g.state().update(|goal| {
        let mut o = goal.into_obj();
        {
            let mut gm = o.make_mut().expect("Goal");
            let mut gs = GoalStateMut { o: gm.take(0) };
            out = Some(f(&mut gs));
            gm.set(0, gs.o);
        }
        Goal::from_obj(o)
    });
    out.expect("set by the update")
}

/// Object-field indices of `EMatchState`'s constructor, as its generated `with_*` setters use them.
pub(crate) mod em_field {
    pub const THM_MAP: usize = 0;
    pub const NEW_THMS: usize = 3;
    pub const PRE_INSTANCES: usize = 7;
}

/// `f` over the goal's E-matching state taken out of the goal state (in place when exclusive; see
/// [`GoalStateMut::modify_struct`]).
pub(crate) fn modify_ematch(
    g: &mut GoalM<'_>,
    f: impl FnOnce(
        lean_types::lean::meta::tactic::grind::types::EMatchState,
    ) -> lean_types::lean::meta::tactic::grind::types::EMatchState,
) {
    modify_goal_state(g, |gs| {
        gs.modify_struct(gs_field::EMATCH, |s: &GoalState| s.ematch(), f)
    })
}

/// `f` over field `i` of the goal's E-matching state (`accessor` reads the same field), the state
/// and the field taken out (see [`GoalStateMut`]) so an exclusive field updates in place.
pub(crate) fn modify_ematch_field<R>(
    g: &mut GoalM<'_>,
    i: usize,
    accessor: fn(&lean_types::lean::meta::tactic::grind::types::EMatchState) -> &lean_obj::Obj,
    f: impl FnOnce(lean_obj::Obj) -> (lean_obj::Obj, R),
) -> R {
    use lean_types::lean::meta::tactic::grind::types::EMatchState;
    modify_goal_state(g, |gs| {
        let mut out = None;
        gs.modify_field(
            gs_field::EMATCH,
            |s: &GoalState| s.ematch().as_obj(),
            |mut em| {
                debug_assert!(
                    accessor(EMatchState::cast_ref(&em))
                        .ptr_eq(em.ctor().expect("EMatchState").field(i)),
                    "EMatchState field {i}"
                );
                let v = em.make_mut().expect("EMatchState").take(i);
                let (v, r) = f(v);
                em.make_mut().expect("EMatchState").set(i, v);
                out = Some(r);
                em
            },
        );
        out.expect("set by the update")
    })
}

/// `ext.modifyState f` for the solver extension numbered `id` (`modifyStateImpl`: `Array.modify`,
/// unchanged out of range): the solver's state taken out of `sstates`, itself taken out of the
/// goal's state, so `f` updates an exclusive state in place.
pub(crate) fn modify_solver_state(
    g: &mut GoalM<'_>,
    id: usize,
    f: impl FnOnce(lean_obj::Obj) -> lean_obj::Obj,
) {
    modify_goal_state(g, |gs| {
        gs.modify_field(
            gs_field::SSTATES,
            |s: &GoalState| s.sstates().as_obj(),
            |a| {
                let mut a = lean_obj::LArray::<lean_obj::Obj>::from_obj(a);
                if id < a.len() {
                    let mut m = a.make_mut();
                    let x = m.take(id);
                    m.set(id, f(x));
                }
                a.into_obj()
            },
        )
    });
}

fn enode_map(goal: &Goal) -> &PersistentHashMap<ExprPtr, ENode> {
    PersistentHashMap::cast_ref(goal.to_goal_state().enode_map())
}

/// `Goal.getENode? goal e`.
pub fn goal_get_enode_q(goal: &Goal, e: &Expr) -> LOption<ENode> {
    LOption::from_option(enode_map(goal).find(&ExprPtr::mk(e.clone())).cloned())
}

fn find_enode(g: &mut GoalM<'_>, e: &Expr) -> Option<ENode> {
    g.with_state(|goal| enode_map(goal).find(&ExprPtr::mk(e.clone())).cloned())
}

/// `getENode? e`.
pub fn get_enode_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<ENode>> {
    Ok(LOption::from_option(find_enode(g, e)))
}

fn throw_non_internalized<T>(m: &mut MetaM<'_>, e: &Expr) -> Res<T> {
    slean_meta::synth_instance::throw_error(
        m,
        m!(
            "internal `grind` error, term has not been internalized",
            indent_expr(e)
        ),
    )
}

/// `Goal.getENode goal e`.
pub fn goal_get_enode(m: &mut MetaM<'_>, goal: &Goal, e: Expr) -> Res<ENode> {
    match enode_map(goal).find(&ExprPtr::mk(e.clone())) {
        Some(n) => Ok(n.clone()),
        None => throw_non_internalized(m, &e),
    }
}

/// `getENode e`.
pub fn get_enode(g: &mut GoalM<'_>, e: &Expr) -> Res<ENode> {
    match find_enode(g, e) {
        Some(n) => Ok(n),
        None => throw_non_internalized(meta(g), e),
    }
}

/// `Goal.getGeneration goal e`: `0` for a term not internalized.
pub fn goal_get_generation(goal: &Goal, e: &Expr) -> Nat {
    match enode_map(goal).find(&ExprPtr::mk(e.clone())) {
        Some(n) => n.generation().clone(),
        None => Nat::small(0),
    }
}

/// `SplitInfo.getGenerationCore goal s`.
pub fn split_info_get_generation_core(goal: &Goal, s: &SplitInfo) -> Nat {
    match s.view() {
        SplitInfoView::Default { e, .. } => goal_get_generation(goal, e),
        SplitInfoView::Imp { e, .. } => match e.view() {
            ExprView::ForallE { binder_type, .. } => goal_get_generation(goal, binder_type),
            _ => goal_get_generation(goal, e),
        },
        SplitInfoView::Arg { a, b, .. } => {
            let ga = goal_get_generation(goal, a);
            let gb = goal_get_generation(goal, b);
            if ga >= gb { ga } else { gb }
        }
        _ => Nat::small(0),
    }
}

/// `SplitInfo.getGeneration s`.
pub fn split_info_get_generation(g: &mut GoalM<'_>, s: &SplitInfo) -> Res<Nat> {
    Ok(g.with_state(|goal| split_info_get_generation_core(goal, s)))
}

/// `getGeneration e`.
pub fn get_generation(g: &mut GoalM<'_>, e: &Expr) -> Res<Nat> {
    Ok(g.with_state(|goal| goal_get_generation(goal, e)))
}

/// `isEqTrue e`: `e`'s root is `True`.
pub fn is_eq_true(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    let n = get_enode(g, e)?;
    let t = slean_sym::sym_m::get_true_expr(sym(g))?;
    Ok(n.root().ptr_eq(&t))
}

/// `isEqFalse e`.
pub fn is_eq_false(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    let n = get_enode(g, e)?;
    let f = slean_sym::sym_m::get_false_expr(sym(g))?;
    Ok(n.root().ptr_eq(&f))
}

/// `isEqBoolTrue e`.
pub fn is_eq_bool_true(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    let n = get_enode(g, e)?;
    let t = slean_sym::sym_m::get_bool_true_expr(sym(g))?;
    Ok(n.root().ptr_eq(&t))
}

/// `isEqBoolFalse e`.
pub fn is_eq_bool_false(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    let n = get_enode(g, e)?;
    let f = slean_sym::sym_m::get_bool_false_expr(sym(g))?;
    Ok(n.root().ptr_eq(&f))
}

/// `isEqv a b`: `a` and `b` are in the same class.
pub fn is_eqv(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<bool> {
    if a.ptr_eq(b) {
        return Ok(true);
    }
    let Some(na) = find_enode(g, a) else {
        return Ok(false);
    };
    let Some(nb) = find_enode(g, b) else {
        return Ok(false);
    };
    Ok(na.root().ptr_eq(nb.root()))
}

/// `isRoot e`.
pub fn is_root(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    Ok(find_enode(g, e).is_some_and(|n| n.root().ptr_eq(e)))
}

/// `Goal.getRoot? goal e`.
pub fn goal_get_root_q(goal: &Goal, e: &Expr) -> LOption<Expr> {
    LOption::from_option(
        enode_map(goal)
            .find(&ExprPtr::mk(e.clone()))
            .map(|n| n.root().clone()),
    )
}

/// `getRoot? e`.
pub fn get_root_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(
        find_enode(g, e).map(|n| n.root().clone()),
    ))
}

/// `Goal.getRoot goal e`.
pub fn goal_get_root(m: &mut MetaM<'_>, goal: &Goal, e: Expr) -> Res<Expr> {
    Ok(goal_get_enode(m, goal, e)?.root().clone())
}

/// `getRoot e`.
pub fn get_root(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    Ok(get_enode(g, e)?.root().clone())
}

/// `getRootENode e`.
pub fn get_root_enode(g: &mut GoalM<'_>, e: &Expr) -> Res<ENode> {
    let r = get_root(g, e)?;
    get_enode(g, &r)
}

/// `getRootENode? e`.
pub fn get_root_enode_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<ENode>> {
    let Some(n) = find_enode(g, e) else {
        return Ok(LOption::none());
    };
    Ok(LOption::from_option(find_enode(g, n.root())))
}

/// `useFunCC e`.
pub fn use_fun_cc(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    Ok(get_enode(g, e)?.fun_cc())
}

/// `Goal.getNext? goal e`.
pub fn goal_get_next_q(goal: &Goal, e: &Expr) -> LOption<Expr> {
    LOption::from_option(
        enode_map(goal)
            .find(&ExprPtr::mk(e.clone()))
            .map(|n| n.next().clone()),
    )
}

/// `Goal.getNext goal e`.
pub fn goal_get_next(m: &mut MetaM<'_>, goal: &Goal, e: Expr) -> Res<Expr> {
    Ok(goal_get_enode(m, goal, e)?.next().clone())
}

/// `getNext e`.
pub fn get_next(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    Ok(get_enode(g, e)?.next().clone())
}

/// `alreadyInternalized e`.
pub fn already_internalized(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    Ok(find_enode(g, e).is_some())
}

/// `Goal.getTarget? goal e`.
pub fn goal_get_target_q(goal: &Goal, e: &Expr) -> LOption<Expr> {
    match enode_map(goal).find(&ExprPtr::mk(e.clone())) {
        Some(n) => n.target_q().clone(),
        None => LOption::none(),
    }
}

slean_version::if_ge_4_36! {
fn push_to_process(g: &mut GoalM<'_>, el: ToProcessElement) {
    modify_goal_state(g, |gs| {
        gs.modify_field(
            gs_field::TO_PROCESS,
            |s: &GoalState| s.to_process().as_obj(),
            |tp| {
                lean_obj::LArray::<ToProcessElement>::from_obj(tp)
                    .push(el)
                    .into_obj()
            },
        )
    });
}
}
slean_version::if_lt_4_36! {
fn push_new_fact_el(g: &mut GoalM<'_>, el: lean_types::lean::meta::tactic::grind::types::NewFact) {
    modify_goal_state(g, |gs| {
        gs.modify_field(
            gs_field::TO_PROCESS,
            |s: &GoalState| s.new_facts().as_obj(),
            |tp| {
                lean_obj::LArray::<lean_types::lean::meta::tactic::grind::types::NewFact>::from_obj(tp)
                    .push(el)
                    .into_obj()
            },
        )
    });
}
}

/// `pushEqCore lhs rhs proof isHEq`: an equality queued for processing (checked in debug mode).
pub fn push_eq_core(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr, is_heq: bool) -> Res<()> {
    slean_version::if_4_35! { if true { return held_4_35_push_eq_core(g, lhs, rhs, proof, is_heq).map(drop); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    if grind_ctx(g).debug() {
        if !already_internalized(g, &lhs)? {
            return throw_error(
                g,
                m!(
                    "`grind` internal error, lhs of new equality has not been internalized",
                    indent_expr(&lhs)
                ),
            );
        }
        if !already_internalized(g, &rhs)? {
            return throw_error(
                g,
                m!(
                    "`grind` internal error, rhs of new equality has not been internalized",
                    indent_expr(&rhs)
                ),
            );
        }
        let eqv = |a: &Expr, b: &Expr| lean_glue::instances::lean_expr_eqv(a.obj(), b.obj());
        if !eqv(&proof, &crate::types_misc::congr_placeholder_proof())
            && !eqv(
                &proof,
                &crate::types_misc::eq_congr_symm_placeholder_proof(),
            )
        {
            let expected = if is_heq {
                slean_meta::app_builder::exports::mk_heq(meta(g), lhs.clone(), rhs.clone())?
            } else {
                mk_eq(meta(g), lhs.clone(), rhs.clone())?
            };
            let mode = if config(g).reducible() {
                TransparencyMode::Reducible
            } else {
                TransparencyMode::Default
            };
            let ok = meta(g).with_transparency(mode, |m| {
                let t = infer_type(m, proof.clone())?;
                is_def_eq(m, t, expected.clone())
            })?;
            if !ok {
                let t = infer_type(meta(g), proof.clone())?;
                return throw_error(
                    g,
                    m!(
                        "`grind` internal error, trying to assert equality",
                        indent_expr(&expected),
                        "\nwith proof",
                        indent_expr(&proof),
                        "\nwhich has type",
                        indent_expr(&t),
                        "\nwhich is not definitionally equal with `reducible` transparency setting"
                    ),
                );
            }
            let ex = expected.clone();
            trace(g, CLS_GRIND_DEBUG.get(), |_| Ok(m!("pushEqCore: ", ex)))?;
        }
    }
    slean_version::if_else_ge_4_36!({
        push_to_process(g, ToProcessElement::eq(lhs, rhs, proof, is_heq));
    } else {
        push_new_fact_el(
            g,
            lean_types::lean::meta::tactic::grind::types::NewFact::eq(lhs, rhs, proof, is_heq),
        );
    });
    Ok(())
}

/// `hasSameType a b`.
pub fn has_same_type(m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<bool> {
    let ta = infer_type(m, a)?;
    let tb = infer_type(m, b)?;
    is_def_eq_d(m, ta, tb)
}

/// `pushPropagateUp e`.
pub fn push_propagate_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    slean_version::if_else_ge_4_36!({
        {
            push_to_process(g, ToProcessElement::propagate_up(e));
            Ok(())
        }
    } else {
        crate::types_misc::propagate_up(g, e)
    })
}

/// `pushNewFactCore prop proof generation`.
pub fn push_new_fact_core(g: &mut GoalM<'_>, prop: Expr, proof: Expr, generation: Nat) -> Res<()> {
    slean_version::if_else_ge_4_36!({
        push_to_process(g, ToProcessElement::fact(prop, proof, generation));
    } else {
        push_new_fact_el(
            g,
            lean_types::lean::meta::tactic::grind::types::NewFact::fact(prop, proof, generation),
        );
    });
    Ok(())
}

/// `pushEqTrue a proof`.
pub fn push_eq_true(g: &mut GoalM<'_>, a: Expr, proof: Expr) -> Res<()> {
    let t = slean_sym::sym_m::get_true_expr(sym(g))?;
    push_eq_core(g, a, t, proof, false)
}

/// `pushEqFalse a proof`.
pub fn push_eq_false(g: &mut GoalM<'_>, a: Expr, proof: Expr) -> Res<()> {
    let f = slean_sym::sym_m::get_false_expr(sym(g))?;
    push_eq_core(g, a, f, proof, false)
}

/// `pushEqBoolTrue a proof`.
pub fn push_eq_bool_true(g: &mut GoalM<'_>, a: Expr, proof: Expr) -> Res<()> {
    let t = slean_sym::sym_m::get_bool_true_expr(sym(g))?;
    push_eq_core(g, a, t, proof, false)
}

/// `pushEqBoolFalse a proof`.
pub fn push_eq_bool_false(g: &mut GoalM<'_>, a: Expr, proof: Expr) -> Res<()> {
    let f = slean_sym::sym_m::get_bool_false_expr(sym(g))?;
    push_eq_core(g, a, f, proof, false)
}

fn parents_map(goal: &Goal) -> &PersistentHashMap<ExprPtr, ParentSet> {
    PersistentHashMap::cast_ref(goal.to_goal_state().parents())
}

fn set_parents_map(
    g: &mut GoalM<'_>,
    f: impl FnOnce(PersistentHashMap<ExprPtr, ParentSet>) -> PersistentHashMap<ExprPtr, ParentSet>,
) {
    modify_goal_state(g, |gs| {
        gs.modify_field(
            gs_field::PARENTS,
            <GoalState as GoalStateApi>::parents,
            |m| f(PersistentHashMap::<ExprPtr, ParentSet>::from_obj(m)).into_obj(),
        )
    });
}

/// `ParentSet.insert ps p`: `List.insert`, by structural equality (with the hash index of long
/// lists, [`crate::parent_index`]).
fn parent_set_insert(ps: &ParentSet, p: Expr) -> ParentSet {
    crate::parent_index::insert(ps, p)
}

fn empty_parents() -> ParentSet {
    ParentSet::mk(List::nil())
}

/// `registerParent parent child`: `parent` recorded among the parents of `child`'s root.
pub fn register_parent(g: &mut GoalM<'_>, parent: Expr, child: &Expr) -> Res<()> {
    let child_root = find_enode(g, child)
        .map(|n| n.root().clone())
        .unwrap_or_else(|| child.clone());
    let key = ExprPtr::mk(child_root);
    set_parents_map(g, move |map| {
        let ps = map.find(&key).cloned().unwrap_or_else(empty_parents);
        map.insert(key, parent_set_insert(&ps, parent))
    });
    Ok(())
}

/// `getParents e`.
pub fn get_parents(g: &mut GoalM<'_>, e: &Expr) -> Res<ParentSet> {
    Ok(
        g.with_state(|goal| parents_map(goal).find(&ExprPtr::mk(e.clone())).cloned())
            .unwrap_or_else(empty_parents),
    )
}

/// `resetParentsOf e`.
pub fn reset_parents_of(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let key = ExprPtr::mk(e.clone());
    set_parents_map(g, move |map| map.erase(&key));
    Ok(())
}

/// `copyParentsTo parents root`.
pub fn copy_parents_to(g: &mut GoalM<'_>, parents: &ParentSet, root: &Expr) -> Res<()> {
    let key = ExprPtr::mk(root.clone());
    let parents = parents.clone();
    set_parents_map(g, move |map| {
        let mut curr = map.find(&key).cloned().unwrap_or_else(empty_parents);
        for p in parents.parents().iter() {
            curr = parent_set_insert(&curr, p.clone());
        }
        map.insert(key, curr)
    });
    Ok(())
}

/// `mkENodeCore e interpreted ctor generation funCC`: a fresh singleton class for `e`.
pub fn mk_enode_core(
    g: &mut GoalM<'_>,
    e: Expr,
    interpreted: bool,
    ctor: bool,
    generation: Nat,
    fun_cc: bool,
) -> Res<()> {
    let diag = grind_ctx(g).ematch_diag_source().clone();
    let (gmt, idx) = g.with_state(|goal| {
        (
            goal.to_goal_state().ematch().gmt().clone(),
            goal.to_goal_state().next_idx().clone(),
        )
    });
    let has_lambdas = matches!(e.view(), ExprView::Lam { .. });
    let n = ENode::mk(
        e.clone(),
        e.clone(),
        e.clone(),
        e.clone(),
        LOption::none(),
        LOption::none(),
        false,
        Nat::small(1),
        interpreted,
        ctor,
        has_lambdas,
        false,
        idx,
        generation,
        gmt,
        SolverTerms::nil(),
        fun_cc,
        diag,
    );
    modify_goal_state(g, |gs| {
        let next = gs.get().next_idx().add(&Nat::small(1));
        gs.modify_field(
            gs_field::ENODE_MAP,
            <GoalState as GoalStateApi>::enode_map,
            |m| {
                PersistentHashMap::<ExprPtr, ENode>::from_obj(m)
                    .insert(ExprPtr::mk(e.clone()), n)
                    .into_obj()
            },
        );
        gs.modify_field(gs_field::EXPRS, <GoalState as GoalStateApi>::exprs, |a| {
            PersistentArray::<Expr>::from_obj(a).push(e).into_obj()
        });
        gs.update(|s| s.with_next_idx(next));
    });
    Ok(())
}

/// `mkENode e generation funCC`.
pub fn mk_enode(g: &mut GoalM<'_>, e: Expr, generation: Nat, fun_cc: bool) -> Res<()> {
    if already_internalized(g, &e)? {
        return Ok(());
    }
    let ctor = slean_meta::dec_level::exports::is_constructor_app_core_q(meta(g), &e)?
        .get()
        .is_some();
    let interpreted = crate::types_misc::is_interpreted(meta(g), e.clone())?;
    mk_enode_core(g, e, interpreted, ctor, generation, fun_cc)
}

/// `setENode e n`.
pub fn set_enode(g: &mut GoalM<'_>, e: Expr, n: ENode) -> Res<()> {
    modify_goal_state(g, |gs| {
        gs.modify_field(
            gs_field::ENODE_MAP,
            <GoalState as GoalStateApi>::enode_map,
            |m| {
                PersistentHashMap::<ExprPtr, ENode>::from_obj(m)
                    .insert(ExprPtr::mk(e), n)
                    .into_obj()
            },
        )
    });
    Ok(())
}

/// `hasType t α`.
pub fn has_type(m: &mut MetaM<'_>, t: Expr, alpha: Expr) -> Res<bool> {
    let ty = infer_type(m, t)?;
    is_def_eq_d(m, ty, alpha)
}

/// `isCongrRoot e`.
pub fn is_congr_root(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    let n = get_enode(g, e)?;
    Ok(n.self_().ptr_eq(n.congr()))
}

/// `getCongrRoot e`.
pub fn get_congr_root(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    let mut e = e.clone();
    loop {
        let n = get_enode(g, &e)?;
        if n.congr().ptr_eq(&e) {
            return Ok(e);
        }
        e = n.congr().clone();
    }
}

/// `isInconsistent`.
pub fn is_inconsistent(g: &mut GoalM<'_>) -> Res<bool> {
    Ok(g.with_state(|goal| goal.to_goal_state().inconsistent()))
}

/// `mkEqHEqProof a b`.
pub fn mk_eq_heq_proof(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<Expr> {
    if has_same_type(meta(g), a.clone(), b.clone())? {
        return crate::proof::mk_eq_proof(g, a, b);
    }
    crate::proof::mk_heq_proof(g, a, b)
}

/// `mkEqTrueProof a`.
pub fn mk_eq_true_proof(g: &mut GoalM<'_>, a: Expr) -> Res<Expr> {
    let t = slean_sym::sym_m::get_true_expr(sym(g))?;
    crate::proof::mk_eq_proof(g, a, t)
}

/// `mkEqFalseProof a`.
pub fn mk_eq_false_proof(g: &mut GoalM<'_>, a: Expr) -> Res<Expr> {
    let f = slean_sym::sym_m::get_false_expr(sym(g))?;
    crate::proof::mk_eq_proof(g, a, f)
}

/// `mkEqBoolTrueProof a`.
pub fn mk_eq_bool_true_proof(g: &mut GoalM<'_>, a: Expr) -> Res<Expr> {
    let t = slean_sym::sym_m::get_bool_true_expr(sym(g))?;
    crate::proof::mk_eq_proof(g, a, t)
}

/// `mkEqBoolFalseProof a`.
pub fn mk_eq_bool_false_proof(g: &mut GoalM<'_>, a: Expr) -> Res<Expr> {
    let f = slean_sym::sym_m::get_bool_false_expr(sym(g))?;
    crate::proof::mk_eq_proof(g, a, f)
}

/// `markAsInconsistent`.
pub fn mark_as_inconsistent(g: &mut GoalM<'_>) -> Res<()> {
    if is_inconsistent(g)? {
        return Ok(());
    }
    if crate::handles::is_tracing_enabled(g, CLS_GRIND.get()) {
        let goal = get_goal(g);
        let tag = slean_meta::tactic_util::exports::get_tag(meta(g), goal.mvar_id().clone())?;
        trace(g, CLS_GRIND.get(), |_| {
            Ok(m!("closed `", slean_core::rt::message::of_name(&tag), "`"))
        })?;
    }
    modify_goal_state(g, |gs| gs.update(|s| s.with_inconsistent(true)));
    Ok(())
}

/// `getExprs`.
pub fn get_exprs(g: &mut GoalM<'_>) -> Res<PersistentArray<Expr>> {
    Ok(
        g.with_state(|goal| {
            PersistentArray::<Expr>::cast_ref(goal.to_goal_state().exprs()).clone()
        }),
    )
}

#[allow(dead_code)]
fn _c(g: &mut GoalM<'_>) {
    let _ = core(g);
}

/// `pushEqHEq lhs rhs proof`: an equality, or a heterogeneous one when the types differ.
pub fn push_eq_heq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr) -> Res<()> {
    // v4.37: `hasSameTypeI` (solvers only receive equalities whose types pass it).
    let heq = slean_version::if_else_ge_4_37!({
        !crate::solvers_v437::has_same_type_i(g, &lhs, &rhs)?
    } else {
        !has_same_type(meta(g), lhs.clone(), rhs.clone())?
    });
    push_eq_core(g, lhs, rhs, proof, heq)
}

/// `pushEq lhs rhs proof`.
pub fn push_eq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr) -> Res<()> {
    push_eq_core(g, lhs, rhs, proof, false)
}

/// `pushHEq lhs rhs proof`.
pub fn push_heq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr) -> Res<()> {
    push_eq_core(g, lhs, rhs, proof, true)
}

/// `Goal.hasSameRoot g a b`.
pub fn goal_has_same_root(goal: &Goal, a: &Expr, b: &Expr) -> bool {
    crate::congr::has_same_root(goal.to_goal_state().enode_map(), a, b)
}

/// `Goal.isCongruent g a b`.
pub fn goal_is_congruent(goal: &Goal, a: &Expr, b: &Expr) -> bool {
    crate::congr::is_congruent(goal.to_goal_state().enode_map(), a, b)
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `getENode`'s C entry signature.
pub fn entry_get_enode(g: &mut GoalM<'_>, e: Expr) -> Res<ENode> {
    get_enode(g, &e)
}
/// `isEqTrue`'s C entry signature.
pub fn entry_is_eq_true(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    is_eq_true(g, &e)
}
/// `isEqFalse`'s C entry signature.
pub fn entry_is_eq_false(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    is_eq_false(g, &e)
}
/// `isEqBoolTrue`'s C entry signature.
pub fn entry_is_eq_bool_true(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    is_eq_bool_true(g, &e)
}
/// `isEqBoolFalse`'s C entry signature.
pub fn entry_is_eq_bool_false(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    is_eq_bool_false(g, &e)
}
/// `getRoot`'s C entry signature.
pub fn entry_get_root(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    get_root(g, &e)
}
/// `getRootENode`'s C entry signature.
pub fn entry_get_root_enode(g: &mut GoalM<'_>, e: Expr) -> Res<ENode> {
    get_root_enode(g, &e)
}
/// `useFunCC`'s C entry signature.
pub fn entry_use_fun_cc(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    use_fun_cc(g, &e)
}
/// `getNext`'s C entry signature.
pub fn entry_get_next(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    get_next(g, &e)
}
/// `registerParent`'s C entry signature.
pub fn entry_register_parent(g: &mut GoalM<'_>, parent: Expr, child: Expr) -> Res<()> {
    register_parent(g, parent, &child)
}
/// `copyParentsTo`'s C entry signature.
pub fn entry_copy_parents_to(g: &mut GoalM<'_>, parents: &ParentSet, root: Expr) -> Res<()> {
    copy_parents_to(g, parents, &root)
}
/// `isCongrRoot`'s C entry signature.
pub fn entry_is_congr_root(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    is_congr_root(g, &e)
}
/// `getCongrRoot`'s C entry signature.
pub fn entry_get_congr_root(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    get_congr_root(g, &e)
}
/// `Goal.isCongruent`'s C entry signature.
pub fn entry_goal_is_congruent(goal: &Goal, a: Expr, b: Expr) -> bool {
    goal_is_congruent(goal, &a, &b)
}

// ---------------------------------------------------------------------------------------------
// E-node traversals (`Types.lean`), their callbacks Lean closures in `GoalM`.
// ---------------------------------------------------------------------------------------------

fn call_enode_k(g: &mut GoalM<'_>, f: &lean_obj::Obj, n: &ENode) -> Res<lean_obj::Obj> {
    lean_obj::closure::Closure::cast_ref(f)
        .call(g, vec![n.clone().into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

fn bool_of(o: &lean_obj::Obj) -> bool {
    lean_types::Boxed::<bool>::cast_ref(o).get()
}

/// `traverseEqc e f`: `f` on each node of `e`'s equivalence class.
pub fn traverse_eqc(g: &mut GoalM<'_>, e: &Expr, f: &lean_obj::Obj) -> Res<()> {
    let mut curr = e.clone();
    loop {
        let n = get_enode(g, &curr)?;
        call_enode_k(g, f, &n)?;
        if n.next().ptr_eq(e) {
            return Ok(());
        }
        curr = n.next().clone();
    }
}

/// `findEqc e f`: whether `f` holds on some node of `e`'s equivalence class (stopping at the
/// first).
pub fn find_eqc(g: &mut GoalM<'_>, e: &Expr, f: &lean_obj::Obj) -> Res<bool> {
    let mut curr = e.clone();
    loop {
        let n = get_enode(g, &curr)?;
        if bool_of(&call_enode_k(g, f, &n)?) {
            return Ok(true);
        }
        if n.next().ptr_eq(e) {
            return Ok(false);
        }
        curr = n.next().clone();
    }
}

fn exprs_vec(g: &mut GoalM<'_>) -> Res<Vec<Expr>> {
    let es = get_exprs(g)?;
    Ok(es.foldl(Vec::new(), |mut v, e| {
        v.push(e.clone());
        v
    }))
}

/// `forEachENode f`: `f` on the node of every internalized term.
pub fn for_each_enode(g: &mut GoalM<'_>, f: &lean_obj::Obj) -> Res<()> {
    for e in exprs_vec(g)? {
        let n = get_enode(g, &e)?;
        call_enode_k(g, f, &n)?;
    }
    Ok(())
}

/// `filterENodes p`: the nodes of the internalized terms satisfying `p`.
pub fn filter_enodes(g: &mut GoalM<'_>, p: &lean_obj::Obj) -> Res<Vec<ENode>> {
    let mut out = Vec::new();
    for e in exprs_vec(g)? {
        let n = get_enode(g, &e)?;
        if bool_of(&call_enode_k(g, p, &n)?) {
            out.push(n);
        }
    }
    Ok(out)
}

/// `forEachEqcRoot f`: `f` on the root of every equivalence class.
pub fn for_each_eqc_root(g: &mut GoalM<'_>, f: &lean_obj::Obj) -> Res<()> {
    for e in exprs_vec(g)? {
        let n = get_enode(g, &e)?;
        if n.self_().ptr_eq(n.root()) {
            call_enode_k(g, f, &n)?;
        }
    }
    Ok(())
}

/// `traverseEqc`'s C entry signature.
pub fn entry_traverse_eqc(g: &mut GoalM<'_>, e: Expr, f: lean_obj::Obj) -> Res<()> {
    let f = &f;
    let e = &e;
    traverse_eqc(g, e, f)
}

/// `findEqc`'s C entry signature.
pub fn entry_find_eqc(g: &mut GoalM<'_>, e: Expr, f: lean_obj::Obj) -> Res<bool> {
    let f = &f;
    let e = &e;
    find_eqc(g, e, f)
}

/// `forEachENode`'s C entry signature.
pub fn entry_for_each_enode(g: &mut GoalM<'_>, f: lean_obj::Obj) -> Res<()> {
    let f = &f;
    for_each_enode(g, f)
}

/// `filterENodes`'s C entry signature.
pub fn entry_filter_enodes(g: &mut GoalM<'_>, p: lean_obj::Obj) -> Res<lean_obj::LArray<ENode>> {
    let p = &p;
    Ok(lean_obj::LArray::from_vec(filter_enodes(g, p)?))
}

/// `forEachEqcRoot`'s C entry signature.
pub fn entry_for_each_eqc_root(g: &mut GoalM<'_>, f: lean_obj::Obj) -> Res<()> {
    let f = &f;
    for_each_eqc_root(g, f)
}

/// `foldEqc e init f` (`Types.lean`): `f` folded over `e`'s equivalence class, starting at `e`.
pub fn entry_fold_eqc(
    g: &mut GoalM<'_>,
    e: Expr,
    init: lean_obj::Obj,
    f: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    use lean_obj::Value;
    let mut curr = e.clone();
    let mut r = init;
    loop {
        let n = get_enode(g, &curr)?;
        r = lean_obj::closure::Closure::cast_ref(&f)
            .call(g, vec![n.clone().into_obj(), r])
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        if n.next().ptr_eq(&e) {
            return Ok(r);
        }
        curr = n.next().clone();
    }
}

/// `throwNonInternalizedExpr e` (`Types.lean`): the internal error for a term without an `ENode`.
pub fn throw_non_internalized_expr<T>(m: &mut lean_types::monad::MetaM<'_>, e: &Expr) -> Res<T> {
    use slean_core::rt::core_m::CoreOps;
    use slean_core::rt::trace::TraceM;
    let r = m.inner_mut().ref_();
    let msg = slean_core::m!(
        "internal `grind` error, term has not been internalized",
        slean_core::rt::message::indent_expr(e)
    );
    let msg = m.add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `throwNonInternalizedExpr`'s C entry signature.
pub fn entry_throw_non_internalized_expr(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
) -> Res<lean_obj::Obj> {
    throw_non_internalized_expr(m, &e)
}

/// `instance : Inhabited (GoalM σ) where default := throwError "<GoalM action default value>"`,
/// the `_redArg` form: the default action, a closure of the monad's arguments throwing at the
/// current reference with the full message context.
pub fn inst_inhabited_goal_m_red_arg() -> lean_obj::Obj {
    lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::GoalFamily>(0, |g, _| {
        let msg = slean_data::vocab::message_format::string_to_message_data_port(
            lean_obj::LString::new("<GoalM action default value>"),
        );
        throw_error::<lean_obj::Obj>(g, msg).map_err(lean_obj::Value::into_obj)
    })
    .into_obj()
}

/// `instInhabitedGoalM`, its erased `σ` dropped.
pub fn inst_inhabited_goal_m() -> lean_obj::Obj {
    inst_inhabited_goal_m_red_arg()
}

// ---- port-drift --route v4.35: the compiled originals of this file's ports held there ----
slean_version::if_4_35! {
    lean_obj::import! {
        /// `Lean.Meta.Grind.pushEqCore` on v4.35: its compiled original.
        fn held_4_35_push_eq_core(g: & mut GoalM < '_ >, lhs: Expr, rhs: Expr, proof: Expr, is_heq: bool) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l_Lean_Meta_Grind_pushEqCore"(lhs, rhs, proof, is_heq, g..10);
    }
}
// ---- end of port-drift --route v4.35 ----
