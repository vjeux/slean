//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, in part: the E-graph's node
//! accessors (`getENode?`, roots, next pointers, generations, equivalence tests), the queue of
//! equalities and facts to process, parent sets, node creation and the inconsistency flag.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::grind::egraph_store::{
    EGraphSlot, with_egraph_mut, with_egraph_ref, with_goal_egraph_ref,
};
use crate::grind::handles::{
    Res, config, core, get_goal, grind_ctx, meta, sym, throw_error, trace,
};
use crate::grind::meta_calls::mk_eq;
use crate::grind::meta_calls::{infer_type, is_def_eq};
use lean_obj::{Nat, Value};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::types::{
    ENode, Goal, GoalState, GoalStateApi, ParentSet, SplitInfo, SplitInfoView, ToProcessElementApi,
};
use slean_base::number::Cut;
use slean_meta_arena::grind::NodeId;
use slean_meta_arena::grind::egraph::node_flag;

use lean_types::lean::meta::tactic::grind::types::ToProcessElement;

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::MetaOps;
use lean_types::Option as LOption;
use lean_types::lean::meta::tactic::grind::homomorphism::StateApi;
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;

names! {
    CLS_GRIND = "grind";
    CLS_GRIND_DEBUG = "grind.debug";
}

/// Object-field indices of `GoalState`'s constructor (`inconsistent`, a `Bool`, is a scalar), as
/// the generated `with_*` setters use them ([`assert_field_indices`]).
pub(crate) mod gs_field {
    pub const ENODE_MAP: usize = 1;
    pub const EXPRS: usize = 2;
    pub const PARENTS: usize = 3;
    pub const CONGR_TABLE: usize = 4;
    pub const APP_MAP: usize = 5;
    pub const INDICES_FOUND: usize = 6;
    pub const TO_PROCESS: usize = 7;
    pub const INTERNALIZING: usize = 8;
    pub const NEXT_IDX: usize = 9;
    pub const NEW_RAW_FACTS: usize = 10;
    pub const FACTS: usize = 11;
    pub const EMATCH: usize = 13;
    pub const INJ: usize = 14;
    pub const SPLIT: usize = 15;
    pub const CLEAN: usize = 16;
    pub const SSTATES: usize = 17;
    /// How many there are.
    pub const COUNT: usize = <lean_types::lean::meta::tactic::grind::types::kinds::GoalState as lean_obj::Kind>::STRUCTURE.0 as usize;
}

/// The goal's `GoalState`, taken out of the goal for an update ([`modify_goal_state`]): a field
/// taken out with [`GoalStateMut::modify_field`] is updated in place when the goal holds the only
/// reference, instead of copying the state (21 fields) and path-copying the field's persistent
/// map, as `goal.toGoalState.clone()` followed by `with_*` does.
pub(crate) struct GoalStateMut {
    o: lean_obj::Obj,
}

impl GoalStateMut {
    /// The state `o`, taken out of its goal.
    pub(crate) fn of(o: lean_obj::Obj) -> Self {
        GoalStateMut { o }
    }

    /// The state, to be put back.
    pub(crate) fn into_obj(self) -> lean_obj::Obj {
        self.o
    }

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
            let mut gs = GoalStateMut::of(gm.take(0));
            out = Some(f(&mut gs));
            gm.set(0, gs.into_obj());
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

/// Panics if an index of [`gs_field`] or [`em_field`], or the homomorphism solver's, isn't the one its
/// accessor reads: another version of Lean may have other fields.
pub fn assert_field_indices() {
    use lean_obj::{Kind, Obj, Value as _};
    use lean_types::lean::meta::tactic::grind::homomorphism::kinds::State as HomState;
    use lean_types::lean::meta::tactic::grind::types::EMatchStateApi as _;
    use lean_types::lean::meta::tactic::grind::types::kinds::{EMatchState, GoalState};
    /// A structure of type `K` whose object fields are their own indices.
    fn numbered<K: Kind>() -> lean_obj::Lean<K> {
        let (fields, scalars) = K::STRUCTURE;
        let fields = (0..usize::from(fields)).map(Obj::boxed);
        lean_obj::Lean::from_obj(Obj::new_ctor_from(0, fields, &vec![0; scalars]))
    }
    let check = |what: &str, i: usize, field: &Obj| {
        assert!(field.ptr_eq(&Obj::boxed(i)), "{what}'s field {i}");
    };
    let gs = numbered::<GoalState>();
    check("GoalState", gs_field::ENODE_MAP, gs.enode_map());
    check("GoalState", gs_field::EXPRS, GoalStateApi::exprs(&gs));
    check("GoalState", gs_field::PARENTS, GoalStateApi::parents(&gs));
    check("GoalState", gs_field::CONGR_TABLE, gs.congr_table());
    check("GoalState", gs_field::APP_MAP, gs.app_map());
    check("GoalState", gs_field::INDICES_FOUND, gs.indices_found());
    check("GoalState", gs_field::TO_PROCESS, gs.to_process().as_obj());
    let internalizing = gs.internalizing().as_obj();
    check("GoalState", gs_field::INTERNALIZING, internalizing);
    check("GoalState", gs_field::NEXT_IDX, gs.next_idx().as_obj());
    check(
        "GoalState",
        gs_field::NEW_RAW_FACTS,
        gs.new_raw_facts().as_obj(),
    );
    check("GoalState", gs_field::FACTS, gs.facts());
    check("GoalState", gs_field::EMATCH, gs.ematch().as_obj());
    check("GoalState", gs_field::INJ, gs.inj().as_obj());
    check("GoalState", gs_field::SPLIT, gs.split().as_obj());
    check("GoalState", gs_field::CLEAN, gs.clean().as_obj());
    check("GoalState", gs_field::SSTATES, gs.sstates().as_obj());
    let em = numbered::<EMatchState>();
    check("EMatch.State", em_field::THM_MAP, em.thm_map());
    check("EMatch.State", em_field::NEW_THMS, em.new_thms());
    check("EMatch.State", em_field::PRE_INSTANCES, em.pre_instances());
    let hom = numbered::<HomState>();
    let internalized = super::goal_fields::INTERNALIZED;
    check("Homo.State", internalized, hom.internalized());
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
    id: impl Into<Cut>,
    f: impl FnOnce(lean_obj::Obj) -> lean_obj::Obj,
) {
    let id = id.into();
    modify_goal_state(g, |gs| {
        gs.modify_field(
            gs_field::SSTATES,
            |s: &GoalState| s.sstates().as_obj(),
            |a| {
                let mut a = lean_obj::LArray::<lean_obj::Obj>::from_obj(a);
                let id = id.min(a.len());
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

/// What `f` reads of the node of `e` in `goal`, a value Lean's code may have made.
fn of_node<R>(goal: &Goal, e: &Expr, f: impl FnOnce(&EGraphSlot, NodeId) -> R) -> Option<R> {
    with_egraph_ref(goal, |eg| {
        eg.core.find(e.as_obj().addr()).map(|id| f(eg, id))
    })
}

/// What `f` reads of the node of `e`, if it has one.
fn find_node<R>(
    g: &mut GoalM<'_>,
    e: &Expr,
    f: impl FnOnce(&EGraphSlot, NodeId) -> R,
) -> Option<R> {
    with_goal_egraph_ref(g, |eg| eg.core.find(e.as_obj().addr()).map(|id| f(eg, id)))
}

/// What `f` reads of the node of `e`, or `getENode`'s error.
fn get_node<R>(g: &mut GoalM<'_>, e: &Expr, f: impl FnOnce(&EGraphSlot, NodeId) -> R) -> Res<R> {
    match find_node(g, e, f) {
        Some(r) => Ok(r),
        None => throw_non_internalized(meta(g), e),
    }
}

/// `r`, or `getENode`'s error for the term without an `ENode` that a walk through the goal's nodes ended at.
pub(crate) fn known<R>(g: &mut GoalM<'_>, r: Result<R, Expr>) -> Res<R> {
    r.or_else(|absent| throw_non_internalized(meta(g), &absent))
}

/// The term of a node.
fn term(eg: &EGraphSlot, id: NodeId) -> Expr {
    eg.exprs[id.0 as usize].clone()
}

/// The term of the root of a node's class.
fn root_term(eg: &EGraphSlot, id: NodeId) -> Expr {
    term(eg, eg.core.root_of(id))
}

/// `Goal.getENode? goal e`.
pub fn goal_get_enode_q(goal: &Goal, e: &Expr) -> LOption<ENode> {
    LOption::from_option(of_node(goal, e, EGraphSlot::materialize_enode))
}

/// `getENode? e`.
pub fn get_enode_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<ENode>> {
    let n = find_node(g, e, EGraphSlot::materialize_enode);
    Ok(LOption::from_option(n))
}

fn throw_non_internalized<T>(m: &mut MetaM<'_>, e: &Expr) -> Res<T> {
    crate::meta::synth_instance::throw_error(
        m,
        m!(
            "internal `grind` error, term has not been internalized",
            indent_expr(e)
        ),
    )
}

/// `Goal.getENode goal e`.
pub fn goal_get_enode(m: &mut MetaM<'_>, goal: &Goal, e: Expr) -> Res<ENode> {
    match of_node(goal, &e, EGraphSlot::materialize_enode) {
        Some(n) => Ok(n),
        None => throw_non_internalized(m, &e),
    }
}

/// `getENode e`.
pub fn get_enode(g: &mut GoalM<'_>, e: &Expr) -> Res<ENode> {
    get_node(g, e, EGraphSlot::materialize_enode)
}

/// `Goal.getGeneration goal e`: `0` for a term not internalized.
pub fn goal_get_generation(goal: &Goal, e: &Expr) -> Nat {
    let generation = of_node(goal, e, |eg, id| eg.core.node(id).generation);
    Nat::from_u64(generation.unwrap_or(0))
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
    let generation = find_node(g, e, |eg, id| eg.core.node(id).generation);
    Ok(Nat::from_u64(generation.unwrap_or(0)))
}

fn is_root_equal_to(g: &mut GoalM<'_>, e: &Expr, target: &Expr) -> Res<bool> {
    get_node(g, e, |eg, id| {
        eg.core.node(eg.core.root_of(id)).addr == target.as_obj().addr()
    })
}

/// `isEqTrue e`: `e`'s root is `True`.
pub fn is_eq_true(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    let t = crate::sym::sym_m::get_true_expr(sym(g))?;
    is_root_equal_to(g, e, &t)
}

/// `isEqFalse e`.
pub fn is_eq_false(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    let f = crate::sym::sym_m::get_false_expr(sym(g))?;
    is_root_equal_to(g, e, &f)
}

/// `isEqBoolTrue e`.
pub fn is_eq_bool_true(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    let t = crate::sym::sym_m::get_bool_true_expr(sym(g))?;
    is_root_equal_to(g, e, &t)
}

/// `isEqBoolFalse e`.
pub fn is_eq_bool_false(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    let f = crate::sym::sym_m::get_bool_false_expr(sym(g))?;
    is_root_equal_to(g, e, &f)
}

/// `isEqv a b`: `a` and `b` are in the same class.
pub fn is_eqv(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<bool> {
    let (a, b) = (a.as_obj().addr(), b.as_obj().addr());
    Ok(a == b || with_goal_egraph_ref(g, |eg| eg.core.is_eqv_addrs(a, b)))
}

/// `isRoot e`.
pub fn is_root(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    Ok(find_node(g, e, |eg, id| eg.core.is_root(id)).unwrap_or(false))
}

/// `Goal.getRoot? goal e`.
pub fn goal_get_root_q(goal: &Goal, e: &Expr) -> LOption<Expr> {
    LOption::from_option(of_node(goal, e, root_term))
}

/// `getRoot? e`.
pub fn get_root_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(find_node(g, e, root_term)))
}

/// `Goal.getRoot goal e`.
pub fn goal_get_root(m: &mut MetaM<'_>, goal: &Goal, e: Expr) -> Res<Expr> {
    match of_node(goal, &e, root_term) {
        Some(r) => Ok(r),
        None => throw_non_internalized(m, &e),
    }
}

/// `getRoot e`.
pub fn get_root(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    get_node(g, e, root_term)
}

/// What `f` reads of the root of the class of `e`, or `getENode`'s error for the one of the two that has no node.
pub(crate) fn root_node<R>(
    g: &mut GoalM<'_>,
    e: &Expr,
    f: impl FnOnce(&EGraphSlot, NodeId) -> R,
) -> Res<R> {
    let r = with_goal_egraph_ref(g, |eg| Ok(f(eg, eg.root(eg.node(e)?)?)));
    known(g, r)
}

/// `getRootENode e`.
pub fn get_root_enode(g: &mut GoalM<'_>, e: &Expr) -> Res<ENode> {
    root_node(g, e, EGraphSlot::materialize_enode)
}

/// `(← getRootENode e).ctor`.
pub fn root_is_ctor(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    root_node(g, e, |eg, root| {
        eg.core.node(root).has_flag(node_flag::CTOR)
    })
}

/// `getRootENode? e`.
pub fn get_root_enode_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<ENode>> {
    let root = with_goal_egraph_ref(g, |eg| {
        Ok::<_, Expr>(eg.materialize_enode(eg.root(eg.node(e)?)?))
    });
    Ok(LOption::from_option(root.ok()))
}

/// `useFunCC e`.
pub fn use_fun_cc(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    get_node(g, e, |eg, id| eg.core.node(id).has_flag(node_flag::FUN_CC))
}

/// `getNext e`.
pub fn get_next(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    get_node(g, e, |eg, id| term(eg, eg.core.node(id).next))
}

/// `alreadyInternalized e`.
pub fn already_internalized(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    Ok(find_node(g, e, |_, _| ()).is_some())
}

/// `Goal.getTarget? goal e`.
pub fn goal_get_target_q(goal: &Goal, e: &Expr) -> LOption<Expr> {
    let target = of_node(goal, e, |eg, id| {
        let t = eg.core.node(id).target;
        t.is_some().then(|| term(eg, t))
    });
    LOption::from_option(target.flatten())
}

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

/// `pushEqCore lhs rhs proof isHEq`: an equality queued for processing (checked in debug mode).
pub fn push_eq_core(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr, is_heq: bool) -> Res<()> {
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
        if !eqv(&proof, &crate::grind::types_misc::congr_placeholder_proof())
            && !eqv(
                &proof,
                &crate::grind::types_misc::eq_congr_symm_placeholder_proof(),
            )
        {
            let expected = if is_heq {
                crate::meta::app_builder::exports::mk_heq(meta(g), lhs.clone(), rhs.clone())?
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
    {
        push_to_process(g, ToProcessElement::eq(lhs, rhs, proof, is_heq));
    }
    Ok(())
}

/// `hasSameType a b`.
pub fn has_same_type(m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<bool> {
    let ta = crate::grind::meta_calls::infer_type(m, a)?;
    let tb = crate::grind::meta_calls::infer_type(m, b)?;
    crate::grind::meta_calls::is_def_eq_d(m, ta, tb)
}

/// `hasSameTypeI a b`: `isDefEqI (← inferType a) (← inferType b)`, the types compared with
/// `instances` transparency.
pub fn has_same_type_i(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<bool> {
    entry_has_same_type_i(meta(g), a.clone(), b.clone())
}

/// `hasSameTypeI`'s C entry signature (`MetaM`).
#[lean_obj::lean_export("Lean.Meta.Grind.hasSameTypeI", boxed)]
pub fn entry_has_same_type_i(m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<bool> {
    let ta = infer_type(m, a)?;
    let tb = infer_type(m, b)?;
    crate::meta::meta_basic::exports::is_def_eq_i(m, ta, tb)
}

/// `pushPropagateUp e`.
pub fn push_propagate_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    {
        push_to_process(g, ToProcessElement::propagate_up(e));
        Ok(())
    }
}

/// `pushNewFactCore prop proof generation`.
pub fn push_new_fact_core(g: &mut GoalM<'_>, prop: Expr, proof: Expr, generation: Nat) -> Res<()> {
    {
        push_to_process(g, ToProcessElement::fact(prop, proof, generation));
    }
    Ok(())
}

/// `pushEqTrue a proof`.
pub fn push_eq_true(g: &mut GoalM<'_>, a: Expr, proof: Expr) -> Res<()> {
    let t = crate::sym::sym_m::get_true_expr(sym(g))?;
    push_eq_core(g, a, t, proof, false)
}

/// `pushEqFalse a proof`.
pub fn push_eq_false(g: &mut GoalM<'_>, a: Expr, proof: Expr) -> Res<()> {
    let f = crate::sym::sym_m::get_false_expr(sym(g))?;
    push_eq_core(g, a, f, proof, false)
}

/// `pushEqBoolTrue a proof`.
pub fn push_eq_bool_true(g: &mut GoalM<'_>, a: Expr, proof: Expr) -> Res<()> {
    let t = crate::sym::sym_m::get_bool_true_expr(sym(g))?;
    push_eq_core(g, a, t, proof, false)
}

/// `pushEqBoolFalse a proof`.
pub fn push_eq_bool_false(g: &mut GoalM<'_>, a: Expr, proof: Expr) -> Res<()> {
    let f = crate::sym::sym_m::get_bool_false_expr(sym(g))?;
    push_eq_core(g, a, f, proof, false)
}

/// `registerParent parent child`: `parent` recorded among the parents of `child`'s root.
pub fn register_parent(g: &mut GoalM<'_>, parent: Expr, child: &Expr) -> Res<()> {
    with_egraph_mut(g, |eg| {
        let parent = eg.node_of(&parent);
        eg.register_parent(parent, child);
    });
    Ok(())
}

/// `getParents e`.
pub fn get_parents(g: &mut GoalM<'_>, e: &Expr) -> Res<ParentSet> {
    let addr = e.as_obj().addr();
    Ok(with_goal_egraph_ref(g, |eg| eg.materialize_parents(addr)))
}

/// `resetParentsOf e`.
pub fn reset_parents_of(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let addr = e.as_obj().addr();
    with_egraph_mut(g, |eg| match eg.core.find(addr) {
        Some(id) => eg.core.reset_parents_of(id),
        None => eg.core.reset_unint_parents_of(addr),
    });
    Ok(())
}

/// `copyParentsTo parents root`.
pub fn copy_parents_to(g: &mut GoalM<'_>, parents: &ParentSet, root: &Expr) -> Res<()> {
    with_egraph_mut(g, |eg| {
        let parents: Vec<NodeId> = parents.parents().iter().map(|p| eg.node_of(p)).collect();
        match eg.core.find(root.as_obj().addr()) {
            Some(id) => eg.copy_parents_to(&parents, id),
            None => parents.iter().for_each(|&p| eg.register_parent(p, root)),
        }
    });
    Ok(())
}

/// `mkENodeCore e interpreted ctor generation funCC`: a fresh singleton class for `e`, which may have a node already.
pub fn mk_enode_core(
    g: &mut GoalM<'_>,
    e: Expr,
    interpreted: bool,
    ctor: bool,
    generation: Nat,
    fun_cc: bool,
) -> Res<()> {
    let diag = grind_ctx(g).ematch_diag_source().clone();
    let gmt = g.with_state(|goal| gmt(goal));
    let generation = generation.to_u64().unwrap_or(u64::MAX);
    with_egraph_mut(g, |eg| {
        eg.mk_node(e, interpreted, ctor, generation, gmt, fun_cc, diag);
    });
    Ok(())
}

/// The goal's E-matching round, as its nodes have it.
pub(crate) fn gmt(goal: &Goal) -> u32 {
    crate::grind::egraph_store::small(goal.to_goal_state().ematch().gmt())
}

/// `mkENode e generation funCC`.
pub fn mk_enode(g: &mut GoalM<'_>, e: Expr, generation: Nat, fun_cc: bool) -> Res<()> {
    if already_internalized(g, &e)? {
        return Ok(());
    }
    let ctor = crate::meta::dec_level::exports::is_constructor_app_core_q(meta(g), &e)?
        .get()
        .is_some();
    let interpreted = crate::grind::types_misc::is_interpreted(meta(g), &e)?;
    mk_enode_core(g, e, interpreted, ctor, generation, fun_cc)
}

/// `setENode e n`.
pub fn set_enode(g: &mut GoalM<'_>, e: Expr, n: ENode) -> Res<()> {
    with_egraph_mut(g, |eg| {
        let id = eg.core.find(e.as_obj().addr());
        let id = id.unwrap_or_else(|| eg.mk_unlisted_node(e, &n));
        eg.overwrite_from_enode(id, &n);
    });
    Ok(())
}

/// `isCongrRoot e`.
pub fn is_congr_root(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    get_node(g, e, |eg, id| eg.core.is_congr_root(id))
}

/// `getCongrRoot e`.
pub fn get_congr_root(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    let root = with_goal_egraph_ref(g, |eg| {
        let root = eg.ended(eg.core.get_congr_root(eg.node(e)?))?;
        Ok(term(eg, root))
    });
    known(g, root)
}

/// `isInconsistent`.
pub fn is_inconsistent(g: &mut GoalM<'_>) -> Res<bool> {
    Ok(g.with_state(|goal| goal.to_goal_state().inconsistent()))
}

/// `mkEqHEqProof a b`.
pub fn mk_eq_heq_proof(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<Expr> {
    if has_same_type(meta(g), a.clone(), b.clone())? {
        return crate::grind::proof::mk_eq_proof(g, a, b);
    }
    crate::grind::proof::mk_heq_proof(g, a, b)
}

/// `mkEqTrueProof a`.
pub fn mk_eq_true_proof(g: &mut GoalM<'_>, a: Expr) -> Res<Expr> {
    let t = crate::sym::sym_m::get_true_expr(sym(g))?;
    crate::grind::proof::mk_eq_proof(g, a, t)
}

/// `mkEqFalseProof a`.
pub fn mk_eq_false_proof(g: &mut GoalM<'_>, a: Expr) -> Res<Expr> {
    let f = crate::sym::sym_m::get_false_expr(sym(g))?;
    crate::grind::proof::mk_eq_proof(g, a, f)
}

/// `mkEqBoolTrueProof a`.
pub fn mk_eq_bool_true_proof(g: &mut GoalM<'_>, a: Expr) -> Res<Expr> {
    let t = crate::sym::sym_m::get_bool_true_expr(sym(g))?;
    crate::grind::proof::mk_eq_proof(g, a, t)
}

/// `mkEqBoolFalseProof a`.
pub fn mk_eq_bool_false_proof(g: &mut GoalM<'_>, a: Expr) -> Res<Expr> {
    let f = crate::sym::sym_m::get_bool_false_expr(sym(g))?;
    crate::grind::proof::mk_eq_proof(g, a, f)
}

/// `markAsInconsistent`.
pub fn mark_as_inconsistent(g: &mut GoalM<'_>) -> Res<()> {
    if is_inconsistent(g)? {
        return Ok(());
    }
    if crate::grind::handles::is_tracing_enabled(g, CLS_GRIND.get()) {
        let goal = get_goal(g);
        let tag = crate::meta::tactic_util::get_tag(meta(g), &goal.mvar_id())?;
        trace(g, CLS_GRIND.get(), |_| {
            Ok(m!("closed `", crate::core::rt::message::of_name(&tag), "`"))
        })?;
    }
    modify_goal_state(g, |gs| gs.update(|s| s.with_inconsistent(true)));
    Ok(())
}

/// `getExprs`, for a `for`.
pub fn get_exprs(g: &mut GoalM<'_>) -> Vec<Expr> {
    g.with_state(|goal| crate::grind::egraph_store::goal_exprs(goal))
}

#[allow(dead_code)]
fn _c(g: &mut GoalM<'_>) {
    let _ = core(g);
}

/// `pushEqHEq lhs rhs proof`: an equality, or a heterogeneous one when the types differ.
pub fn push_eq_heq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr) -> Res<()> {
    // v4.37: `hasSameTypeI` (solvers only receive equalities whose types pass it).
    let heq = !crate::grind::goal_types::has_same_type_i(g, &lhs, &rhs)?;
    push_eq_core(g, lhs, rhs, proof, heq)
}

/// `pushEq lhs rhs proof`.
pub fn push_eq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr) -> Res<()> {
    push_eq_core(g, lhs, rhs, proof, false)
}

/// `pushInternalizeRhsAddEq lhs rhs proof generation`: `rhs` internalized with `generation` and the
/// equality `lhs = rhs` added when the queue is processed (when no application is in progress).
#[lean_obj::lean_export("Lean.Meta.Grind.pushInternalizeRhsAddEq", boxed, red_arg(x0, x1, x2, x3, x4 borrowed, void), red_arg_boxed)]
pub fn push_internalize_rhs_add_eq(
    g: &mut GoalM<'_>,
    lhs: Expr,
    rhs: Expr,
    proof: Expr,
    generation: Nat,
) -> Res<()> {
    push_to_process(
        g,
        ToProcessElement::internalize_rhs_add_eq(lhs, rhs, proof, generation),
    );
    Ok(())
}

/// `pushHEq lhs rhs proof`.
pub fn push_heq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr) -> Res<()> {
    push_eq_core(g, lhs, rhs, proof, true)
}

// C entry signatures (owned arguments where the compiled code passes them owned).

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
/// `registerParent`'s C entry signature.
pub fn entry_register_parent(g: &mut GoalM<'_>, parent: Expr, child: Expr) -> Res<()> {
    register_parent(g, parent, &child)
}

// ---------------------------------------------------------------------------------------------
// E-node traversals (`Types.lean`), their callbacks Lean closures in `GoalM`.
// ---------------------------------------------------------------------------------------------

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        pap fn p_l_lean_meta_grind_evaltactic_skip_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_EvalTactic_skip___boxed" / 12;
        pap fn p_l_lean_meta_grind_instinhabitedmethods_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instInhabitedMethods_default___lam__0___boxed" / 12;
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_lean_meta_grind_instbeqhoistkey_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instBEqHoistKey_beq___boxed" / 2;
        pap fn p_l_lean_meta_grind_insthashablehoistkey_hash_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instHashableHoistKey_hash___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.anchorPrefixToString._boxed_const_1", module = "Lean.Meta.Tactic.Grind.Types")] pub c_l_lean_meta_grind_anchorprefixtostring_boxed_const_1 "Lean.Meta.Grind.anchorPrefixToString._boxed_const_1" = { let x_1 = 48u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedMethods", module = "Lean.Meta.Tactic.Grind.Types")] pub c_l_lean_meta_grind_instinhabitedmethods "Lean.Meta.Grind.instInhabitedMethods" = { c_l_lean_meta_grind_instinhabitedmethods_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedMethods.default", module = "Lean.Meta.Tactic.Grind.Types")] pub c_l_lean_meta_grind_instinhabitedmethods_default "Lean.Meta.Grind.instInhabitedMethods.default" = {
        let v954_x_1 = obj(p_l_lean_meta_grind_evaltactic_skip_boxed_0());
        let v954_x_2 = obj(p_l_lean_meta_grind_instinhabitedmethods_default_lam_0_boxed_0());
        ctor(0, [v954_x_2.clone(), v954_x_2.clone(), v954_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedSolverExtensionState", module = "Lean.Meta.Tactic.Grind.Types")] pub c_l_lean_meta_grind_instinhabitedsolverextensionstate "Lean.Meta.Grind.instInhabitedSolverExtensionState" = {
        let x_1 = c_l_lean_meta_grind_solverextensionstatespec();
        x_1.ctor().expect("a constructor object").field(1).clone()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.SolverExtensionStateSpec", module = "Lean.Meta.Tactic.Grind.Types")] pub c_l_lean_meta_grind_solverextensionstatespec "Lean.Meta.Grind.SolverExtensionStateSpec" = { let v979_x_1 = boxed(0); ctor(0, [boxed(0), v979_x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.instBEqHoistKey", module = "Lean.Meta.Tactic.Grind.Types")] pub c_l_lean_meta_grind_instbeqhoistkey "Lean.Meta.Grind.instBEqHoistKey" = {
        let x_1 = c_l_lean_meta_grind_instbeqhoistkey_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_instbeqhoistkey_closed_0 "Lean.Meta.Grind.instBEqHoistKey._closed_0" = {
        let x_1 = obj(p_l_lean_meta_grind_instbeqhoistkey_beq_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.instHashableHoistKey", module = "Lean.Meta.Tactic.Grind.Types")] pub c_l_lean_meta_grind_insthashablehoistkey "Lean.Meta.Grind.instHashableHoistKey" = {
        let x_1 = c_l_lean_meta_grind_insthashablehoistkey_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_insthashablehoistkey_closed_0 "Lean.Meta.Grind.instHashableHoistKey._closed_0" = {
        let x_1 = obj(p_l_lean_meta_grind_insthashablehoistkey_hash_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedProofInfo", module = "Lean.Meta.Tactic.Grind.Types")] pub c_l_lean_meta_grind_instinhabitedproofinfo "Lean.Meta.Grind.instInhabitedProofInfo" = {
        let x_1 = c_l_lean_meta_grind_instinhabitedproofinfo_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedProofInfo.default", module = "Lean.Meta.Tactic.Grind.Types")] pub c_l_lean_meta_grind_instinhabitedproofinfo_default "Lean.Meta.Grind.instInhabitedProofInfo.default" = {
        let x_1 = c_l_lean_meta_grind_instinhabitedproofinfo_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_instinhabitedproofinfo_default_closed_0 "Lean.Meta.Grind.instInhabitedProofInfo.default._closed_0" = {
        let x_1 = 0u8;
        let x_2 = boxed(1);
        let x_3 = ctor(0, [x_2.clone()], 2).u8(0, x_1).u8(1, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.doElemTrace_goal[_]__", module = "Lean.Meta.Tactic.Grind.Types")] pub c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d "Lean.Meta.Grind.doElemTrace_goal[_]__" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_23();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_0 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_0" = {
        let x_1 = s("doElemTrace_goal[_]__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_1 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_1" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_0();
        let x_2 = c_l_private_lean_meta_tactic_grind_types_0_lean_meta_grind_initfn_closed_7_00_x40_lean_meta_tactic_grind_types_1294673021_hygctx_hyg_4();
        let x_3 = c_l_private_lean_meta_tactic_grind_types_0_lean_meta_grind_initfn_closed_6_00_x40_lean_meta_tactic_grind_types_1294673021_hygctx_hyg_4();
        let x_4 = c_l_private_lean_meta_tactic_grind_types_0_lean_meta_grind_initfn_closed_5_00_x40_lean_meta_tactic_grind_types_1294673021_hygctx_hyg_4();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_10 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_10" = {
        let x_1 = s("]");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_11 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_11" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_10();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_12 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_12" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_11();
        let x_2 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_9();
        let x_3 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_13 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_13" = {
        let x_1 = s("orelse");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_14 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_14" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_13();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_15 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_15" = {
        let x_1 = s("interpolatedStr");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_16 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_16" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_15();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_17 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_17" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_18 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_18" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_17();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_19 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_19" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_18();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_2 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_2" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_20 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_20" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_19();
        let x_2 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_16();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_21 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_21" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_19();
        let x_2 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_20();
        let x_3 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_14();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_22 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_22" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_21();
        let x_2 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_12();
        let x_3 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_23 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_23" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_22();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_3 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_3" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_2();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_4 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_4" = {
        let x_1 = s("trace_goal[");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_5 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_5" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_4();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_6 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_6" = {
        let x_1 = s("ident");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_7 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_7" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_6();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_8 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_8" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_7();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_9 "Lean.Meta.Grind.doElemTrace_goal[_]__._closed_9" = {
        let x_1 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_8();
        let x_2 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_5();
        let x_3 = c_l_lean_meta_grind_doelemtrace_goal_x5b_x5d_00_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_types_0_lean_meta_grind_initfn_closed_5_00_x40_lean_meta_tactic_grind_types_1294673021_hygctx_hyg_4 "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.initFn._closed_5._@.Lean.Meta.Tactic.Grind.Types.1294673021._hygCtx._hyg.4" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_types_0_lean_meta_grind_initfn_closed_6_00_x40_lean_meta_tactic_grind_types_1294673021_hygctx_hyg_4 "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.initFn._closed_6._@.Lean.Meta.Tactic.Grind.Types.1294673021._hygCtx._hyg.4" = {
        let x_1 = s("Meta");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_types_0_lean_meta_grind_initfn_closed_7_00_x40_lean_meta_tactic_grind_types_1294673021_hygctx_hyg_4 "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.initFn._closed_7._@.Lean.Meta.Tactic.Grind.Types.1294673021._hygCtx._hyg.4" = {
        let x_1 = s("Grind");
        x_1
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "goal_types/derived.rs"]
pub mod derived;
