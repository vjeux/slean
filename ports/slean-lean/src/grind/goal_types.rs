//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, in part: the E-graph's node
//! accessors (`getENode?`, roots, next pointers, generations, equivalence tests), the queue of
//! equalities and facts to process, parent sets, node creation and the inconsistency flag.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::grind::handles::{
    Res, config, core, get_goal, grind_ctx, meta, sym, throw_error, trace,
};
use crate::grind::meta_calls::mk_eq;
use crate::grind::meta_calls::{infer_type, is_def_eq, is_def_eq_d};
use lean_obj::{Nat, Value};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::types::{
    ENode, Goal, GoalState, GoalStateApi, ParentSet, SolverTerms, SplitInfo, SplitInfoView,
};
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

use lean_types::lean::meta::tactic::grind::types::ToProcessElement;

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::name;
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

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
    pub const CONGR_TABLE: usize = 4;
    pub const TO_PROCESS: usize = 7;

    pub const INTERNALIZING: usize = 8;
    pub const NEW_RAW_FACTS: usize = 10;
    pub const FACTS: usize = 11;
    pub const EMATCH: usize = 13;
    pub const INJ: usize = 14;
    pub const SPLIT: usize = 15;
    pub const CLEAN: usize = 16;
    pub const SSTATES: usize = 17;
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
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.getENode?", boxed)]
pub fn goal_get_enode_q(goal: &Goal, e: &Expr) -> LOption<ENode> {
    if let Some(opt) = crate::grind::egraph_store::with_egraph_ref(goal, |eg| {
        eg.core
            .find(e.as_obj().addr())
            .map(|id| eg.materialize_enode(id))
    }) {
        return LOption::from_option(opt);
    }
    LOption::from_option(enode_map(goal).find(&ExprPtr::mk(e.clone())).cloned())
}

fn find_enode(g: &mut GoalM<'_>, e: &Expr) -> Option<ENode> {
    g.with_state(|goal| {
        if let Some(opt) = crate::grind::egraph_store::with_egraph_ref(goal, |eg| {
            eg.core
                .find(e.as_obj().addr())
                .map(|id| eg.materialize_enode(id))
        }) {
            return opt;
        }
        enode_map(goal).find(&ExprPtr::mk(e.clone())).cloned()
    })
}

/// `getENode? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.getENode?", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn get_enode_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<ENode>> {
    Ok(LOption::from_option(find_enode(g, e)))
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
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.getENode", boxed)]
pub fn goal_get_enode(m: &mut MetaM<'_>, goal: &Goal, e: Expr) -> Res<ENode> {
    if let Some(opt) = crate::grind::egraph_store::with_egraph_ref(goal, |eg| {
        eg.core
            .find(e.as_obj().addr())
            .map(|id| eg.materialize_enode(id))
    }) {
        return match opt {
            Some(n) => Ok(n),
            None => throw_non_internalized(m, &e),
        };
    }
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
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.getGeneration", boxed)]
pub fn goal_get_generation(goal: &Goal, e: &Expr) -> Nat {
    if let Some(gen_) = crate::grind::egraph_store::with_egraph_ref(goal, |eg| {
        eg.core
            .find(e.as_obj().addr())
            .map(|id| eg.core.node(id).generation)
            .unwrap_or(0)
    }) {
        return Nat::from_u64(gen_ as u64);
    }
    match enode_map(goal).find(&ExprPtr::mk(e.clone())) {
        Some(n) => n.generation().clone(),
        None => Nat::small(0),
    }
}

/// `SplitInfo.getGenerationCore goal s`.
#[lean_obj::lean_export("Lean.Meta.Grind.SplitInfo.getGenerationCore", boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.SplitInfo.getGeneration", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn split_info_get_generation(g: &mut GoalM<'_>, s: &SplitInfo) -> Res<Nat> {
    Ok(g.with_state(|goal| split_info_get_generation_core(goal, s)))
}

/// `getGeneration e`.
#[lean_obj::lean_export("Lean.Meta.Grind.getGeneration", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn get_generation(g: &mut GoalM<'_>, e: &Expr) -> Res<Nat> {
    Ok(g.with_state(|goal| goal_get_generation(goal, e)))
}

fn is_root_equal_to(g: &mut GoalM<'_>, e: &Expr, target: &Expr) -> Res<bool> {
    if let Some(opt) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        eg.core.find(e.as_obj().addr()).map(|id| {
            let r = eg.core.root_of(id);
            eg.core.node(r).addr == target.as_obj().addr()
        })
    }) {
        return match opt {
            Some(b) => Ok(b),
            None => throw_non_internalized(meta(g), e),
        };
    }
    let n = get_enode(g, e)?;
    Ok(n.root().ptr_eq(target))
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
#[lean_obj::lean_export("Lean.Meta.Grind.isEqv", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn is_eqv(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<bool> {
    if a.ptr_eq(b) {
        return Ok(true);
    }
    if let Some(res) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        eg.core.is_eqv_addrs(a.as_obj().addr(), b.as_obj().addr())
    }) {
        return Ok(res);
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
#[lean_obj::lean_export("Lean.Meta.Grind.isRoot", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn is_root(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    if let Some(res) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        eg.core
            .find(e.as_obj().addr())
            .is_some_and(|id| eg.core.is_root(id))
    }) {
        return Ok(res);
    }
    Ok(find_enode(g, e).is_some_and(|n| n.root().ptr_eq(e)))
}

/// `Goal.getRoot? goal e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.getRoot?", boxed)]
pub fn goal_get_root_q(goal: &Goal, e: &Expr) -> LOption<Expr> {
    if let Some(opt) = crate::grind::egraph_store::with_egraph_ref(goal, |eg| {
        eg.core.find(e.as_obj().addr()).map(|id| {
            let r = eg.core.root_of(id);
            eg.exprs[r.0 as usize].clone()
        })
    }) {
        return LOption::from_option(opt);
    }
    LOption::from_option(
        enode_map(goal)
            .find(&ExprPtr::mk(e.clone()))
            .map(|n| n.root().clone()),
    )
}

/// `getRoot? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.getRoot?", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn get_root_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Expr>> {
    if let Some(opt) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        eg.core.find(e.as_obj().addr()).map(|id| {
            let r = eg.core.root_of(id);
            eg.exprs[r.0 as usize].clone()
        })
    }) {
        return Ok(LOption::from_option(opt));
    }
    Ok(LOption::from_option(
        find_enode(g, e).map(|n| n.root().clone()),
    ))
}

/// `Goal.getRoot goal e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.getRoot", boxed)]
pub fn goal_get_root(m: &mut MetaM<'_>, goal: &Goal, e: Expr) -> Res<Expr> {
    if let Some(opt) = crate::grind::egraph_store::with_egraph_ref(goal, |eg| {
        eg.core.find(e.as_obj().addr()).map(|id| {
            let r = eg.core.root_of(id);
            eg.exprs[r.0 as usize].clone()
        })
    }) {
        return match opt {
            Some(r) => Ok(r),
            None => throw_non_internalized(m, &e),
        };
    }
    Ok(goal_get_enode(m, goal, e)?.root().clone())
}

/// `getRoot e`.
pub fn get_root(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    if let Some(opt) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        eg.core.find(e.as_obj().addr()).map(|id| {
            let r = eg.core.root_of(id);
            eg.exprs[r.0 as usize].clone()
        })
    }) {
        return match opt {
            Some(r) => Ok(r),
            None => throw_non_internalized(meta(g), e),
        };
    }
    Ok(get_enode(g, e)?.root().clone())
}

/// `getRootENode e`.
pub fn get_root_enode(g: &mut GoalM<'_>, e: &Expr) -> Res<ENode> {
    if let Some(opt) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        eg.core.find(e.as_obj().addr()).map(|id| {
            let r = eg.core.root_of(id);
            eg.materialize_enode(r)
        })
    }) {
        return match opt {
            Some(n) => Ok(n),
            None => throw_non_internalized(meta(g), e),
        };
    }
    let r = get_root(g, e)?;
    get_enode(g, &r)
}

/// `getRootENode? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.getRootENode?", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn get_root_enode_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<ENode>> {
    if let Some(opt) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        eg.core.find(e.as_obj().addr()).map(|id| {
            let r = eg.core.root_of(id);
            eg.materialize_enode(r)
        })
    }) {
        return Ok(LOption::from_option(opt));
    }
    let Some(n) = find_enode(g, e) else {
        return Ok(LOption::none());
    };
    Ok(LOption::from_option(find_enode(g, n.root())))
}

/// `useFunCC e`.
pub fn use_fun_cc(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    if let Some(opt) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        eg.core.find(e.as_obj().addr()).map(|id| {
            eg.core
                .node(id)
                .has_flag(slean_meta_arena::grind::egraph::node_flag::FUN_CC)
        })
    }) {
        return match opt {
            Some(b) => Ok(b),
            None => throw_non_internalized(meta(g), e),
        };
    }
    Ok(get_enode(g, e)?.fun_cc())
}

/// `Goal.getNext? goal e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.getNext?", boxed)]
pub fn goal_get_next_q(goal: &Goal, e: &Expr) -> LOption<Expr> {
    if let Some(opt) = crate::grind::egraph_store::with_egraph_ref(goal, |eg| {
        eg.core.find(e.as_obj().addr()).map(|id| {
            let nxt = eg.core.node(id).next;
            eg.exprs[nxt.0 as usize].clone()
        })
    }) {
        return LOption::from_option(opt);
    }
    LOption::from_option(
        enode_map(goal)
            .find(&ExprPtr::mk(e.clone()))
            .map(|n| n.next().clone()),
    )
}

/// `Goal.getNext goal e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.getNext", boxed)]
pub fn goal_get_next(m: &mut MetaM<'_>, goal: &Goal, e: Expr) -> Res<Expr> {
    if let Some(opt) = crate::grind::egraph_store::with_egraph_ref(goal, |eg| {
        eg.core.find(e.as_obj().addr()).map(|id| {
            let nxt = eg.core.node(id).next;
            eg.exprs[nxt.0 as usize].clone()
        })
    }) {
        return match opt {
            Some(n) => Ok(n),
            None => throw_non_internalized(m, &e),
        };
    }
    Ok(goal_get_enode(m, goal, e)?.next().clone())
}

/// `getNext e`.
pub fn get_next(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    if let Some(opt) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        eg.core.find(e.as_obj().addr()).map(|id| {
            let nxt = eg.core.node(id).next;
            eg.exprs[nxt.0 as usize].clone()
        })
    }) {
        return match opt {
            Some(n) => Ok(n),
            None => throw_non_internalized(meta(g), e),
        };
    }
    Ok(get_enode(g, e)?.next().clone())
}

/// `alreadyInternalized e`.
#[lean_obj::lean_export("Lean.Meta.Grind.alreadyInternalized", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn already_internalized(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    if let Some(res) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        eg.core.find(e.as_obj().addr()).is_some()
    }) {
        return Ok(res);
    }
    Ok(find_enode(g, e).is_some())
}

/// `Goal.getTarget? goal e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.getTarget?", boxed)]
pub fn goal_get_target_q(goal: &Goal, e: &Expr) -> LOption<Expr> {
    if let Some(opt) = crate::grind::egraph_store::with_egraph_ref(goal, |eg| {
        eg.core.find(e.as_obj().addr()).and_then(|id| {
            let t = eg.core.node(id).target;
            t.is_some().then(|| eg.exprs[t.0 as usize].clone())
        })
    }) {
        return LOption::from_option(opt);
    }
    match enode_map(goal).find(&ExprPtr::mk(e.clone())) {
        Some(n) => n.target_q().clone(),
        None => LOption::none(),
    }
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
#[lean_obj::lean_export("Lean.Meta.Grind.pushEqCore", boxed, red_arg(x0, x1, x2, x3, x4 borrowed, x6 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.hasSameType", boxed)]
pub fn has_same_type(m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<bool> {
    crate::grind::arena_bridge::has_same_type(m, a, b)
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
#[lean_obj::lean_export("Lean.Meta.Grind.pushPropagateUp", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn push_propagate_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    {
        push_to_process(g, ToProcessElement::propagate_up(e));
        Ok(())
    }
}

/// `pushNewFactCore prop proof generation`.
#[lean_obj::lean_export("Lean.Meta.Grind.pushNewFactCore", boxed, red_arg(x0, x1, x2, x3 borrowed, void), red_arg_boxed)]
pub fn push_new_fact_core(g: &mut GoalM<'_>, prop: Expr, proof: Expr, generation: Nat) -> Res<()> {
    {
        push_to_process(g, ToProcessElement::fact(prop, proof, generation));
    }
    Ok(())
}

/// `pushEqTrue a proof`.
#[lean_obj::lean_export("Lean.Meta.Grind.pushEqTrue", boxed, red_arg(x0, x1, x2 borrowed, x4 borrowed, x6 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn push_eq_true(g: &mut GoalM<'_>, a: Expr, proof: Expr) -> Res<()> {
    let t = crate::sym::sym_m::get_true_expr(sym(g))?;
    push_eq_core(g, a, t, proof, false)
}

/// `pushEqFalse a proof`.
#[lean_obj::lean_export("Lean.Meta.Grind.pushEqFalse", boxed, red_arg(x0, x1, x2 borrowed, x4 borrowed, x6 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn push_eq_false(g: &mut GoalM<'_>, a: Expr, proof: Expr) -> Res<()> {
    let f = crate::sym::sym_m::get_false_expr(sym(g))?;
    push_eq_core(g, a, f, proof, false)
}

/// `pushEqBoolTrue a proof`.
#[lean_obj::lean_export("Lean.Meta.Grind.pushEqBoolTrue", boxed, red_arg(x0, x1, x2 borrowed, x4 borrowed, x6 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn push_eq_bool_true(g: &mut GoalM<'_>, a: Expr, proof: Expr) -> Res<()> {
    let t = crate::sym::sym_m::get_bool_true_expr(sym(g))?;
    push_eq_core(g, a, t, proof, false)
}

/// `pushEqBoolFalse a proof`.
#[lean_obj::lean_export("Lean.Meta.Grind.pushEqBoolFalse", boxed, red_arg(x0, x1, x2 borrowed, x4 borrowed, x6 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn push_eq_bool_false(g: &mut GoalM<'_>, a: Expr, proof: Expr) -> Res<()> {
    let f = crate::sym::sym_m::get_bool_false_expr(sym(g))?;
    push_eq_core(g, a, f, proof, false)
}

fn empty_parents() -> ParentSet {
    ParentSet::mk(List::nil())
}

/// `registerParent parent child`: `parent` recorded among the parents of `child`'s root.
pub fn register_parent(g: &mut GoalM<'_>, parent: Expr, child: &Expr) -> Res<()> {
    let p_addr = parent.as_obj().addr();
    let c_addr = child.as_obj().addr();
    let _ = crate::grind::egraph_store::with_egraph_mut(g, |eg| {
        if let Some(pid) = eg.core.find(p_addr) {
            eg.register_parent(pid, c_addr);
        }
    });
    Ok(())
}

/// `getParents e`.
#[lean_obj::lean_export("Lean.Meta.Grind.getParents", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn get_parents(g: &mut GoalM<'_>, e: &Expr) -> Res<ParentSet> {
    Ok(crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        eg.materialize_parents(e.as_obj().addr())
    })
    .unwrap_or_else(empty_parents))
}

/// `resetParentsOf e`.
#[lean_obj::lean_export("Lean.Meta.Grind.resetParentsOf", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn reset_parents_of(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let addr = e.as_obj().addr();
    let _ = crate::grind::egraph_store::with_egraph_mut(g, |eg| {
        if let Some(id) = eg.core.find(addr) {
            eg.core.reset_parents_of(id);
        } else {
            eg.core.unint_parents.remove(&addr);
        }
    });
    Ok(())
}

/// `copyParentsTo parents root`.
pub fn copy_parents_to(g: &mut GoalM<'_>, parents: &ParentSet, root: &Expr) -> Res<()> {
    let root_addr = root.as_obj().addr();
    let _ = crate::grind::egraph_store::with_egraph_mut(g, |eg| {
        if let Some(dst) = eg.core.find(root_addr) {
            let mut ids: Vec<slean_meta_arena::grind::NodeId> = Vec::new();
            for p in parents.parents().iter() {
                if let Some(pid) = eg.core.find(p.as_obj().addr()) {
                    ids.push(pid);
                }
            }
            eg.copy_parents_to(&ids, dst);
        }
    });
    Ok(())
}

/// `mkENodeCore e interpreted ctor generation funCC`: a fresh singleton class for `e`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkENodeCore", boxed, red_arg(x0, x1, x2, x3, x4, x5 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn mk_enode_core(
    g: &mut GoalM<'_>,
    e: Expr,
    interpreted: bool,
    ctor: bool,
    generation: Nat,
    fun_cc: bool,
) -> Res<()> {
    let diag = grind_ctx(g).ematch_diag_source().clone();
    let gmt_u32 = g.with_state(|goal| {
        goal.to_goal_state()
            .ematch()
            .gmt()
            .to_u64()
            .unwrap_or(u32::MAX as u64) as u32
    });
    let gen_u32 = generation.to_u64().unwrap_or(u32::MAX as u64) as u32;
    let mut e_opt = Some(e);
    let mut diag_opt = Some(diag);
    if crate::grind::egraph_store::with_egraph_mut(g, |eg| {
        let e = e_opt.take().expect("once");
        let diag = diag_opt.take().expect("once");
        let addr = e.as_obj().addr();
        if eg.core.find(addr).is_none() {
            eg.mk_node(e, interpreted, ctor, gen_u32, gmt_u32, fun_cc, diag);
        }
    })
    .is_some()
    {
        return Ok(());
    }
    let e = e_opt.expect("fallback");
    let diag = diag_opt.expect("fallback");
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
#[lean_obj::lean_export("Lean.Meta.Grind.mkENode", boxed, red_arg(x0, x1, x2, x3 borrowed, x5 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.setENode", boxed, red_arg(x0, x1, x2 borrowed, void), red_arg_boxed)]
pub fn set_enode(g: &mut GoalM<'_>, e: Expr, n: ENode) -> Res<()> {
    let addr = e.as_obj().addr();
    let mut dropped = None;
    if crate::grind::egraph_store::with_egraph_mut(g, |eg| {
        if let Some(id) = eg.core.find(addr) {
            dropped = Some(eg.overwrite_from_enode(id, &n));
        }
    })
    .is_some()
    {
        drop(dropped);
        return Ok(());
    }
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
#[lean_obj::lean_export("Lean.Meta.Grind.hasType", boxed)]
pub fn has_type(m: &mut MetaM<'_>, t: Expr, alpha: Expr) -> Res<bool> {
    let ty = infer_type(m, t)?;
    is_def_eq_d(m, ty, alpha)
}

/// `isCongrRoot e`.
pub fn is_congr_root(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    if let Some(opt) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        eg.core
            .find(e.as_obj().addr())
            .map(|id| eg.core.is_congr_root(id))
    }) {
        return match opt {
            Some(b) => Ok(b),
            None => throw_non_internalized(meta(g), e),
        };
    }
    let n = get_enode(g, e)?;
    Ok(n.self_().ptr_eq(n.congr()))
}

/// `getCongrRoot e`.
pub fn get_congr_root(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    if let Some(opt) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        eg.core.find(e.as_obj().addr()).map(|id| {
            let r = eg.core.get_congr_root(id);
            eg.exprs[r.0 as usize].clone()
        })
    }) {
        return match opt {
            Some(r) => Ok(r),
            None => throw_non_internalized(meta(g), e),
        };
    }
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
#[lean_obj::lean_export("Lean.Meta.Grind.isInconsistent", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn is_inconsistent(g: &mut GoalM<'_>) -> Res<bool> {
    Ok(g.with_state(|goal| goal.to_goal_state().inconsistent()))
}

/// `mkEqHEqProof a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEqHEqProof", boxed)]
pub fn mk_eq_heq_proof(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<Expr> {
    if has_same_type(meta(g), a.clone(), b.clone())? {
        return crate::grind::proof::mk_eq_proof(g, a, b);
    }
    crate::grind::proof::mk_heq_proof(g, a, b)
}

/// `mkEqTrueProof a`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEqTrueProof", boxed)]
pub fn mk_eq_true_proof(g: &mut GoalM<'_>, a: Expr) -> Res<Expr> {
    let t = crate::sym::sym_m::get_true_expr(sym(g))?;
    crate::grind::proof::mk_eq_proof(g, a, t)
}

/// `mkEqFalseProof a`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEqFalseProof", boxed)]
pub fn mk_eq_false_proof(g: &mut GoalM<'_>, a: Expr) -> Res<Expr> {
    let f = crate::sym::sym_m::get_false_expr(sym(g))?;
    crate::grind::proof::mk_eq_proof(g, a, f)
}

/// `mkEqBoolTrueProof a`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEqBoolTrueProof", boxed)]
pub fn mk_eq_bool_true_proof(g: &mut GoalM<'_>, a: Expr) -> Res<Expr> {
    let t = crate::sym::sym_m::get_bool_true_expr(sym(g))?;
    crate::grind::proof::mk_eq_proof(g, a, t)
}

/// `mkEqBoolFalseProof a`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEqBoolFalseProof", boxed)]
pub fn mk_eq_bool_false_proof(g: &mut GoalM<'_>, a: Expr) -> Res<Expr> {
    let f = crate::sym::sym_m::get_bool_false_expr(sym(g))?;
    crate::grind::proof::mk_eq_proof(g, a, f)
}

/// `markAsInconsistent`.
#[lean_obj::lean_export("Lean.Meta.Grind.markAsInconsistent", boxed, red_arg(x0 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn mark_as_inconsistent(g: &mut GoalM<'_>) -> Res<()> {
    if is_inconsistent(g)? {
        return Ok(());
    }
    if crate::grind::handles::is_tracing_enabled(g, CLS_GRIND.get()) {
        let goal = get_goal(g);
        let tag = crate::meta::tactic_util::exports::get_tag(meta(g), goal.mvar_id().clone())?;
        trace(g, CLS_GRIND.get(), |_| {
            Ok(m!("closed `", crate::core::rt::message::of_name(&tag), "`"))
        })?;
    }
    modify_goal_state(g, |gs| gs.update(|s| s.with_inconsistent(true)));
    Ok(())
}

/// `getExprs`.
#[lean_obj::lean_export("Lean.Meta.Grind.getExprs", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_exprs(g: &mut GoalM<'_>) -> Res<PersistentArray<Expr>> {
    if let Some(exprs) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| eg.exprs.clone())
    {
        let mut pa = PersistentArray::<Expr>::empty();
        for e in exprs {
            pa = pa.push(e);
        }
        return Ok(pa);
    }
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
#[lean_obj::lean_export("Lean.Meta.Grind.pushEqHEq", boxed, red_arg(x0, x1, x2, x3 borrowed, x5 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn push_eq_heq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr) -> Res<()> {
    // v4.37: `hasSameTypeI` (solvers only receive equalities whose types pass it).
    let heq = !crate::grind::goal_types::has_same_type_i(g, &lhs, &rhs)?;
    push_eq_core(g, lhs, rhs, proof, heq)
}

/// `pushEq lhs rhs proof`.
#[lean_obj::lean_export("Lean.Meta.Grind.pushEq", boxed, red_arg(x0, x1, x2, x3 borrowed, x5 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.pushHEq", boxed, red_arg(x0, x1, x2, x3 borrowed, x5 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn push_heq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr) -> Res<()> {
    push_eq_core(g, lhs, rhs, proof, true)
}

/// `Goal.hasSameRoot g a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.hasSameRoot", boxed)]
pub fn goal_has_same_root(goal: &Goal, a: &Expr, b: &Expr) -> bool {
    if let Some(res) = crate::grind::egraph_store::goal_has_same_root(goal, a, b) {
        return res;
    }
    crate::grind::congr::has_same_root(goal.to_goal_state().enode_map(), a, b)
}

/// `Goal.isCongruent g a b`.
pub fn goal_is_congruent(goal: &Goal, a: &Expr, b: &Expr) -> bool {
    if let Some(res) = crate::grind::egraph_store::goal_is_congruent(goal, a, b) {
        return res;
    }
    crate::grind::congr::is_congruent(goal.to_goal_state().enode_map(), a, b)
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `getENode`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getENode", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_get_enode(g: &mut GoalM<'_>, e: Expr) -> Res<ENode> {
    get_enode(g, &e)
}
/// `isEqTrue`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.isEqTrue", boxed, red_arg(x0, x1 borrowed, x5 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_is_eq_true(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    is_eq_true(g, &e)
}
/// `isEqFalse`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.isEqFalse", boxed, red_arg(x0, x1 borrowed, x5 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_is_eq_false(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    is_eq_false(g, &e)
}
/// `isEqBoolTrue`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.isEqBoolTrue", boxed, red_arg(x0, x1 borrowed, x5 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_is_eq_bool_true(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    is_eq_bool_true(g, &e)
}
/// `isEqBoolFalse`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.isEqBoolFalse", boxed, red_arg(x0, x1 borrowed, x5 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_is_eq_bool_false(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    is_eq_bool_false(g, &e)
}
/// `getRoot`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getRoot", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_get_root(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    get_root(g, &e)
}
/// `getRootENode`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getRootENode", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_get_root_enode(g: &mut GoalM<'_>, e: Expr) -> Res<ENode> {
    get_root_enode(g, &e)
}
/// `useFunCC`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.useFunCC", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_use_fun_cc(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    use_fun_cc(g, &e)
}
/// `getNext`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getNext", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_get_next(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    get_next(g, &e)
}
/// `registerParent`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.registerParent", boxed, red_arg(x0, x1, x2 borrowed, void), red_arg_boxed)]
pub fn entry_register_parent(g: &mut GoalM<'_>, parent: Expr, child: Expr) -> Res<()> {
    register_parent(g, parent, &child)
}
/// `copyParentsTo`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.copyParentsTo", boxed)]
pub fn entry_copy_parents_to(g: &mut GoalM<'_>, parents: &ParentSet, root: Expr) -> Res<()> {
    copy_parents_to(g, parents, &root)
}
/// `isCongrRoot`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.isCongrRoot", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_is_congr_root(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    is_congr_root(g, &e)
}
/// `getCongrRoot`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getCongrRoot", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_get_congr_root(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    get_congr_root(g, &e)
}
/// `Goal.isCongruent`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.isCongruent", boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.traverseEqc", boxed)]
pub fn entry_traverse_eqc(g: &mut GoalM<'_>, e: Expr, f: lean_obj::Obj) -> Res<()> {
    let f = &f;
    let e = &e;
    traverse_eqc(g, e, f)
}

/// `findEqc`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.findEqc", boxed)]
pub fn entry_find_eqc(g: &mut GoalM<'_>, e: Expr, f: lean_obj::Obj) -> Res<bool> {
    let f = &f;
    let e = &e;
    find_eqc(g, e, f)
}

/// `forEachENode`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.forEachENode", boxed)]
pub fn entry_for_each_enode(g: &mut GoalM<'_>, f: lean_obj::Obj) -> Res<()> {
    let f = &f;
    for_each_enode(g, f)
}

/// `filterENodes`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.filterENodes", boxed)]
pub fn entry_filter_enodes(g: &mut GoalM<'_>, p: lean_obj::Obj) -> Res<lean_obj::LArray<ENode>> {
    let p = &p;
    Ok(lean_obj::LArray::from_vec(filter_enodes(g, p)?))
}

/// `forEachEqcRoot`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.forEachEqcRoot", boxed)]
pub fn entry_for_each_eqc_root(g: &mut GoalM<'_>, f: lean_obj::Obj) -> Res<()> {
    let f = &f;
    for_each_eqc_root(g, f)
}

/// `foldEqc e init f` (`Types.lean`): `f` folded over `e`'s equivalence class, starting at `e`.
#[lean_obj::lean_export("Lean.Meta.Grind.foldEqc", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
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
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
    let r = m.inner_mut().ref_();
    let msg = crate::m!(
        "internal `grind` error, term has not been internalized",
        crate::core::rt::message::indent_expr(e)
    );
    let msg = m.add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `throwNonInternalizedExpr`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.throwNonInternalizedExpr", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn entry_throw_non_internalized_expr(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
) -> Res<lean_obj::Obj> {
    throw_non_internalized_expr(m, &e)
}

/// `instance : Inhabited (GoalM σ) where default := throwError "<GoalM action default value>"`,
/// the `_redArg` form: the default action, a closure of the monad's arguments throwing at the
/// current reference with the full message context.
#[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedGoalM._redArg", world, boxed)]
pub fn inst_inhabited_goal_m_red_arg() -> lean_obj::Obj {
    lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::GoalFamily>(0, |g, _| {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(
            lean_obj::LString::new("<GoalM action default value>"),
        );
        throw_error::<lean_obj::Obj>(g, msg).map_err(lean_obj::Value::into_obj)
    })
    .into_obj()
}

/// `instInhabitedGoalM`, its erased `σ` dropped.
#[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedGoalM", erased = [0])]
pub fn inst_inhabited_goal_m() -> lean_obj::Obj {
    inst_inhabited_goal_m_red_arg()
}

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
