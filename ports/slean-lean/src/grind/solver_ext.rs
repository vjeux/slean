//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, the solver terms of
//! E-classes: `SolverExtension.markTerm` (a solver's representative recorded at the root, with the
//! equalities and disequalities it implies queued), `getTerm`, `hasTermAtRoot`, and the
//! disequality walk `forEachDiseq` behind it.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::goal_types::{
    get_parents, get_root_enode, has_same_type, is_eq_false, is_eqv, set_enode,
};
use crate::grind::handles::{Res, meta};
use lean_obj::Nat;
use lean_types::Option as LOption;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::types::{
    ENode, ParentSet, SolverExtension, SolverTerms, SolverTermsView,
};

use lean_types::lean::meta::tactic::grind::types::ToProcessElement;

use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_types::monad::GoalM;
use lean_types::prelude::*;

name! {
    EQ = "Eq",
}

fn push_to_process(g: &mut GoalM<'_>, el: ToProcessElement) {
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        gsm.modify_field(
            crate::grind::goal_types::gs_field::TO_PROCESS,
            |s: &lean_types::lean::meta::tactic::grind::types::GoalState| {
                lean_obj::Value::as_obj(s.to_process())
            },
            |tp| {
                let tp = <lean_obj::LArray<ToProcessElement> as lean_obj::Value>::from_obj(tp);
                lean_obj::Value::into_obj(tp.push(el))
            },
        )
    });
}

/// `withSolverTermsOf id lhs rhs k` (private): `k` on the solver's terms of the two classes.
pub(crate) fn with_solver_terms_of(
    g: &mut GoalM<'_>,
    id: &Nat,
    lhs: &Expr,
    rhs: &Expr,
    k: impl FnOnce(&mut GoalM<'_>, Expr, Expr) -> Res<()>,
) -> Res<()> {
    // `visitLhs`
    let mut terms = get_root_enode(g, lhs)?.s_terms().clone();
    let lhs_term = loop {
        match terms.view() {
            SolverTermsView::Next { solver_id, e, rest } => {
                if solver_id == id {
                    break e.clone();
                }
                if id < solver_id {
                    return Ok(());
                }
                let r = rest.clone();
                terms = r;
            }
            _ => return Ok(()),
        }
    };
    // `visitRhs`
    let mut terms = get_root_enode(g, rhs)?.s_terms().clone();
    loop {
        match terms.view() {
            SolverTermsView::Next { solver_id, e, rest } => {
                if solver_id == id {
                    let e = e.clone();
                    return k(g, lhs_term, e);
                }
                if id < solver_id {
                    return Ok(());
                }
                let r = rest.clone();
                terms = r;
            }
            _ => return Ok(()),
        }
    }
}

/// `pushSolverDiseqOf id lhs rhs` (private): the solver's disequality queued.
#[allow(unreachable_code)]
pub fn push_solver_diseq_of(g: &mut GoalM<'_>, id: &Nat, lhs: &Expr, rhs: &Expr) -> Res<()> {
    // spec 036 FR4: v4.37 reworked this function (solvers_v437).

    let id2 = id.clone();
    with_solver_terms_of(g, id, lhs, rhs, move |g, l, r| {
        push_to_process(g, ToProcessElement::solver_diseq(id2, l, r));
        Ok(())
    })
}

/// `forEachDiseq parents k`, specialized to `pushSolverDiseqOf id`: each parent `b = c` known
/// false, until one whose sides are already equal.
fn for_each_diseq_push(g: &mut GoalM<'_>, parents: &ParentSet, id: &Nat) -> Res<()> {
    let elems: Vec<Expr> = parents.parents().iter().cloned().collect();
    for parent in elems {
        let (head, args) = spine(&parent);
        let Some([_, b, c]) = app_of(&head, &args, EQ.get(), 3) else {
            continue;
        };
        let (b, c) = (b.clone(), c.clone());
        if is_eq_false(g, &parent)? {
            if is_eqv(g, &b, &c)? {
                return Ok(());
            }
            push_solver_diseq_of(g, id, &b, &c)?;
        }
    }
    Ok(())
}

/// `SolverExtension.markTerm.go`: the solver's term inserted in the id-sorted list, an
/// equality with the solver's existing term queued (unless heterogeneous); the list itself back
/// when unchanged.
fn mark_go(
    g: &mut GoalM<'_>,
    root: &ENode,
    id: &Nat,
    e: &Expr,
    s_terms: &SolverTerms,
) -> Res<SolverTerms> {
    match s_terms.view() {
        SolverTermsView::Next {
            solver_id,
            e: e2,
            rest,
        } => {
            if solver_id == id {
                if !root.heq_proofs() || has_same_type(meta(g), e.clone(), e2.clone())? {
                    {
                        push_to_process(
                            g,
                            ToProcessElement::solver_eq(id.clone(), e.clone(), e2.clone()),
                        );
                    }
                }
                return Ok(s_terms.clone());
            }
            if id < solver_id {
                return Ok(SolverTerms::next(id.clone(), e.clone(), s_terms.clone()));
            }
            let (sid, e2, rest) = (solver_id.clone(), e2.clone(), rest.clone());
            let new_rest = mark_go(g, root, id, e, &rest)?;
            if new_rest.ptr_eq(&rest) {
                return Ok(s_terms.clone());
            }
            Ok(SolverTerms::next(sid, e2, new_rest))
        }
        _ => Ok(SolverTerms::next(id.clone(), e.clone(), SolverTerms::nil())),
    }
}

/// `SolverExtension.markTerm ext e`.
#[allow(unreachable_code)]
pub fn solver_extension_mark_term(
    g: &mut GoalM<'_>,
    ext: &SolverExtension<lean_obj::Obj>,
    e: Expr,
) -> Res<()> {
    // spec 036 FR4: v4.37 reworked this function (solvers_v437).

    let root = get_root_enode(g, &e)?;
    let id = ext.id().clone();
    let new_terms = mark_go(g, &root, &id, &e, root.s_terms())?;
    if new_terms.ptr_eq(root.s_terms()) {
        return Ok(());
    }
    let self_ = root.self_().clone();
    set_enode(g, self_.clone(), root.clone().with_s_terms(new_terms))?;
    let parents = get_parents(g, &self_)?;
    for_each_diseq_push(g, &parents, &id)
}

/// `SolverExtension.getTerm ext e`.
#[lean_obj::lean_export("Lean.Meta.Grind.SolverExtension.getTerm", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn solver_extension_get_term(ext: &SolverExtension<lean_obj::Obj>, e: &ENode) -> LOption<Expr> {
    let id = ext.id();
    let mut t = e.s_terms();
    loop {
        match t.view() {
            SolverTermsView::Next { solver_id, e, rest } => {
                if solver_id == id {
                    return LOption::some(e.clone());
                }
                t = rest;
            }
            _ => return LOption::none(),
        }
    }
}

/// `SolverExtension.hasTermAtRoot ext e`.
pub fn solver_extension_has_term_at_root(
    g: &mut GoalM<'_>,
    ext: &SolverExtension<lean_obj::Obj>,
    e: &Expr,
) -> Res<bool> {
    let id = ext.id();
    let terms = if let Some(opt) = crate::grind::egraph_store::root_solver_terms(g, e) {
        match opt {
            Some((_, t)) => t,
            None => get_root_enode(g, e)?.s_terms().clone(),
        }
    } else {
        get_root_enode(g, e)?.s_terms().clone()
    };
    let mut t = &terms;
    loop {
        match t.view() {
            SolverTermsView::Next {
                solver_id, rest, ..
            } => {
                if solver_id == id {
                    return Ok(true);
                }
                t = rest;
            }
            _ => return Ok(false),
        }
    }
}

/// `isSameSolverTerms a b`: pointer equality.
#[lean_obj::lean_export("Lean.Meta.Grind.isSameSolverTerms", boxed)]
pub fn is_same_solver_terms(a: &SolverTerms, b: &SolverTerms) -> bool {
    a.ptr_eq(b)
}

/// `SolverExtension.markTerm`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.SolverExtension.markTerm", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_mark_term(g: &mut GoalM<'_>, ext: SolverExtension<lean_obj::Obj>, e: Expr) -> Res<()> {
    // `solver_extension_mark_term` dispatches to v4.37's port (`if_ge_4_37!`).
    solver_extension_mark_term(g, &ext, e)
}

/// `SolverExtension.hasTermAtRoot`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.SolverExtension.hasTermAtRoot", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_has_term_at_root(
    g: &mut GoalM<'_>,
    ext: &SolverExtension<lean_obj::Obj>,
    e: Expr,
) -> Res<bool> {
    solver_extension_has_term_at_root(g, ext, &e)
}

/// `pushSolverDiseqOf`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.pushSolverDiseqOf",
    boxed
)]
pub fn entry_push_solver_diseq_of(g: &mut GoalM<'_>, id: Nat, lhs: Expr, rhs: Expr) -> Res<()> {
    push_solver_diseq_of(g, &id, &lhs, &rhs)
}

/// `SolverExtension.getState ext` (`ext.getStateCore (← get)`): the solver's state in the goal.
#[lean_obj::lean_export("Lean.Meta.Grind.SolverExtension.getState", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn solver_extension_get_state(
    g: &mut GoalM<'_>,
    ext: &SolverExtension<lean_obj::Obj>,
) -> Res<lean_obj::Obj> {
    use lean_types::lean::meta::tactic::grind::types::{GoalApi, GoalStateApi, SolverExtensionApi};
    let id = ext.id().to_small();
    let s = g.with_state(|goal| id.and_then(|i| goal.to_goal_state().sstates().get(i).cloned()));
    match s {
        Some(s) => Ok(s),
        None => crate::grind::handles::panic_m(
            "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
        ),
    }
}

/// `SolverExtension.modifyState ext f` (`modifyStateImpl`): the solver's state in the goal updated
/// (`Array.modify`: unchanged out of range).
pub fn solver_extension_modify_state(
    g: &mut GoalM<'_>,
    ext: &SolverExtension<lean_obj::Obj>,
    f: impl FnOnce(lean_obj::Obj) -> lean_obj::Obj,
) {
    use lean_types::lean::meta::tactic::grind::types::SolverExtensionApi;
    let i = ext.id().to_small().unwrap_or(usize::MAX);
    crate::grind::goal_types::modify_solver_state(g, i, f);
}

/// `SolverExtension.modifyStateImpl`'s C entry signature (`f` a Lean function).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.SolverExtension.modifyStateImpl", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, void), red_arg_boxed)]
pub fn entry_solver_extension_modify_state(
    g: &mut GoalM<'_>,
    ext: &SolverExtension<lean_obj::Obj>,
    f: lean_obj::Obj,
) -> Res<()> {
    use lean_obj::Value;
    solver_extension_modify_state(g, ext, move |s| {
        lean_obj::closure::Closure::cast_ref(&f).apply1(s)
    });
    Ok(())
}

/// `Methods.toMethodsRef m` (`Types.lean`): the same object (`unsafeCast`).
#[lean_obj::lean_export("Lean.Meta.Grind.Methods.toMethodsRef", boxed)]
pub fn methods_to_methods_ref(
    m: &lean_types::lean::meta::tactic::grind::types::Methods,
) -> lean_obj::Obj {
    m.clone().into_obj()
}

/// `SolverExtension.getStateCoreImpl ext goal` (`IO`): `goal.sstates[ext.id]!` (out of range,
/// Lean's panic and the default state).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.SolverExtension.getStateCoreImpl", erased = [0], io, boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_solver_extension_get_state_core(
    ext: &SolverExtension<lean_obj::Obj>,
    goal: &lean_types::lean::meta::tactic::grind::types::Goal,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::meta::tactic::grind::types::{GoalApi, GoalStateApi, SolverExtensionApi};
    match ext
        .id()
        .to_small()
        .and_then(|i| goal.to_goal_state().sstates().get(i).cloned())
    {
        Some(s) => Ok(s),
        None => {
            // not a Lean exception: `panic_m`'s default, after its message.
            let _ = crate::grind::handles::panic_m::<()>(
                "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
            );
            Ok(lean_obj::Obj::boxed(0))
        }
    }
}
