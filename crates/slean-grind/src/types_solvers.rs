//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, the solver framework's
//! dispatch: the registered solver extensions (`solverExtensionsRef`) called on internalization
//! (`Solvers.internalize`), on equalities and disequalities (`Solvers.newEq`,
//! `Solvers.newDiseq`, `Solvers.propagateDiseqs`, `propagateDiseqOf`) and for checks
//! (`Solvers.check?`, `Solvers.check`, `Solvers.mbtc`, `Solvers.checkInvariants`); the merge of two
//! classes' solver terms (`Solvers.mergeTerms`, `PendingSolverPropagations.propagate`); and
//! `forEachDiseq`. The solver terms themselves (`markTerm`, `getTerm`, `hasTermAtRoot`) are in
//! `solver_ext`.
//!
//! Safe code over lean-types handles; the extensions' methods are Lean closures, called in
//! `GoalM`. Entries from export!.

use crate::goal_types::{
    get_parents, get_root_enode, has_same_type, is_eq_false, is_eqv, is_inconsistent, set_enode,
};
use crate::handles::{Res, meta};
use lean_calls::lean::meta::tactic::grind::types::SOLVER_EXTENSIONS_REF;
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::types::{
    ENode, ENodeApi, ParentSet, ParentSetApi, PendingSolverPropagations,
    PendingSolverPropagationsApi, PendingSolverPropagationsData, PendingSolverPropagationsDataApi,
    PendingSolverPropagationsDataView, SolverExtension, SolverExtensionApi, SolverTerms,
    SolverTermsApi, SolverTermsView,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_sym::expr_match::safe::{app_of, spine};
use slean_sym::name;

name! {
    EQ = "Eq",
}

/// `solverExtensionsRef.get`.
fn extensions() -> LArray<SolverExtension<Obj>> {
    match LeanRef::<LArray<SolverExtension<Obj>>>::new(SOLVER_EXTENSIONS_REF.get().clone()) {
        Some(r) => r.get(),
        None => LArray::new(),
    }
}

/// `(← solverExtensionsRef.get)[id]!`.
fn extension(id: &Nat) -> SolverExtension<Obj> {
    let exts = extensions();
    let i = id.to_u64().map_or(usize::MAX, |v| v as usize);
    match exts.get(i) {
        Some(e) => e.clone(),
        None => {
            let none = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
            let _ = lean_calls::init::prelude::panic::<Obj>(
                &none,
                lean_obj::LString::new(
                    "PANIC at Array.get!Internal Init.GetElem:242:14: index out of bounds",
                ),
            );
            lean_calls::lean::meta::tactic::grind::types::inst_inhabited_solver_extension_default::<
                Obj,
            >()
        }
    }
}

fn call(g: &mut GoalM<'_>, f: &Obj, args: Vec<Obj>) -> Res<Obj> {
    Closure::cast_ref(f)
        .call(g, args)
        .map_err(Exception::from_obj)
}

fn call_bool(g: &mut GoalM<'_>, f: &Obj) -> Res<bool> {
    Ok(call(g, f, Vec::new())?.unbox() == Some(1))
}

/// `Solvers.internalize e parent?`: every solver's `internalize`.
pub fn solvers_internalize(g: &mut GoalM<'_>, e: Expr, parent: LOption<Expr>) -> Res<()> {
    for ext in extensions().iter() {
        call(
            g,
            ext.internalize(),
            vec![e.clone().into_obj(), parent.clone().into_obj()],
        )?;
    }
    Ok(())
}

/// `Solvers.checkInvariants`.
pub fn solvers_check_invariants(g: &mut GoalM<'_>) -> Res<()> {
    for ext in extensions().iter() {
        call(g, ext.check_inv(), Vec::new())?;
    }
    Ok(())
}

/// `Solvers.check?`: the solvers that made progress (the to-do queue processed after them).
pub fn solvers_check_q(g: &mut GoalM<'_>) -> Res<LOption<LArray<Nat>>> {
    let mut result: Vec<Nat> = Vec::new();
    for ext in extensions().iter() {
        if is_inconsistent(g)? {
            return Ok(LOption::some(LArray::from_vec(result)));
        }
        if call_bool(g, ext.check())? {
            result.push(ext.id().clone());
        }
    }
    if !result.is_empty() {
        crate::core::process_to_do(g)?;
        Ok(LOption::some(LArray::from_vec(result)))
    } else {
        Ok(LOption::none())
    }
}

/// `Solvers.check`.
pub fn solvers_check(g: &mut GoalM<'_>) -> Res<bool> {
    Ok(solvers_check_q(g)?.get().is_some())
}

/// `Solvers.mbtc`: every solver's model-based theory combination.
pub fn solvers_mbtc(g: &mut GoalM<'_>) -> Res<bool> {
    let mut result = false;
    for ext in extensions().iter() {
        if call_bool(g, ext.mbtc())? {
            result = true;
        }
    }
    Ok(result)
}

fn solver_terms(n: &ENode) -> SolverTerms {
    n.s_terms().clone()
}

/// `Solvers.propagateDiseqs lhs rhs`: the disequality sent to the solvers of both classes.
pub fn solvers_propagate_diseqs(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr) -> Res<()> {
    let mut l = solver_terms(&get_root_enode(g, &lhs)?);
    let mut r = solver_terms(&get_root_enode(g, &rhs)?);
    loop {
        let (
            SolverTermsView::Next {
                solver_id: id1,
                e: lt,
                rest: lrest,
            },
            SolverTermsView::Next {
                solver_id: id2,
                e: rt,
                rest: rrest,
            },
        ) = (l.view(), r.view())
        else {
            return Ok(());
        };
        let (id1, lt, lrest, id2, rt, rrest) = (
            id1.clone(),
            lt.clone(),
            lrest.clone(),
            id2.clone(),
            rt.clone(),
            rrest.clone(),
        );
        if id1 == id2 {
            let ext = extension(&id1);
            call(g, ext.new_diseq(), vec![lt.into_obj(), rt.into_obj()])?;
            l = lrest;
            r = rrest;
        } else if id1 < id2 {
            l = lrest;
        } else {
            r = rrest;
        }
    }
}

/// `propagateDiseqOf id lhs rhs` (private).
pub fn propagate_diseq_of(g: &mut GoalM<'_>, id: &Nat, lhs: &Expr, rhs: &Expr) -> Res<()> {
    crate::solver_ext::with_solver_terms_of(g, id, lhs, rhs, |g, a, b| {
        let ext = extension(id);
        call(g, ext.new_diseq(), vec![a.into_obj(), b.into_obj()]).map(|_| ())
    })
}

/// `Solvers.newEq solverId lhs rhs`.
pub fn solvers_new_eq(g: &mut GoalM<'_>, solver_id: &Nat, lhs: Expr, rhs: Expr) -> Res<()> {
    let ext = extension(solver_id);
    call(g, ext.new_eq(), vec![lhs.into_obj(), rhs.into_obj()]).map(|_| ())
}

/// `Solvers.newDiseq solverId lhs rhs`.
pub fn solvers_new_diseq(g: &mut GoalM<'_>, solver_id: &Nat, lhs: Expr, rhs: Expr) -> Res<()> {
    let ext = extension(solver_id);
    call(g, ext.new_diseq(), vec![lhs.into_obj(), rhs.into_obj()]).map(|_| ())
}

/// `forEachDiseq parents k`: `k b c` for each parent `b = c` known false (stopping at a
/// contradiction: `b` and `c` in one class).
pub fn for_each_diseq(
    g: &mut GoalM<'_>,
    parents: &ParentSet,
    mut k: impl FnMut(&mut GoalM<'_>, &Expr, &Expr) -> Res<()>,
) -> Res<()> {
    let ps: Vec<Expr> = parents.parents().iter().cloned().collect();
    for parent in ps.iter() {
        let (h, a) = spine(parent);
        let Some([_, b, c]) = app_of(&h, &a, EQ.get(), 3) else {
            continue;
        };
        let (b, c) = (b.clone(), c.clone());
        if is_eq_false(g, parent)? {
            if is_eqv(g, &b, &c)? {
                return Ok(());
            }
            k(g, &b, &c)?;
        }
    }
    Ok(())
}

/// `Solvers.mergeTerms.toPendingDiseqs sTerms ps`.
fn to_pending_diseqs(s_terms: &SolverTerms, ps: &ParentSet) -> PendingSolverPropagationsData {
    let ids: Vec<Nat> = {
        let mut v = Vec::new();
        let mut s = s_terms.clone();
        while let SolverTermsView::Next {
            solver_id, rest, ..
        } = s.view()
        {
            v.push(solver_id.clone());
            let rest = rest.clone();
            s = rest;
        }
        v
    };
    ids.into_iter()
        .rev()
        .fold(PendingSolverPropagationsData::nil(), |acc, id| {
            PendingSolverPropagationsData::diseqs(id, ps.clone(), acc)
        })
}

/// `Solvers.mergeTerms rhsRoot lhsRoot`: the solver terms of the merged class (stored on
/// `rhsRoot`), and the propagations the merge owes the solvers.
pub fn solvers_merge_terms(
    g: &mut GoalM<'_>,
    rhs_root: &ENode,
    lhs_root: &ENode,
) -> Res<PendingSolverPropagations> {
    fn go(
        g: &mut GoalM<'_>,
        rhs_root: &ENode,
        lhs_root: &ENode,
        rhs_terms: &SolverTerms,
        lhs_terms: &SolverTerms,
    ) -> Res<(SolverTerms, PendingSolverPropagationsData)> {
        match (rhs_terms.view(), lhs_terms.view()) {
            (SolverTermsView::Nil, SolverTermsView::Nil) => {
                Ok((SolverTerms::nil(), PendingSolverPropagationsData::nil()))
            }
            (SolverTermsView::Nil, SolverTermsView::Next { .. }) => {
                let ps = get_parents(g, rhs_root.self_())?;
                Ok((lhs_terms.clone(), to_pending_diseqs(lhs_terms, &ps)))
            }
            (SolverTermsView::Next { .. }, SolverTermsView::Nil) => {
                let ps = get_parents(g, lhs_root.self_())?;
                Ok((rhs_terms.clone(), to_pending_diseqs(rhs_terms, &ps)))
            }
            (
                SolverTermsView::Next {
                    solver_id: id1,
                    e: rhs,
                    rest: rrest,
                },
                SolverTermsView::Next {
                    solver_id: id2,
                    e: lhs,
                    rest: lrest,
                },
            ) => {
                let (id1, rhs, rrest, id2, lhs, lrest) = (
                    id1.clone(),
                    rhs.clone(),
                    rrest.clone(),
                    id2.clone(),
                    lhs.clone(),
                    lrest.clone(),
                );
                if id1 == id2 {
                    let (s, p) = go(g, rhs_root, lhs_root, &rrest, &lrest)?;
                    Ok((
                        SolverTerms::next(id1.clone(), rhs.clone(), s),
                        PendingSolverPropagationsData::eq(id1, lhs, rhs, p),
                    ))
                } else if id1 < id2 {
                    let (s, p) = go(g, rhs_root, lhs_root, &rrest, lhs_terms)?;
                    let ps = get_parents(g, lhs_root.self_())?;
                    Ok((
                        SolverTerms::next(id1.clone(), rhs, s),
                        PendingSolverPropagationsData::diseqs(id1, ps, p),
                    ))
                } else {
                    let (s, p) = go(g, rhs_root, lhs_root, rhs_terms, &lrest)?;
                    let ps = get_parents(g, rhs_root.self_())?;
                    Ok((
                        SolverTerms::next(id2.clone(), lhs, s),
                        PendingSolverPropagationsData::diseqs(id2, ps, p),
                    ))
                }
            }
            _ => Ok((SolverTerms::nil(), PendingSolverPropagationsData::nil())),
        }
    }
    let (s_terms, data) = go(
        g,
        rhs_root,
        lhs_root,
        rhs_root.s_terms(),
        lhs_root.s_terms(),
    )?;
    if !matches!(s_terms.view(), SolverTermsView::Nil) {
        let self_e = rhs_root.self_().clone();
        let n = crate::goal_types::get_enode(g, &self_e)?;
        set_enode(g, self_e, n.with_s_terms(s_terms))?;
    }
    Ok(PendingSolverPropagations::mk(data))
}

/// `PendingSolverPropagations.propagate p`.
pub fn pending_solver_propagations_propagate(
    g: &mut GoalM<'_>,
    p: PendingSolverPropagations,
) -> Res<()> {
    let mut d = p.data().clone();
    loop {
        match d.view() {
            PendingSolverPropagationsDataView::Eq {
                solver_id,
                lhs,
                rhs,
                rest,
            } => {
                let (solver_id, lhs, rhs, rest) =
                    (solver_id.clone(), lhs.clone(), rhs.clone(), rest.clone());
                let root = get_root_enode(g, &lhs)?;
                let ok = !root.heq_proofs() || has_same_type(meta(g), lhs.clone(), rhs.clone())?;
                if ok {
                    let ext = extension(&solver_id);
                    call(g, ext.new_eq(), vec![lhs.into_obj(), rhs.into_obj()])?;
                }
                d = rest;
            }
            PendingSolverPropagationsDataView::Diseqs {
                solver_id,
                ps,
                rest,
            } => {
                let (solver_id, ps, rest) = (solver_id.clone(), ps.clone(), rest.clone());
                for_each_diseq(g, &ps, |g, b, c| propagate_diseq_of(g, &solver_id, b, c))?;
                d = rest;
            }
            _ => return Ok(()),
        }
    }
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `Solvers.propagateDiseqs`'s C entry signature.
pub fn entry_solvers_propagate_diseqs(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr) -> Res<()> {
    solvers_propagate_diseqs(g, lhs, rhs)
}

#[allow(dead_code)]
fn _unused(_: List<Expr>, _: ENode) {}

/// `Solvers.mergeTerms`'s C entry signature.
pub fn entry_solvers_merge_terms(
    g: &mut GoalM<'_>,
    rhs_root: ENode,
    lhs_root: ENode,
) -> Res<PendingSolverPropagations> {
    solvers_merge_terms(g, &rhs_root, &lhs_root)
}

/// `propagateDiseqOf`'s C entry signature.
pub fn entry_propagate_diseq_of(g: &mut GoalM<'_>, id: Nat, lhs: Expr, rhs: Expr) -> Res<()> {
    propagate_diseq_of(g, &id, &lhs, &rhs)
}

/// `forEachDiseq`'s C entry signature (`k` a Lean closure in `GoalM`).
pub fn entry_for_each_diseq(g: &mut GoalM<'_>, parents: &ParentSet, k: lean_obj::Obj) -> Res<()> {
    let k = &k;
    for_each_diseq(g, parents, |g, b, c| {
        lean_obj::closure::Closure::cast_ref(k)
            .call(g, vec![b.clone().into_obj(), c.clone().into_obj()])
            .map(|_| ())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

lean_obj::import! {
    /// `Action.andAlso x y`.
    pap fn and_also(x: Obj, y: Obj) -> Closure = "l_Lean_Meta_Grind_Action_andAlso___boxed" / 15;
    /// `Action.notApplicable`.
    pap fn not_applicable() -> Closure = "l_Lean_Meta_Grind_Action_notApplicable___boxed" / 13;
    /// `Solvers.mkActionCore.go exts i acc`.
    pap fn mk_action_core_go(exts: Obj, i: Obj, acc: Obj) -> Closure = "l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_Solvers_mkActionCore_go___boxed" / 16;
}

/// `Solvers.mkActionCore.go exts i acc` (an action): `acc.andAlso exts[i].action`, then the next
/// extension's, up to the last; the combined action runs on the goal.
pub fn entry_mk_action_core_go(
    m: &mut lean_types::monad::GrindM<'_>,
    exts: &LArray<SolverExtension<Obj>>,
    i: Nat,
    acc: Obj,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
    kna: Obj,
    kp: Obj,
) -> Res<lean_types::lean::meta::tactic::grind::types::ActionResult> {
    let mut acc = acc;
    let mut i = i.to_u64().map_or(usize::MAX, |v| v as usize);
    while let Some(ext) = exts.get(i) {
        acc = and_also(acc, ext.action().clone()).into_obj();
        i += 1;
    }
    let r = Closure::cast_ref(&acc)
        .call(m, vec![goal.into_obj(), kna, kp])
        .map_err(Exception::from_obj)?;
    Ok(lean_types::lean::meta::tactic::grind::types::ActionResult::from_obj(r))
}

/// `Solvers.mkActionCore`: the registered solvers' actions combined by `Action.andAlso`
/// (`Action.notApplicable` without solvers).
pub fn mk_action_core() -> Result<Obj, lean_types::init::system::io_error::Error> {
    let exts = extensions();
    match exts.get(0) {
        None => Ok(not_applicable().into_obj()),
        Some(e) => {
            let action = e.action().clone();
            Ok(
                mk_action_core_go(exts.clone().into_obj(), Nat::small(1).into_obj(), action)
                    .into_obj(),
            )
        }
    }
}

/// `Solvers.mkInitialStates` (tactic-meta track): each registered solver's initial state, its
/// `mkInitial : IO SolverExtensionState` run in order.
pub fn solvers_mk_initial_states() -> Result<LArray<Obj>, lean_types::init::system::io_error::Error>
{
    let mut out = Vec::new();
    for ext in extensions().iter() {
        // An `IO` action is a closure over the world, returning an `EST.Out` cell.
        let r = lean_obj::closure::decode_est_out(
            Closure::cast_ref(ext.mk_initial()).apply1(Obj::boxed(0)),
        );
        match r {
            Ok(s) => out.push(s),
            Err(e) => return Err(lean_types::init::system::io_error::Error::from_obj(e)),
        }
    }
    Ok(LArray::from_vec(out))
}
