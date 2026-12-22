//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, the solver framework's
//! dispatch: the registered solver extensions (`solverExtensionsRef`), the ones the configuration
//! enables (`Solvers.activeIds`, `Context.activeSolvers`), called on internalization
//! (`Solvers.internalize`), on equalities and disequalities (`Solvers.newEq`, `Solvers.newDiseq`,
//! `Solvers.propagateDiseqs`, `propagateDiseqOf`) and for checks (`Solvers.check?`,
//! `Solvers.check`, `Solvers.mbtc`, `Solvers.checkInvariants`); their actions combined
//! (`Solvers.mkActionCore`); the merge of two classes' solver terms, per type when the merged class
//! has heterogeneous equalities (`findSolverTerm?`, `SolverTerms.insert`, `Solvers.mergeTerms`,
//! `PendingSolverPropagations.propagate`); and `forEachDiseq`/`forEachDiseqOfType`. The solver
//! terms themselves (`markTerm`, `getTerm`, `hasTermAtRoot`) are in `solver_ext`.
//!
//! Safe code over lean-types handles; the extensions' methods are Lean closures, called in
//! `GoalM`. Entries from export!.

use crate::grind::goal_types::{
<<<<<<< branch
    get_parents, get_root_enode, has_same_type_i, is_eq_false, is_eqv, is_inconsistent, set_enode,
||||||| base
    get_parents, get_root_enode, has_same_type, is_eq_false, is_eqv, is_inconsistent, set_enode,
=======
    get_parents, get_root_enode, has_same_type, is_eq_false, is_eqv, is_inconsistent,
>>>>>>> main
};
use crate::grind::handles::Res;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::types::{
    ContextApi as _, ENode, ENodeApi, ParentSet, ParentSetApi, PendingSolverPropagations,
    PendingSolverPropagationsApi, PendingSolverPropagationsData, PendingSolverPropagationsDataApi,
    PendingSolverPropagationsDataView, SolverExtension, SolverExtensionApi, SolverTerms,
    SolverTermsApi, SolverTermsView,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;

name! {
    EQ = "Eq",
}

/// `solverExtensionsRef.get`.
fn extensions() -> LArray<SolverExtension<Obj>> {
    match LeanRef::<LArray<SolverExtension<Obj>>>::new(
        crate::lean_globals::lean::meta::tactic::grind::types::SOLVER_EXTENSIONS_REF
            .get()
            .clone(),
    ) {
        Some(r) => r.get(),
        None => LArray::new(),
    }
}

/// `exts[id]!`: out of range, Lean's panic and the default extension.
fn extension_of(exts: &LArray<SolverExtension<Obj>>, id: &Nat) -> SolverExtension<Obj> {
    let i = id.to_u64().map_or(usize::MAX, |v| v as usize);
    match exts.get(i) {
        Some(e) => e.clone(),
        None => {
            let none = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
            let _ = slean_init::core_data::init::prelude::panic(
                &none,
                lean_obj::LString::new("Error: index out of bounds"),
            );
            lean_obj::Value::from_obj(
                crate::grind::goal_types::derived::lean_meta_grind_inst_inhabited_solver_extension_default(),
            )
        }
    }
}

/// `(← solverExtensionsRef.get)[id]!`.
fn extension(id: &Nat) -> SolverExtension<Obj> {
    extension_of(&extensions(), id)
}

fn call(g: &mut GoalM<'_>, f: &Obj, args: Vec<Obj>) -> Res<Obj> {
    Closure::cast_ref(f)
        .call(g, args)
        .map_err(Exception::from_obj)
}

fn call_bool(g: &mut GoalM<'_>, f: &Obj) -> Res<bool> {
    Ok(call(g, f, Vec::new())?.unbox() == Some(1))
}

<<<<<<< branch
/// `(← readThe Context).activeSolvers`.
fn active_solvers(g: &GoalM<'_>) -> Vec<Nat> {
    crate::grind::handles::grind_ctx(g)
        .active_solvers()
        .iter()
        .cloned()
        .collect()
}

/// `Solvers.internalize e parent?`: the active solvers' `internalize`.
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.internalize", boxed)]
||||||| base
/// `Solvers.internalize e parent?`: every solver's `internalize`.
#[allow(unreachable_code)]
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.internalize", boxed)]
=======
/// `Solvers.internalize e parent?`: every solver's `internalize`.
#[allow(unreachable_code)]
>>>>>>> main
pub fn solvers_internalize(g: &mut GoalM<'_>, e: Expr, parent: LOption<Expr>) -> Res<()> {
    let exts = extensions();
    for id in active_solvers(g) {
        let ext = extension_of(&exts, &id);
        call(
            g,
            ext.internalize(),
            vec![e.clone().into_obj(), parent.clone().into_obj()],
        )?;
    }
    Ok(())
}

<<<<<<< branch
/// `Solvers.checkInvariants`: the active solvers' `checkInv`.
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.checkInvariants", boxed)]
||||||| base
/// `Solvers.checkInvariants`.
#[allow(unreachable_code)]
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.checkInvariants", boxed)]
=======
/// `Solvers.checkInvariants`.
#[allow(unreachable_code)]
>>>>>>> main
pub fn solvers_check_invariants(g: &mut GoalM<'_>) -> Res<()> {
    let exts = extensions();
    for id in active_solvers(g) {
        let ext = extension_of(&exts, &id);
        call(g, ext.check_inv(), Vec::new())?;
    }
    Ok(())
}

<<<<<<< branch
/// `Solvers.check?`: the active solvers that made progress (the to-do queue processed after them).
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.check?", boxed)]
||||||| base
/// `Solvers.check?`: the solvers that made progress (the to-do queue processed after them).
#[allow(unreachable_code)]
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.check?", boxed)]
=======
/// `Solvers.check?`: the solvers that made progress (the to-do queue processed after them).
#[allow(unreachable_code)]
>>>>>>> main
pub fn solvers_check_q(g: &mut GoalM<'_>) -> Res<LOption<LArray<Nat>>> {
    let exts = extensions();
    let mut result: Vec<Nat> = Vec::new();
    for id in active_solvers(g) {
        if is_inconsistent(g)? {
            return Ok(LOption::some(LArray::from_vec(result)));
        }
        let ext = extension_of(&exts, &id);
        if call_bool(g, ext.check())? {
            result.push(id);
        }
    }
    if !result.is_empty() {
        crate::grind::core::process_to_do(g)?;
        Ok(LOption::some(LArray::from_vec(result)))
    } else {
        Ok(LOption::none())
    }
}

<<<<<<< branch
/// `Solvers.mbtc`: the active solvers' model-based theory combination.
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.mbtc", boxed)]
||||||| base
/// `Solvers.check`.
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.check", boxed)]
pub fn solvers_check(g: &mut GoalM<'_>) -> Res<bool> {
    Ok(solvers_check_q(g)?.get().is_some())
}

/// `Solvers.mbtc`: every solver's model-based theory combination.
#[allow(unreachable_code)]
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.mbtc", boxed)]
=======
/// `Solvers.check`.
pub fn solvers_check(g: &mut GoalM<'_>) -> Res<bool> {
    Ok(solvers_check_q(g)?.get().is_some())
}

/// `Solvers.mbtc`: every solver's model-based theory combination.
#[allow(unreachable_code)]
>>>>>>> main
pub fn solvers_mbtc(g: &mut GoalM<'_>) -> Res<bool> {
    let exts = extensions();
    let mut result = false;
    for id in active_solvers(g) {
        let ext = extension_of(&exts, &id);
        if call_bool(g, ext.mbtc())? {
            result = true;
        }
    }
    Ok(result)
}

/// `Solvers.check`.
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.check", boxed)]
pub fn solvers_check(g: &mut GoalM<'_>) -> Res<bool> {
    Ok(solvers_check_q(g)?.get().is_some())
}

/// `findSolverTerm? id e checkType sTerms` (private): the representative of the solver `id` whose
/// type is `e`'s (the first one when `checkType` is false).
pub(crate) fn find_solver_term_q(
    g: &mut GoalM<'_>,
    id: &Nat,
    e: &Expr,
    check_type: bool,
    s_terms: &SolverTerms,
) -> Res<Option<Expr>> {
    let mut t = s_terms.clone();
    loop {
        let (sid, e2, rest) = match t.view() {
            SolverTermsView::Next {
                solver_id,
                e: e2,
                rest,
            } => (solver_id.clone(), e2.clone(), rest.clone()),
            _ => return Ok(None),
        };
        if *id == sid {
            if !check_type || has_same_type_i(g, e, &e2)? {
                return Ok(Some(e2));
            }
        } else if *id < sid {
            return Ok(None);
        }
        t = rest;
    }
}

/// `Solvers.propagateDiseqs lhs rhs`: the disequality sent to the solvers both classes have a
/// representative of (of the sides' types when a class has heterogeneous equalities).
pub fn solvers_propagate_diseqs(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr) -> Res<()> {
    let lhs_root = get_root_enode(g, &lhs)?;
    let rhs_root = get_root_enode(g, &rhs)?;
    let exts = extensions();
    if lhs_root.heq_proofs() || rhs_root.heq_proofs() {
        // `goHEq lhsRoot rhsRoot none lhsRoot.sTerms`
        let mut prev: Option<Nat> = None;
        let mut lhs_terms = lhs_root.s_terms().clone();
        loop {
            let (id, rest) = match lhs_terms.view() {
                SolverTermsView::Next {
                    solver_id, rest, ..
                } => (solver_id.clone(), rest.clone()),
                _ => return Ok(()),
            };
            if prev.as_ref() != Some(&id) {
                if let Some(lhs_term) =
                    find_solver_term_q(g, &id, &lhs, lhs_root.heq_proofs(), &lhs_terms)?
                    && let Some(rhs_term) =
                        find_solver_term_q(g, &id, &rhs, rhs_root.heq_proofs(), rhs_root.s_terms())?
                {
                    let ext = extension_of(&exts, &id);
                    call(
                        g,
                        ext.new_diseq(),
                        vec![lhs_term.into_obj(), rhs_term.into_obj()],
                    )?;
                }
            }
            prev = Some(id);
            lhs_terms = rest;
        }
    }
    // `go lhsRoot.sTerms rhsRoot.sTerms`
    let mut l = lhs_root.s_terms().clone();
    let mut r = rhs_root.s_terms().clone();
    loop {
        let (id1, lt, lrest, id2, rt, rrest) = match (l.view(), r.view()) {
            (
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
            ) => (
                id1.clone(),
                lt.clone(),
                lrest.clone(),
                id2.clone(),
                rt.clone(),
                rrest.clone(),
            ),
            _ => return Ok(()),
        };
        if id1 == id2 {
            let ext = extension_of(&exts, &id1);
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

/// `propagateDiseqOf id lhs rhs` (private): the solver's `newDiseq` on its terms of both classes.
pub fn propagate_diseq_of(g: &mut GoalM<'_>, id: &Nat, lhs: &Expr, rhs: &Expr) -> Res<()> {
    crate::grind::solver_ext::with_solver_terms_of(g, id, lhs, rhs, |g, a, b| {
        let ext = extension_of(&extensions(), id);
        call(g, ext.new_diseq(), vec![a.into_obj(), b.into_obj()]).map(drop)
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

/// `forEachDiseq parents k`: `k b c` for each parent `b = c` known false (stopping when `b` and `c`
/// are already in one class).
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

/// `forEachDiseqOfType parents e k` (private): `forEachDiseq` restricted to the disequalities
/// between terms of `e`'s type (`hasSameTypeI e lhs`).
pub(crate) fn for_each_diseq_of_type(
    g: &mut GoalM<'_>,
    parents: &ParentSet,
    e: &Expr,
    mut k: impl FnMut(&mut GoalM<'_>, &Expr, &Expr) -> Res<()>,
) -> Res<()> {
    for_each_diseq(g, parents, |g, lhs, rhs| {
        if has_same_type_i(g, e, lhs)? {
            k(g, lhs, rhs)?;
        }
        Ok(())
    })
}

/// `SolverTerms.insert sTerms id e` (private): `e` after the solver's existing representatives.
fn solver_terms_insert(s_terms: &SolverTerms, id: &Nat, e: &Expr) -> SolverTerms {
    match s_terms.view() {
        SolverTermsView::Next {
            solver_id,
            e: e2,
            rest,
        } => {
            if id < solver_id {
                SolverTerms::next(id.clone(), e.clone(), s_terms.clone())
            } else {
                SolverTerms::next(
                    solver_id.clone(),
                    e2.clone(),
                    solver_terms_insert(rest, id, e),
                )
            }
        }
        _ => SolverTerms::next(id.clone(), e.clone(), SolverTerms::nil()),
    }
}

/// `Solvers.mergeTerms.toPendingDiseqs sTerms ps`.
fn to_pending_diseqs(s_terms: &SolverTerms, ps: &ParentSet) -> PendingSolverPropagationsData {
    let mut ids = Vec::new();
    let mut s = s_terms.clone();
    while let SolverTermsView::Next {
        solver_id, rest, ..
    } = s.view()
    {
        ids.push(solver_id.clone());
        let rest = rest.clone();
        s = rest;
    }
    ids.into_iter()
        .rev()
        .fold(PendingSolverPropagationsData::nil(), |acc, id| {
            PendingSolverPropagationsData::diseqs(id, ps.clone(), acc)
        })
}

/// `Solvers.mergeTerms.go rhsTerms lhsTerms`.
fn merge_go(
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
                let (s, p) = merge_go(g, rhs_root, lhs_root, &rrest, &lrest)?;
                Ok((
                    SolverTerms::next(id1.clone(), rhs.clone(), s),
                    PendingSolverPropagationsData::eq(id1, lhs, rhs, p),
                ))
            } else if id1 < id2 {
                let (s, p) = merge_go(g, rhs_root, lhs_root, &rrest, lhs_terms)?;
                let ps = get_parents(g, lhs_root.self_())?;
                Ok((
                    SolverTerms::next(id1.clone(), rhs, s),
                    PendingSolverPropagationsData::diseqs(id1, ps, p),
                ))
            } else {
                let (s, p) = merge_go(g, rhs_root, lhs_root, rhs_terms, &lrest)?;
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

/// `Solvers.mergeTerms.goHEqLhs lhsTerms sTerms p`: each representative of `lhsRoot` added to
/// `sTerms` unless `rhsRoot` has one of the same solver and type, which the solver learns equal.
fn merge_heq_lhs(
    g: &mut GoalM<'_>,
    rhs_root: &ENode,
    lhs_terms: &SolverTerms,
    mut s_terms: SolverTerms,
    mut p: PendingSolverPropagationsData,
) -> Res<(SolverTerms, PendingSolverPropagationsData)> {
    let mut t = lhs_terms.clone();
    loop {
        let (id, lhs, rest) = match t.view() {
            SolverTermsView::Next { solver_id, e, rest } => {
                (solver_id.clone(), e.clone(), rest.clone())
            }
            _ => return Ok((s_terms, p)),
        };
        if let Some(rhs) = find_solver_term_q(g, &id, &lhs, true, rhs_root.s_terms())? {
            p = PendingSolverPropagationsData::eq(id, lhs, rhs, p);
        } else {
            s_terms = solver_terms_insert(&s_terms, &id, &lhs);
            let ps = get_parents(g, rhs_root.self_())?;
            p = PendingSolverPropagationsData::diseqs_of_type(id, lhs, ps, p);
        }
        t = rest;
    }
}

/// `Solvers.mergeTerms.goHEqRhs rhsTerms p`: the representatives of `rhsRoot` without one of the
/// same solver and type in `lhsRoot`.
fn merge_heq_rhs(
    g: &mut GoalM<'_>,
    lhs_root: &ENode,
    rhs_terms: &SolverTerms,
    mut p: PendingSolverPropagationsData,
) -> Res<PendingSolverPropagationsData> {
    let mut t = rhs_terms.clone();
    loop {
        let (id, rhs, rest) = match t.view() {
            SolverTermsView::Next { solver_id, e, rest } => {
                (solver_id.clone(), e.clone(), rest.clone())
            }
            _ => return Ok(p),
        };
        if find_solver_term_q(g, &id, &rhs, true, lhs_root.s_terms())?.is_none() {
            let ps = get_parents(g, lhs_root.self_())?;
            p = PendingSolverPropagationsData::diseqs_of_type(id, rhs, ps, p);
        }
        t = rest;
    }
}

/// `Solvers.mergeTerms rhsRoot lhsRoot heqProofs`: the solver terms of the merged class (stored on
/// `rhsRoot`), and the propagations the merge owes the solvers.
pub fn solvers_merge_terms(
    g: &mut GoalM<'_>,
    rhs_root: &ENode,
    lhs_root: &ENode,
    heq_proofs: bool,
) -> Res<PendingSolverPropagations> {
    let (s_terms, data) = if heq_proofs {
        // `goHEq`
        let (s, p) = merge_heq_lhs(
            g,
            rhs_root,
            lhs_root.s_terms(),
            rhs_root.s_terms().clone(),
            PendingSolverPropagationsData::nil(),
        )?;
        let p = merge_heq_rhs(g, lhs_root, rhs_root.s_terms(), p)?;
        (s, p)
    } else {
        merge_go(
            g,
            rhs_root,
            lhs_root,
            rhs_root.s_terms(),
            lhs_root.s_terms(),
        )?
    };
    if !matches!(s_terms.view(), SolverTermsView::Nil) {
        let self_e = rhs_root.self_().clone();
        crate::grind::egraph_store::set_solver_terms(g, &self_e, s_terms);
    }
    Ok(PendingSolverPropagations::mk(data))
}

/// `PendingSolverPropagations.propagate p`.
<<<<<<< branch
#[lean_obj::lean_export("Lean.Meta.Grind.PendingSolverPropagations.propagate", boxed)]
||||||| base
#[allow(unreachable_code)]
#[lean_obj::lean_export("Lean.Meta.Grind.PendingSolverPropagations.propagate", boxed)]
=======
#[allow(unreachable_code)]
>>>>>>> main
pub fn pending_solver_propagations_propagate(
    g: &mut GoalM<'_>,
    p: PendingSolverPropagations,
) -> Res<()> {
    let exts = extensions();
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
                let ext = extension_of(&exts, &solver_id);
                call(g, ext.new_eq(), vec![lhs.into_obj(), rhs.into_obj()])?;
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
            PendingSolverPropagationsDataView::DiseqsOfType {
                solver_id,
                e,
                ps,
                rest,
            } => {
                let (solver_id, e, ps, rest) =
                    (solver_id.clone(), e.clone(), ps.clone(), rest.clone());
                for_each_diseq_of_type(g, &ps, &e, |g, b, c| {
                    propagate_diseq_of(g, &solver_id, b, c)
                })?;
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

<<<<<<< branch
/// `Solvers.mergeTerms rhsRoot lhsRoot heqProofs`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.mergeTerms", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_solvers_merge_terms(
    g: &mut GoalM<'_>,
    rhs_root: ENode,
    lhs_root: ENode,
    heq_proofs: bool,
) -> Res<PendingSolverPropagations> {
    solvers_merge_terms(g, &rhs_root, &lhs_root, heq_proofs)
}

/// `propagateDiseqOf`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.propagateDiseqOf",
    boxed
)]
pub fn entry_propagate_diseq_of(g: &mut GoalM<'_>, id: Nat, lhs: Expr, rhs: Expr) -> Res<()> {
    propagate_diseq_of(g, &id, &lhs, &rhs)
}

/// `forEachDiseq`'s C entry signature (`k` a Lean closure in `GoalM`).
#[lean_obj::lean_export("Lean.Meta.Grind.forEachDiseq", boxed)]
pub fn entry_for_each_diseq(g: &mut GoalM<'_>, parents: &ParentSet, k: lean_obj::Obj) -> Res<()> {
    let k = &k;
    for_each_diseq(g, parents, |g, b, c| {
        lean_obj::closure::Closure::cast_ref(k)
            .call(g, vec![b.clone().into_obj(), c.clone().into_obj()])
            .map(|_| ())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

||||||| base
#[allow(dead_code)]
fn _unused(_: List<Expr>, _: ENode) {}

/// `Solvers.mergeTerms`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.mergeTerms", boxed, red_arg(x0, x1, x2 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_solvers_merge_terms(
    g: &mut GoalM<'_>,
    rhs_root: ENode,
    lhs_root: ENode,
) -> Res<PendingSolverPropagations> {
    solvers_merge_terms(g, &rhs_root, &lhs_root)
}

/// `propagateDiseqOf`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.propagateDiseqOf",
    boxed
)]
pub fn entry_propagate_diseq_of(g: &mut GoalM<'_>, id: Nat, lhs: Expr, rhs: Expr) -> Res<()> {
    propagate_diseq_of(g, &id, &lhs, &rhs)
}

/// `forEachDiseq`'s C entry signature (`k` a Lean closure in `GoalM`).
#[lean_obj::lean_export("Lean.Meta.Grind.forEachDiseq", boxed)]
pub fn entry_for_each_diseq(g: &mut GoalM<'_>, parents: &ParentSet, k: lean_obj::Obj) -> Res<()> {
    let k = &k;
    for_each_diseq(g, parents, |g, b, c| {
        lean_obj::closure::Closure::cast_ref(k)
            .call(g, vec![b.clone().into_obj(), c.clone().into_obj()])
            .map(|_| ())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

=======
>>>>>>> main
lean_obj::import! {
    /// `Action.andAlso x y`.
    pap fn and_also(x: Obj, y: Obj) -> Closure = "l_Lean_Meta_Grind_Action_andAlso___boxed" / 15;
    /// `Action.notApplicable`.
    pap fn not_applicable() -> Closure = "l_Lean_Meta_Grind_Action_notApplicable___boxed" / 13;
}

<<<<<<< branch
/// `Solvers.mkActionCore`: the action combining the active solvers' actions with
/// `Action.andAlso` (`Action.notApplicable` when no solver is active). The extensions are read
/// once; the active solvers are read from the context each time the action runs.
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.mkActionCore", io, boxed)]
||||||| base
/// `Solvers.mkActionCore`: the registered solvers' actions combined by `Action.andAlso`
/// (`Action.notApplicable` without solvers).
#[allow(unreachable_code)]
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.mkActionCore", io, boxed)]
=======
/// `Solvers.mkActionCore`: the registered solvers' actions combined by `Action.andAlso`
/// (`Action.notApplicable` without solvers).
#[allow(unreachable_code)]
>>>>>>> main
pub fn mk_action_core() -> Result<Obj, lean_types::init::system::io_error::Error> {
    let exts = extensions();
    let action = Closure::from_monadic_fn_with::<lean_types::monad::GrindFamily>(
        [exts.into_obj()],
        3,
        |m, caps, mut args| {
            let exts = LArray::<SolverExtension<Obj>>::cast_ref(&caps[0]);
            let kp = args.pop().expect("kp");
            let kna = args.pop().expect("kna");
            let goal = args.pop().expect("goal");
            let active: Vec<Nat> = m.inner().ctx().active_solvers().iter().cloned().collect();
            let mut action = not_applicable().into_obj();
            for id in &active {
                let ext = extension_of(exts, id);
                action = and_also(action, ext.action().clone()).into_obj();
            }
            Closure::cast_ref(&action).call(m, vec![goal, kna, kp])
        },
    );
    Ok(action.into_obj())
}

/// `Solvers.activeIds`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.activeIds", io, boxed)]
pub fn entry_solvers_active_ids(
    config: lean_types::init::grind::config::Config,
) -> Result<LArray<Nat>, lean_types::init::system::io_error::Error> {
    solvers_active_ids(&config)
}

/// `Solvers.activeIds config`: the ids of the solver extensions that `config` enables.
pub fn solvers_active_ids(
    config: &lean_types::init::grind::config::Config,
) -> Result<LArray<Nat>, lean_types::init::system::io_error::Error> {
    let mut ids = Vec::new();
    for ext in extensions().iter() {
        let enabled = Closure::cast_ref(ext.enabled()).apply1(config.clone().into_obj());
        if enabled.unbox() == Some(1) {
            ids.push(ext.id().clone());
        }
    }
    Ok(LArray::from_vec(ids))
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

// `registerSolverExtension` and `SolverExtension.setMethods` (`Types.lean`): the solver table is
// written during initialization only.

/// `fun c => f c` as a `SolverExtension.enabled` closure (`Grind.Config → Bool`), e.g.
/// `(·.ring)`.
pub fn enabled_by(f: fn(&lean_types::init::grind::config::Config) -> bool) -> Obj {
    Closure::from_fn(1, move |args| {
        Obj::boxed(usize::from(f(
            lean_types::init::grind::config::Config::cast_ref(&args[0]),
        )))
    })
    .into_obj()
}

static ENABLED_ALWAYS: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| Closure::from_fn(1, |_| Obj::boxed(1)).into_obj());
static RETURN_UNIT2: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    Closure::from_monadic_fn::<lean_types::monad::GoalFamily>(2, |_, _| Ok(Obj::boxed(0)))
        .into_obj()
});
static RETURN_FALSE: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    Closure::from_monadic_fn::<lean_types::monad::GoalFamily>(0, |_, _| Ok(Obj::boxed(0)))
        .into_obj()
});
static RETURN_UNIT: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    Closure::from_monadic_fn::<lean_types::monad::GoalFamily>(0, |_, _| Ok(Obj::boxed(0)))
        .into_obj()
});
static NOT_APPLICABLE: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| not_applicable().into_obj());

/// The default `internalize`, `newEq` and `newDiseq` of `registerSolverExtension` and
/// `SolverExtension.setMethods`: `fun _ _ => return ()`.
pub fn default_return_unit2() -> Obj {
    RETURN_UNIT2.get().clone()
}

/// The default `mbtc` and `check`: `return false`.
pub fn default_return_false() -> Obj {
    RETURN_FALSE.get().clone()
}

/// The default `checkInv`: `return ()`.
pub fn default_return_unit() -> Obj {
    RETURN_UNIT.get().clone()
}

/// The default `action`: `Action.notApplicable`.
pub fn default_action() -> Obj {
    NOT_APPLICABLE.get().clone()
}

/// The default `enabled`: `fun _ => true`.
pub fn default_enabled() -> Obj {
    ENABLED_ALWAYS.get().clone()
}

fn solver_user_error(msg: &str) -> lean_types::init::system::io_error::Error {
    use lean_types::init::system::io_error::ErrorApi;
    lean_types::init::system::io_error::Error::user_error(lean_obj::LString::new(msg))
}

fn solver_extensions_ref() -> LeanRef<LArray<SolverExtension<Obj>>> {
    LeanRef::<LArray<SolverExtension<Obj>>>::new(
        crate::lean_globals::lean::meta::tactic::grind::types::SOLVER_EXTENSIONS_REF
            .get()
            .clone(),
    )
    .expect("solverExtensionsRef: an IO.Ref")
}

/// `registerSolverExtension mkInitial`: a new solver with Lean's default handlers, appended to the
/// table (its index is its id).
#[lean_obj::lean_export("Lean.Meta.Grind.registerSolverExtension", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn register_solver_extension(
    mk_initial: Obj,
) -> Result<SolverExtension<Obj>, lean_types::init::system::io_error::Error> {
    use lean_types::lean::meta::tactic::grind::types::SolverExtensionApi;
    if !crate::data::util::importing_flag::initializing() {
        return Err(solver_user_error(
            "failed to register `grind` solver, extensions can only be registered during initialization",
        ));
    }
    let r = solver_extensions_ref();
    let id = Nat::from_u64(r.get().len() as u64);
    let ext = SolverExtension::<Obj>::mk(
        id,
        mk_initial,
        default_enabled(),
        default_return_unit2(),
        default_return_unit2(),
        default_return_unit2(),
        default_return_false(),
        default_action(),
        default_return_false(),
        default_return_unit(),
    );
    r.modify(|exts| exts.push(ext.clone()));
    Ok(ext)
}

/// `SolverExtension.setMethods ext enabled internalize newEq newDiseq mbtc action check checkInv`.
#[allow(clippy::too_many_arguments)]
<<<<<<< branch
#[lean_obj::lean_export("Lean.Meta.Grind.SolverExtension.setMethods", erased = [0], io, boxed, red_arg(x1 borrowed, x2, x3, x4, x5, x6, x7, x8, x9, void), red_arg_boxed)]
||||||| base
#[lean_obj::lean_export("Lean.Meta.Grind.SolverExtension.setMethods", erased = [0], io, boxed, red_arg(x1 borrowed, x2, x3, x4, x5, x6, x7, x8, void), red_arg_boxed)]
=======
>>>>>>> main
pub fn solver_extension_set_methods(
    ext: &SolverExtension<Obj>,
    enabled: Obj,
    internalize: Obj,
    new_eq: Obj,
    new_diseq: Obj,
    mbtc: Obj,
    action: Obj,
    check: Obj,
    check_inv: Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::lean::meta::tactic::grind::types::SolverExtensionApi;
    if !crate::data::util::importing_flag::initializing() {
        return Err(solver_user_error(
            "failed to register `grind` solver, extensions can only be registered during initialization",
        ));
    }
    let r = solver_extensions_ref();
    let id = ext.id().to_u64().map_or(usize::MAX, |v| v as usize);
    if id >= r.get().len() {
        return Err(solver_user_error(
            "failed to register `grind` solver methods, invalid solver id",
        ));
    }
    // `exts.modify ext.id`: the entry taken out (exclusive) and put back updated.
    r.modify(|mut exts| {
        let mut m = exts.make_mut();
        let s = m.take(id);
        m.set(
            id,
            s.with_enabled(enabled)
                .with_internalize(internalize)
                .with_new_eq(new_eq)
                .with_new_diseq(new_diseq)
                .with_mbtc(mbtc)
                .with_action(action)
                .with_check(check)
                .with_check_inv(check_inv),
        );
        drop(m);
        exts
    });
    Ok(())
}

static BUILTIN_SOLVER_IDS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

pub(crate) fn register_builtin_solver_extension(
    mk_initial: Obj,
) -> Result<SolverExtension<Obj>, lean_types::init::system::io_error::Error> {
    let ext = register_solver_extension(mk_initial)?;
    if let Some(i) = ext.id().to_u64()
        && i < 64
    {
        BUILTIN_SOLVER_IDS.fetch_or(1u64 << i, std::sync::atomic::Ordering::Relaxed);
    }
    Ok(ext)
}
