//! Port of Lean v4.37.0-rc2's solver framework (`src/Lean/Meta/Tactic/Grind/Types.lean`): the
//! solvers the configuration enables (`Context.activeSolvers`, `SolverExtension.enabled`), and the
//! representatives of an E-class kept per solver and per type when the class has heterogeneous
//! equalities (`findSolverTerm?`, `Solvers.propagateDiseqs.goHEq`, `withSolverTermsOf`,
//! `forEachDiseqOfType`, `SolverExtension.markTerm`, `Solvers.mergeTerms.goHEq`,
//! `PendingSolverPropagations.propagate`). The v4.36 functions in `types_solvers` and
//! `solver_ext` dispatch here on v4.37 (spec 036 FR4).

#![forbid(unsafe_code)]

use crate::grind::goal_types::{get_parents, get_root_enode, is_eq_false, is_eqv, set_enode};
use crate::grind::handles::{Res, meta};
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
    SolverTermsApi, SolverTermsView, ToProcessElement, ToProcessElementApi as _,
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

/// `exts[id]!`.
fn extension_of(exts: &LArray<SolverExtension<Obj>>, id: &Nat) -> SolverExtension<Obj> {
    let i = id.to_u64().map_or(usize::MAX, |v| v as usize);
    match exts.get(i) {
        Some(e) => e.clone(),
        None => {
            let none = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
            let _ = slean_init::core_data::init::prelude::panic(
                &none,
                lean_obj::LString::new(
                    "PANIC at Array.get!Internal Init.GetElem:242:14: index out of bounds",
                ),
            );
            SolverExtension::from_obj(
                crate::derived::lean_meta_grind_inst_inhabited_solver_extension_default(),
            )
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

/// `(← readThe Context).activeSolvers`.
fn active_solvers(g: &GoalM<'_>) -> Vec<Nat> {
    crate::grind::handles::grind_ctx(g)
        .active_solvers()
        .iter()
        .cloned()
        .collect()
}

/// `Solvers.internalize e parent?`: the active solvers' `internalize`.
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

/// `Solvers.checkInvariants`: the active solvers' `checkInv`.
pub fn solvers_check_invariants(g: &mut GoalM<'_>) -> Res<()> {
    let exts = extensions();
    for id in active_solvers(g) {
        let ext = extension_of(&exts, &id);
        call(g, ext.check_inv(), Vec::new())?;
    }
    Ok(())
}

/// `Solvers.check?`: the active solvers that made progress (the to-do queue processed after them).
pub fn solvers_check_q(g: &mut GoalM<'_>) -> Res<LOption<LArray<Nat>>> {
    let exts = extensions();
    let mut result: Vec<Nat> = Vec::new();
    for id in active_solvers(g) {
        if crate::grind::goal_types::is_inconsistent(g)? {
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

/// `Solvers.mbtc`: the active solvers' model-based theory combination.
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

/// `hasSameTypeI a b`: `isDefEqI (← inferType a) (← inferType b)`.
pub fn has_same_type_i(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<bool> {
    let m = meta(g);
    let ta = crate::grind::meta_calls::infer_type(m, a.clone())?;
    let tb = crate::grind::meta_calls::infer_type(m, b.clone())?;
    crate::meta::meta_basic::exports::is_def_eq_i(m, ta, tb)
}

/// `findSolverTerm? id e checkType sTerms` (private): the representative of the solver `id` whose
/// type is `e`'s (the first one when `checkType` is false).
fn find_solver_term_q(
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

/// The first term of the solver `id` in `terms` (`visitLhs`/`visitRhsTerms`).
fn first_term_of(id: &Nat, terms: &SolverTerms) -> Option<Expr> {
    let mut t = terms.clone();
    loop {
        let (sid, e, rest) = match t.view() {
            SolverTermsView::Next { solver_id, e, rest } => {
                (solver_id.clone(), e.clone(), rest.clone())
            }
            _ => return None,
        };
        if *id == sid {
            return Some(e);
        }
        if *id < sid {
            return None;
        }
        t = rest;
    }
}

/// `withSolverTermsOf id lhs rhs k` (private): `k` on the terms of the solver `id` both classes
/// have, of the sides' types when a class has heterogeneous equalities.
pub fn with_solver_terms_of(
    g: &mut GoalM<'_>,
    id: &Nat,
    lhs: &Expr,
    rhs: &Expr,
    k: impl FnOnce(&mut GoalM<'_>, Expr, Expr) -> Res<()>,
) -> Res<()> {
    let lhs_root = get_root_enode(g, lhs)?;
    let lhs_term = if lhs_root.heq_proofs() {
        match find_solver_term_q(g, id, lhs, true, lhs_root.s_terms())? {
            Some(t) => t,
            None => return Ok(()),
        }
    } else {
        match first_term_of(id, lhs_root.s_terms()) {
            Some(t) => t,
            None => return Ok(()),
        }
    };
    // `visitRhs lhsTerm`
    let rhs_root = get_root_enode(g, rhs)?;
    let rhs_term = if rhs_root.heq_proofs() {
        match find_solver_term_q(g, id, rhs, true, rhs_root.s_terms())? {
            Some(t) => t,
            None => return Ok(()),
        }
    } else {
        match first_term_of(id, rhs_root.s_terms()) {
            Some(t) => t,
            None => return Ok(()),
        }
    };
    k(g, lhs_term, rhs_term)
}

/// `propagateDiseqOf id lhs rhs` (private): the solver's `newDiseq` on its terms of both classes.
pub fn propagate_diseq_of(g: &mut GoalM<'_>, id: &Nat, lhs: &Expr, rhs: &Expr) -> Res<()> {
    with_solver_terms_of(g, id, lhs, rhs, |g, a, b| {
        let ext = extension_of(&extensions(), id);
        call(g, ext.new_diseq(), vec![a.into_obj(), b.into_obj()]).map(drop)
    })
}

fn push_to_process(g: &mut GoalM<'_>, el: ToProcessElement) {
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        gsm.modify_field(
            crate::grind::goal_types::gs_field::TO_PROCESS,
            |s: &lean_types::lean::meta::tactic::grind::types::GoalState| {
                lean_obj::Value::as_obj(s.to_process())
            },
            |tp| {
                let tp = <LArray<ToProcessElement> as lean_obj::Value>::from_obj(tp);
                lean_obj::Value::into_obj(tp.push(el))
            },
        )
    });
}

/// `pushSolverDiseqOf id lhs rhs` (private): the solver's disequality queued.
pub fn push_solver_diseq_of(g: &mut GoalM<'_>, id: &Nat, lhs: &Expr, rhs: &Expr) -> Res<()> {
    let id2 = id.clone();
    with_solver_terms_of(g, id, lhs, rhs, move |g, l, r| {
        push_to_process(g, ToProcessElement::solver_diseq(id2, l, r));
        Ok(())
    })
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
pub fn for_each_diseq_of_type(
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

/// `SolverExtension.markTerm.go sTerms`: `e` added as a representative of the solver (after its
/// representatives of other types), or the equality with its representative of `e`'s type queued.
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
            let (sid, e2, rest) = (solver_id.clone(), e2.clone(), rest.clone());
            if *id == sid {
                if !root.heq_proofs() || has_same_type_i(g, e, &e2)? {
                    push_to_process(g, ToProcessElement::solver_eq(id.clone(), e.clone(), e2));
                    return Ok(s_terms.clone());
                }
            } else if *id < sid {
                return Ok(SolverTerms::next(id.clone(), e.clone(), s_terms.clone()));
            }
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
pub fn mark_term(g: &mut GoalM<'_>, ext: &SolverExtension<Obj>, e: Expr) -> Res<()> {
    let root = get_root_enode(g, &e)?;
    let id = ext.id().clone();
    let new_terms = mark_go(g, &root, &id, &e, root.s_terms())?;
    if new_terms.ptr_eq(root.s_terms()) {
        return Ok(());
    }
    let self_ = root.self_().clone();
    set_enode(g, self_.clone(), root.clone().with_s_terms(new_terms))?;
    let parents = get_parents(g, &self_)?;
    if root.heq_proofs() {
        for_each_diseq_of_type(g, &parents, &e, |g, b, c| {
            push_solver_diseq_of(g, &id, b, c)
        })
    } else {
        for_each_diseq(g, &parents, |g, b, c| push_solver_diseq_of(g, &id, b, c))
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
pub fn merge_terms(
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
        let n = crate::grind::goal_types::get_enode(g, &self_e)?;
        set_enode(g, self_e, n.with_s_terms(s_terms))?;
    }
    Ok(PendingSolverPropagations::mk(data))
}

/// `PendingSolverPropagations.propagate p`.
pub fn pending_propagate(g: &mut GoalM<'_>, p: PendingSolverPropagations) -> Res<()> {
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
