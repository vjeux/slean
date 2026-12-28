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

// v4.37 builds leave out this module's functions that only held ports reach (spec 036 FR4).
use crate::grind::goal_types::{
    get_parents, get_root_enode, has_same_type, is_eq_false, is_eqv, is_inconsistent,
};
use crate::grind::handles::{Res, meta};
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::closure::{Closure, Code};
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::types::{
    ENode, ParentSet, PendingSolverPropagations, PendingSolverPropagationsApi,
    PendingSolverPropagationsData, PendingSolverPropagationsDataApi,
    PendingSolverPropagationsDataView, SolverExtension, SolverTerms, SolverTermsApi,
    SolverTermsView,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_base::sync::OnceLock;

names! {
    EQ = "Eq";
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

/// Where a run of `grind` finds what was registered by now: the solvers, `SymM`'s extensions, the builtin propagators.
pub(crate) fn registered() -> [LeanRef<Obj>; 3] {
    use crate::lean_globals::lean::meta as g;
    let refs = [
        g::tactic::grind::types::SOLVER_EXTENSIONS_REF.get(),
        g::sym::sym_m::SYM_EXTENSIONS_REF.get(),
        g::tactic::grind::propagator_attr::BUILTIN_PROPAGATORS_REF.get(),
    ];
    refs.map(|r| LeanRef::new(r.clone()).expect("an IO.Ref"))
}

/// `(← solverExtensionsRef.get)[id]!`.
fn extension(id: &Nat) -> SolverExtension<Obj> {
    let exts = extensions();
    let i = id.to_u64().map_or(usize::MAX, |v| v as usize);
    crate::data::panic::elem(exts.as_slice(), i, || {
        lean_obj::Value::from_obj(
            crate::grind::goal_types::derived::lean_meta_grind_inst_inhabited_solver_extension_default(),
        )
    })
}

fn call(g: &mut GoalM<'_>, f: &Obj, args: Vec<Obj>) -> Res<Obj> {
    Closure::cast_ref(f)
        .call(g, args)
        .map_err(Exception::from_obj)
}

fn call_bool(g: &mut GoalM<'_>, f: &Obj) -> Res<bool> {
    Ok(call(g, f, Vec::new())?.unbox() == Some(1))
}

lean_obj::import! {
    pap fn ac() -> Closure = "l_Lean_Meta_Grind_AC_internalize___boxed" / 13;
    pap fn ring() -> Closure = "l_Lean_Meta_Grind_Arith_CommRing_internalize___boxed" / 13;
    pap fn lia() -> Closure = "l_Lean_Meta_Grind_Arith_Cutsat_internalize___boxed" / 13;
    pap fn linarith() -> Closure = "l_Lean_Meta_Grind_Arith_Linear_internalize___boxed" / 13;
    pap fn homo() -> Closure = "l_Lean_Meta_Grind_Homo_internalize___boxed" / 13;
    pap fn order() -> Closure = "l_Lean_Meta_Grind_Order_internalize___boxed" / 13;
}

type Internalize = fn(&mut GoalM<'_>, &Expr, &LOption<Expr>) -> Res<()>;

/// `grind`'s own solvers' `internalize`, each by the function that its closure is.
fn own_solvers() -> &'static [(Code, Internalize); 6] {
    use crate::grind::{ac, arith, homomorphism, order};
    static OWN: OnceLock<[(Code, Internalize); 6]> = OnceLock::new();
    OWN.get_or_init(|| {
        let own: [(Closure, Internalize); 6] = [
            (self::ac(), |g, e, p| {
                ac::internalize::internalize(g, e.clone(), p.clone())
            }),
            (ring(), |g, e, p| {
                arith::comm_ring::internalize::internalize(g, e.clone(), p.clone())
            }),
            (lia(), |g, e, p| {
                arith::cutsat::eq_cnstr::internalize(g, e.clone(), p)
            }),
            (linarith(), |g, e, p| {
                arith::linear::reify::internalize(g, e.clone(), p.clone())
            }),
            (homo(), |g, e, p| homomorphism::internalize(g, e.clone(), p)),
            (self::order(), |g, e, p| {
                order::internalize::internalize(g, e.clone(), p.clone())
            }),
        ];
        own.map(|(f, port)| (f.code().expect("a function without arguments"), port))
    })
}

/// A solver's `internalize`, which is `f`, of `e` with `parent?`. `grind` asks each solver about each term, three times and more,
/// and most have nothing to say: a call through the closure costs more than their answer, so `grind`'s own are called as the
/// functions that they are (spec 027 FR26). What somebody else registers is the closure that it is. (Where each call counts as one
/// of Lean's code, theirs do, too.)
fn internalize_by(g: &mut GoalM<'_>, f: &Obj, e: &Expr, parent: &LOption<Expr>) -> Res<()> {
    let code = Closure::cast_ref(f).code();
    let own = own_solvers().iter().find(|own| code == Some(own.0));
    match own.filter(|_| !lean_obj::states::crosses_always()) {
        Some((_, port)) => port(g, e, parent),
        None => call(g, f, vec![e.clone().into_obj(), parent.clone().into_obj()]).map(|_| ()),
    }
}

/// `Solvers.internalize e parent?`: every solver's `internalize`.
#[allow(unreachable_code)]
pub fn solvers_internalize(g: &mut GoalM<'_>, e: Expr, parent: LOption<Expr>) -> Res<()> {
    // spec 036 FR4: v4.37 reworked this function (solvers_v437).

    for ext in extensions().iter() {
        internalize_by(g, ext.internalize(), &e, &parent)?;
    }
    Ok(())
}

/// `Solvers.checkInvariants`.
#[allow(unreachable_code)]
pub fn solvers_check_invariants(g: &mut GoalM<'_>) -> Res<()> {
    // spec 036 FR4: v4.37 reworked this function (solvers_v437).

    for ext in extensions().iter() {
        call(g, ext.check_inv(), Vec::new())?;
    }
    Ok(())
}

/// `Solvers.check?`: the solvers that made progress (the to-do queue processed after them).
#[allow(unreachable_code)]
pub fn solvers_check_q(g: &mut GoalM<'_>) -> Res<LOption<LArray<Nat>>> {
    // spec 036 FR4: v4.37 reworked this function (solvers_v437).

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
        crate::grind::core::process_to_do(g)?;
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
#[allow(unreachable_code)]
pub fn solvers_mbtc(g: &mut GoalM<'_>) -> Res<bool> {
    // spec 036 FR4: v4.37 reworked this function (solvers_v437).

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
#[allow(unreachable_code)]
pub fn solvers_propagate_diseqs(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr) -> Res<()> {
    // spec 036 FR4: v4.37 reworked this function (solvers_v437).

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
#[allow(unreachable_code)]
pub fn propagate_diseq_of(g: &mut GoalM<'_>, id: &Nat, lhs: &Expr, rhs: &Expr) -> Res<()> {
    // spec 036 FR4: v4.37 reworked this function (solvers_v437).

    crate::grind::solver_ext::with_solver_terms_of(g, id, lhs, rhs, |g, a, b| {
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
        crate::grind::egraph_store::set_solver_terms(g, &self_e, s_terms);
    }
    Ok(PendingSolverPropagations::mk(data))
}

/// `PendingSolverPropagations.propagate p`.
#[allow(unreachable_code)]
pub fn pending_solver_propagations_propagate(
    g: &mut GoalM<'_>,
    p: PendingSolverPropagations,
) -> Res<()> {
    // spec 036 FR4: v4.37 reworked this function (solvers_v437).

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
    // `solvers_propagate_diseqs` dispatches to v4.37's port (`if_ge_4_37!`).
    solvers_propagate_diseqs(g, lhs, rhs)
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.Solvers.mkActionCore.go",
    boxed
)]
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
    let r = Closure::from_obj(acc)
        .into_call(m, vec![goal.into_obj(), kna, kp])
        .map_err(Exception::from_obj)?;
    Ok(lean_types::lean::meta::tactic::grind::types::ActionResult::from_obj(r))
}

/// `Solvers.mkActionCore`: the registered solvers' actions combined by `Action.andAlso`
/// (`Action.notApplicable` without solvers).
#[allow(unreachable_code)]
pub fn mk_action_core() -> Result<Obj, lean_types::init::system::io_error::Error> {
    // spec 036 FR4: v4.37 changed this function (port-drift); its compiled original runs there.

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

// `registerSolverExtension` and `SolverExtension.setMethods` (`Types.lean`): the solver table is
// written during initialization only. The default handlers are Lean's own closures (paps over
// the compiled lambdas; `newEq`/`newDiseq` and `mbtc`/`check` share one closure each, as the
// compiled code does).

lean_obj::import! {
    pap fn default_internalize() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_registerSolverExtension___redArg___lam__0___boxed" / 13;
    pap fn default_new_eq() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_registerSolverExtension___redArg___lam__1___boxed" / 13;
    pap fn default_mbtc() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_registerSolverExtension___redArg___lam__2___boxed" / 11;
    pap fn default_check_inv() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_registerSolverExtension___redArg___lam__3___boxed" / 11;
    pap fn default_action() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instInhabitedSolverExtension_default___redArg___lam__3___boxed" / 13;
}

/// The default handlers (internalize, newEq, mbtc, checkInv, action), built once (Lean's are
/// closed terms).
fn default_handlers() -> (Obj, Obj, Obj, Obj, Obj) {
    static I: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| default_internalize().into_obj());
    static E: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| default_new_eq().into_obj());
    static M: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| default_mbtc().into_obj());
    static C: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| default_check_inv().into_obj());
    static A: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| default_action().into_obj());
    (
        I.get().clone(),
        E.get().clone(),
        M.get().clone(),
        C.get().clone(),
        A.get().clone(),
    )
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
    let (internalize, new_eq, mbtc, check_inv, action) = default_handlers();
    let ext = SolverExtension::<Obj>::mk(
        id,
        mk_initial,
        internalize,
        new_eq.clone(),
        new_eq,
        mbtc.clone(),
        action,
        mbtc,
        check_inv,
    );
    r.modify(|exts| exts.push(ext.clone()));
    Ok(ext)
}

/// `SolverExtension.setMethods ext internalize newEq newDiseq mbtc action check checkInv`.
#[allow(clippy::too_many_arguments)]
pub fn solver_extension_set_methods(
    ext: &SolverExtension<Obj>,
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
            s.with_internalize(internalize)
                .with_new_eq(new_eq)
                .with_new_diseq(new_diseq)
                .with_mbtc(mbtc)
                .with_action(action)
                .with_check(check)
                .with_check_inv(check_inv),
        );
        exts
    });
    Ok(())
}

/// `registerSolverExtension`'s default `internalize` (`fun _ _ => return ()`).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.registerSolverExtension._redArg._lam_0",
    via = "Lean.Meta.Grind.GoalM",
    boxed
)]
pub fn default_internalize_lam(_g: &mut GoalM<'_>, _e: &Obj, _parent: &Obj) -> Res<Obj> {
    Ok(Obj::boxed(0))
}

/// `registerSolverExtension`'s default `newEq`/`newDiseq` (`fun _ _ => return ()`).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.registerSolverExtension._redArg._lam_1",
    via = "Lean.Meta.Grind.GoalM",
    boxed
)]
pub fn default_new_eq_lam(_g: &mut GoalM<'_>, _a: &Obj, _b: &Obj) -> Res<Obj> {
    Ok(Obj::boxed(0))
}

/// `registerSolverExtension`'s default `mbtc`/`check` (`return false`).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.registerSolverExtension._redArg._lam_2",
    via = "Lean.Meta.Grind.GoalM",
    boxed
)]
pub fn default_mbtc_lam(_g: &mut GoalM<'_>) -> Res<Obj> {
    Ok(Obj::boxed(0))
}

/// `registerSolverExtension`'s default `checkInv` (`return ()`).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.registerSolverExtension._redArg._lam_3",
    via = "Lean.Meta.Grind.GoalM",
    boxed
)]
pub fn default_check_inv_lam(_g: &mut GoalM<'_>) -> Res<Obj> {
    Ok(Obj::boxed(0))
}

/// The default solver extension's `action` (`Action.notApplicable`: `kna goal`).
#[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._lam_3", via = "Lean.Meta.Grind.GrindM", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8], boxed)]
pub fn default_action_lam(
    m: &mut lean_types::monad::GrindM<'_>,
    goal: Obj,
    kna: Obj,
    _kp: &Obj,
) -> Res<Obj> {
    lean_obj::closure::Closure::from_obj(kna)
        .into_call(m, vec![goal])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}
