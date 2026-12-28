//! The functions of `grind`'s linear solver that a program calls by name with a constraint of its own, or in a monad of its own (Lean v4.36.0's
//! `src/Lean/Meta/Tactic/Grind/Arith/Linear/`: `Den.lean`, `IneqCnstr.lean`, `LinearM.lean`, `Proof.lean`, `SearchM.lean` and `Util.lean`;
//! Copyright Amazon.com, Inc. or its affiliates, Apache 2.0). Each is the solver's own function, between Lean's constraint and the engine's,
//! which are one ([`Known`]). A program's `ProofM`, `SearchM` and `CollectDecVarsM` have their states as Lean has them.

use super::known::{Cnstr, Known};
use super::linear_m::{self as lm, get_struct, modify_struct_with};
use super::proof::{self, Decl, Proof, SoFar, Term, collect_decisions};
use super::store::{self, By, Linear};
use super::{den, ineq_cnstr};
use crate::core::rt::fields::{modify_field, modify_field_as};
use crate::grind::ac::proof::fresh_fvar;
use crate::grind::arith::comm_ring::proof::Term as RingTerm;
use crate::grind::egraph_store::{EGraphSlot, with_goal_egraph_ref};
use crate::grind::handles::{Res, charge};
use crate::grind::solver_store;
use crate::meta::arena::OffTheCount;
use lean_obj::{Int, Nat, Obj, Value};
use lean_types::init::data::rat::basic::Rat;
use lean_types::init::grind::ordered::linarith::{Expr as LinExpr, Poly as LPoly};
use lean_types::init::grind::ring::comm_solver::{Expr as LRingExpr, Poly as LRingPoly};
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::meta::tactic::grind::arith::linear::proof::{
    ContextApi, State as LProofState, StateApi as _,
};
use lean_types::lean::meta::tactic::grind::arith::linear::search_m::{
    Case, CaseApi, StateApi as _,
};
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstr as LDiseq, EqCnstr as LEq, IneqCnstr as LIneq, RingDiseqCnstr as LRingDiseq,
    RingEqCnstr as LRingEq, RingIneqCnstr as LRingIneq, Struct, UnsatProof,
};
use lean_types::lean::meta::tactic::grind::arith::util::{State as DecVars, StateApi as _};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, LinearM, LinearProofM, LinearSearchM};
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption, Prod};
use slean_base::number::Natural;
use slean_base::rational::Rational;
use slean_init::arith::init::data::rat::basic::lean_rat;
use slean_init::tactics::init::grind::ordered::linarith::{block, lean_poly};
use slean_init::tactics::init::grind::ring::comm_solver::{lean_poly as lean_ring_poly, terms_of};
use slean_meta_arena::grind::linear::beats;
use slean_meta_arena::grind::named::Names as _;
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::KeyOps;
use slean_rt::containers::name::fvar_cmp;
use slean_rt::containers::{
    HashMapExt as _, HashSetExt as _, PersistentArrayExt as _, TreeSetExt as _,
};

type FVarIdSet = TreeSet<FVarId>;

/// `f` on which object each constraint of the goal's is.
fn known<R>(m: &mut LinearM<'_>, f: impl FnOnce(&mut Known) -> R) -> R {
    solver_store::known::<Linear, R>(m.inner_mut(), f)
}

/// `Poly.eval? p`: `p`'s value under the candidate assignment, `none` past its end.
fn value(m: &mut LinearM<'_>, p: &LPoly) -> Res<Option<Rational>> {
    let p = block(p);
    charge(beats::eval(p.len()));
    store::read(m, |c| c.eval(&p))
}

/// `Poly.eval? p`
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.eval?", lends = [0], boxed)]
pub fn poly_eval_q(m: &mut LinearM<'_>, p: &LPoly) -> Res<LOption<Rat>> {
    let v = value(m, p)?;
    // (its numbers are counted as they're made)
    let _off = OffTheCount::from_here();
    Ok(LOption::from_option(v.map(|v| lean_rat(&v))))
}

fn truth(v: Option<Rational>, holds: impl FnOnce(Rational) -> bool) -> LBool {
    match v.map(holds) {
        Some(true) => LBool::True,
        Some(false) => LBool::False,
        None => LBool::Undef,
    }
}

/// `IneqCnstr.satisfied c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.IneqCnstr.satisfied", lends = [0], boxed, ret_repr = u8)]
pub fn ineq_cnstr_satisfied(m: &mut LinearM<'_>, c: &LIneq) -> Res<LBool> {
    let v = value(m, c.p())?;
    Ok(truth(v, |v| match c.strict() {
        true => v < Rational::ZERO,
        false => v <= Rational::ZERO,
    }))
}

/// `DiseqCnstr.satisfied c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.DiseqCnstr.satisfied", lends = [0], boxed, ret_repr = u8)]
pub fn diseq_cnstr_satisfied(m: &mut LinearM<'_>, c: &LDiseq) -> Res<LBool> {
    let v = value(m, c.p())?;
    Ok(truth(v, |v| v != Rational::ZERO))
}

/// `resetAssignmentFrom x`: the assignment shrunk to its first `x` values.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.resetAssignmentFrom", lends = [0], boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn reset_assignment_from(m: &mut LinearM<'_>, x: &Nat) -> Res<()> {
    store::modify(m, |c| c.values.keep(&x.into()))
}

/// `Poly.updateOccs p`
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.updateOccs", lends = [0], boxed)]
pub fn poly_update_occs(m: &mut LinearM<'_>, p: &LPoly) -> Res<()> {
    lm::update_occs(m, &block(p))
}

/// `Poly.findVarToSubst p`: the first variable of `p` with an elimination equation.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.findVarToSubst", boxed)]
pub fn poly_find_var_to_subst(
    m: &mut LinearM<'_>,
    p: &LPoly,
) -> Res<LOption<Prod<Int, Prod<Nat, LEq>>>> {
    let Some((k, x, c)) = lm::var_to_subst(m, &block(p))? else {
        return Ok(LOption::none());
    };
    let c = known(m, |k| k.lean_eq(&c));
    let found = Prod::new(Int::from(&k), Prod::new(Nat::from(&x), c));
    Ok(LOption::some(found))
}

/// `IneqCnstr.assert c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.IneqCnstr.assert", boxed)]
pub fn ineq_cnstr_assert(m: &mut LinearM<'_>, c: LIneq) -> Res<()> {
    let c = known(m, |k| k.ineq_of(&c));
    ineq_cnstr::assert(m, c)
}

/// `RingIneqCnstr.cleanupDenominators c`
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Linear.RingIneqCnstr.cleanupDenominators",
    boxed
)]
pub fn ring_ineq_cnstr_cleanup_denominators(m: &mut LinearM<'_>, c: LRingIneq) -> Res<LRingIneq> {
    let c = known(m, |k| k.ring_ineq_of(&c));
    let c = den::ineq(m, c)?;
    Ok(known(m, |k| k.lean_ring_ineq(&c)))
}

/// `RingEqCnstr.cleanupDenominators c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.RingEqCnstr.cleanupDenominators", boxed)]
pub fn ring_eq_cnstr_cleanup_denominators(m: &mut LinearM<'_>, c: LRingEq) -> Res<LRingEq> {
    let c = known(m, |k| k.ring_eq_of(&c));
    let c = den::eq(m, c)?;
    Ok(known(m, |k| k.lean_ring_eq(&c)))
}

/// `RingDiseqCnstr.cleanupDenominators c`
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Linear.RingDiseqCnstr.cleanupDenominators",
    boxed
)]
pub fn ring_diseq_cnstr_cleanup_denominators(
    m: &mut LinearM<'_>,
    c: LRingDiseq,
) -> Res<LRingDiseq> {
    let c = known(m, |k| k.ring_diseq_of(&c));
    let c = den::diseq(m, c)?;
    Ok(known(m, |k| k.lean_ring_diseq(&c)))
}

/// `setInconsistent h`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.setInconsistent", boxed)]
pub fn set_inconsistent(m: &mut LinearM<'_>, h: UnsatProof) -> Res<()> {
    let h = known(m, |k| k.unsat_of(&h));
    proof::set_inconsistent(m, h)
}

/// `propagateImpEq c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.propagateImpEq", boxed)]
pub fn propagate_imp_eq(m: &mut LinearM<'_>, c: LEq) -> Res<()> {
    let c = known(m, |k| k.eq_of(&c));
    proof::propagate_imp_eq(m, &c)
}

/// `UnsatProof.toExprProof h`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.UnsatProof.toExprProof", boxed)]
pub fn unsat_proof_to_expr_proof(m: &mut LinearM<'_>, h: UnsatProof) -> Res<Expr> {
    let h = known(m, |k| k.unsat_of(&h));
    proof::of_unsat(m, &h)
}

// ---- `SearchM` ----

/// `mkCase c`: a decision variable for splitting `c`, the structure saved.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkCase", boxed)]
pub fn mk_case(m: &mut LinearSearchM<'_>, c: LDiseq) -> Res<FVarId> {
    let meta = crate::grind::handles::meta(m.inner_mut().inner_mut());
    let x = crate::meta::basic::MetaOps::mk_fresh_fvar_id(meta);
    let saved = get_struct(m.inner_mut())?;
    let case = Case::mk(c, x.clone(), saved);
    m.state().update(|s| {
        let cases = |cases| {
            PersistentArray::<Case>::from_obj(cases)
                .push(case)
                .into_obj()
        };
        let s = modify_field(s, 0, |s| s.cases(), cases);
        let vars = |vars| {
            let vars = TreeSet::<FVarId>::from_obj(vars);
            vars.insert(fvar_cmp, x.clone()).into_obj()
        };
        modify_field(s, 1, |s| s.dec_vars().as_obj(), vars)
    });
    modify_struct_with(m.inner_mut(), |s: Struct| s.with_case_splits(true));
    Ok(x)
}

// ---- `CollectDecVarsM` ----

/// `collectDecVars` of the constraint that `of` finds for Lean's, from the state `s` on.
fn collected(s: DecVars, of: impl FnOnce(&mut Known) -> Cnstr) -> Obj {
    let mut known = Known::default();
    let first = of(&mut known);
    let s = std::cell::RefCell::new(Some(s));
    let is_new = |c: &Cnstr| {
        let at = Boxed::<u64>::new((known.object_at(c.at()).addr() as u64) >> 2);
        let mut s = s.borrow_mut();
        let is_new = s.as_ref().is_some_and(|s| !s.visited().contains(&at));
        if is_new {
            let add = |seen: HashSet<Boxed<u64>>| seen.insert(at);
            *s = s
                .take()
                .map(|s| modify_field_as(s, 0, DecVars::visited, add));
        }
        is_new
    };
    let found = |x: &FVarId| {
        let add = |found| crate::data::vocab::expr_odb::fvar_id_set_insert(found, x.clone());
        let mut s = s.borrow_mut();
        *s = s.take().map(|s| modify_field_as(s, 1, DecVars::found, add));
    };
    collect_decisions(first, is_new, found);
    let s = s.into_inner().expect("the state");
    Prod::<Obj, DecVars>::new(Obj::boxed(0), s).into_obj()
}

/// `IneqCnstr.collectDecVars c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.IneqCnstr.collectDecVars", boxed)]
pub fn ineq_cnstr_collect_dec_vars(c: LIneq, _dec_vars: &FVarIdSet, s: DecVars) -> Obj {
    collected(s, |k| Cnstr::Ineq(k.ineq_of(&c)))
}

/// `DiseqCnstr.collectDecVars c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.DiseqCnstr.collectDecVars", boxed, red_arg(x0 borrowed, x2), red_arg_boxed)]
pub fn diseq_cnstr_collect_dec_vars(c: &LDiseq, _dec_vars: &FVarIdSet, s: DecVars) -> Obj {
    collected(s, |k| Cnstr::Diseq(k.diseq_of(c)))
}

/// `EqCnstr.collectDecVars c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.EqCnstr.collectDecVars", boxed, red_arg(x0 borrowed, x2), red_arg_boxed)]
pub fn eq_cnstr_collect_dec_vars(c: &LEq, _dec_vars: &FVarIdSet, s: DecVars) -> Obj {
    collected(s, |k| Cnstr::Eq(k.eq_of(c)))
}

/// `UnsatProof.collectDecVars h`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.UnsatProof.collectDecVars", boxed)]
pub fn unsat_proof_collect_dec_vars(h: UnsatProof, _dec_vars: &FVarIdSet, s: DecVars) -> Obj {
    collected(s, |k| k.unsat_of(&h).cnstr())
}

// ---- `ProofM` ----

/// A program's `ProofM.State`. (`None` while it changes.)
struct Leans(Option<LProofState>);

impl Leans {
    fn change<F: Value>(&mut self, i: usize, get: fn(&LProofState) -> &F, f: impl FnOnce(F) -> F) {
        self.0 = self.0.take().map(|s| modify_field_as(s, i, get, f));
    }

    /// `declare!` in the map that's the field `i`, whose keys are told by `by`.
    fn declare<K: Value>(
        &mut self,
        (i, get): (usize, fn(&LProofState) -> &HashMap<K, Expr>),
        by: impl KeyOps,
        key: K,
        g: &mut GoalM<'_>,
    ) -> Expr {
        let key = key.into_obj();
        let map = get(self.0.as_ref().expect("the state")).obj();
        if let Some((_, x)) = raw::find_entry(&by, map, &key) {
            return Expr::cast_ref(x).clone();
        }
        let x = fresh_fvar(g);
        let y = x.clone().into_obj();
        let add = |map: HashMap<K, Expr>| raw::insert(&by, map.into_obj(), key, y, true);
        self.change(i, get, |map| HashMap::from_obj(add(map)));
        x
    }
}

impl SoFar for Leans {
    fn proof(&self, at: usize, g: &mut GoalM<'_>) -> Option<Expr> {
        self.0.as_ref()?.cache().get(&address(at, g)).cloned()
    }

    fn add_proof(&mut self, at: usize, h: Expr, g: &mut GoalM<'_>) {
        let at = address(at, g);
        self.change(0, LProofState::cache, |cache| cache.insert(at, h));
    }

    fn declared(&mut self, what: Decl<'_>, g: &mut GoalM<'_>) -> Expr {
        let nat = By(|x: &Obj| Natural::from(Nat::cast_ref(x)));
        match what {
            Decl::Var(x) => self.declare((1, LProofState::var_decls), nat, x.into(), g),
            Decl::Poly(p) => {
                let by = By(|p: &Obj| block(LPoly::cast_ref(p)));
                // (Lean has it: it's no heartbeat)
                let off = OffTheCount::from_here();
                let p = lean_poly(p);
                drop(off);
                self.declare((2, LProofState::poly_decls), by, p, g)
            }
            Decl::Expr(e) => {
                let by = By(|e: &Obj| Term(LinExpr::cast_ref(e).clone()));
                self.declare((3, LProofState::expr_decls), by, e.clone(), g)
            }
            Decl::RingPoly(p) => {
                let by = By(|p: &Obj| terms_of(LRingPoly::cast_ref(p)));
                let p = lean_ring_poly(p);
                self.declare((4, LProofState::ring_poly_decls), by, p, g)
            }
            Decl::RingExpr(e) => {
                let by = By(|e: &Obj| RingTerm(LRingExpr::cast_ref(e).clone()));
                self.declare((5, LProofState::ring_expr_decls), by, e.clone(), g)
            }
            Decl::RingVar(x) => self.declare((6, LProofState::ring_var_decls), nat, x.into(), g),
        }
    }
}

/// What `caching` goes by: the address of the object that the constraint at `at` is.
fn address(at: usize, g: &mut GoalM<'_>) -> Boxed<u64> {
    let of = |s: &EGraphSlot| s.linear.known.object_at(at).addr();
    Boxed::new((with_goal_egraph_ref(g, of) as u64) >> 2)
}

/// `f` with the context and the state of a program's `ProofM`.
fn with_proof(
    m: &mut LinearProofM<'_>,
    f: impl FnOnce(&mut Proof<Leans>, &mut LinearM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    let (ctx, ring_ctx) = (m.ctx().ctx().clone(), m.ctx().ring_ctx().clone());
    let mut state = None;
    // (it's back before anybody else can ask for it: what `f` calls has no `ProofM`)
    m.inner_mut().state().update(|s| {
        state = Some(s);
        LProofState::from_obj(Obj::boxed(0))
    });
    let so_far = Leans(state);
    let mut p = Proof {
        ctx,
        ring_ctx,
        so_far,
    };
    let h = f(&mut p, m.inner_mut().inner_mut());
    let state = p.so_far.0.expect("the state");
    m.inner_mut().state().set(state);
    h
}

/// `mkVarDecl x`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkVarDecl", lends = [0], boxed)]
pub fn mk_var_decl(m: &mut LinearProofM<'_>, x: &Nat) -> Res<Expr> {
    let what = Decl::Var(&x.into());
    with_proof(m, |p, m| Ok(p.so_far.declared(what, m.inner_mut())))
}

/// `mkPolyDecl p`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkPolyDecl", lends = [0], boxed)]
pub fn mk_poly_decl(m: &mut LinearProofM<'_>, p: &LPoly) -> Res<Expr> {
    let what = Decl::Poly(&block(p));
    with_proof(m, |p, m| Ok(p.so_far.declared(what, m.inner_mut())))
}

/// `mkExprDecl e`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkExprDecl", lends = [0], boxed)]
pub fn mk_expr_decl(m: &mut LinearProofM<'_>, e: &LinExpr) -> Res<Expr> {
    with_proof(m, |p, m| {
        Ok(p.so_far.declared(Decl::Expr(e), m.inner_mut()))
    })
}

/// `mkRingPolyDecl p`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkRingPolyDecl", lends = [0], boxed)]
pub fn mk_ring_poly_decl(m: &mut LinearProofM<'_>, p: &LRingPoly) -> Res<Expr> {
    let what = Decl::RingPoly(&terms_of(p));
    with_proof(m, |p, m| Ok(p.so_far.declared(what, m.inner_mut())))
}

/// `mkRingExprDecl e`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkRingExprDecl", lends = [0], boxed)]
pub fn mk_ring_expr_decl(m: &mut LinearProofM<'_>, e: &LRingExpr) -> Res<Expr> {
    with_proof(m, |p, m| {
        Ok(p.so_far.declared(Decl::RingExpr(e), m.inner_mut()))
    })
}

/// `mkRingVarDecl x`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkRingVarDecl", lends = [0], boxed)]
pub fn mk_ring_var_decl(m: &mut LinearProofM<'_>, x: &Nat) -> Res<Expr> {
    let what = Decl::RingVar(&x.into());
    with_proof(m, |p, m| Ok(p.so_far.declared(what, m.inner_mut())))
}

/// `IneqCnstr.toExprProof c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.IneqCnstr.toExprProof", lends = [0], boxed)]
pub fn ineq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c: &LIneq) -> Res<Expr> {
    with_proof(m, |p, m| {
        let c = known(m, |k| k.ineq_of(c));
        p.ineq(m, &c)
    })
}

/// `DiseqCnstr.toExprProof c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.DiseqCnstr.toExprProof", lends = [0], boxed)]
pub fn diseq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c: &LDiseq) -> Res<Expr> {
    with_proof(m, |p, m| {
        let c = known(m, |k| k.diseq_of(c));
        p.diseq(m, &c)
    })
}

/// `EqCnstr.toExprProof c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.EqCnstr.toExprProof", lends = [0], boxed)]
pub fn eq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c: &LEq) -> Res<Expr> {
    with_proof(m, |p, m| {
        let c = known(m, |k| k.eq_of(c));
        p.eq(m, &c)
    })
}

/// `RingIneqCnstr.toExprProof c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.RingIneqCnstr.toExprProof", lends = [0], boxed)]
pub fn ring_ineq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c: &LRingIneq) -> Res<Expr> {
    with_proof(m, |p, m| {
        let c = known(m, |k| k.ring_ineq_of(c));
        p.ring_ineq(m, &c)
    })
}

/// `RingEqCnstr.toExprProof c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.RingEqCnstr.toExprProof", lends = [0], boxed)]
pub fn ring_eq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c: &LRingEq) -> Res<Expr> {
    with_proof(m, |p, m| {
        let c = known(m, |k| k.ring_eq_of(c));
        p.ring_eq(m, &c)
    })
}

/// `RingDiseqCnstr.toExprProof c`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.RingDiseqCnstr.toExprProof", lends = [0], boxed)]
pub fn ring_diseq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c: &LRingDiseq) -> Res<Expr> {
    with_proof(m, |p, m| {
        let c = known(m, |k| k.ring_diseq_of(c));
        p.ring_diseq(m, &c)
    })
}

/// `UnsatProof.toExprProofCore h`
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.UnsatProof.toExprProofCore", lends = [0], boxed)]
pub fn unsat_proof_to_expr_proof_core(m: &mut LinearProofM<'_>, h: &UnsatProof) -> Res<Expr> {
    with_proof(m, |p, m| {
        let h = known(m, |k| k.unsat_of(h));
        p.unsat(m, &h)
    })
}

/// `getContext` (private)
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.getContext", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_context(m: &mut LinearProofM<'_>) -> Res<Expr> {
    Ok(m.ctx().ctx().clone())
}

/// `getRingContext` (private)
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.getRingContext", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_ring_context(m: &mut LinearProofM<'_>) -> Res<Expr> {
    Ok(m.ctx().ring_ctx().clone())
}
