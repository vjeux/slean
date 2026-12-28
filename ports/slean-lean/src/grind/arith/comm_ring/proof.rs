//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Proof.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache
//! 2.0): the proof terms of the ring solver: the certificates of equations (`EqCnstr.toExprProof`) and polynomial derivations, checked step
//! by step with merge hints, or at once by Kronecker substitution or with a sum tree of packed polynomials; the contradictions, the implied
//! equalities, and the normalization proofs of (in)equalities other solvers ask for.
//!
//! Every `(← …)` of a Lean `mkAppN` runs in source order here too: a declaration gets a fresh free variable where it's first named. The
//! declarations stand in Lean's `Std.HashMap`s, whose order `mkContext` shows ([`Map`]). A program with a `ProofM` of its own has Lean's
//! code for all of these but the last kind.

use super::arith_insts::{NcRingArith, NcSemiringArith, RingArith, SemiringArith};
use super::non_comm::{nc_get_ring, nc_get_ring_state, nc_get_semiring, nc_get_semiring_state};
use super::ring_m::{get_comm_ring, get_comm_ring_state, no_zero_divisors_inst_q};
use super::semiring_m::{get_comm_semiring, get_semiring_state};
use super::store::{Derived, Diseqn, Eqn, Given};
use super::types::semiring_m_run;
use crate::core::rt::message::indent_expr;
use crate::data::vocab::expr_consts::inst_inhabited_expr;
use crate::grind::ac::proof::lets;
use crate::grind::arith::linear::proof::vars_at;
use crate::grind::handles::{Res, meta, report_panic, throw_error};
use crate::grind::util::apps;
use crate::grind::var_rename::{found_vars_to_array, mk_var_rename};
use crate::m;
use crate::sym::arith::kronecker::{
    expr_deg_b, expr_expands_sum, expr_majorant, expr_max_code, kron_exponent_q, mon_code,
    poly_max_code, poly_max_deg, poly_norm1,
};
use crate::sym::arith::norm::cert::{StepMemo, of_packed_poly, refl_poly};
use crate::sym::arith::to_expr::{int_to_expr, nat_to_expr, ring_expr};
use crate::sym::arith::var_rename::{
    expr_collect_vars, expr_rename_vars, renamed_mon, renamed_poly, vars_of_mon, vars_of_poly,
};
use lean_obj::{Int, LArray, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, ExprApi as _, ExprView};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::arith::types::{CommRing, CommSemiring};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::proof::{NormResult, NormResultApi};
use lean_types::lean::meta::tactic::grind::var_rename::VarRename;
use lean_types::monad::{GoalM, NonCommRingM, NonCommSemiringM, RingM, SemiringM};
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use slean_base::heartbeats::{as_int, int};
use slean_base::number::{Integer, Natural};
use slean_base::ring::{BOTH_HELD, Modulo, Mon, Poly, Term as Monomial};
use slean_base::sync::Arc;
use slean_init::tactics::init::grind::ring::comm_solver::{number, poly_of};
use slean_meta_arena::grind::comm_ring::cnstr::{EqWhy, Step};
use slean_meta_arena::lean_map::{Key, Map};
use slean_rt::containers::HashSetExt;
use std::collections::BTreeSet;

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.CommRing.Proof";

names! {
    CORE = "Lean.Grind.CommRing.Stepwise.core";
    CORE_C = "Lean.Grind.CommRing.Stepwise.coreC";
    CORE_K = "Lean.Grind.CommRing.Stepwise.coreK";
    CORE_KC = "Lean.Grind.CommRing.Stepwise.coreKC";
    SIMP1 = "Lean.Grind.CommRing.Stepwise.simp1";
    SIMP1_C = "Lean.Grind.CommRing.Stepwise.simp1C";
    SIMPS_K = "Lean.Grind.CommRing.Stepwise.simpsK";
    SIMPS_KC = "Lean.Grind.CommRing.Stepwise.simpsKC";
    SIMPS_M = "Lean.Grind.CommRing.Stepwise.simpsM";
    SIMPS_MC = "Lean.Grind.CommRing.Stepwise.simpsMC";
    SIMPS_P = "Lean.Grind.CommRing.Stepwise.simpsP";
    SIMPS_PC = "Lean.Grind.CommRing.Stepwise.simpsPC";
    D_STEPS_K = "Lean.Grind.CommRing.Stepwise.d_stepsK";
    D_STEPS_KC = "Lean.Grind.CommRing.Stepwise.d_stepsKC";
    D_STEPS_M = "Lean.Grind.CommRing.Stepwise.d_stepsM";
    D_STEPS_MC = "Lean.Grind.CommRing.Stepwise.d_stepsMC";
    D_STEPS_P = "Lean.Grind.CommRing.Stepwise.d_stepsP";
    D_STEPS_PC = "Lean.Grind.CommRing.Stepwise.d_stepsPC";
    IMP_1EQ_K = "Lean.Grind.CommRing.Stepwise.imp_1eqK";
    IMP_1EQ_KC = "Lean.Grind.CommRing.Stepwise.imp_1eqKC";
    IMP_KEQ_K = "Lean.Grind.CommRing.Stepwise.imp_keqK";
    IMP_KEQ_KC = "Lean.Grind.CommRing.Stepwise.imp_keqKC";
    PPOLY = "Lean.Grind.CommRing.PPoly";
    PSUM_TREE_ALL_ZERO = "Lean.Grind.CommRing.PSumTree.AllZero";
    PSUM_TREE_NODE = "Lean.Grind.CommRing.PSumTree.node";
    PSUM_TREE_LEAF = "Lean.Grind.CommRing.PSumTree.leaf";
    PSUM_TREE_LEAF_ZERO = "Lean.Grind.CommRing.PSumTree.leaf_zero";
    MLIST_NIL = "Lean.Grind.CommRing.MList.nil";
    MLIST_CONS = "Lean.Grind.CommRing.MList.cons";
    MLIST_ALL_ZERO_NIL = "Lean.Grind.CommRing.MList.allZero_nil";
    MLIST_ALL_ZERO_CONS = "Lean.Grind.CommRing.MList.allZero_cons";
    KLIST_NIL = "Lean.Grind.CommRing.KList.nil";
    KLIST_CONS = "Lean.Grind.CommRing.KList.cons";
    KLIST_ALL_ZERO_NIL = "Lean.Grind.CommRing.KList.allZero_nil";
    KLIST_ALL_ZERO_CONS = "Lean.Grind.CommRing.KList.allZero_cons";
    EQ_REFL = "Eq.refl";
    AND_INTRO = "And.intro";
    NAT = "Nat";
    LIST_NIL = "List.nil";
    LIST_CONS = "List.cons";
    N_PP = "pp";
    SUPERPOSE = "Lean.Grind.CommRing.Stepwise.superpose";
    SUPERPOSE_C = "Lean.Grind.CommRing.Stepwise.superposeC";
    SIMP = "Lean.Grind.CommRing.Stepwise.simp";
    SIMP_C = "Lean.Grind.CommRing.Stepwise.simpC";
    MUL = "Lean.Grind.CommRing.Stepwise.mul";
    MUL_C = "Lean.Grind.CommRing.Stepwise.mulC";
    DIV = "Lean.Grind.CommRing.Stepwise.div";
    DIV_C = "Lean.Grind.CommRing.Stepwise.divC";
    D_INIT = "Lean.Grind.CommRing.Stepwise.d_init";
    D_STEP1 = "Lean.Grind.CommRing.Stepwise.d_step1";
    D_STEP1_C = "Lean.Grind.CommRing.Stepwise.d_step1C";
    D_STEPK = "Lean.Grind.CommRing.Stepwise.d_stepk";
    D_STEPK_C = "Lean.Grind.CommRing.Stepwise.d_stepkC";
    IMP_1EQ = "Lean.Grind.CommRing.Stepwise.imp_1eq";
    IMP_1EQ_C = "Lean.Grind.CommRing.Stepwise.imp_1eqC";
    IMP_KEQ = "Lean.Grind.CommRing.Stepwise.imp_keq";
    IMP_KEQ_C = "Lean.Grind.CommRing.Stepwise.imp_keqC";
    UNSAT_EQ = "Lean.Grind.CommRing.Stepwise.unsat_eq";
    UNSAT_EQ_C = "Lean.Grind.CommRing.Stepwise.unsat_eqC";
    OF_EQ = "Lean.Grind.Ring.OfSemiring.of_eq";
    OF_DISEQ = "Lean.Grind.Ring.OfSemiring.of_diseq";
    EQ_GCD = "Lean.Grind.CommRing.eq_gcd";
    EQ_NORM_EQ0 = "Lean.Grind.CommRing.eq_normEq0";
    D_NORM_EQ0 = "Lean.Grind.CommRing.d_normEq0";
    ONE_EQ_ZERO_UNSAT = "Lean.Grind.CommRing.one_eq_zero_unsat";
    EQ_NORM_S = "Lean.Grind.CommRing.eq_normS";
    EQ_NORM_S_NC = "Lean.Grind.CommRing.eq_normS_nc";
    EQ_OF_TO_POLY_C_NC_EQ = "Lean.Grind.CommRing.Expr.eq_of_toPolyC_nc_eq";
    EQ_OF_TO_POLY_NC_EQ = "Lean.Grind.CommRing.Expr.eq_of_toPoly_nc_eq";
    EQ_OF_TO_POLY_EQ = "Lean.Grind.CommRing.Expr.eq_of_toPoly_eq";
    LE_NORM_EXPR = "Lean.Grind.CommRing.le_norm_expr";
    LT_NORM_EXPR = "Lean.Grind.CommRing.lt_norm_expr";
    LE_NORM_EXPR_NC = "Lean.Grind.CommRing.le_norm_expr_nc";
    LT_NORM_EXPR_NC = "Lean.Grind.CommRing.lt_norm_expr_nc";
    EQ_OF_CHAR_ONE = "Lean.Grind.IsCharP.eq_of_charOne";
    POLY = "Lean.Grind.CommRing.Poly";
    MON = "Lean.Grind.CommRing.Mon";
    EXPR = "Lean.Grind.CommRing.Expr";
    RARRAY = "Lean.RArray";
    EQ = "Eq";
    LE = "LE.le";
    LT = "LT.lt";
    N_P = "p";
    N_M = "m";
    N_E = "e";
    N_S = "s";
    N_CTX = "ctx";
    N_SCTX = "sctx";
}

fn cnst(n: &Name, u: &Level) -> Expr {
    Expr::r#const(n.clone(), List::from_vec(vec![u.clone()]))
}

fn refl_true() -> Expr {
    crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone()
}

fn refl_false() -> Expr {
    crate::lean_globals::lean::expr::EAGER_REFL_BOOL_FALSE
        .get()
        .clone()
}

fn cnst0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn raw(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_raw_nat_lit(n.clone())
}

fn n2e(k: &Nat) -> Expr {
    nat_to_expr(k)
}

fn fresh_fvar(g: &mut GoalM<'_>) -> Expr {
    let id: FVarId = crate::meta::basic::MetaOps::mk_fresh_fvar_id(meta(g));
    Expr::fvar(id)
}

/// `throwNoNatZeroDivisors` (private).
fn throw_no_nat_zero_divisors<T>(m: &mut RingM<'_>) -> Res<T> {
    let ty = get_comm_ring(m)?.to_ring().r#type().clone();
    throw_error(
        m.inner_mut(),
        m!(
            "`grind` internal error, `NoNatZeroDivisors` instance is needed, but it is not available for",
            indent_expr(&ty)
        ),
    )
}

/// A ring's expression as a key of `exprDecls` and `sexprDecls`, and of the linear solver's `ringExprDecls` (`instHashableExpr`,
/// `instBEqExpr`).
pub(crate) struct Term(pub(crate) RingExpr);

impl PartialEq for Term {
    fn eq(&self, other: &Term) -> bool {
        use lean_types::init::grind::ring::comm_solver::lean_grind_comm_ring_inst_beq_expr_beq as beq;
        beq::<crate::data::derive_rt::Rt>(&self.0, &other.0)
    }
}

impl Key for Term {
    fn hash(&self) -> u64 {
        use lean_types::init::grind::ring::comm_solver::lean_grind_comm_ring_inst_hashable_expr_hash as hash;
        hash::<crate::data::derive_rt::Rt>(&self.0)
    }
}

/// `ProofM`'s context and state, and the ring.
struct Proof {
    ring: CommRing,
    ctx: Expr,
    sctx: Option<Expr>,
    /// The proofs so far, by the constraint's address, as in Lean: whoever asks for one holds it.
    cache: FxHashMap<usize, Expr>,
    polys: Map<Poly, Expr>,
    mons: Map<Mon, Expr>,
    exprs: Map<Term, Expr>,
    sexprs: Map<Term, Expr>,
    /// Packed polynomials, each in a base.
    ppolys: Map<(Poly, Natural), Expr>,
}

/// An argument of a theorem's.
enum Arg<'a> {
    Int(&'a Integer),
    Nat(&'a Natural),
    Poly(&'a Poly),
    Mon(&'a Mon),
    Expr(&'a RingExpr),
    SExpr(&'a RingExpr),
    /// `mkPPolyDecl p B`
    PPoly(&'a Poly, &'a Nat),
    /// `mkPolyRefl p`: `p = p`, for a step that the kernel checks by definitional equality
    Same(&'a Poly),
    /// `eagerReflBoolTrue`
    Rfl,
    Eq(&'a Eqn),
    /// `mkEqProof a b`, `mkDiseqProof a b`
    Given(&'a Given, fn(&mut GoalM<'_>, Expr, Expr) -> Res<Expr>),
    Done(Expr),
}

/// No characteristic.
const NONE: Modulo<'static> = Modulo(None);

/// `kronQuotientMaxTerms` (private): the largest number of terms of the quotient `E` of a Kronecker certificate, through whose term the kernel
/// recurses.
const KRON_QUOTIENT_MAX_TERMS: u64 = 2048;

/// How many bits the values at the point of a Kronecker certificate may have.
const KRON_MAX_BITS: u64 = 4_000_000;

/// A step of a chain that doesn't multiply what stands before it: `p` is that one plus `q`, which is `by` times `of`'s polynomial, and `h` is
/// `of`'s proof.
struct Link<'c> {
    by: &'c Monomial,
    of: &'c Eqn,
    p: &'c Poly,
    q: Poly,
    h: Expr,
}

/// What a chain of steps leads to: an equation, or the polynomial of a derivation.
#[derive(Clone, Copy)]
enum Chain {
    Simps,
    Derivation,
}

impl Chain {
    /// The theorems of one step, and of all of them by Kronecker substitution, by that with the multiples of one polynomial together, and with
    /// packed polynomials; each without a characteristic and with one.
    fn theorems(self) -> [[&'static Name; 2]; 4] {
        match self {
            Chain::Simps => [
                [SIMP1.get(), SIMP1_C.get()],
                [SIMPS_K.get(), SIMPS_KC.get()],
                [SIMPS_M.get(), SIMPS_MC.get()],
                [SIMPS_P.get(), SIMPS_PC.get()],
            ],
            Chain::Derivation => [
                [D_STEP1.get(), D_STEP1_C.get()],
                [D_STEPS_K.get(), D_STEPS_KC.get()],
                [D_STEPS_M.get(), D_STEPS_MC.get()],
                [D_STEPS_P.get(), D_STEPS_PC.get()],
            ],
        }
    }
}

/// `mergeHints a b #[]` (private): for each term of `b`, how many of `a`'s terms stand before it since the last one, times two, and one more where
/// `a` has its monomial, too.
fn merge_hints(a: &Poly, b: &Poly) -> Vec<u64> {
    let mut left = a.terms();
    let hint = |(_, m): &Monomial| {
        let larger = left.iter().take_while(|(_, n)| n.grevlex(m).is_gt());
        let before = larger.count();
        let meets = left.get(before);
        let meets = usize::from(meets.is_some_and(|(_, n)| n.grevlex(m).is_eq()));
        left = &left[before + meets..];
        (2 * before + meets) as u64
    };
    b.terms().iter().map(hint).collect()
}

/// `hintsWalk hs` (private): how many monomials the kernel goes over to check `a.mergeHint hs b`.
fn walk(hints: &[u64]) -> u64 {
    hints.iter().map(|h| h / 2 + 1).sum()
}

/// `stepwiseCost` (private): about what it costs the kernel to check the links one at a time, in monomials: each step goes over what stands
/// before it and what's added, and each polynomial between them is part of the proof.
fn stepwise_cost(base: &Poly, links: &[Link<'_>]) -> u64 {
    let len = |p: &Poly| p.length() as u64;
    let (mut cost, mut before) = (0, len(base));
    for (i, link) in links.iter().enumerate() {
        let n = len(link.p);
        let between = if i + 1 < links.len() { n / 2 } else { 0 };
        cost += before + len(&link.q) + between;
        before = n;
    }
    cost
}

/// A base for packed monomials that's larger than every degree of the links' step from `base` to `p`.
fn base_of(base: &Poly, p: &Poly, links: &[Link<'_>]) -> Nat {
    let degree = |link: &Link<'_>| {
        let of = Nat::from(&link.by.1.degree());
        of.add(&poly_max_deg(&link.of.p))
    };
    let ends = poly_max_deg(base).max(poly_max_deg(p));
    let degree = links.iter().map(degree).fold(ends, Ord::max);
    Nat::small(2).max(degree.add(&Nat::small(1)))
}

/// `less / c`, if `c` divides each coefficient.
fn quotient(c: &Natural, less: &Poly) -> Option<Poly> {
    let c = Integer::from(as_int(c).clone());
    let e = less.div_const(&c);
    (e.mul_const(&c, NONE) == *less).then_some(e)
}

/// The bound `norm` with the quotient's part.
fn norm_with(norm: Nat, quotient: Option<&(Natural, Poly)>) -> Nat {
    match quotient {
        Some((c, e)) => norm.add(&Nat::from(c).mul(&poly_norm1(e))),
        None => norm,
    }
}

/// The option `grind.debug`.
fn is_debug(m: &mut RingM<'_>) -> bool {
    let options = meta(m.inner_mut())
        .inner()
        .ctx()
        .to_cold()
        .options()
        .clone();
    let debug = crate::lean_globals::lean::meta::tactic::grind::types::DEBUG.get();
    crate::data::data::options::get(&options, debug)
}

/// `termsPow limit t k acc` (private): `acc * t ^ k`, or a value larger than `limit` if it is
/// larger. For `t ≥ 2` the accumulator passes `limit` within a few steps, and for `t ≤ 1` the
/// first step returns, so an exponent past `u64` behaves as `u64::MAX`.
fn terms_pow(limit: u64, t: u64, k: &Nat, acc: u64) -> u64 {
    let mut k = k.to_u64().unwrap_or(u64::MAX);
    let mut acc = acc;
    loop {
        if k == 0 {
            return std::cmp::min(limit + 1, acc);
        }
        if acc > limit || t <= 1 {
            return std::cmp::min(limit + 1, acc * t);
        }
        acc = std::cmp::min(limit + 1, acc * t);
        k -= 1;
    }
}

/// `exprTermsBySize limit e` (private): an upper bound on the number of terms of `e.toPoly` by
/// sums and products, or a value larger than `limit` (each value is at most `limit + 1`).
fn expr_terms_by_size(limit: u64, e: &RingExpr) -> u64 {
    match e.view() {
        ExprView::Num { .. }
        | ExprView::NatCast { .. }
        | ExprView::IntCast { .. }
        | ExprView::Var { .. } => 1,
        ExprView::Neg { a } => expr_terms_by_size(limit, a),
        ExprView::Add { a, b } | ExprView::Sub { a, b } => std::cmp::min(
            limit + 1,
            expr_terms_by_size(limit, a) + expr_terms_by_size(limit, b),
        ),
        ExprView::Mul { a, b } => std::cmp::min(
            limit + 1,
            expr_terms_by_size(limit, a) * expr_terms_by_size(limit, b),
        ),
        ExprView::Pow { a, k } => terms_pow(limit, expr_terms_by_size(limit, a), k, 1),
    }
}

/// `numMonomials limit d n 1 1` (private): the number `C(d + n, n)` of monomials of degree at most
/// `d` in `n` variables, computed as `C(d + i, i)` for `i = 1, …, n`, or a value larger than
/// `limit`.
fn num_monomials(limit: &Nat, d: &Nat, n: usize) -> Nat {
    let mut acc = Nat::small(1);
    let mut i = Nat::small(1);
    for _ in 0..n {
        if acc > *limit {
            return acc;
        }
        acc = acc.mul(&d.add(&i)).div(&i);
        i = i.add(&Nat::small(1));
    }
    acc
}

/// `exprTermsBound limit e` (private): an upper bound on the number of terms of `e.toPoly` over
/// `Int`, or a value larger than `limit`.
fn expr_terms_bound(limit: u64, e: &RingExpr) -> Nat {
    let by_size = Nat::from_u64(expr_terms_by_size(limit, e));
    let vars = expr_collect_vars(
        e,
        lean_types::lean_std::data::hash_set::basic::HashSet::<Nat>::empty(),
    );
    let by_vars = num_monomials(
        &Nat::from_u64(limit),
        &expr_deg_b(e),
        HashSetExt::size(&vars),
    );
    by_size.min(by_vars)
}

/// `declare! decls k`
fn declare<K: Key>(decls: &mut Map<K, Expr>, k: K, g: &mut GoalM<'_>) -> Expr {
    if let Some(x) = decls.get(&k) {
        return x.clone();
    }
    let x = fresh_fvar(g);
    decls.insert(k, x.clone());
    x
}

impl Proof {
    /// The term of `arg`.
    fn term(&mut self, m: &mut RingM<'_>, arg: &Arg<'_>) -> Res<Expr> {
        Ok(match arg {
            Arg::Int(k) => int_to_expr(&number(*k)),
            Arg::Nat(k) => nat_to_expr(&number(*k)),
            Arg::Poly(p) => declare(&mut self.polys, (*p).clone(), m.inner_mut()),
            Arg::Mon(x) => declare(&mut self.mons, (*x).clone(), m.inner_mut()),
            Arg::Expr(e) => declare(&mut self.exprs, Term((*e).clone()), m.inner_mut()),
            Arg::SExpr(e) => declare(&mut self.sexprs, Term((*e).clone()), m.inner_mut()),
            Arg::PPoly(p, b) => {
                declare(&mut self.ppolys, ((*p).clone(), (*b).into()), m.inner_mut())
            }
            Arg::Same(p) => refl_poly(&declare(&mut self.polys, (*p).clone(), m.inner_mut())),
            Arg::Rfl => refl_true(),
            Arg::Eq(c) => self.eq(m, c)?,
            Arg::Given(of, proof) => proof(m.inner_mut(), of.a.clone(), of.b.clone())?,
            Arg::Done(h) => h.clone(),
        })
    }

    /// `f` on `args`, each worked out in turn.
    fn on(&mut self, m: &mut RingM<'_>, mut f: Expr, args: &[Arg<'_>]) -> Res<Expr> {
        for arg in args {
            let x = self.term(m, arg)?;
            f = Expr::app(f, x);
        }
        Ok(f)
    }

    /// `mkStepBasicPrefix declName` (private): `declName ring.type ring.commRingInst ctx`.
    fn basic_prefix(&self, name: &Name) -> Expr {
        let r = self.ring.to_ring();
        let inst = self.ring.comm_ring_inst().clone();
        apps(
            cnst(name, r.u()),
            [r.r#type().clone(), inst, self.ctx.clone()],
        )
    }

    /// `mkStepPrefix declName declNameC` (private): the characteristic's variant of the step when the ring has one that isn't 0.
    fn prefix(&self, name: &Name, name_c: &Name) -> Expr {
        let r = self.ring.to_ring();
        match r.char_inst_q().get().filter(|c| !c.snd().is_zero()) {
            Some(c) => apps(
                cnst(name_c, r.u()),
                [
                    r.r#type().clone(),
                    nat_to_expr(c.snd()),
                    self.ring.comm_ring_inst().clone(),
                    c.fst().clone(),
                    self.ctx.clone(),
                ],
            ),
            None => self.basic_prefix(name),
        }
    }

    /// `nonzeroChar?`: the ring's characteristic, if it isn't 0.
    fn char(&self) -> Option<Natural> {
        let char = self.ring.to_ring().char_inst_q().get().map(|c| c.snd());
        char.map(Natural::from).filter(|c| !c.is_zero())
    }

    /// `mulMonR k m p`: a multiple of `p` in the ring.
    fn times(&self, (k, m): &Monomial, p: &Poly) -> Poly {
        p.mul_mon(k, m, Modulo(self.char().as_ref()))
    }

    /// `mkMergeHints a b p` (private): the hints for checking `p = a.mergeHint hs b`. With `grind.debug` it's asked whether `p` is that sum.
    fn hints(&self, m: &mut RingM<'_>, [a, b, p]: [&Poly; 3]) -> Res<Expr> {
        let modulo = self.char();
        if is_debug(m) && a.combine(b, Modulo(modulo.as_ref()), BOTH_HELD) != *p {
            return throw_error(
                m.inner_mut(),
                m!("`grind` internal error, unexpected polynomial in ring proof step"),
            );
        }
        // `hintsToExpr`
        let (nat, zero) = (cnst0(NAT.get()), Level::zero());
        let nil = Expr::app(cnst(LIST_NIL.get(), &zero), nat.clone());
        let cons = Expr::app(cnst(LIST_CONS.get(), &zero), nat);
        let hints = merge_hints(a, b);
        Ok(hints.iter().rev().fold(nil, |rest, h| {
            apps(cons.clone(), [raw(&Nat::from_u64(*h)), rest])
        }))
    }

    /// `getSContext` (private): the semiring variable context's free variable.
    fn semiring_context(&self, m: &mut RingM<'_>) -> Res<Expr> {
        match &self.sctx {
            Some(s) => Ok(s.clone()),
            None => throw_error(
                m.inner_mut(),
                m!("`grind` internal error, semiring context is not available"),
            ),
        }
    }

    /// `c.toExprProof`: the stepwise certificate of `c`.
    fn eq(&mut self, m: &mut RingM<'_>, c: &Eqn) -> Res<Expr> {
        let key = Arc::as_ptr(c).addr();
        if let Some(h) = self.cache.get(&key) {
            return Ok(h.clone());
        }
        let h = self.eq_core(m, c)?;
        self.cache.insert(key, h.clone());
        Ok(h)
    }

    fn eq_core(&mut self, m: &mut RingM<'_>, c: &Eqn) -> Res<Expr> {
        use Arg::{Done, Eq, Int as I, Mon as M, Nat as N, Poly as P, Rfl, Same};
        let of_eq = crate::grind::proof::mk_eq_proof;
        match &c.why {
            EqWhy::Gone => unreachable!("one that's in use"),
            EqWhy::Given(g) => {
                let given = match &g.semiring {
                    None => Arg::Given(g, of_eq),
                    Some([sa, sb]) => {
                        let sctx = self.semiring_context(m)?;
                        let h = semiring_prefix(m, OF_EQ.get(), sctx)?;
                        let args = [Arg::SExpr(sa), Arg::SExpr(sb), Arg::Given(g, of_eq)];
                        Arg::Done(self.on(m, h, &args)?)
                    }
                };
                // (Lean asks for the core's proof before it knows whether it takes it)
                let given = Arg::Done(self.term(m, &given)?);
                if let Some(h) = self.core_at_a_point(m, [&g.ra, &g.rb], &c.p, &given)? {
                    return Ok(h);
                }
                let h = self.prefix(CORE.get(), CORE_C.get());
                let args = [
                    Arg::Expr(&g.ra),
                    Arg::Expr(&g.rb),
                    P(&c.p),
                    Same(&c.p),
                    given,
                ];
                self.on(m, h, &args)
            }
            EqWhy::Superpose(by1, c1, by2, c2) => {
                let h = self.prefix(SUPERPOSE.get(), SUPERPOSE_C.get());
                let (q1, q2) = (self.times(by1, &c1.p), self.times(by2, &c2.p));
                let hints = Done(self.hints(m, [&q1, &q2, &c.p])?);
                let ((k1, m1), (k2, m2)) = (by1, by2);
                let args = [I(k1), M(m1), P(&c1.p), I(k2), M(m2), P(&c2.p), P(&c.p)];
                let h = self.on(m, h, &args)?;
                self.on(m, h, &[hints, Same(&c.p), Eq(c1), Eq(c2)])
            }
            EqWhy::Simp(k1, ..) if *k1 == Integer::ONE => self.simplified(m, c),
            EqWhy::Simp(k1, c1, by, c2) => {
                let h = self.prefix(SIMP.get(), SIMP_C.get());
                let q1 = c1.p.mul_const(k1, Modulo(self.char().as_ref()));
                let hints = Done(self.hints(m, [&q1, &self.times(by, &c2.p), &c.p])?);
                let (k2, m2) = by;
                let args = [I(k1), P(&c1.p), I(k2), M(m2), P(&c2.p), P(&c.p)];
                let h = self.on(m, h, &args)?;
                self.on(m, h, &[hints, Same(&c.p), Eq(c1), Eq(c2)])
            }
            EqWhy::Mul(k, c1) => {
                let h = self.prefix(MUL.get(), MUL_C.get());
                self.on(m, h, &[P(&c1.p), I(k), P(&c.p), Rfl, Eq(c1)])
            }
            EqWhy::Div(k, c1) => {
                let h = self.prefix(DIV.get(), DIV_C.get());
                let Some(inst) = no_zero_divisors_inst_q(m)?.get().cloned() else {
                    return throw_no_nat_zero_divisors(m);
                };
                let args = [Arg::Done(inst), P(&c1.p), I(k), P(&c.p), Rfl, Eq(c1)];
                self.on(m, h, &args)
            }
            EqWhy::Gcd(a, b, c1, c2) => {
                let h = self.basic_prefix(EQ_GCD.get());
                let args = [I(a), I(b), P(&c1.p), P(&c2.p), P(&c.p), Rfl, Eq(c1), Eq(c2)];
                self.on(m, h, &args)
            }
            EqWhy::NumEq0(k, c1, c2) => {
                let h = self.basic_prefix(EQ_NORM_EQ0.get());
                let args = [N(k), P(&c1.p), P(&c2.p), P(&c.p), Rfl, Eq(c1), Eq(c2)];
                self.on(m, h, &args)
            }
        }
    }

    /// The step by `by` times `of`, which gives `p`.
    fn link<'c>(
        &mut self,
        m: &mut RingM<'_>,
        by: &'c Monomial,
        of: &'c Eqn,
        p: &'c Poly,
    ) -> Res<Link<'c>> {
        let (q, h) = (self.times(by, &of.p), self.eq(m, of)?);
        Ok(Link { by, of, p, q, h })
    }

    /// `c.toExprProof` of an equation that's another one plus a multiple of a third: with those that led to that other one in the same way
    /// (`collectSimps1`), as far as they have no proof yet.
    fn simplified(&mut self, m: &mut RingM<'_>, c: &Eqn) -> Res<Expr> {
        let mut made = vec![c];
        let mut base = c;
        while let EqWhy::Simp(k1, c1, ..) = &base.why {
            if *k1 != Integer::ONE || (made.len() > 1 && self.is_proved(base)) {
                break;
            }
            base = c1;
            made.push(c1);
        }
        made.pop();
        made.reverse();
        let mut links = Vec::with_capacity(made.len());
        for c in &made {
            if let EqWhy::Simp(_, _, by, of) = &c.why {
                links.push(self.link(m, by, of, &c.p)?);
            }
        }
        let h = self.eq(m, base)?;
        self.along(m, Chain::Simps, &[], &base.p, h, &links, &made)
    }

    /// `isProofCached c`
    fn is_proved(&self, c: &Eqn) -> bool {
        self.cache.contains_key(&Arc::as_ptr(c).addr())
    }

    /// From `h`, a proof for `base`, the one for the last link's polynomial: at once by Kronecker substitution where that applies, else with a
    /// sum tree where that pays off, else one step at a time. `made`: the equations that the links lead to, whose proofs are kept then.
    #[allow(clippy::too_many_arguments)]
    fn along(
        &mut self,
        m: &mut RingM<'_>,
        chain: Chain,
        pre: &[Expr],
        base: &Poly,
        mut h: Expr,
        links: &[Link<'_>],
        made: &[&Eqn],
    ) -> Res<Expr> {
        use Arg::{Done, Int as I, Mon as M, Poly as P, Same};
        let [one, kron, grouped, packed] = chain.theorems();
        let pre: Vec<Arg<'_>> = pre.iter().map(|x| Done(x.clone())).collect();
        if let [.., last] = links
            && links.len() > 1
        {
            if let Some(f) = self.sum_at_a_point(m, [kron, grouped], &pre, base, links)? {
                return Ok(Expr::app(f, h));
            }
            let (q, tree) = self.sum_tree(links);
            let whole = tree + walk(&merge_hints(base, &q));
            // `useSumTree`: it has a fixed cost for each node
            if 3 * whole < stepwise_cost(base, links) {
                let f = self.packed_sum(m, packed, &pre, [base, last.p], links)?;
                return Ok(Expr::app(f, h));
            }
        }
        let mut prev = base;
        for (i, link) in links.iter().enumerate() {
            let hints = Done(self.hints(m, [prev, &link.q, link.p])?);
            let f = self.prefix(one[0], one[1]);
            let f = self.on(m, f, &pre)?;
            let (k, x) = link.by;
            let args = [P(prev), I(k), M(x), P(&link.of.p), P(link.p), hints];
            let f = self.on(m, f, &args)?;
            h = self.on(m, f, &[Same(link.p), Done(h), Done(link.h.clone())])?;
            if i + 1 < links.len()
                && let Some(c) = made.get(i)
            {
                self.cache.insert(Arc::as_ptr(c).addr(), h.clone());
            }
            prev = link.p;
        }
        Ok(h)
    }

    /// `sumTreeCost` (private): the sum of the links' multiples, and what it costs the kernel to put them together in a balanced tree.
    fn sum_tree(&self, links: &[Link<'_>]) -> (Poly, u64) {
        if let [link] = links {
            return (link.q.clone(), 0);
        }
        let (left, right) = links.split_at(links.len() / 2);
        let ((a, ca), (b, cb)) = (self.sum_tree(left), self.sum_tree(right));
        let modulo = self.char();
        // `combineHints`
        let sum = a.combine(&b, Modulo(modulo.as_ref()), BOTH_HELD);
        (sum, ca + cb + walk(&merge_hints(&a, &b)))
    }

    /// `thm type inst ctx`, for a theorem about the ring's context: `inst` is that of `Ring`.
    fn about_context(&self, name: &Name) -> Expr {
        let r = self.ring.to_ring();
        let args = [r.r#type().clone(), r.ring_inst().clone(), self.ctx.clone()];
        apps(cnst(name, r.u()), args)
    }

    /// `mkPSumTree` (private): a balanced `PSumTree` of `leaves`, and the proof that all of them are 0 (`PSumTree.AllZero`).
    fn packed_tree(&self, b: &Expr, leaves: &[(Expr, Expr)]) -> (Expr, Expr) {
        if let [leaf] = leaves {
            return leaf.clone();
        }
        let (left, right) = leaves.split_at(leaves.len() / 2);
        let (left, right) = (self.packed_tree(b, left), self.packed_tree(b, right));
        let all_zero = |t: &Expr| {
            let f = self.about_context(PSUM_TREE_ALL_ZERO.get());
            apps(f, [b.clone(), t.clone()])
        };
        let args = [all_zero(&left.0), all_zero(&right.0), left.1, right.1];
        let h = apps(cnst0(AND_INTRO.get()), args);
        (apps(cnst0(PSUM_TREE_NODE.get()), [left.0, right.0]), h)
    }

    /// `mkPackedSum` (private): the proof that `p` is `base` plus the links' multiples, with packed monomials in a base that's larger than every
    /// degree. Each polynomial is packed once.
    fn packed_sum(
        &mut self,
        m: &mut RingM<'_>,
        names: [&Name; 2],
        pre: &[Arg<'_>],
        [base, p]: [&Poly; 2],
        links: &[Link<'_>],
    ) -> Res<Expr> {
        use Arg::{Done, Int as I, Mon as M, PPoly as Q, Poly as P, Rfl};
        let b = base_of(base, p, links);
        let refl = |x: &Expr| {
            let refl = cnst(EQ_REFL.get(), &Level::succ(Level::zero()));
            apps(refl, [cnst0(PPOLY.get()), x.clone()])
        };
        let mut packed: FxHashMap<&Poly, (Expr, Expr)> = FxHashMap::default();
        let mut leaves = Vec::with_capacity(links.len());
        for link in links {
            let q = &link.of.p;
            let (x, h) = match packed.get(q) {
                Some(made) => made.clone(),
                None => {
                    let x = self.term(m, &Q(q, &b))?;
                    let h = self.basic_prefix(PSUM_TREE_LEAF_ZERO.get());
                    let (same, zero) = (Done(refl(&x)), Done(link.h.clone()));
                    let args = [Done(raw(&b)), P(q), Done(x.clone()), Rfl, same, zero];
                    let h = self.on(m, h, &args)?;
                    packed.insert(q, (x.clone(), h.clone()));
                    (x, h)
                }
            };
            let (k, y) = link.by;
            let args = [I(k), M(y), Done(raw(&poly_max_deg(q))), Done(x)];
            leaves.push((self.on(m, cnst0(PSUM_TREE_LEAF.get()), &args)?, h));
        }
        let (tree, h) = self.packed_tree(&raw(&b), &leaves);
        let x = self.term(m, &Q(p, &b))?;
        let f = self.prefix(names[0], names[1]);
        let f = self.on(m, f, pre)?;
        let args = [
            Done(raw(&b)),
            P(base),
            P(p),
            Done(x.clone()),
            Done(tree),
            Rfl,
        ];
        let f = self.on(m, f, &args)?;
        self.on(m, f, &[Done(refl(&x)), Done(refl(&x)), Done(h)])
    }

    /// `mkKronSum?` (private): the proof that the last link's polynomial is `base` plus the links' multiples, by Kronecker substitution, with the
    /// multiples of one polynomial together where that pays off, if the values at the point stay below a few million bits. In the
    /// characteristic `c` the difference over the integers is `c * E`, for a polynomial `E` that's stated.
    fn sum_at_a_point(
        &mut self,
        m: &mut RingM<'_>,
        [single, grouped]: [[&Name; 2]; 2],
        pre: &[Arg<'_>],
        base: &Poly,
        links: &[Link<'_>],
    ) -> Res<Option<Expr>> {
        use Arg::{Done, Int as I, Mon as M, Poly as P, Rfl};
        let p = links.last().expect("a link").p;
        let b = base_of(base, p, links);
        let of = |link: &Link<'_>| {
            let k = Nat::from(link.by.0.magnitude());
            k.mul(&poly_norm1(&link.of.p))
        };
        let norm = poly_norm1(p).add(&poly_norm1(base));
        let norm = links.iter().fold(norm, |sum, link| sum.add(&of(link)));
        let codes = links.iter().map(|link| {
            let code = mon_code(&b, &link.by.1);
            code.add(&poly_max_code(&b, &link.of.p))
        });
        let codes = codes.chain([poly_max_code(&b, base), poly_max_code(&b, p)]);
        let max_code = codes.max().expect("two at least");
        let bits = Nat::from_u64(KRON_MAX_BITS);
        // (without the quotient first)
        if kron_exponent_q(&norm, &max_code, &bits).is_none() {
            return Ok(None);
        }
        let quotient = match self.char() {
            None => None,
            Some(c) => {
                let minus = |k: &Integer, x: &Mon, q: &Poly| q.mul_mon(&int(-k), x, NONE);
                let less = base.mul_const(&Integer::from(-1), NONE);
                let less = p.combine(&less, NONE, BOTH_HELD);
                let less = links.iter().fold(less, |less, link| {
                    let q = minus(&link.by.0, &link.by.1, &link.of.p);
                    less.combine(&q, NONE, BOTH_HELD)
                });
                match quotient(&c, &less).filter(|e| e.length() as u64 <= KRON_QUOTIENT_MAX_TERMS) {
                    Some(e) => Some((c, e)),
                    None => return Ok(None),
                }
            }
        };
        let norm = norm_with(norm, quotient.as_ref());
        let Some(at) = kron_exponent_q(&norm, &max_code, &bits) else {
            return Ok(None);
        };
        // the multiples `kᵢ * mᵢ * q` of one `q` are one multiple `(Σ kᵢ * mᵢ) * q`
        let mut places: FxHashMap<&Poly, usize> = FxHashMap::default();
        let mut groups: Vec<(Vec<Monomial>, &Link<'_>)> = Vec::new();
        for link in links {
            let at = *places.entry(&link.of.p).or_insert(groups.len());
            if at == groups.len() {
                groups.push((Vec::new(), link));
            }
            groups[at].0.push(link.by.clone());
        }
        // (a group costs a product of two values, a multiple a shift)
        let is_grouped = 4 * groups.len() < links.len();
        let (all, zero, names) = if is_grouped {
            let mut all = cnst0(MLIST_NIL.get());
            let mut zero = self.about_context(MLIST_ALL_ZERO_NIL.get());
            for (by, link) in groups.iter().rev() {
                let by = by.iter().rev().cloned().collect();
                let by = Poly::new(by, Integer::ZERO);
                let of = [P(&by), P(&link.of.p), Done(all)];
                let f = self.about_context(MLIST_ALL_ZERO_CONS.get());
                let f = self.on(m, f, &of)?;
                zero = apps(f, [link.h.clone(), zero]);
                all = self.on(m, cnst0(MLIST_CONS.get()), &of)?;
            }
            (all, zero, grouped)
        } else {
            let mut all = cnst0(KLIST_NIL.get());
            let mut zero = self.about_context(KLIST_ALL_ZERO_NIL.get());
            for link in links.iter().rev() {
                let (k, x) = link.by;
                let of = [I(k), M(x), P(&link.of.p), Done(all)];
                let f = self.about_context(KLIST_ALL_ZERO_CONS.get());
                let f = self.on(m, f, &of)?;
                zero = apps(f, [link.h.clone(), zero]);
                all = self.on(m, cnst0(KLIST_CONS.get()), &of)?;
            }
            (all, zero, single)
        };
        let last = self.term(m, &P(p))?;
        let f = self.prefix(names[0], names[1]);
        let f = self.on(m, f, pre)?;
        let quotient = self.stated(m, quotient.as_ref(), &b)?;
        let args = [Done(raw(&at)), Done(raw(&b)), P(base), Done(last)];
        let f = apps(self.on(m, f, &args)?, quotient);
        let args = [Done(all), Rfl, Rfl, Done(zero)];
        Ok(Some(self.on(m, f, &args)?))
    }

    /// The argument that states the quotient `E` in the base `b`, where the ring has a characteristic.
    fn stated(
        &mut self,
        m: &mut RingM<'_>,
        quotient: Option<&(Natural, Poly)>,
        b: &Nat,
    ) -> Res<Option<Expr>> {
        let e = quotient.map(|(_, e)| self.term(m, &Arg::PPoly(e, b)));
        e.transpose()
    }

    /// What `mkKronCore?` and `mkKronImp?` have in common: that `lhs - rhs` and `p` have the same value at a point. The exponent and the base of
    /// that point, and the quotient by the characteristic. None: the values would be too long, or the quotient too large.
    fn point(
        &self,
        [lhs, rhs]: [&RingExpr; 2],
        p: &Poly,
    ) -> Option<(Nat, Nat, Option<(Natural, Poly)>)> {
        let e = RingExpr::sub(lhs.clone(), rhs.clone());
        let degree = expr_deg_b(&e).max(poly_max_deg(p));
        let b = Nat::small(2).max(degree.add(&Nat::small(1)));
        let max_code = expr_max_code(&b, &e).max(poly_max_code(&b, p));
        let bits = Nat::from_u64(KRON_MAX_BITS);
        // (`e` over the integers can be much larger than `p`: the bound and its size are asked for first)
        let norm = expr_majorant(&e).add(&poly_norm1(p));
        kron_exponent_q(&norm, &max_code, &bits)?;
        let quotient = match self.char() {
            None => None,
            Some(c) => {
                let limit = Nat::from_u64(KRON_QUOTIENT_MAX_TERMS);
                if expr_terms_bound(KRON_QUOTIENT_MAX_TERMS, &e) > limit {
                    return None;
                }
                let less = p.mul_const(&Integer::from(-1), NONE);
                let less = poly_of(&e, true, NONE).combine(&less, NONE, BOTH_HELD);
                let e = quotient(&c, &less)?;
                Some((c, e))
            }
        };
        let norm = norm_with(norm, quotient.as_ref());
        let at = kron_exponent_q(&norm, &max_code, &bits)?;
        Some((at, b, quotient))
    }

    /// `mkKronCore?` (private): from `given`, a proof of `lhs = rhs`, the one for `p`, `lhs - rhs`'s polynomial, by Kronecker substitution, where
    /// `lhs - rhs` multiplies out sums of degree 3 or more.
    fn core_at_a_point(
        &mut self,
        m: &mut RingM<'_>,
        sides: [&RingExpr; 2],
        p: &Poly,
        given: &Arg<'_>,
    ) -> Res<Option<Expr>> {
        use Arg::{Done, Poly as P, Rfl};
        let e = RingExpr::sub(sides[0].clone(), sides[1].clone());
        if !expr_expands_sum(&e) || expr_deg_b(&e) < Nat::small(3) {
            return Ok(None);
        }
        let Some((at, b, quotient)) = self.point(sides, p) else {
            return Ok(None);
        };
        let f = self.prefix(CORE_K.get(), CORE_KC.get());
        let quotient = self.stated(m, quotient.as_ref(), &b)?;
        let [lhs, rhs] = sides.map(Arg::Expr);
        let args = [Done(raw(&at)), Done(raw(&b)), lhs, rhs, P(p)];
        let f = apps(self.on(m, f, &args)?, quotient);
        let f = self.on(m, f, &[Rfl, Rfl])?;
        let Done(given) = given else {
            unreachable!("a proof that's made")
        };
        Ok(Some(Expr::app(f, given.clone())))
    }

    /// `mkKronImp?` (private): `lhs = rhs` from `h`, a proof of `k * p₀ = d.p`, by Kronecker substitution.
    fn implied_at_a_point(
        &mut self,
        m: &mut RingM<'_>,
        sides: [&RingExpr; 2],
        d: &Derived,
        k: &Integer,
        p0: &Poly,
        h: &Expr,
    ) -> Res<Option<Expr>> {
        use Arg::{Done, Int as I, Poly as P, Rfl};
        let Some((at, b, quotient)) = self.point(sides, p0) else {
            return Ok(None);
        };
        let is_one = *k == Integer::ONE;
        let f = match is_one {
            true => self.prefix(IMP_1EQ_K.get(), IMP_1EQ_KC.get()),
            false => {
                let Some(inst) = no_zero_divisors_inst_q(m)?.get().cloned() else {
                    return Ok(None);
                };
                let f = self.prefix(IMP_KEQ_K.get(), IMP_KEQ_KC.get());
                self.on(m, f, &[Done(inst), I(k)])?
            }
        };
        let quotient = self.stated(m, quotient.as_ref(), &b)?;
        let zero = self.term(m, &P(&d.p))?;
        let [lhs, rhs] = sides.map(Arg::Expr);
        let args = [Done(raw(&at)), Done(raw(&b)), lhs, rhs, P(p0)];
        let f = Expr::app(self.on(m, f, &args)?, zero.clone());
        let f = apps(f, quotient);
        let f = apps(f, (!is_one).then(refl_false));
        let args = [Rfl, Rfl, Done(refl_poly(&zero)), Done(h.clone())];
        Ok(Some(self.on(m, f, &args)?))
    }

    /// `derivToExprProof d` (private): `(k, p₀, h)` with `h : k * p₀ = d.p`.
    fn derivation(&mut self, m: &mut RingM<'_>, d: &Derived) -> Res<(Integer, Poly, Expr)> {
        use Arg::{Done, Int as I, Mon as M, Nat as N, Poly as P, Rfl, Same};
        // (Lean goes down the chain, and makes the terms on its way back)
        let mut chain = vec![d];
        while let Some((of, _)) = chain.last().and_then(|d| d.why.named()) {
            chain.push(of);
        }
        let first = chain.pop().expect("the first one");
        let mut p0 = first.p.clone();
        let h = self.basic_prefix(D_INIT.get());
        let mut h = self.on(m, h, &[P(&p0)])?;
        let mut k = Integer::ONE;
        while let Some(d) = chain.pop() {
            match &d.why {
                Step::Input | Step::Gone => unreachable!("one that's made of another"),
                Step::Simp(k1, of, by, c) if *k1 == Integer::ONE => {
                    // `collectSteps1`: this one, and those behind it that multiply by 1, too
                    let mut links = vec![self.link(m, by, c, &d.p)?];
                    while let Some(Step::Simp(k1, _, by, c)) = chain.last().map(|d| &d.why) {
                        if *k1 != Integer::ONE {
                            break;
                        }
                        let d = chain.pop().expect("the last one");
                        links.push(self.link(m, by, c, &d.p)?);
                    }
                    let k = int_to_expr(&number(&k));
                    let p0 = declare(&mut self.polys, p0.clone(), m.inner_mut());
                    h = self.along(m, Chain::Derivation, &[k, p0], &of.p, h, &links, &[])?;
                }
                Step::Simp(k1, of, by, c) => {
                    let h2 = self.eq(m, c)?;
                    let f = self.prefix(D_STEPK.get(), D_STEPK_C.get());
                    let f = self.on(m, f, &[I(k1)])?;
                    let q1 = of.p.mul_const(k1, Modulo(self.char().as_ref()));
                    let hints = Done(self.hints(m, [&q1, &self.times(by, &c.p), &d.p])?);
                    let (k2, m2) = by;
                    let args = [I(&k), P(&p0), P(&of.p), I(k2), M(m2), P(&c.p), P(&d.p)];
                    let f = self.on(m, f, &args)?;
                    h = self.on(m, f, &[hints, Same(&d.p), Done(h), Done(h2)])?;
                    k = int(k1 * &k);
                }
                Step::NormEq0(of, c) => {
                    let h2 = self.eq(m, c)?;
                    let Some(a) = c.p.as_num().map(|a| a.magnitude().clone()) else {
                        // (one that a program made by hand. `ProofM` has a state: the step gives the triple's default, and the next goes on with it)
                        report_panic(&format!(
                            "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.Arith.CommRing.derivToExprProof {MODULE}:605:24: unreachable code has been reached"
                        ));
                        (k, p0, h) = (
                            Integer::ZERO,
                            Poly::num(Integer::ZERO),
                            inst_inhabited_expr(),
                        );
                        continue;
                    };
                    let f = self.basic_prefix(D_NORM_EQ0.get());
                    let args = [I(&k), N(&a), P(&p0), P(&of.p), P(&c.p), P(&d.p), Rfl];
                    let f = self.on(m, f, &args)?;
                    h = self.on(m, f, &[Done(h), Done(h2)])?;
                }
            }
        }
        Ok((k, p0, h))
    }

    /// `mkImpEqExprProof lhs rhs d` (private): from `d` deriving `k * (lhs - rhs) = 0`, a proof of `lhs = rhs`.
    fn implied(&mut self, m: &mut RingM<'_>, sides: [&RingExpr; 2], d: &Derived) -> Res<Expr> {
        // (`assert! d.p matches .num 0`: whoever calls asked for it)
        let (k, p0, h1) = self.derivation(m, d)?;
        if let Some(h) = self.implied_at_a_point(m, sides, d, &k, &p0, &h1)? {
            return Ok(h);
        }
        let h = match k == Integer::ONE {
            true => self.prefix(IMP_1EQ.get(), IMP_1EQ_C.get()),
            false => {
                let Some(inst) = no_zero_divisors_inst_q(m)?.get().cloned() else {
                    return throw_no_nat_zero_divisors(m);
                };
                let f = self.prefix(IMP_KEQ.get(), IMP_KEQ_C.get());
                self.on(m, f, &[Arg::Done(inst), Arg::Int(&k)])?
            }
        };
        let [lhs, rhs] = sides.map(Arg::Expr);
        let args = [
            lhs,
            rhs,
            Arg::Poly(&p0),
            Arg::Poly(&d.p),
            Arg::Rfl,
            Arg::Done(h1),
        ];
        self.on(m, h, &args)
    }

    /// `mkContext h` (private): the declarations of the ring's polynomials, monomials and expressions as `let`s over `h`, their variables
    /// renamed densely, and the variable context bound when used.
    fn bind(&self, m: &mut RingM<'_>, h: Expr) -> Res<Expr> {
        let mut used: BTreeSet<Natural> =
            self.mons.iter().flat_map(|(x, _)| vars_of_mon(x)).collect();
        used.extend(self.polys.iter().flat_map(|(p, _)| vars_of_poly(p)));
        used.extend(vars_of_terms(&self.exprs));
        let used: Vec<Natural> = used.into_iter().collect();
        let renamed = |x: &Natural| Natural::from(used.binary_search(x).expect("a used variable"));
        let vars2: LArray<Nat> = used.iter().map(Nat::from).collect();
        let rename = mk_var_rename(&vars2);
        let vars = vars_at(&ring_vars(m)?, &vars2);
        // (`SharedExprCache`: they have few distinct monomials)
        let mut memo = StepMemo::default();
        let polys = self.polys.iter();
        let polys = polys.map(|(p, x)| (memo.poly_e(&renamed_poly(p, renamed)), x));
        let h = lets(h, polys, N_P.get(), POLY.get());
        let mons = self.mons.iter();
        let mons = mons.map(|(k, x)| (memo.mon_e(&renamed_mon(k, renamed)), x));
        let h = lets(h, mons, N_M.get(), MON.get());
        let ppolys = self.ppolys.iter();
        let ppolys = ppolys.map(|((p, b), x)| {
            let p = renamed_poly(p, renamed);
            (of_packed_poly(&Nat::from(b), &p), x)
        });
        let h = lets(h, ppolys, N_PP.get(), PPOLY.get());
        let h = lets(h, terms(&self.exprs, &rename), N_E.get(), EXPR.get());
        let h = slean_leanobj::abstract_::abstract_(&h, &LArray::from_vec(vec![self.ctx.clone()]));
        if h.loose_bvar_range() == 0 {
            return Ok(h);
        }
        let ring = get_comm_ring(m)?;
        let r = ring.to_ring();
        let ty = Expr::app(cnst(RARRAY.get(), r.u()), r.r#type().clone());
        let value = to_context_expr(&mut RingArith(m), &vars)?;
        Ok(Expr::let_e(N_CTX.get().clone(), ty, value, h, false))
    }

    /// `mkSemiringContext h` (private): the semiring declarations as `let`s, as [`Proof::bind`].
    fn bind_semiring(&self, m: &mut RingM<'_>, h: Expr) -> Res<Expr> {
        let id = get_comm_ring(m)?.semiring_id_q().get().cloned();
        let (Some(sctx), Some(id)) = (&self.sctx, id) else {
            return Ok(h);
        };
        let semiring = get_semiring_of(m)?;
        let used: BTreeSet<Natural> = vars_of_terms(&self.sexprs).collect();
        let vars2: LArray<Nat> = used.iter().map(Nat::from).collect();
        let rename = mk_var_rename(&vars2);
        let svars = semiring_m_run(m.inner_mut(), id.clone(), semiring_vars)?;
        let vars = vars_at(&svars, &vars2);
        let sexprs = terms(&self.sexprs, &rename);
        let h = lets(h, sexprs, N_S.get(), EXPR.get());
        let h = slean_leanobj::abstract_::abstract_(&h, &LArray::from_vec(vec![sctx.clone()]));
        if h.loose_bvar_range() == 0 {
            return Ok(h);
        }
        let s = semiring.to_semiring();
        let ty = Expr::app(cnst(RARRAY.get(), s.u()), s.r#type().clone());
        let value = to_s_context_expr(m, &id, vars)?;
        Ok(Expr::let_e(N_SCTX.get().clone(), ty, value, h, false))
    }
}

/// The variables of the expressions of `decls`.
pub(crate) fn vars_of_terms(decls: &Map<Term, Expr>) -> impl Iterator<Item = Natural> {
    let used = lean_types::lean_std::data::hash_set::basic::HashSet::<Nat>::empty();
    let used = decls
        .iter()
        .fold(used, |used, (e, _)| expr_collect_vars(&e.0, used));
    let used = found_vars_to_array(&used);
    let used: Vec<Natural> = used.iter().map(Natural::from).collect();
    used.into_iter()
}

/// The expressions of `decls` with their variables renamed.
pub(crate) fn terms<'a>(
    decls: &'a Map<Term, Expr>,
    f: &VarRename,
) -> impl Iterator<Item = (Expr, &'a Expr)> {
    decls
        .iter()
        .map(move |(e, x)| (ring_expr(&expr_rename_vars(&e.0, f)), x))
}

/// The variables of `m`'s ring.
fn ring_vars(m: &mut RingM<'_>) -> Res<PersistentArray<Expr>> {
    let st = get_comm_ring_state(m)?;
    let vars = crate::grind::arith::comm_ring::types::comm_ring_state_vars(&st);
    Ok(PersistentArray::<Expr>::cast_ref(vars).clone())
}

/// The variables of `s`'s semiring.
fn semiring_vars(s: &mut SemiringM<'_>) -> Res<PersistentArray<Expr>> {
    let st = get_semiring_state(s)?;
    let vars = crate::grind::arith::comm_ring::types::comm_semiring_state_vars(&st);
    Ok(PersistentArray::<Expr>::cast_ref(vars).clone())
}

/// `getSemiringIdOf` (private): the semiring the ring envelopes.
pub fn get_semiring_id_of(m: &mut RingM<'_>) -> Res<Nat> {
    match get_comm_ring(m)?.semiring_id_q().get() {
        Some(id) => Ok(id.clone()),
        None => throw_error(
            m.inner_mut(),
            m!("`grind` internal error, semiring is not available"),
        ),
    }
}

/// `getSemiringOf` (private).
pub fn get_semiring_of(m: &mut RingM<'_>) -> Res<CommSemiring> {
    let id = get_semiring_id_of(m)?;
    semiring_m_run(m.inner_mut(), id, get_comm_semiring)
}

/// `mkSemiringPrefix declName` (private), for the context `sctx`.
fn semiring_prefix(m: &mut RingM<'_>, name: &Name, sctx: Expr) -> Res<Expr> {
    let semiring = get_semiring_of(m)?;
    let s = semiring.to_semiring();
    let args = [s.r#type().clone(), s.semiring_inst().clone(), sctx];
    Ok(apps(cnst(name, s.u()), args))
}

/// `mkSemiringAddRightCancelPrefix declName` (private), for the context `sctx`.
fn semiring_cancel_prefix(m: &mut RingM<'_>, name: &Name, sctx: Expr) -> Res<Expr> {
    let semiring = get_semiring_of(m)?;
    let id = get_semiring_id_of(m)?;
    let inst = semiring_m_run(m.inner_mut(), id, |s| {
        crate::sym::arith::functions::get_add_right_cancel_inst_q(&mut SemiringArith(s))
    })?;
    let Some(inst) = inst else {
        return throw_error(
            m.inner_mut(),
            m!("`grind` internal error, `AddRightCancel` instance is not available"),
        );
    };
    let s = semiring.to_semiring();
    let args = [s.r#type().clone(), s.semiring_inst().clone(), inst, sctx];
    Ok(apps(cnst(name, s.u()), args))
}

/// `toSContextExpr semiringId vars` (private): the semiring variable context.
pub fn to_s_context_expr(m: &mut RingM<'_>, semiring_id: &Nat, vars: LArray<Expr>) -> Res<Expr> {
    semiring_m_run(m.inner_mut(), semiring_id.clone(), |s| {
        to_s_context_expr_prime(&mut SemiringArith(s), &vars)
    })
}

/// `withProofContext x` (private): `x` in a fresh `ProofM`, its declarations then bound by `mkContext` and `mkSemiringContext`.
fn with_proof_context(
    m: &mut RingM<'_>,
    x: impl FnOnce(&mut Proof, &mut RingM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    let ring = get_comm_ring(m)?;
    let ctx = fresh_fvar(m.inner_mut());
    let has_semiring = ring.semiring_id_q().get().is_some();
    let sctx = has_semiring.then(|| fresh_fvar(m.inner_mut()));
    let mut p = Proof {
        ring,
        ctx,
        sctx,
        cache: FxHashMap::default(),
        polys: Map::default(),
        mons: Map::default(),
        exprs: Map::default(),
        sexprs: Map::default(),
        ppolys: Map::default(),
    };
    let h = x(&mut p, m)?;
    let h = p.bind(m, h)?;
    p.bind_semiring(m, h)
}

/// `c.setUnsat`: `c` is a constant that isn't 0: the goal closed by its contradiction.
pub(super) fn set_eq_unsat(m: &mut RingM<'_>, c: &Eqn) -> Res<()> {
    let h = with_proof_context(m, |p, m| {
        let ring = p.ring.clone();
        let r = ring.to_ring();
        if let Some(char) = r.char_inst_q().get() {
            let mut h = p.prefix(UNSAT_EQ.get(), UNSAT_EQ_C.get());
            if char.snd().is_zero() {
                h = Expr::app(h, char.fst().clone());
            }
            let k = c.p.as_num().expect("a constant");
            let args = [Arg::Poly(&c.p), Arg::Int(k), Arg::Rfl, Arg::Eq(c)];
            return p.on(m, h, &args);
        }
        if let Some(field_inst) = ring.field_inst_q().get().cloned() {
            let h = apps(
                cnst(ONE_EQ_ZERO_UNSAT.get(), r.u()),
                [r.r#type().clone(), field_inst, p.ctx.clone()],
            );
            return p.on(m, h, &[Arg::Poly(&c.p), Arg::Rfl, Arg::Eq(c)]);
        }
        let e = super::denote_expr::denote_eq(&mut RingArith(m), &c.p)?;
        throw_error(
            m.inner_mut(),
            m!("`grind ring` internal error, unexpected unsat eq proof ", e),
        )
    })?;
    crate::grind::types_misc::close_goal(m.inner_mut(), h).map(|_| ())
}

/// `c.setUnsat` of a disequality: `c.d.p` is `0`: `lhs = rhs` contradicts it.
pub(super) fn set_diseq_unsat(m: &mut RingM<'_>, c: &Diseqn) -> Res<()> {
    let h = with_proof_context(m, |p, m| {
        let g = &*c.given;
        let heq = p.implied(m, [&g.ra, &g.rb], &c.d)?;
        let given = Arg::Given(g, crate::grind::diseq::mk_diseq_proof);
        let hne = match &g.semiring {
            Some([sa, sb]) => {
                let sctx = p.semiring_context(m)?;
                let h = semiring_cancel_prefix(m, OF_DISEQ.get(), sctx)?;
                p.on(m, h, &[Arg::SExpr(sa), Arg::SExpr(sb), given])?
            }
            None => crate::grind::diseq::mk_diseq_proof(m.inner_mut(), g.a.clone(), g.b.clone())?,
        };
        Ok(Expr::app(hne, heq))
    })?;
    crate::grind::types_misc::close_goal(m.inner_mut(), h).map(|_| ())
}

/// `propagateEq a b ra rb d`: the implied equality `a = b` (`d` derives `ra - rb = 0`).
pub(super) fn propagate_eq(
    m: &mut RingM<'_>,
    a: Expr,
    b: Expr,
    ra: RingExpr,
    rb: RingExpr,
    d: &Derived,
) -> Res<()> {
    let heq = with_proof_context(m, |p, m| p.implied(m, [&ra, &rb], d))?;
    let ring = get_comm_ring(m)?;
    let r = ring.to_ring();
    let eq = apps(eq_fn(r.u(), r.r#type()), [a.clone(), b.clone()]);
    let h = expected(heq, eq);
    crate::grind::goal_types::push_eq(m.inner_mut(), a, b, h).map(|_| ())
}

/// The renamed variables and terms of a proof by normalization (`collectVars`, `mkVarRename`).
fn rename_all(vars: &PersistentArray<Expr>, es: &[&RingExpr]) -> Res<(LArray<Expr>, VarRename)> {
    let mut used = lean_types::lean_std::data::hash_set::basic::HashSet::<Nat>::empty();
    for e in es {
        used = expr_collect_vars(e, used);
    }
    let vars2 = found_vars_to_array(&used);
    let var_rename = mk_var_rename(&vars2);
    let vs = vars_at(vars, &vars2);
    Ok((vs, var_rename))
}

/// `setSemiringDiseqUnsat a b sa sb`: `a ≠ b` while `sa` and `sb` normalize alike.
pub fn set_semiring_diseq_unsat(
    s: &mut SemiringM<'_>,
    a: Expr,
    b: Expr,
    sa: RingExpr,
    sb: RingExpr,
) -> Res<()> {
    let semiring = get_comm_semiring(s)?;
    let hne = crate::grind::diseq::mk_diseq_proof(s.inner_mut(), a, b)?;
    let vars = PersistentArray::<Expr>::cast_ref(
        crate::grind::arith::comm_ring::types::comm_semiring_state_vars(&get_semiring_state(s)?),
    )
    .clone();
    let (vs, r) = rename_all(&vars, &[&sa, &sb])?;
    let sa = expr_rename_vars(&sa, &r);
    let sb = expr_rename_vars(&sb, &r);
    let ctx = to_s_context_expr_prime(&mut SemiringArith(s), &vs)?;
    let sr = semiring.to_semiring();
    let h = apps(
        cnst(EQ_NORM_S.get(), sr.u()),
        [
            sr.r#type().clone(),
            semiring.comm_semiring_inst().clone(),
            ctx,
        ],
    );
    let h = apps(h, [ring_expr(&sa), ring_expr(&sb), refl_true()]);
    crate::grind::types_misc::close_goal(s.inner_mut(), Expr::app(hne, h)).map(|_| ())
}

/// `setNonCommRingDiseqUnsat a b ra rb`.
pub fn set_non_comm_ring_diseq_unsat(
    n: &mut NonCommRingM<'_>,
    a: Expr,
    b: Expr,
    ra: RingExpr,
    rb: RingExpr,
) -> Res<()> {
    let ring = nc_get_ring(n)?;
    let hne = crate::grind::diseq::mk_diseq_proof(n.inner_mut(), a, b)?;
    let vars = PersistentArray::<Expr>::cast_ref(nc_get_ring_state(n)?.vars()).clone();
    let (vs, r) = rename_all(&vars, &[&ra, &rb])?;
    let ra = expr_rename_vars(&ra, &r);
    let rb = expr_rename_vars(&rb, &r);
    let ctx = to_context_expr(&mut NcRingArith(n), &vs)?;
    let h = if let Some(ci) = ring.char_inst_q().get().cloned() {
        apps(
            cnst(EQ_OF_TO_POLY_C_NC_EQ.get(), ring.u()),
            [
                ring.r#type().clone(),
                n2e(ci.snd()),
                ring.ring_inst().clone(),
                ci.fst().clone(),
                ctx,
            ],
        )
    } else {
        apps(
            cnst(EQ_OF_TO_POLY_NC_EQ.get(), ring.u()),
            [ring.r#type().clone(), ring.ring_inst().clone(), ctx],
        )
    };
    let h = apps(h, [ring_expr(&ra), ring_expr(&rb), refl_true()]);
    crate::grind::types_misc::close_goal(n.inner_mut(), Expr::app(hne, h)).map(|_| ())
}

/// `setNonCommSemiringDiseqUnsat a b sa sb`.
pub fn set_non_comm_semiring_diseq_unsat(
    n: &mut NonCommSemiringM<'_>,
    a: Expr,
    b: Expr,
    sa: RingExpr,
    sb: RingExpr,
) -> Res<()> {
    let semiring = nc_get_semiring(n)?;
    let hne = crate::grind::diseq::mk_diseq_proof(n.inner_mut(), a, b)?;
    let vars = PersistentArray::<Expr>::cast_ref(nc_get_semiring_state(n)?.vars()).clone();
    let (vs, r) = rename_all(&vars, &[&sa, &sb])?;
    let sa = expr_rename_vars(&sa, &r);
    let sb = expr_rename_vars(&sb, &r);
    let ctx = to_s_context_expr_prime(&mut NcSemiringArith(n), &vs)?;
    let h = apps(
        cnst(EQ_NORM_S_NC.get(), semiring.u()),
        [
            semiring.r#type().clone(),
            semiring.semiring_inst().clone(),
            ctx,
        ],
    );
    let h = apps(h, [ring_expr(&sa), ring_expr(&sb), refl_true()]);
    crate::grind::types_misc::close_goal(n.inner_mut(), Expr::app(hne, h)).map(|_| ())
}

/// `setCharOneDiseqUnsat u type semiringInst charInst a b` (Lean v4.37.0): `a ≠ b` in the core,
/// while `a = b` holds in a semiring of characteristic `1` (`IsCharP.eq_of_charOne`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.setCharOneDiseqUnsat", boxed)]
pub fn set_char_one_diseq_unsat(
    g: &mut GoalM<'_>,
    u: Level,
    ty: Expr,
    semiring_inst: Expr,
    char_inst: Expr,
    a: Expr,
    b: Expr,
) -> Res<()> {
    let h = apps(
        cnst(EQ_OF_CHAR_ONE.get(), &u),
        [ty, semiring_inst, char_inst, a.clone(), b.clone()],
    );
    let hne = crate::grind::diseq::mk_diseq_proof(g, a, b)?;
    crate::grind::types_misc::close_goal(g, Expr::app(hne, h)).map(|_| ())
}

/// `norm vars lhs rhs lhs' rhs'` (private): the four terms over densely renamed variables.
pub fn norm(
    vars: &Obj,
    lhs: RingExpr,
    rhs: RingExpr,
    lhs2: RingExpr,
    rhs2: RingExpr,
) -> NormResult {
    let vars = PersistentArray::<Expr>::cast_ref(vars);
    // not a Lean exception: `renameAll` is pure, its error a `panic!`'s default.
    let (vs, r) = match rename_all(vars, &[&lhs, &rhs, &lhs2, &rhs2]) {
        Ok(x) => x,
        Err(_) => (LArray::new(), mk_var_rename(&LArray::new())),
    };
    NormResult::mk(
        expr_rename_vars(&lhs, &r),
        expr_rename_vars(&rhs, &r),
        expr_rename_vars(&lhs2, &r),
        expr_rename_vars(&rhs2, &r),
        vs,
    )
}

/// `lhs.denoteExpr' vars` at `RingM`.
fn denote_prime(m: &mut RingM<'_>, vars: &LArray<Expr>, e: &RingExpr) -> Res<Expr> {
    let vs: Vec<Expr> = vars.iter().cloned().collect();
    crate::sym::arith::denote_expr::denote_ring_expr_prime(&mut RingArith(m), &vs, e)
}

/// `lhs.denoteExpr' vars` at `NonCommRingM`.
fn nc_denote_prime(n: &mut NonCommRingM<'_>, vars: &LArray<Expr>, e: &RingExpr) -> Res<Expr> {
    let vs: Vec<Expr> = vars.iter().cloned().collect();
    crate::sym::arith::denote_expr::denote_ring_expr_prime(&mut NcRingArith(n), &vs, e)
}

/// `mkPropEq a b` (`@Eq Prop a b`).
fn mk_prop_eq(a: Expr, b: Expr) -> Expr {
    crate::data::vocab::expr3::mk_prop_eq(a, b)
}

fn expected(h: Expr, ty: Expr) -> Expr {
    crate::grind::meta_calls::mk_expected_prop_hint(h, ty)
}

/// `mkLeIffProof leInst ltInst isPreorderInst orderedRingInst lhs rhs lhs' rhs'`.
#[allow(clippy::too_many_arguments)]
pub fn mk_le_iff_proof(
    m: &mut RingM<'_>,
    le_inst: Expr,
    lt_inst: Expr,
    is_preorder_inst: Expr,
    ordered_ring_inst: Expr,
    lhs: RingExpr,
    rhs: RingExpr,
    lhs2: RingExpr,
    rhs2: RingExpr,
) -> Res<Expr> {
    let ring = get_comm_ring(m)?;
    let r = ring.to_ring();
    let vars =
        crate::grind::arith::comm_ring::types::comm_ring_state_vars(&get_comm_ring_state(m)?)
            .clone();
    let nr = norm(&vars, lhs, rhs, lhs2, rhs2);
    let ctx = to_context_expr(&mut RingArith(m), nr.vars())?;
    let h = apps(
        cnst(LE_NORM_EXPR.get(), r.u()),
        [
            r.r#type().clone(),
            ring.comm_ring_inst().clone(),
            le_inst.clone(),
            lt_inst,
            is_preorder_inst,
            ordered_ring_inst,
        ],
    );
    let h = apps(
        h,
        [
            ctx,
            ring_expr(&nr.lhs()),
            ring_expr(&nr.rhs()),
            ring_expr(&nr.lhs_prime()),
            ring_expr(&nr.rhs_prime()),
            refl_true(),
        ],
    );
    let le_fn = apps(cnst(LE.get(), r.u()), [r.r#type().clone(), le_inst]);
    let vs = nr.vars().clone();
    let a = denote_prime(m, &vs, nr.lhs())?;
    let b = denote_prime(m, &vs, nr.rhs())?;
    let le = apps(le_fn.clone(), [a, b]);
    let a = denote_prime(m, &vs, nr.lhs_prime())?;
    let b = denote_prime(m, &vs, nr.rhs_prime())?;
    let le2 = apps(le_fn, [a, b]);
    Ok(expected(h, mk_prop_eq(le, le2)))
}

/// `mkLtIffProof leInst ltInst lawfulOrdLtInst isPreorderInst orderedRingInst lhs rhs lhs' rhs'`.
#[allow(clippy::too_many_arguments)]
pub fn mk_lt_iff_proof(
    m: &mut RingM<'_>,
    le_inst: Expr,
    lt_inst: Expr,
    lawful_ord_lt_inst: Expr,
    is_preorder_inst: Expr,
    ordered_ring_inst: Expr,
    lhs: RingExpr,
    rhs: RingExpr,
    lhs2: RingExpr,
    rhs2: RingExpr,
) -> Res<Expr> {
    let ring = get_comm_ring(m)?;
    let r = ring.to_ring();
    let vars =
        crate::grind::arith::comm_ring::types::comm_ring_state_vars(&get_comm_ring_state(m)?)
            .clone();
    let nr = norm(&vars, lhs, rhs, lhs2, rhs2);
    let ctx = to_context_expr(&mut RingArith(m), nr.vars())?;
    let h = apps(
        cnst(LT_NORM_EXPR.get(), r.u()),
        [
            r.r#type().clone(),
            ring.comm_ring_inst().clone(),
            le_inst,
            lt_inst.clone(),
            lawful_ord_lt_inst,
            is_preorder_inst,
            ordered_ring_inst,
        ],
    );
    let h = apps(
        h,
        [
            ctx,
            ring_expr(&nr.lhs()),
            ring_expr(&nr.rhs()),
            ring_expr(&nr.lhs_prime()),
            ring_expr(&nr.rhs_prime()),
            refl_true(),
        ],
    );
    let lt_fn = apps(cnst(LT.get(), r.u()), [r.r#type().clone(), lt_inst]);
    let vs = nr.vars().clone();
    let a = denote_prime(m, &vs, nr.lhs())?;
    let b = denote_prime(m, &vs, nr.rhs())?;
    let lt = apps(lt_fn.clone(), [a, b]);
    let a = denote_prime(m, &vs, nr.lhs_prime())?;
    let b = denote_prime(m, &vs, nr.rhs_prime())?;
    let lt2 = apps(lt_fn, [a, b]);
    Ok(expected(h, mk_prop_eq(lt, lt2)))
}

/// `@Eq type`, at the ring's universe.
fn eq_fn(u: &Level, ty: &Expr) -> Expr {
    Expr::app(
        Expr::r#const(
            EQ.get().clone(),
            List::from_vec(vec![Level::succ(u.clone())]),
        ),
        ty.clone(),
    )
}

/// `mkTermEqProof e e'`: `e.denote ctx = e'.denote ctx` when both normalize alike.
pub fn mk_term_eq_proof(m: &mut RingM<'_>, e: RingExpr, e2: RingExpr) -> Res<Expr> {
    let ring = get_comm_ring(m)?;
    let r = ring.to_ring();
    let vars =
        crate::grind::arith::comm_ring::types::comm_ring_state_vars(&get_comm_ring_state(m)?)
            .clone();
    let zero = RingExpr::num(Int::from_i64(0));
    let nr = norm(&vars, e, zero.clone(), e2, zero);
    let ctx = to_context_expr(&mut RingArith(m), nr.vars())?;
    let h = apps(
        cnst(EQ_OF_TO_POLY_EQ.get(), r.u()),
        [r.r#type().clone(), ring.comm_ring_inst().clone()],
    );
    let h = apps(
        h,
        [
            ctx,
            ring_expr(&nr.lhs()),
            ring_expr(&nr.lhs_prime()),
            refl_true(),
        ],
    );
    let f = eq_fn(r.u(), r.r#type());
    let vs = nr.vars().clone();
    let a = denote_prime(m, &vs, nr.lhs())?;
    let b = denote_prime(m, &vs, nr.lhs_prime())?;
    Ok(expected(h, apps(f, [a, b])))
}

/// `mkNonCommLeIffProof leInst ltInst isPreorderInst orderedRingInst lhs rhs lhs' rhs'`.
#[allow(clippy::too_many_arguments)]
pub fn mk_non_comm_le_iff_proof(
    n: &mut NonCommRingM<'_>,
    le_inst: Expr,
    lt_inst: Expr,
    is_preorder_inst: Expr,
    ordered_ring_inst: Expr,
    lhs: RingExpr,
    rhs: RingExpr,
    lhs2: RingExpr,
    rhs2: RingExpr,
) -> Res<Expr> {
    let ring = nc_get_ring(n)?;
    let vars = nc_get_ring_state(n)?.vars().clone();
    let nr = norm(&vars, lhs, rhs, lhs2, rhs2);
    let ctx = to_context_expr(&mut NcRingArith(n), nr.vars())?;
    let h = apps(
        cnst(LE_NORM_EXPR_NC.get(), ring.u()),
        [
            ring.r#type().clone(),
            ring.ring_inst().clone(),
            le_inst.clone(),
            lt_inst,
            is_preorder_inst,
            ordered_ring_inst,
        ],
    );
    let h = apps(
        h,
        [
            ctx,
            ring_expr(&nr.lhs()),
            ring_expr(&nr.rhs()),
            ring_expr(&nr.lhs_prime()),
            ring_expr(&nr.rhs_prime()),
            refl_true(),
        ],
    );
    let le_fn = apps(cnst(LE.get(), ring.u()), [ring.r#type().clone(), le_inst]);
    let vs = nr.vars().clone();
    let a = nc_denote_prime(n, &vs, nr.lhs())?;
    let b = nc_denote_prime(n, &vs, nr.rhs())?;
    let le = apps(le_fn.clone(), [a, b]);
    let a = nc_denote_prime(n, &vs, nr.lhs_prime())?;
    let b = nc_denote_prime(n, &vs, nr.rhs_prime())?;
    let le2 = apps(le_fn, [a, b]);
    Ok(expected(h, mk_prop_eq(le, le2)))
}

/// `mkNonCommLtIffProof leInst ltInst lawfulOrdLtInst isPreorderInst orderedRingInst lhs rhs
/// lhs' rhs'`.
#[allow(clippy::too_many_arguments)]
pub fn mk_non_comm_lt_iff_proof(
    n: &mut NonCommRingM<'_>,
    le_inst: Expr,
    lt_inst: Expr,
    lawful_ord_lt_inst: Expr,
    is_preorder_inst: Expr,
    ordered_ring_inst: Expr,
    lhs: RingExpr,
    rhs: RingExpr,
    lhs2: RingExpr,
    rhs2: RingExpr,
) -> Res<Expr> {
    let ring = nc_get_ring(n)?;
    let vars = nc_get_ring_state(n)?.vars().clone();
    let nr = norm(&vars, lhs, rhs, lhs2, rhs2);
    let ctx = to_context_expr(&mut NcRingArith(n), nr.vars())?;
    let h = apps(
        cnst(LT_NORM_EXPR_NC.get(), ring.u()),
        [
            ring.r#type().clone(),
            ring.ring_inst().clone(),
            le_inst,
            lt_inst.clone(),
            lawful_ord_lt_inst,
            is_preorder_inst,
            ordered_ring_inst,
        ],
    );
    let h = apps(
        h,
        [
            ctx,
            ring_expr(&nr.lhs()),
            ring_expr(&nr.rhs()),
            ring_expr(&nr.lhs_prime()),
            ring_expr(&nr.rhs_prime()),
            refl_true(),
        ],
    );
    let lt_fn = apps(cnst(LT.get(), ring.u()), [ring.r#type().clone(), lt_inst]);
    let vs = nr.vars().clone();
    let a = nc_denote_prime(n, &vs, nr.lhs())?;
    let b = nc_denote_prime(n, &vs, nr.rhs())?;
    let lt = apps(lt_fn.clone(), [a, b]);
    let a = nc_denote_prime(n, &vs, nr.lhs_prime())?;
    let b = nc_denote_prime(n, &vs, nr.rhs_prime())?;
    let lt2 = apps(lt_fn, [a, b]);
    Ok(expected(h, mk_prop_eq(lt, lt2)))
}

/// `mkNonCommTermEqProof e e'`.
pub fn mk_non_comm_term_eq_proof(n: &mut NonCommRingM<'_>, e: RingExpr, e2: RingExpr) -> Res<Expr> {
    let ring = nc_get_ring(n)?;
    let vars = nc_get_ring_state(n)?.vars().clone();
    let zero = RingExpr::num(Int::from_i64(0));
    let nr = norm(&vars, e, zero.clone(), e2, zero);
    let ctx = to_context_expr(&mut NcRingArith(n), nr.vars())?;
    let h = apps(
        cnst(EQ_OF_TO_POLY_NC_EQ.get(), ring.u()),
        [ring.r#type().clone(), ring.ring_inst().clone()],
    );
    let h = apps(
        h,
        [
            ctx,
            ring_expr(&nr.lhs()),
            ring_expr(&nr.lhs_prime()),
            refl_true(),
        ],
    );
    let f = eq_fn(ring.u(), ring.r#type());
    let vs = nr.vars().clone();
    let a = nc_denote_prime(n, &vs, nr.lhs())?;
    let b = nc_denote_prime(n, &vs, nr.lhs_prime())?;
    Ok(expected(h, apps(f, [a, b])))
}

/// `toContextExpr vars` (private): the variable context of a ring proof (`RArray` of the
/// variables, or of `↑0` when there are none; `↑0` built only then, as Lean does).
fn to_context_expr<'a, A: crate::sym::arith::monad::ArithM<'a>>(
    d: &mut A,
    vars: &LArray<Expr>,
) -> Res<Expr> {
    use lean_types::lean::meta::sym::arith::types::RingApi as _;
    let ring = d.get_ring()?;
    let vs: Vec<Expr> = vars.iter().cloned().collect();
    let zero = if vs.is_empty() {
        Expr::app(
            crate::sym::arith::functions::get_nat_cast_fn(d)?,
            nat_to_expr(&Nat::small(0)),
        )
    } else {
        Expr::bvar(Nat::small(0))
    };
    crate::sym::arith::to_expr::mk_context(d.meta(), ring.r#type(), &zero, &vs)
}

/// `toSContextExpr' vars` (private): [`to_context_expr`] for a semiring.
fn to_s_context_expr_prime<'a, A: crate::sym::arith::monad::ArithM<'a>>(
    d: &mut A,
    vars: &LArray<Expr>,
) -> Res<Expr> {
    use lean_types::lean::meta::sym::arith::types::SemiringApi as _;
    let semiring = d.get_semiring()?;
    let vs: Vec<Expr> = vars.iter().cloned().collect();
    let zero = if vs.is_empty() {
        Expr::app(
            crate::sym::arith::functions::get_nat_cast_fn_p(d)?,
            nat_to_expr(&Nat::small(0)),
        )
    } else {
        Expr::bvar(Nat::small(0))
    };
    crate::sym::arith::to_expr::mk_context(d.meta(), semiring.r#type(), &zero, &vs)
}

/// The module's closed constants (spec 016): without them the module has no initializer row.
pub mod lean_consts {
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_num_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_num___override";
        fn f_l_lean_name_str_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_str___override";
    }
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.kronQuotientMaxTerms", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.Proof")] pub c_kron_quotient_max_terms "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.kronQuotientMaxTerms" = { boxed(super::KRON_QUOTIENT_MAX_TERMS as usize) } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_sym_arith_functions_0_lean_meta_sym_arith_mknatcastfn_at_00lean_meta_sym_arith_getnatcastfn_x27_at_00_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_toscontextexpr_x27_at_00_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_toscontextexpr_spec_0_spec_0_spec_1_redarg_closed_0 "_private.Lean.Meta.Sym.Arith.Functions.0.Lean.Meta.Sym.Arith.mkNatCastFn._at_.Lean.Meta.Sym.Arith.getNatCastFn'._at_._private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.toSContextExpr'._at_._private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.toSContextExpr.spec_0.spec_0.spec_1._redArg._closed_0" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_sym_arith_functions_0_lean_meta_sym_arith_mknatcastfn_at_00lean_meta_sym_arith_getnatcastfn_x27_at_00_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_toscontextexpr_x27_at_00_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_toscontextexpr_spec_0_spec_0_spec_1_redarg_closed_1 "_private.Lean.Meta.Sym.Arith.Functions.0.Lean.Meta.Sym.Arith.mkNatCastFn._at_.Lean.Meta.Sym.Arith.getNatCastFn'._at_._private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.toSContextExpr'._at_._private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.toSContextExpr.spec_0.spec_0.spec_1._redArg._closed_1" = {
        let x_1 = s("Grind");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.Proof")] pub c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_31();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_0 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_0" = {
        let x_1 = s("_private");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_1 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_1" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_0();
        let x_2 = boxed(0);
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_10 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_10" = {
        let x_1 = s("CommRing");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_11 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_11" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_9();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_12 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_12" = {
        let x_1 = s("Proof");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_13 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_13" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_12();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_11();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_14 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_14" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_13();
        let x_3 = f_l_lean_name_num_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_15 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_15" = {
        let x_1 = c_l_private_lean_meta_sym_arith_functions_0_lean_meta_sym_arith_mknatcastfn_at_00lean_meta_sym_arith_getnatcastfn_x27_at_00_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_toscontextexpr_x27_at_00_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_toscontextexpr_spec_0_spec_0_spec_1_redarg_closed_0();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_14();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_16 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_16" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_3();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_15();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_17 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_17" = {
        let x_1 = c_l_private_lean_meta_sym_arith_functions_0_lean_meta_sym_arith_mknatcastfn_at_00lean_meta_sym_arith_getnatcastfn_x27_at_00_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_toscontextexpr_x27_at_00_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_toscontextexpr_spec_0_spec_0_spec_1_redarg_closed_1();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_16();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_18 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_18" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_17();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_19 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_19" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_18();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_2 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_2" = {
        let x_1 = c_l_private_lean_meta_sym_arith_functions_0_lean_meta_sym_arith_mknatcastfn_at_00lean_meta_sym_arith_getnatcastfn_x27_at_00_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_toscontextexpr_x27_at_00_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_toscontextexpr_spec_0_spec_0_spec_1_redarg_closed_0();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_1();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_20 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_20" = {
        let x_1 = s("termDeclare!__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_21 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_21" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_20();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_19();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_22 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_22" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_23 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_23" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_22();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_24 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_24" = {
        let x_1 = s("declare! ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_25 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_25" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_24();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_26 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_26" = {
        let x_1 = s("ident");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_27 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_27" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_26();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_28 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_28" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_27();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_29 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_29" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_28();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_25();
        let x_3 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_23();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_3 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_3" = {
        let x_1 = s("Meta");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_30 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_30" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_28();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_29();
        let x_3 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_23();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_31 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_31" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_30();
        let x_2 = boxed(1022);
        let x_3 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_21();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_4 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_4" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_3();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_2();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_5 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_5" = {
        let x_1 = s("Tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_6 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_6" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_5();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_4();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_7 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_7" = {
        let x_1 = c_l_private_lean_meta_sym_arith_functions_0_lean_meta_sym_arith_mknatcastfn_at_00lean_meta_sym_arith_getnatcastfn_x27_at_00_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_toscontextexpr_x27_at_00_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_toscontextexpr_spec_0_spec_0_spec_1_redarg_closed_1();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_6();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_8 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_8" = {
        let x_1 = s("Arith");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_9 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.termDeclare!__._closed_9" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_commring_proof_0_lean_meta_grind_arith_commring_termdeclare_x21_00_closed_7();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
}
