//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Proof.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache
//! 2.0): the proof terms of the ring solver: the stepwise certificates of equations (`EqCnstr.toExprProof`) and polynomial derivations,
//! the contradictions, the implied equalities, and the normalization proofs of (in)equalities other solvers ask for.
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
use crate::sym::arith::to_expr::{int_to_expr, mon_expr, nat_to_expr, poly_expr, ring_expr};
use crate::sym::arith::var_rename::{
    expr_collect_vars, expr_rename_vars, renamed_mon, renamed_poly, vars_of_mon, vars_of_poly,
};
use lean_obj::{Int, LArray, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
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
use slean_base::heartbeats::int;
use slean_base::number::{Integer, Natural};
use slean_base::ring::{Mon, Poly};
use slean_base::sync::Arc;
use slean_init::tactics::init::grind::ring::comm_solver::number;
use slean_meta_arena::grind::comm_ring::cnstr::{EqWhy, Step};
use slean_meta_arena::lean_map::{Key, Map};
use slean_rt::containers::HashSetExt;
use std::collections::BTreeSet;

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.CommRing.Proof";

names! {
    CORE = "Lean.Grind.CommRing.Stepwise.core";
    CORE_C = "Lean.Grind.CommRing.Stepwise.coreC";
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
}

/// An argument of a theorem's.
enum Arg<'a> {
    Int(&'a Integer),
    Nat(&'a Natural),
    Poly(&'a Poly),
    Mon(&'a Mon),
    Expr(&'a RingExpr),
    SExpr(&'a RingExpr),
    /// `eagerReflBoolTrue`
    Rfl,
    Eq(&'a Eqn),
    /// `mkEqProof a b`, `mkDiseqProof a b`
    Given(&'a Given, fn(&mut GoalM<'_>, Expr, Expr) -> Res<Expr>),
    Done(Expr),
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
    /// `f` on `args`, each worked out in turn.
    fn on(&mut self, m: &mut RingM<'_>, mut f: Expr, args: &[Arg<'_>]) -> Res<Expr> {
        for arg in args {
            let x = match arg {
                Arg::Int(k) => int_to_expr(&number(*k)),
                Arg::Nat(k) => nat_to_expr(&number(*k)),
                Arg::Poly(p) => declare(&mut self.polys, (*p).clone(), m.inner_mut()),
                Arg::Mon(x) => declare(&mut self.mons, (*x).clone(), m.inner_mut()),
                Arg::Expr(e) => declare(&mut self.exprs, Term((*e).clone()), m.inner_mut()),
                Arg::SExpr(e) => declare(&mut self.sexprs, Term((*e).clone()), m.inner_mut()),
                Arg::Rfl => refl_true(),
                Arg::Eq(c) => self.eq(m, c)?,
                Arg::Given(of, proof) => proof(m.inner_mut(), of.a.clone(), of.b.clone())?,
                Arg::Done(h) => h.clone(),
            };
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
        use Arg::{Eq, Int as I, Mon as M, Nat as N, Poly as P, Rfl};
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
                let h = self.prefix(CORE.get(), CORE_C.get());
                self.on(
                    m,
                    h,
                    &[Arg::Expr(&g.ra), Arg::Expr(&g.rb), P(&c.p), Rfl, given],
                )
            }
            EqWhy::Superpose((k1, m1), c1, (k2, m2), c2) => {
                let h = self.prefix(SUPERPOSE.get(), SUPERPOSE_C.get());
                let args = [I(k1), M(m1), P(&c1.p), I(k2), M(m2), P(&c2.p), P(&c.p), Rfl];
                let h = self.on(m, h, &args)?;
                self.on(m, h, &[Eq(c1), Eq(c2)])
            }
            EqWhy::Simp(k1, c1, (k2, m2), c2) => {
                let h = self.prefix(SIMP.get(), SIMP_C.get());
                let args = [I(k1), P(&c1.p), I(k2), M(m2), P(&c2.p), P(&c.p), Rfl];
                let h = self.on(m, h, &args)?;
                self.on(m, h, &[Eq(c1), Eq(c2)])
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

    /// `derivToExprProof d` (private): `(k, p₀, h)` with `h : k * p₀ = d.p`.
    fn derivation(&mut self, m: &mut RingM<'_>, d: &Derived) -> Res<(Integer, Poly, Expr)> {
        use Arg::{Done, Int as I, Mon as M, Nat as N, Poly as P, Rfl};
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
                Step::Simp(k1, of, (k2, m2), c) => {
                    let h2 = self.eq(m, c)?;
                    let f = match *k1 == Integer::ONE {
                        true => self.prefix(D_STEP1.get(), D_STEP1_C.get()),
                        false => {
                            let f = self.prefix(D_STEPK.get(), D_STEPK_C.get());
                            self.on(m, f, &[I(k1)])?
                        }
                    };
                    let args = [I(&k), P(&p0), P(&of.p), I(k2), M(m2), P(&c.p), P(&d.p), Rfl];
                    let f = self.on(m, f, &args)?;
                    h = self.on(m, f, &[Done(h), Done(h2)])?;
                    k = int(k1 * &k);
                }
                Step::NormEq0(of, c) => {
                    let h2 = self.eq(m, c)?;
                    let Some(a) = c.p.as_num().map(|a| a.magnitude().clone()) else {
                        // (one that a program made by hand. `ProofM` has a state: the step gives the triple's default, and the next goes on with it)
                        report_panic(&format!(
                            "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.Arith.CommRing.derivToExprProof {MODULE}:215:24: unreachable code has been reached"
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
        let polys = self.polys.iter();
        let polys = polys.map(|(p, x)| (poly_expr(&renamed_poly(p, &renamed)), x));
        let h = lets(h, polys, N_P.get(), POLY.get());
        let mons = self.mons.iter();
        let mons = mons.map(|(k, x)| (mon_expr(&renamed_mon(k, &renamed)), x));
        let h = lets(h, mons, N_M.get(), MON.get());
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
