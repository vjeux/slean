//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/Proof.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0):
//! the proof terms of linarith's constraints and of the ring's that they come of (`toExprProof`), what closes a goal or gives an equality
//! (`setInconsistent`, `propagateImpEq`), and the decisions that a conflict depends on (`collectDecVars`).
//!
//! Every `(← …)` of a Lean `mkAppN` runs in source order here too: a declaration gets a fresh free variable where it's first named. The
//! declarations stand in Lean's `Std.HashMap`s, whose order `mkContext` shows ([`Map`]). A program's own `ProofM` has them in its state
//! ([`super::entries`]).

use super::den::power;
use super::known::{Cnstr, Diseq, Eqn, Given, Ineq, RingDiseq, RingEqn, RingIneq, Unsat};
use super::linear_m::{self as lm, get_struct};
use super::of_nat_module::{get_nat_struct, of_nat_module};
use super::store;
use super::var::denote_poly;
use crate::data::panic::option_expr;
use crate::grind::ac::proof::{declare, fresh_fvar, let_in, lets, rfl_true};
use crate::grind::arith::comm_ring::proof::{Term as RingTerm, terms, vars_of_terms};
use crate::grind::handles::{Res, panic_goal, throw_error};
use crate::grind::util::apps;
use crate::grind::var_rename::{found_vars_to_array, mk_var_rename};
use crate::m;
use crate::meta::app_builder::exports::{mk_of_eq_false_core_e, mk_of_eq_true_core_e};
use crate::sym::arith::to_expr::{int_to_expr, nat_to_expr, poly_expr};
use crate::sym::arith::var_rename::{renamed_poly, vars_of_poly};
use lean_obj::monad::MonadHandle as _;
use lean_obj::{Int, LArray, Nat, Value};
use lean_types::init::grind::ordered::linarith::{Expr as LinExpr, ExprApi as LinExprApi};
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::{BinderInfo, Expr, FVarId};
use lean_types::lean::meta::tactic::grind::arith::linear::of_nat_module::Context as NatContext;
use lean_types::lean::meta::tactic::grind::arith::linear::types::NatStruct;
use lean_types::monad::{GoalM, LinearM, OfNatModuleM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::linarith::Poly;
use slean_base::number::{Integer, Natural};
use slean_base::ring::{Modulo, Poly as RingPoly};
use slean_base::sync::Arc;
use slean_meta_arena::grind::linear::cnstr::{DiseqWhy, EqWhy, IneqWhy, RingWhy};
use slean_meta_arena::grind::named::Names as _;
use slean_meta_arena::lean_map::{Key, Map};
use slean_rt::containers::HashSetExt as _;
use slean_rt::containers::name::fvar_cmp;
use std::collections::BTreeSet;

names! {
    LT_NORM = "Lean.Grind.Linarith.lt_norm";
    LE_NORM = "Lean.Grind.Linarith.le_norm";
    NOT_LE_NORM = "Lean.Grind.Linarith.not_le_norm";
    NOT_LT_NORM = "Lean.Grind.Linarith.not_lt_norm";
    CR_LT_INT_MODULE = "Lean.Grind.CommRing.lt_int_module";
    CR_LE_INT_MODULE = "Lean.Grind.CommRing.le_int_module";
    OF_LT = "Lean.Grind.IntModule.OfNatModule.of_lt";
    OF_LE = "Lean.Grind.IntModule.OfNatModule.of_le";
    OF_NOT_LE = "Lean.Grind.IntModule.OfNatModule.of_not_le";
    OF_NOT_LT = "Lean.Grind.IntModule.OfNatModule.of_not_lt";
    OF_EQ = "Lean.Grind.IntModule.OfNatModule.of_eq";
    OF_DISEQ = "Lean.Grind.IntModule.OfNatModule.of_diseq";
    LT_LT_COMBINE = "Lean.Grind.Linarith.lt_lt_combine";
    LE_LT_COMBINE = "Lean.Grind.Linarith.le_lt_combine";
    LE_LE_COMBINE = "Lean.Grind.Linarith.le_le_combine";
    ZERO_LT_ONE = "Lean.Grind.Linarith.zero_lt_one";
    LE_OF_EQ = "Lean.Grind.Linarith.le_of_eq";
    CR_EQ_INT_MODULE = "Lean.Grind.CommRing.eq_int_module";
    DISEQ_SPLIT_RESOLVE = "Lean.Grind.Linarith.diseq_split_resolve";
    DISEQ_NORM = "Lean.Grind.Linarith.diseq_norm";
    CR_DISEQ_INT_MODULE = "Lean.Grind.CommRing.diseq_int_module";
    DISEQ_NEG = "Lean.Grind.Linarith.diseq_neg";
    EQ_DISEQ_SUBST = "Lean.Grind.Linarith.eq_diseq_subst";
    EQ_DISEQ_SUBST1 = "Lean.Grind.Linarith.eq_diseq_subst1";
    EQ_NORM = "Lean.Grind.Linarith.eq_norm";
    EQ_NEG = "Lean.Grind.Linarith.eq_neg";
    EQ_COEFF = "Lean.Grind.Linarith.eq_coeff";
    EQ_EQ_SUBST = "Lean.Grind.Linarith.eq_eq_subst";
    LT_UNSAT = "Lean.Grind.Linarith.lt_unsat";
    DISEQ_UNSAT = "Lean.Grind.Linarith.diseq_unsat";
    CR_LT_NORM = "Lean.Grind.CommRing.lt_norm";
    CR_LE_NORM = "Lean.Grind.CommRing.le_norm";
    CR_NOT_LE_NORM = "Lean.Grind.CommRing.not_le_norm";
    CR_NOT_LT_NORM = "Lean.Grind.CommRing.not_lt_norm";
    CR_LT_MUL = "Lean.Grind.CommRing.lt_mul";
    CR_LE_MUL = "Lean.Grind.CommRing.le_mul";
    CR_INV_INT_EQ = "Lean.Grind.CommRing.inv_int_eq'";
    CR_LT_CANCEL_VAR = "Lean.Grind.CommRing.lt_cancel_var";
    CR_LE_CANCEL_VAR = "Lean.Grind.CommRing.le_cancel_var";
    CR_EQ_NORM = "Lean.Grind.CommRing.eq_norm";
    CR_STEPWISE_INV = "Lean.Grind.CommRing.Stepwise.inv";
    CR_STEPWISE_EQ_MUL = "Lean.Grind.CommRing.Stepwise.eq_mul";
    CR_EQ_CANCEL_VAR = "Lean.Grind.CommRing.eq_cancel_var";
    CR_DISEQ_NORM = "Lean.Grind.CommRing.diseq_norm";
    CR_STEPWISE_DISEQ_MUL = "Lean.Grind.CommRing.Stepwise.diseq_mul";
    CR_DISEQ_CANCEL_VAR = "Lean.Grind.CommRing.diseq_cancel_var";
    LIN_EXPR = "Lean.Grind.Linarith.Expr";
    LIN_POLY = "Lean.Grind.Linarith.Poly";
    CR_EXPR = "Lean.Grind.CommRing.Expr";
    CR_POLY = "Lean.Grind.CommRing.Poly";
    RARRAY = "Lean.RArray";
    IMP_EQ = "Lean.Grind.Linarith.imp_eq";
    H = "h";
    N_E = "e";
    N_P = "p";
    N_RE = "re";
    N_RP = "rp";
    N_CTX = "ctx";
    N_RCTX = "rctx";
}

fn cnst(n: &Name, u: &lean_types::lean::level::Level) -> Expr {
    Expr::r#const(n.clone(), List::from_vec(vec![u.clone()]))
}

/// `toExpr (k : Nat)`.
pub(crate) fn nat_e(k: &Nat) -> Expr {
    nat_to_expr(k)
}

/// An expression of the module's as a key of `exprDecls` (`instHashableExpr`, `instBEqExpr`).
pub(super) struct Term(pub(super) LinExpr);

impl PartialEq for Term {
    fn eq(&self, other: &Term) -> bool {
        use lean_types::init::grind::ordered::linarith::lean_grind_linarith_inst_beq_expr_beq as beq;
        beq::<crate::data::derive_rt::Rt>(&self.0, &other.0)
    }
}

impl Key for Term {
    fn hash(&self) -> u64 {
        crate::derived::lean_meta_grind_arith_linear_inst_hashable_expr_lean_hash(&self.0)
    }
}

/// An instance of the structure that a theorem asks for.
#[derive(Clone, Copy)]
enum Inst {
    IntModule,
    NoNatDiv,
    Le,
    Lt,
    LawfulLt,
    Preorder,
    LinearOrder,
    OrderedAdd,
    Ring,
    CommRing,
    OrderedRing,
}

impl Inst {
    fn get(self, m: &mut LinearM<'_>) -> Res<Expr> {
        match self {
            Inst::IntModule => Ok(get_struct(m)?.int_module_inst().clone()),
            Inst::NoNatDiv => lm::get_no_nat_div_inst(m),
            Inst::Le => lm::get_le_inst(m),
            Inst::Lt => lm::get_lt_inst(m),
            Inst::LawfulLt => lm::get_lawful_order_lt_inst(m),
            Inst::Preorder => lm::get_is_preorder_inst(m),
            Inst::LinearOrder => lm::get_is_linear_order_inst(m),
            Inst::OrderedAdd => lm::get_ordered_add_inst(m),
            Inst::Ring => lm::get_ring_inst(m),
            Inst::CommRing => lm::get_comm_ring_inst(m),
            Inst::OrderedRing => lm::get_ordered_ring_inst(m),
        }
    }
}

/// What a theorem's first arguments are, behind the type and before the context: `mkIntModThmPrefix`, `mkCommRingThmPrefix` and the like.
mod asks {
    use super::Inst::{self, *};

    pub(super) const MODULE: &[Inst] = &[IntModule];
    pub(super) const MODULE_NO_DIV: &[Inst] = &[IntModule, NoNatDiv];
    pub(super) const MODULE_PRE: &[Inst] = &[IntModule, Le, Lt, LawfulLt, Preorder];
    pub(super) const MODULE_PRE_ORD: &[Inst] = &[IntModule, Le, Preorder, OrderedAdd];
    pub(super) const MODULE_LAWFUL: &[Inst] = &[IntModule, Le, Lt, LawfulLt, Preorder, OrderedAdd];
    pub(super) const MODULE_LINEAR: &[Inst] =
        &[IntModule, Le, Lt, LawfulLt, LinearOrder, OrderedAdd];
    pub(super) const ONE: &[Inst] = &[Ring, Le, Lt, LawfulLt, Preorder, OrderedRing];
    pub(super) const RING: &[Inst] = &[CommRing];
    pub(super) const RING_NO_DIV: &[Inst] = &[CommRing, NoNatDiv];
    pub(super) const RING_LE: &[Inst] = &[CommRing, Le];
    pub(super) const RING_LT: &[Inst] = &[CommRing, Lt];
    pub(super) const RING_PRE_ORD: &[Inst] = &[CommRing, Le, Lt, Preorder, OrderedRing];
    pub(super) const RING_LAWFUL: &[Inst] = &[CommRing, Le, Lt, LawfulLt, Preorder, OrderedRing];
    pub(super) const RING_LINEAR: &[Inst] = &[CommRing, Le, Lt, LawfulLt, LinearOrder, OrderedRing];
}

/// An argument of a theorem's.
enum Arg<'a> {
    Int(&'a Integer),
    Nat(&'a Natural),
    Var(&'a Natural),
    Poly(&'a Poly),
    Expr(&'a LinExpr),
    /// `.zero`
    Zero,
    RingVar(&'a Natural),
    RingPoly(&'a RingPoly),
    RingExpr(&'a RingExpr),
    /// `eagerReflBoolTrue`
    Rfl,
    Ineq(&'a Ineq),
    Eq(&'a Eqn),
    Diseq(&'a Diseq),
    RingIneq(&'a RingIneq),
    RingEq(&'a RingEqn),
    RingDiseq(&'a RingDiseq),
    /// `mkOfEqTrueCore e (← mkEqTrueProof e)`
    True(&'a Expr),
    /// `mkOfEqFalseCore e (← mkEqFalseProof e)`
    False(&'a Expr),
    /// `mkEqProof a b`
    AreEqual(&'a Expr, &'a Expr),
    /// `mkDiseqProof a b`
    AreNotEqual(&'a Expr, &'a Expr),
    Done(Expr),
}

/// `mkOfEqTrueCore e (← mkEqTrueProof e)`
fn is_true(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    let h = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
    Ok(mk_of_eq_true_core_e(e.clone(), h))
}

/// `mkOfEqFalseCore e (← mkEqFalseProof e)`
fn is_false(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    let h = crate::grind::goal_types::mk_eq_false_proof(g, e.clone())?;
    Ok(mk_of_eq_false_core_e(e.clone(), h))
}

/// What a theorem's argument declares.
pub(super) enum Decl<'a> {
    Var(&'a Natural),
    Poly(&'a Poly),
    Expr(&'a LinExpr),
    RingVar(&'a Natural),
    RingPoly(&'a RingPoly),
    RingExpr(&'a RingExpr),
}

/// `ProofM`'s state: the solver's own ([`Maps`]), or that of a program's own `ProofM`.
pub(super) trait SoFar {
    /// The proof of the constraint at this address, if there's one.
    fn proof(&self, at: usize, g: &mut GoalM<'_>) -> Option<Expr>;
    fn add_proof(&mut self, at: usize, h: Expr, g: &mut GoalM<'_>);
    /// The free variable that stands for `what`: a new one where it's named first.
    fn declared(&mut self, what: Decl<'_>, g: &mut GoalM<'_>) -> Expr;
}

/// The solver's own state.
#[derive(Default)]
struct Maps {
    /// The proofs so far, by the constraint's address, as in Lean: whoever asks for one holds it.
    cache: FxHashMap<usize, Expr>,
    vars: Map<Natural, Expr>,
    polys: Map<Poly, Expr>,
    exprs: Map<Term, Expr>,
    ring_vars: Map<Natural, Expr>,
    ring_polys: Map<RingPoly, Expr>,
    ring_exprs: Map<RingTerm, Expr>,
}

impl SoFar for Maps {
    fn proof(&self, at: usize, _: &mut GoalM<'_>) -> Option<Expr> {
        self.cache.get(&at).cloned()
    }

    fn add_proof(&mut self, at: usize, h: Expr, _: &mut GoalM<'_>) {
        self.cache.insert(at, h);
    }

    fn declared(&mut self, what: Decl<'_>, g: &mut GoalM<'_>) -> Expr {
        match what {
            Decl::Var(x) => declare(&mut self.vars, x.clone(), g),
            Decl::Poly(p) => declare(&mut self.polys, p.clone(), g),
            Decl::Expr(e) => declare(&mut self.exprs, Term(e.clone()), g),
            Decl::RingVar(x) => declare(&mut self.ring_vars, x.clone(), g),
            Decl::RingPoly(p) => declare(&mut self.ring_polys, p.clone(), g),
            Decl::RingExpr(e) => declare(&mut self.ring_exprs, RingTerm(e.clone()), g),
        }
    }
}

/// `ProofM`'s context and state.
pub(super) struct Proof<S> {
    pub(super) ctx: Expr,
    pub(super) ring_ctx: Expr,
    pub(super) so_far: S,
}

impl<S: SoFar> Proof<S> {
    /// The theorem `name` with its type and the instances `asks`, and the context of the module's variables or, for `RING…`, of the ring's.
    fn thm(&self, m: &mut LinearM<'_>, name: &Name, asks: &[Inst]) -> Res<Expr> {
        let s = get_struct(m)?;
        let mut h = Expr::app(cnst(name, s.u()), s.r#type().clone());
        for inst in asks {
            h = Expr::app(h, inst.get(m)?);
        }
        let ctx = match asks[0] {
            Inst::CommRing => &self.ring_ctx,
            _ => &self.ctx,
        };
        Ok(Expr::app(h, ctx.clone()))
    }

    /// `f` on `args`, each worked out in turn.
    fn on(&mut self, m: &mut LinearM<'_>, mut f: Expr, args: &[Arg<'_>]) -> Res<Expr> {
        for arg in args {
            let g = m.inner_mut();
            let x = match arg {
                Arg::Int(k) => int_to_expr(&Int::from(*k)),
                Arg::Nat(k) => nat_to_expr(&Nat::from(*k)),
                Arg::Var(x) => self.so_far.declared(Decl::Var(x), g),
                Arg::Poly(p) => self.so_far.declared(Decl::Poly(p), g),
                Arg::Expr(e) => self.so_far.declared(Decl::Expr(e), g),
                Arg::Zero => self.so_far.declared(Decl::Expr(&LinExpr::zero()), g),
                Arg::RingVar(x) => self.so_far.declared(Decl::RingVar(x), g),
                Arg::RingPoly(p) => self.so_far.declared(Decl::RingPoly(p), g),
                Arg::RingExpr(e) => self.so_far.declared(Decl::RingExpr(e), g),
                Arg::Rfl => rfl_true(),
                Arg::Ineq(c) => self.ineq(m, c)?,
                Arg::Eq(c) => self.eq(m, c)?,
                Arg::Diseq(c) => self.diseq(m, c)?,
                Arg::RingIneq(c) => self.ring_ineq(m, c)?,
                Arg::RingEq(c) => self.ring_eq(m, c)?,
                Arg::RingDiseq(c) => self.ring_diseq(m, c)?,
                Arg::True(e) => is_true(g, e)?,
                Arg::False(e) => is_false(g, e)?,
                Arg::AreEqual(a, b) => {
                    crate::grind::proof::mk_eq_proof(g, (*a).clone(), (*b).clone())?
                }
                Arg::AreNotEqual(a, b) => {
                    crate::grind::diseq::mk_diseq_proof(g, (*a).clone(), (*b).clone())?
                }
                Arg::Done(h) => h.clone(),
            };
            f = Expr::app(f, x);
        }
        Ok(f)
    }

    /// `caching c k` (private)
    fn caching(
        &mut self,
        m: &mut LinearM<'_>,
        at: usize,
        k: impl FnOnce(&mut Self, &mut LinearM<'_>) -> Res<Expr>,
    ) -> Res<Expr> {
        if let Some(h) = self.so_far.proof(at, m.inner_mut()) {
            return Ok(h);
        }
        let h = k(self, m)?;
        self.so_far.add_proof(at, h.clone(), m.inner_mut());
        Ok(h)
    }

    /// `mkFieldChar0ThmPrefix declName` (private), on `val`: a proof that `val * val⁻¹` is 1.
    fn inverse(&mut self, m: &mut LinearM<'_>, val: &Integer) -> Res<Expr> {
        let s = get_struct(m)?;
        let field = option_expr(s.field_inst_q());
        let char = match s.char_inst_q().get() {
            Some(c) => c.fst().clone(),
            None => option_expr(&LOption::none()),
        };
        let h = cnst(CR_INV_INT_EQ.get(), s.u());
        let h = apps(h, [s.r#type().clone(), field, char]);
        self.on(m, h, &[Arg::Int(val), Arg::Rfl])
    }

    /// `cancelDen c val x n` of a constraint that's `p` then, `of.p` before: by `mul` from `c` times `val ^ n`, by `cancel` from that.
    fn without_inverse(
        &mut self,
        m: &mut LinearM<'_>,
        [mul, cancel]: [(&Name, &[Inst]); 2],
        (of, c): (&RingPoly, Arg<'_>),
        (val, x, n): (&Integer, &Natural, &Natural),
        p: &RingPoly,
    ) -> Res<Expr> {
        use Arg::{Done, Int, Rfl, RingPoly, RingVar};
        let h = self.thm(m, mul.0, mul.1)?;
        let power = power(val, n);
        let p1 = Decl::RingPoly(&of.mul_const(&power, Modulo(None)));
        let p1 = self.so_far.declared(p1, m.inner_mut());
        let args = [RingPoly(of), Int(&power), Done(p1.clone()), Rfl, c];
        let h = self.on(m, h, &args)?;
        let one = self.inverse(m, val)?;
        let f = self.thm(m, cancel.0, cancel.1)?;
        let args = [
            Int(val),
            RingVar(x),
            Done(p1),
            RingPoly(p),
            Rfl,
            Done(one),
            Done(h),
        ];
        self.on(m, f, &args)
    }

    /// `c.toExprProof`
    pub(super) fn ring_ineq(&mut self, m: &mut LinearM<'_>, c: &RingIneq) -> Res<Expr> {
        use Arg::{False, Rfl, RingExpr as E, RingPoly as P, True};
        match &c.why {
            RingWhy::Given(Given::RingOne { e, lhs, rhs, not }) => {
                let h = match (not, c.strict) {
                    (false, true) => self.thm(m, CR_LT_NORM.get(), asks::RING_LAWFUL)?,
                    (false, false) => self.thm(m, CR_LE_NORM.get(), asks::RING_PRE_ORD)?,
                    (true, true) => self.thm(m, CR_NOT_LE_NORM.get(), asks::RING_LINEAR)?,
                    (true, false) => self.thm(m, CR_NOT_LT_NORM.get(), asks::RING_LINEAR)?,
                };
                let fact = if *not { False(e) } else { True(e) };
                self.on(m, h, &[E(lhs), E(rhs), P(&c.p), Rfl, fact])
            }
            RingWhy::CancelDen(of, val, x, n) => {
                let by = match of.strict {
                    true => [
                        (CR_LT_MUL.get(), asks::RING_LAWFUL),
                        (CR_LT_CANCEL_VAR.get(), asks::RING_LT),
                    ],
                    false => [
                        (CR_LE_MUL.get(), asks::RING_PRE_ORD),
                        (CR_LE_CANCEL_VAR.get(), asks::RING_LE),
                    ],
                };
                self.without_inverse(m, by, (&of.p, Arg::RingIneq(of)), (val, x, n), &c.p)
            }
            _ => unreachable!("an inequality of a ring's"),
        }
    }

    /// `c.toExprProof`
    pub(super) fn ring_eq(&mut self, m: &mut LinearM<'_>, c: &RingEqn) -> Res<Expr> {
        use Arg::{AreEqual, Done, Rfl, RingExpr as E, RingPoly as P};
        match &c.why {
            RingWhy::Given(Given::RingTwo { a, b, ra, rb }) => {
                let h = self.thm(m, CR_EQ_NORM.get(), asks::RING)?;
                self.on(m, h, &[E(ra), E(rb), P(&c.p), Rfl, AreEqual(a, b)])
            }
            RingWhy::Symm(of) => {
                let h = self.ring_eq(m, of)?;
                let f = self.thm(m, CR_STEPWISE_INV.get(), asks::RING)?;
                self.on(m, f, &[P(&of.p), P(&c.p), Rfl, Done(h)])
            }
            RingWhy::CancelDen(of, val, x, n) => {
                let by = [
                    (CR_STEPWISE_EQ_MUL.get(), asks::RING),
                    (CR_EQ_CANCEL_VAR.get(), asks::RING),
                ];
                self.without_inverse(m, by, (&of.p, Arg::RingEq(of)), (val, x, n), &c.p)
            }
            _ => unreachable!("an equation of a ring's"),
        }
    }

    /// `c.toExprProof`
    pub(super) fn ring_diseq(&mut self, m: &mut LinearM<'_>, c: &RingDiseq) -> Res<Expr> {
        use Arg::{AreNotEqual, Rfl, RingExpr as E, RingPoly as P};
        match &c.why {
            RingWhy::Given(Given::RingTwo { a, b, ra, rb }) => {
                let h = self.thm(m, CR_DISEQ_NORM.get(), asks::RING)?;
                self.on(m, h, &[E(ra), E(rb), P(&c.p), Rfl, AreNotEqual(a, b)])
            }
            RingWhy::CancelDen(of, val, x, n) => {
                let by = [
                    (CR_STEPWISE_DISEQ_MUL.get(), asks::RING_NO_DIV),
                    (CR_DISEQ_CANCEL_VAR.get(), asks::RING),
                ];
                self.without_inverse(m, by, (&of.p, Arg::RingDiseq(of)), (val, x, n), &c.p)
            }
            _ => unreachable!("a disequality of a ring's"),
        }
    }

    /// `lt_norm` or `le_norm`
    fn norm(&self, m: &mut LinearM<'_>, strict: bool) -> Res<Expr> {
        match strict {
            true => self.thm(m, LT_NORM.get(), asks::MODULE_LAWFUL),
            false => self.thm(m, LE_NORM.get(), asks::MODULE_PRE_ORD),
        }
    }

    /// `not_le_norm` or `not_lt_norm`
    fn not_norm(&self, m: &mut LinearM<'_>, strict: bool) -> Res<Expr> {
        let name = if strict {
            NOT_LE_NORM.get()
        } else {
            NOT_LT_NORM.get()
        };
        self.thm(m, name, asks::MODULE_LINEAR)
    }

    /// `c.toExprProof`
    pub(super) fn ineq(&mut self, m: &mut LinearM<'_>, c: &Ineq) -> Res<Expr> {
        let at = Arc::as_ptr(c).addr();
        self.caching(m, at, |p, m| p.ineq_core(m, c))
    }

    fn ineq_core(&mut self, m: &mut LinearM<'_>, c: &Ineq) -> Res<Expr> {
        use Arg::{
            AreEqual, Done, Expr as E, False, Ineq as I, Poly as P, Rfl, RingPoly, True, Zero,
        };
        let strict = c.strict;
        match &c.why {
            IneqWhy::Given(Given::Core { e, lhs, rhs }) => {
                let h = self.norm(m, strict)?;
                self.on(m, h, &[E(lhs), E(rhs), P(&c.p), Rfl, True(e)])
            }
            IneqWhy::Given(Given::NotCore { e, lhs, rhs }) => {
                let h = self.not_norm(m, strict)?;
                self.on(m, h, &[E(lhs), E(rhs), P(&c.p), Rfl, False(e)])
            }
            IneqWhy::Ring(of, Given::Lhs(lhs)) => {
                let h = self.ring_ineq(m, of)?;
                let f = match strict {
                    true => self.thm(m, CR_LT_INT_MODULE.get(), asks::RING_LT)?,
                    false => self.thm(m, CR_LE_INT_MODULE.get(), asks::RING_LE)?,
                };
                let h = self.on(m, f, &[RingPoly(&of.p), Done(h)])?;
                let f = self.norm(m, strict)?;
                self.on(m, f, &[E(lhs), Zero, P(&c.p), Rfl, Done(h)])
            }
            IneqWhy::Given(Given::CoreOfNat { e, id, lhs, rhs }) => {
                let h = of_nat_fact(m, id, e, strict, false)?;
                let f = self.norm(m, strict)?;
                self.on(m, f, &[E(lhs), E(rhs), P(&c.p), Rfl, Done(h)])
            }
            IneqWhy::Given(Given::NotCoreOfNat { e, id, lhs, rhs }) => {
                let h = of_nat_fact(m, id, e, strict, true)?;
                let f = self.not_norm(m, strict)?;
                self.on(m, f, &[E(lhs), E(rhs), P(&c.p), Rfl, Done(h)])
            }
            IneqWhy::Combine(c1, c2) => {
                let (name, asks, c1, c2) = match (c1.strict, c2.strict) {
                    (true, true) => (LT_LT_COMBINE.get(), asks::MODULE_LAWFUL, c1, c2),
                    (true, false) => (LE_LT_COMBINE.get(), asks::MODULE_LAWFUL, c2, c1),
                    (false, true) => (LE_LT_COMBINE.get(), asks::MODULE_LAWFUL, c1, c2),
                    (false, false) => (LE_LE_COMBINE.get(), asks::MODULE_PRE_ORD, c1, c2),
                };
                let f = self.thm(m, name, asks)?;
                self.on(m, f, &[P(&c1.p), P(&c2.p), P(&c.p), Rfl, I(c1), I(c2)])
            }
            IneqWhy::OneGtZero => {
                let f = self.thm(m, ZERO_LT_ONE.get(), asks::ONE)?;
                let f = self.on(m, f, &[P(&c.p), Rfl])?;
                let one = lm::get_one(m)?;
                let meta = crate::grind::handles::meta(m.inner_mut());
                let refl = crate::grind::meta_calls::mk_eq_refl(meta, one)?;
                Ok(Expr::app(f, refl))
            }
            IneqWhy::Given(Given::Two { a, b, lhs, rhs }) => {
                let f = self.thm(m, LE_OF_EQ.get(), asks::MODULE_PRE_ORD)?;
                self.on(m, f, &[E(lhs), E(rhs), P(&c.p), Rfl, AreEqual(a, b)])
            }
            IneqWhy::Given(Given::TwoOfNat { a, b, id, lhs, rhs }) => {
                let h = of_nat_eq(m, id, a, b)?;
                let f = self.thm(m, LE_OF_EQ.get(), asks::MODULE_PRE_ORD)?;
                self.on(m, f, &[E(lhs), E(rhs), P(&c.p), Rfl, Done(h)])
            }
            IneqWhy::RingEq(of, Given::Lhs(lhs)) => {
                let h = self.ring_eq(m, of)?;
                let f = self.thm(m, CR_EQ_INT_MODULE.get(), asks::RING)?;
                let h = self.on(m, f, &[RingPoly(&of.p), Done(h)])?;
                let f = self.thm(m, LE_OF_EQ.get(), asks::MODULE_PRE_ORD)?;
                self.on(m, f, &[E(lhs), Zero, P(&c.p), Rfl, Done(h)])
            }
            IneqWhy::Given(Given::Dec(h)) => Ok(Expr::fvar(h.clone())),
            IneqWhy::OfDiseqSplit(c1, h, Given::Split { dec_var, .. }) => {
                let falsity = self.unsat(m, h)?;
                let Some(lt) = get_struct(m)?.lt_fn_q().get().cloned() else {
                    let what =
                        "`grind linarith` internal error, structure is not an ordered module";
                    return throw_error(m.inner_mut(), m!(what));
                };
                let p = denote_poly(m, &c1.p)?;
                let zero = lm::get_zero(m)?;
                let of = LArray::from_vec(vec![Expr::fvar(dec_var.clone())]);
                let body = slean_leanobj::abstract_::abstract_(&falsity, &of);
                let ty = apps(lt, [p, zero]);
                let not = Expr::lam(H.get().clone(), ty, body, BinderInfo::Default);
                let f = self.thm(m, DISEQ_SPLIT_RESOLVE.get(), asks::MODULE_LINEAR)?;
                self.on(m, f, &[P(&c1.p), P(&c.p), Rfl, Arg::Diseq(c1), Done(not)])
            }
            IneqWhy::Subst(..) | IneqWhy::Norm(..) => throw_error(m.inner_mut(), m!("NIY")),
            _ => unreachable!("an inequality that's in use"),
        }
    }

    /// `c.toExprProof`
    pub(super) fn diseq(&mut self, m: &mut LinearM<'_>, c: &Diseq) -> Res<Expr> {
        let at = Arc::as_ptr(c).addr();
        self.caching(m, at, |p, m| p.diseq_core(m, c))
    }

    fn diseq_core(&mut self, m: &mut LinearM<'_>, c: &Diseq) -> Res<Expr> {
        use Arg::{
            AreNotEqual, Diseq as D, Done, Eq, Expr as E, Int, Poly as P, Rfl, RingPoly, Zero,
        };
        match &c.why {
            DiseqWhy::Given(Given::Two { a, b, lhs, rhs }) => {
                let f = self.thm(m, DISEQ_NORM.get(), asks::MODULE)?;
                self.on(m, f, &[E(lhs), E(rhs), P(&c.p), Rfl, AreNotEqual(a, b)])
            }
            DiseqWhy::Ring(of, Given::Lhs(lhs)) => {
                let h = self.ring_diseq(m, of)?;
                let f = self.thm(m, CR_DISEQ_INT_MODULE.get(), asks::RING)?;
                let h = self.on(m, f, &[RingPoly(&of.p), Done(h)])?;
                let f = self.thm(m, DISEQ_NORM.get(), asks::MODULE)?;
                self.on(m, f, &[E(lhs), Zero, P(&c.p), Rfl, Done(h)])
            }
            DiseqWhy::Given(Given::TwoOfNat { a, b, id, lhs, rhs }) => {
                let h = of_nat_diseq(m, id, a, b)?;
                let f = self.thm(m, DISEQ_NORM.get(), asks::MODULE)?;
                self.on(m, f, &[E(lhs), E(rhs), P(&c.p), Rfl, Done(h)])
            }
            DiseqWhy::Neg(of) => {
                let f = self.thm(m, DISEQ_NEG.get(), asks::MODULE)?;
                self.on(m, f, &[P(&of.p), P(&c.p), Rfl, D(of)])
            }
            DiseqWhy::Subst(k1, k2, c1, c2) => {
                let f = self.thm(m, EQ_DISEQ_SUBST.get(), asks::MODULE_NO_DIV)?;
                let args = [
                    Int(k1),
                    Int(k2),
                    P(&c1.p),
                    P(&c2.p),
                    P(&c.p),
                    Rfl,
                    Eq(c1),
                    D(c2),
                ];
                self.on(m, f, &args)
            }
            DiseqWhy::Subst1(k, c1, c2) => {
                let f = self.thm(m, EQ_DISEQ_SUBST1.get(), asks::MODULE)?;
                let args = [Int(k), P(&c1.p), P(&c2.p), P(&c.p), Rfl, Eq(c1), D(c2)];
                self.on(m, f, &args)
            }
            DiseqWhy::OneNeZero => throw_error(m.inner_mut(), m!("not implemented yet")),
            _ => unreachable!("a disequality that's in use"),
        }
    }

    /// `c.toExprProof`
    pub(super) fn eq(&mut self, m: &mut LinearM<'_>, c: &Eqn) -> Res<Expr> {
        let at = Arc::as_ptr(c).addr();
        self.caching(m, at, |p, m| p.eq_core(m, c))
    }

    fn eq_core(&mut self, m: &mut LinearM<'_>, c: &Eqn) -> Res<Expr> {
        use Arg::{AreEqual, Done, Eq, Expr as E, Nat, Poly as P, Rfl, Var};
        match &c.why {
            EqWhy::Given(Given::Two { a, b, lhs, rhs }) => {
                let f = self.thm(m, EQ_NORM.get(), asks::MODULE)?;
                self.on(m, f, &[E(lhs), E(rhs), P(&c.p), Rfl, AreEqual(a, b)])
            }
            EqWhy::Given(Given::CommRing { .. }) => {
                throw_error(m.inner_mut(), m!("not implemented yet"))
            }
            EqWhy::Given(Given::TwoOfNat { a, b, id, lhs, rhs }) => {
                let h = of_nat_eq(m, id, a, b)?;
                let f = self.thm(m, EQ_NORM.get(), asks::MODULE)?;
                self.on(m, f, &[E(lhs), E(rhs), P(&c.p), Rfl, Done(h)])
            }
            EqWhy::Neg(of) => {
                let f = self.thm(m, EQ_NEG.get(), asks::MODULE)?;
                self.on(m, f, &[P(&of.p), P(&c.p), Rfl, Eq(of)])
            }
            EqWhy::Coeff(k, of) => {
                let f = self.thm(m, EQ_COEFF.get(), asks::MODULE_NO_DIV)?;
                self.on(m, f, &[P(&of.p), P(&c.p), Nat(k), Rfl, Eq(of)])
            }
            EqWhy::Subst(x, c1, c2) => {
                let f = self.thm(m, EQ_EQ_SUBST.get(), asks::MODULE)?;
                let args = [Var(x), P(&c1.p), P(&c2.p), P(&c.p), Rfl, Eq(c1), Eq(c2)];
                self.on(m, f, &args)
            }
            _ => unreachable!("an equation that's in use"),
        }
    }

    /// `h.toExprProofCore`
    pub(super) fn unsat(&mut self, m: &mut LinearM<'_>, h: &Unsat) -> Res<Expr> {
        match h {
            Unsat::Lt(c) => {
                let f = self.thm(m, LT_UNSAT.get(), asks::MODULE_PRE)?;
                self.on(m, f, &[Arg::Ineq(c)])
            }
            Unsat::Diseq(c) => {
                let f = self.thm(m, DISEQ_UNSAT.get(), asks::MODULE)?;
                self.on(m, f, &[Arg::Diseq(c)])
            }
        }
    }
}

impl Proof<Maps> {
    /// `mkContext h` (private): the declarations of the module's polynomials and expressions as `let`s over `h`, their variables renamed
    /// densely, and the variable context bound when used.
    fn bind(&self, m: &mut LinearM<'_>, h: Expr) -> Res<Expr> {
        let mut used: BTreeSet<Natural> = self.so_far.vars.iter().map(|(x, _)| x.clone()).collect();
        for (p, _) in self.so_far.polys.iter() {
            used.extend(p.terms().iter().map(|(_, x)| x.clone()));
        }
        let found = lean_types::lean_std::data::hash_set::basic::HashSet::<Nat>::empty();
        let found = self.so_far.exprs.iter().fold(found, |found, (e, _)| {
            super::var_rename::collect(&e.0, found)
        });
        used.extend(found_vars_to_array(&found).iter().map(Natural::from));
        let used: Vec<Natural> = used.into_iter().collect();
        let vars2: LArray<Nat> = used.iter().map(Nat::from).collect();
        let s = get_struct(m)?;
        let vars = vars_at(PersistentArray::<Expr>::cast_ref(s.vars()), &vars2);
        let default = crate::data::vocab::expr_consts::inst_inhabited_expr;
        let fvar = |x| self.so_far.vars.get(x).cloned().unwrap_or_else(default);
        let fvars: LArray<Expr> = used.iter().map(fvar).collect();
        let ids: LArray<Expr> = (0..used.len()).map(|i| nat_e(&Nat::small(i))).collect();
        let h = crate::data::vocab::expr2::replace_fvars(&h, &fvars, &ids);
        let rename = mk_var_rename(&vars2);
        let exprs = self.so_far.exprs.iter().map(|(e, x)| {
            let e = super::var_rename::expr_rename_vars(e.0.clone(), &rename);
            (super::to_expr::lin_expr(&e), x)
        });
        let h = lets(h, exprs, N_E.get(), LIN_EXPR.get());
        let renamed = |x: &Natural| Natural::from(used.binary_search(x).expect("a used variable"));
        let polys = self.so_far.polys.iter();
        let polys = polys.map(|(p, x)| (super::to_expr::poly_expr(&p.rename(renamed)), x));
        let h = lets(h, polys, N_P.get(), LIN_POLY.get());
        in_context(m, h, &self.ctx, N_CTX.get(), &vars)
    }

    /// `mkRingContext h` (private): the declarations of the ring's polynomials, expressions and variables, as [`Proof::bind`].
    fn bind_ring(&self, m: &mut LinearM<'_>, h: Expr) -> Res<Expr> {
        if !lm::is_comm_ring(m)? {
            return Ok(h);
        }
        let all = lm::with_ring_m(m, |r| {
            let st = crate::grind::arith::comm_ring::ring_m::get_comm_ring_state(r)?;
            let vars = crate::grind::arith::comm_ring::types::comm_ring_state_vars(&st);
            Ok(PersistentArray::<Expr>::cast_ref(vars).clone())
        })?;
        let Maps {
            ring_polys,
            ring_exprs,
            ..
        } = &self.so_far;
        let mut used: BTreeSet<Natural> = vars_of_terms(ring_exprs).collect();
        used.extend(ring_polys.iter().flat_map(|(p, _)| vars_of_poly(p)));
        used.extend(self.so_far.ring_vars.iter().map(|(x, _)| x.clone()));
        let used: Vec<Natural> = used.into_iter().collect();
        let renamed = |x: &Natural| Natural::from(used.binary_search(x).expect("a used variable"));
        let vars2: LArray<Nat> = used.iter().map(Nat::from).collect();
        let vars = vars_at(&all, &vars2);
        let rename = mk_var_rename(&vars2);
        let h = lets(h, terms(ring_exprs, &rename), N_RE.get(), CR_EXPR.get());
        let polys = ring_polys.iter();
        let polys = polys.map(|(p, x)| (poly_expr(&renamed_poly(p, renamed)), x));
        let h = lets(h, polys, N_RP.get(), CR_POLY.get());
        let fvars: LArray<Expr> = self
            .so_far
            .ring_vars
            .iter()
            .map(|(_, x)| x.clone())
            .collect();
        let ids = self.so_far.ring_vars.iter();
        let ids: LArray<Expr> = ids.map(|(x, _)| nat_e(&Nat::from(&renamed(x)))).collect();
        let h = crate::data::vocab::expr2::replace_fvars(&h, &fvars, &ids);
        in_context(m, h, &self.ring_ctx, N_RCTX.get(), &vars)
    }
}

/// `h` with the context `ctx` bound to `vars` by a `let`, if it has it.
fn in_context(
    m: &mut LinearM<'_>,
    h: Expr,
    ctx: &Expr,
    name: &Name,
    vars: &LArray<Expr>,
) -> Res<Expr> {
    let_in(h, ctx, name.clone(), || {
        let s = get_struct(m)?;
        let ty = Expr::app(cnst(RARRAY.get(), s.u()), s.r#type().clone());
        Ok((ty, to_context_expr(m, vars)?))
    })
}

/// `toContextExpr vars`: the variables' `RArray` over the structure's type (its `zero` when there are none).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.toContextExpr", lends = [0], boxed)]
pub fn to_context_expr(m: &mut LinearM<'_>, vars: &LArray<Expr>) -> Res<Expr> {
    let s = get_struct(m)?;
    let vars: Vec<Expr> = vars.iter().cloned().collect();
    let meta = crate::grind::handles::meta(m.inner_mut());
    crate::sym::arith::to_expr::mk_context(meta, s.r#type(), s.zero(), &vars)
}

/// `f` in the module of natural multiples numbered `id`, with that and what `a` and `b` are there: a term of its envelope, and a proof.
fn in_nat_module(
    m: &mut LinearM<'_>,
    id: &Nat,
    [a, b]: [&Expr; 2],
    f: impl FnOnce(&mut GoalM<'_>, &NatStruct, [Expr; 6]) -> Res<Expr>,
) -> Res<Expr> {
    let ctx = NatContext::mk(id.clone());
    let mut m = OfNatModuleM::new(&ctx, m.inner_mut().reborrow());
    let ns = get_nat_struct(&mut m)?;
    let a2 = of_nat_module(&mut m, a.clone())?;
    let b2 = of_nat_module(&mut m, b.clone())?;
    let args = [
        a.clone(),
        b.clone(),
        a2.fst().clone(),
        b2.fst().clone(),
        a2.snd().clone(),
        b2.snd().clone(),
    ];
    f(m.inner_mut(), &ns, args)
}

/// The two sides of the relation `e`: `e.appFn!.appArg!` and `e.appArg!`.
fn sides(e: &Expr) -> [Expr; 2] {
    use crate::data::vocab::expr::{app_arg_bang, app_fn_bang};
    [app_arg_bang(&app_fn_bang(e)), app_arg_bang(e)]
}

/// Of `coreOfNat` and `notCoreOfNat`: what the fact `e`, which holds or for `not` doesn't, says of the module's envelope.
fn of_nat_fact(m: &mut LinearM<'_>, id: &Nat, e: &Expr, strict: bool, not: bool) -> Res<Expr> {
    let [a, b] = sides(e);
    in_nat_module(m, id, [&a, &b], |g, ns, args| {
        let name = match (not, strict) {
            (false, true) => OF_LT.get(),
            (false, false) => OF_LE.get(),
            (true, true) => OF_NOT_LE.get(),
            (true, false) => OF_NOT_LT.get(),
        };
        let first = [ns.r#type().clone(), ns.nat_module_inst().clone()];
        let mut h = apps(cnst(name, ns.u()), first);
        h = Expr::app(h, option_expr(ns.le_inst_q()));
        // (`<` of the module's in the fact)
        if strict != not {
            h = Expr::app(h, option_expr(ns.lt_inst_q()));
            h = Expr::app(h, option_expr(ns.lawful_order_lt_inst_q()));
        }
        h = Expr::app(h, option_expr(ns.is_preorder_inst_q()));
        h = Expr::app(h, option_expr(ns.ordered_add_inst_q()));
        let fact = if not { is_false(g, e)? } else { is_true(g, e)? };
        Ok(Expr::app(apps(h, args), fact))
    })
}

/// Of `coreOfNat` and `ofEqOfNat`: that `a` and `b` are equal in the module's envelope.
fn of_nat_eq(m: &mut LinearM<'_>, id: &Nat, a: &Expr, b: &Expr) -> Res<Expr> {
    in_nat_module(m, id, [a, b], |g, ns, args| {
        let h = crate::grind::proof::mk_eq_proof(g, a.clone(), b.clone())?;
        let first = [ns.r#type().clone(), ns.nat_module_inst().clone()];
        let f = apps(cnst(OF_EQ.get(), ns.u()), first);
        Ok(Expr::app(apps(f, args), h))
    })
}

/// Of `coreOfNat`: that `a` and `b` aren't equal in the module's envelope.
fn of_nat_diseq(m: &mut LinearM<'_>, id: &Nat, a: &Expr, b: &Expr) -> Res<Expr> {
    in_nat_module(m, id, [a, b], |g, ns, args| {
        let h = crate::grind::diseq::mk_diseq_proof(g, a.clone(), b.clone())?;
        let first = [
            ns.r#type().clone(),
            ns.nat_module_inst().clone(),
            option_expr(ns.add_right_cancel_inst_q()),
        ];
        let f = apps(cnst(OF_DISEQ.get(), ns.u()), first);
        Ok(Expr::app(apps(f, args), h))
    })
}

/// `withProofContext x` (private): `x` in a fresh `ProofM`, its declarations then bound by `mkRingContext` and `mkContext`.
fn with_proof_context(
    m: &mut LinearM<'_>,
    x: impl FnOnce(&mut Proof<Maps>, &mut LinearM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    let mut p = Proof {
        ctx: fresh_fvar(m.inner_mut()),
        ring_ctx: fresh_fvar(m.inner_mut()),
        so_far: Maps::default(),
    };
    let h = x(&mut p, m)?;
    let h = p.bind_ring(m, h)?;
    p.bind(m, h)
}

/// `h.toExprProof`: the proof of `False` for the constraint `h`, which doesn't hold.
pub(super) fn of_unsat(m: &mut LinearM<'_>, h: &Unsat) -> Res<Expr> {
    with_proof_context(m, |p, m| p.unsat(m, h))
}

/// `setInconsistent h`: the conflict recorded while case splits are active, else the goal closed.
pub(super) fn set_inconsistent(m: &mut LinearM<'_>, h: Unsat) -> Res<()> {
    if get_struct(m)?.case_splits() {
        return store::change(m, |c| c.set_conflict(h));
    }
    let h = of_unsat(m, &h)?;
    crate::grind::types_misc::close_goal(m.inner_mut(), h)
}

/// `propagateImpEq c`: `x - y = 0` turned into the equality `a = b` of the variables' terms.
pub(super) fn propagate_imp_eq(m: &mut LinearM<'_>, c: &Eqn) -> Res<()> {
    let xy = match c.p.terms() {
        [(k, x), (l, y)] if *k == Integer::ONE && *l == -Integer::ONE => Some((x, y)),
        _ => None,
    };
    let Some((x, y)) = xy else {
        return panic_goal(
            m.inner_mut(),
            "PANIC at Lean.Meta.Grind.Arith.Linear.propagateImpEq Lean.Meta.Tactic.Grind.Arith.Linear.Proof:490:43: unreachable code has been reached",
        );
    };
    let a = lm::get_var(m, &Nat::from(x))?;
    let b = lm::get_var(m, &Nat::from(y))?;
    let h = with_proof_context(m, |p, m| {
        let f = p.thm(m, IMP_EQ.get(), asks::MODULE)?;
        p.on(
            m,
            f,
            &[
                Arg::Poly(&c.p),
                Arg::Var(x),
                Arg::Var(y),
                Arg::Rfl,
                Arg::Eq(c),
            ],
        )
    })?;
    let meta = crate::grind::handles::meta(m.inner_mut());
    let eq = crate::grind::meta_calls::mk_eq(meta, a.clone(), b.clone())?;
    let h = crate::grind::meta_calls::mk_expected_prop_hint(h, eq);
    crate::grind::goal_types::push_eq(m.inner_mut(), a, b, h)
}

/// `c.collectDecVars`: `found` for each decision that `first` depends on, by the constraints that it rests on, each of which `is_new` once, in
/// Lean's order.
pub(super) fn collect_decisions(
    first: Cnstr,
    mut is_new: impl FnMut(&Cnstr) -> bool,
    mut found: impl FnMut(&FVarId),
) {
    let mut left = vec![first];
    while let Some(c) = left.pop() {
        if !is_new(&c) {
            continue;
        }
        match &c {
            Cnstr::Ineq(c) => match &c.why {
                IneqWhy::Given(Given::Dec(h)) => found(h),
                // (it goes no further there)
                IneqWhy::OfDiseqSplit(_, _, Given::Split { dec_vars, .. }) => {
                    dec_vars.iter().for_each(&mut found);
                    continue;
                }
                IneqWhy::Ring(..) | IneqWhy::RingEq(..) => continue,
                _ => {}
            },
            Cnstr::Diseq(c) if matches!(c.why, DiseqWhy::Ring(..)) => continue,
            _ => {}
        }
        left.extend(c.named().into_iter().rev());
    }
}

/// `h.collectDecVars`: the decisions that `h` depends on, in the order of an `FVarIdSet`; and on how many constraints it rests.
pub(super) fn decisions(h: &Unsat) -> (Vec<FVarId>, usize) {
    let (mut found, mut seen) = (Vec::new(), FxHashSet::default());
    let is_new = |c: &Cnstr| seen.insert(c.at());
    collect_decisions(h.cnstr(), is_new, |h| found.push(h.clone()));
    // order: two of one name are one variable, of which one stays
    found.sort_by(fvar_cmp);
    found.dedup();
    (found, seen.len())
}

/// `mkLetOfMap m e varPrefix varType toExpr` (Grind/ProofUtil.lean): the map's declarations
/// abstracted out of `e` and bound by `let`s, in the map's order.
pub(crate) fn mk_let_of_map(
    map: &lean_obj::Obj,
    e: Expr,
    var_prefix: &Name,
    var_type: &Expr,
    to_expr: impl Fn(&lean_obj::Obj) -> Expr,
) -> Expr {
    if slean_rt::containers::hash_map::raw::size(map) == 0 {
        return e;
    }
    let entries: Vec<(lean_obj::Obj, Expr)> =
        slean_rt::containers::hash_map::raw::fold(map, Vec::new(), |mut v, k, x| {
            v.push((k.clone(), Expr::cast_ref(x).clone()));
            v
        });
    let fvars: lean_obj::LArray<Expr> = entries.iter().map(|(_, x)| x.clone()).collect();
    let mut e = slean_leanobj::abstract_::abstract_(&e, &fvars);
    let mut i = entries.len();
    for (p, _) in entries.iter().rev() {
        let n = slean_init::core_data::init::meta::defs::name_append_index_after(
            var_prefix.clone(),
            Nat::small(i),
        );
        e = Expr::let_e(n, var_type.clone(), to_expr(p), e, false);
        i -= 1;
    }
    e
}

/// `vars'.map fun x => vars[x]!`.
pub(crate) fn vars_at(
    all: &lean_types::lean::data::persistent_array::PersistentArray<Expr>,
    xs: &lean_obj::LArray<Nat>,
) -> lean_obj::LArray<Expr> {
    let var = |x| crate::data::panic::persistent_expr(all, x);
    lean_obj::LArray::from_vec(xs.iter().map(var).collect())
}

/// `mkLetOfMap m e varPrefix varType toExpr` (`ProofUtil.lean`) at any key type: [`mk_let_of_map`]
/// with `toExpr` applied as a closure (the key's `Hashable`/`BEq` instances are not used: the map
/// is read in its own order).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Grind.mkLetOfMap", erased = [0], boxed, red_arg(x3, x4 borrowed, x5, x6, x7), red_arg_boxed)]
pub fn entry_mk_let_of_map(
    _hashable: &lean_types::init::prelude::Hashable<lean_obj::Obj>,
    _beq: &lean_types::init::prelude::BEq<lean_obj::Obj>,
    m: lean_types::lean_std::data::hash_map::basic::HashMap<lean_obj::Obj, Expr>,
    e: &Expr,
    var_prefix: Name,
    var_type: Expr,
    to_expr: lean_obj::Obj,
) -> Expr {
    let f = lean_obj::closure::Closure::cast_ref(&to_expr);
    let m = m.into_obj();
    mk_let_of_map(&m, e.clone(), &var_prefix, &var_type, |p| {
        Expr::from_obj(f.apply(vec![p.clone()]))
    })
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_num_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_num___override";
        fn f_l_lean_name_str_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_str___override";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__", module = "Lean.Meta.Tactic.Grind.Arith.Linear.Proof")] pub c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_33();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_0 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_0" = {
        let x_1 = s("_private");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_1 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_1" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_0();
        let x_2 = boxed(0);
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_10 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_10" = {
        let x_1 = s("Arith");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_11 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_11" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_9();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_12 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_12" = {
        let x_1 = s("Linear");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_13 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_13" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_12();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_11();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_14 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_14" = {
        let x_1 = s("Proof");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_15 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_15" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_14();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_13();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_16 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_16" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_15();
        let x_3 = f_l_lean_name_num_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_17 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_17" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_2();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_16();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_18 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_18" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_4();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_17();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_19 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_19" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_18();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_2 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_2" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_20 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_20" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_19();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_21 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_21" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_12();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_20();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_22 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_22" = {
        let x_1 = s("termDeclare!__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_23 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_23" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_22();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_21();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_24 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_24" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_25 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_25" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_24();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_26 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_26" = {
        let x_1 = s("declare! ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_27 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_27" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_26();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_28 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_28" = {
        let x_1 = s("ident");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_29 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_29" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_28();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_3 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_3" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_2();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_1();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_30 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_30" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_29();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_31 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_31" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_30();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_27();
        let x_3 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_25();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_32 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_32" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_30();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_31();
        let x_3 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_25();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_33 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_33" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_32();
        let x_2 = boxed(1022);
        let x_3 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_23();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_4 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_4" = {
        let x_1 = s("Meta");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_5 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_5" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_4();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_3();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_6 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_6" = {
        let x_1 = s("Tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_7 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_7" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_6();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_5();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_8 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_8" = {
        let x_1 = s("Grind");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_9 "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.termDeclare!__._closed_9" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_arith_linear_proof_0_lean_meta_grind_arith_linear_termdeclare_x21_00_closed_7();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
}
