//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Proof.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the proof terms of cutsat's
//! justifications, which the constraints have as data ([`slean_meta_arena::grind::cutsat::cnstr`]), the
//! multiplication/division/modulo/power equalities, the disjunctions of `orHull`, the `ProofM` helpers (the orders of the variables, the split
//! depths, the cache by address, the declarations of each order, the variable contexts, made when they're asked for), the facts hoisted to
//! enclosing case splits, and `mkProof`: the variables renamed, the declarations put in their places, the variable contexts hoisted or bound as
//! `let`s.
//!
//! Every `(← …)` of a Lean `mkAppN` runs in source order here too: declarations get fresh free
//! variables in that order.

use super::known::{Cnstr, Diseq, Dvd, Eqn, Given, Le, Split, Unsat};
use super::store::{known, object_of};
use super::util::{at, denote_poly, dvd_pp, dvd_unexpected, eq_pp, eq_unexpected, get, le_pp};
use super::var_rename::{collect, expr_rename_vars};
use crate::core::rt::message::indent_expr;
use crate::data::panic::persistent_expr;
use crate::data::vocab::expr_consts::inst_inhabited_expr;
use crate::grind::ac::proof::{declare, fresh_fvar, rfl_true};
use crate::grind::arith::comm_ring::proof::{Term as RingTerm, terms, vars_of_terms};
use crate::grind::handles::{Res, called, meta, report_panic, throw_error, trace};
use crate::grind::hoist;
use crate::grind::meta_calls::mk_eq_refl;
use crate::grind::util::apps;
use crate::grind::var_rename::{FoundVars, found_vars_to_array, mk_var_rename};
use crate::m;
use crate::meta::arena::OffTheCount;
use crate::meta::inst_testers;
use crate::simp::arith::exports::int_of_linear_expr;
use crate::simp::arith::poly_to_expr;
use crate::sym::arith::to_expr::{int_to_expr, nat_to_expr, poly_expr};
use crate::sym::arith::var_rename::{renamed_poly, vars_of_poly};
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Int, LArray, LeanLazy, Nat, Obj, Value};
use lean_types::init::core::NonScalar;
use lean_types::init::data::int::linear::{Expr as LinExpr, Poly as LPoly};
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{BinderInfo, Expr, FVarId, MVarId};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::sym::object_ptr::{ObjectPtr, ObjectPtrApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    EqCnstr, OrHullAlt, OrHullAltApi, OrHullKind, State as CState, UnsatProof,
};
use lean_types::lean::meta::tactic::grind::types::{GoalState, HoistKey, HoistKeyApi};
use lean_types::monad::{CutsatProofM, GoalM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_base::hash::table::FxHashMap;
use slean_base::linear::{Poly, gcd_ext};
use slean_base::number::{Integer, Natural};
use slean_base::ring::Poly as RingPoly;
use slean_base::sync::Arc;
use slean_init::arith::init::data::int::basic::pow as int_pow;
use slean_init::arith::init::data::int::linear::{block, difference, lean_poly};
use slean_meta_arena::grind::cutsat::beats;
use slean_meta_arena::grind::cutsat::cnstr::{
    CooperPred, DiseqWhy, DvdWhy, EqWhy, LeWhy, SplitWhy, Why,
};
use slean_meta_arena::grind::named::Names as _;
use slean_meta_arena::lean_map::{Key, Map, hash_of};
use slean_rt::containers::{HashSetExt, PersistentArrayExt, PersistentHashMapExt};
use std::collections::BTreeSet;

names! {
    NORM_INT_K = "Lean.Grind.CommRing.norm_int_k";
    TO_NAT_NONNEG = "Nat.ToInt.toNat_nonneg";
    EQ_REFL = "Eq.refl";
    INT = "Int";
    HMUL = "HMul.hMul";
    HDIV = "HDiv.hDiv";
    HMOD = "HMod.hMod";
    HPOW = "HPow.hPow";
    AND = "And";
    AND_LEFT = "And.left";
    AND_RIGHT = "And.right";
    OR = "Or";
    OR_ELIM = "Or.elim";
    CLS_PROOF = "grind.debug.lia.proof";
    H = "h";
}

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof";

type Vars = PersistentArray<Expr>;
type VarMap = PersistentHashMap<ExprPtr, Nat>;

/// The theorems of `Int.Internal.Linear`, each a constant that's made once, as Lean's closed terms are.
macro_rules! thms {
    ($($id:ident = $name:literal;)*) => {$(
        static $id: LeanLazy<Expr> = LeanLazy::new(|| {
            let name = crate::lean_name!(concat!("Int.Internal.Linear.", $name));
            Expr::r#const(name, List::nil())
        });
    )*};
}

thms! {
    COOPER_DVD_LEFT = "cooper_dvd_left";
    COOPER_DVD_LEFT_SPLIT = "cooper_dvd_left_split";
    COOPER_DVD_LEFT_SPLIT_DVD1 = "cooper_dvd_left_split_dvd1";
    COOPER_DVD_LEFT_SPLIT_DVD2 = "cooper_dvd_left_split_dvd2";
    COOPER_DVD_LEFT_SPLIT_INEQ = "cooper_dvd_left_split_ineq";
    COOPER_DVD_RIGHT = "cooper_dvd_right";
    COOPER_DVD_RIGHT_SPLIT = "cooper_dvd_right_split";
    COOPER_DVD_RIGHT_SPLIT_DVD1 = "cooper_dvd_right_split_dvd1";
    COOPER_DVD_RIGHT_SPLIT_DVD2 = "cooper_dvd_right_split_dvd2";
    COOPER_DVD_RIGHT_SPLIT_INEQ = "cooper_dvd_right_split_ineq";
    COOPER_LEFT = "cooper_left";
    COOPER_LEFT_SPLIT = "cooper_left_split";
    COOPER_LEFT_SPLIT_DVD = "cooper_left_split_dvd";
    COOPER_LEFT_SPLIT_INEQ = "cooper_left_split_ineq";
    COOPER_RIGHT = "cooper_right";
    COOPER_RIGHT_SPLIT = "cooper_right_split";
    COOPER_RIGHT_SPLIT_DVD = "cooper_right_split_dvd";
    COOPER_RIGHT_SPLIT_INEQ = "cooper_right_split_ineq";
    COOPER_UNSAT = "cooper_unsat";
    DISEQ_COEFF = "diseq_coeff";
    DISEQ_NEG = "diseq_neg";
    DISEQ_NORM = "diseq_norm_rfl";
    DISEQ_NORM_POLY = "diseq_norm_poly";
    DISEQ_OF_CORE = "diseq_of_core";
    DISEQ_SPLIT_RESOLVE = "diseq_split_resolve";
    DISEQ_UNSAT = "diseq_unsat";
    DIV_EQ = "div_eq";
    DIV_EQ2 = "div_eq'";
    DVD_BMOD_COEFFS = "dvd_bmod_coeffs";
    DVD_COEFF = "dvd_coeff";
    DVD_ELIM = "dvd_elim";
    DVD_LE_TIGHT_MOD = "dvd_le_tight_mod";
    DVD_NORM = "dvd_norm";
    DVD_NORM_EXPR = "dvd_norm_expr";
    DVD_NORM_POLY = "dvd_norm_poly";
    DVD_OF_EQ_ZERO = "dvd_of_eq_zero";
    DVD_SOLVE_COMBINE = "dvd_solve_combine";
    DVD_SOLVE_ELIM = "dvd_solve_elim";
    DVD_UNSAT = "dvd_unsat";
    EQ_COEFF = "eq_coeff";
    EQ_DEF = "eq_def_rfl";
    EQ_DEF2 = "eq_def'_rfl";
    EQ_DEF2_NORM = "eq_def'_norm";
    EQ_DEF_NORM = "eq_def_norm";
    EQ_DISEQ_SUBST = "eq_diseq_subst_rfl";
    EQ_DVD_SUBST = "eq_dvd_subst";
    EQ_EQ_SUBST2 = "eq_eq_subst'_rfl";
    EQ_LE_SUBST_NONNEG = "eq_le_subst_nonneg_rfl";
    EQ_LE_SUBST_NONPOS = "eq_le_subst_nonpos_rfl";
    EQ_LE_WEAKEN = "eq_le_weaken";
    EQ_LE_WEAKEN_NEG = "eq_le_weaken_neg";
    EQ_NORM = "eq_norm_rfl";
    EQ_NORM_EXPR = "eq_norm_expr_rfl";
    EQ_NORM_POLY = "eq_norm_poly";
    EQ_OF_CORE = "eq_of_core_rfl";
    EQ_OF_DVD_EDIV = "eq_of_dvd_ediv";
    EQ_OF_LE_GE = "eq_of_le_ge";
    EQ_OF_ZERO_DVD = "eq_of_zero_dvd";
    EQ_ONE_MUL = "eq_one_mul";
    EQ_UNSAT = "eq_unsat";
    EQ_UNSAT_COEFF = "eq_unsat_coeff";
    LE_COEFF = "le_coeff";
    LE_COMBINE = "le_combine_rfl";
    LE_COMBINE_COEFF = "le_combine_coeff_rfl";
    LE_NEG = "le_neg";
    LE_NORM = "le_norm_rfl";
    LE_NORM_EXPR = "le_norm_expr_rfl";
    LE_NORM_POLY = "le_norm_poly";
    LE_OF_LE_DISEQ = "le_of_le_diseq";
    LE_UNSAT = "le_unsat";
    LE_WEAKEN = "le_weaken";
    MOD_EQ = "mod_eq";
    MOD_EQ2 = "mod_eq'";
    MUL_EQ_KK = "mul_eq_kk";
    MUL_EQ_KKX = "mul_eq_kkx";
    MUL_EQ_KXK = "mul_eq_kxk";
    MUL_EQ_ZERO_LEFT = "mul_eq_zero_left";
    MUL_EQ_ZERO_RIGHT = "mul_eq_zero_right";
    NOT_EQ_NORM_EXPR = "not_eq_norm_expr";
    NOT_LE_NORM_EXPR = "not_le_norm_expr";
    OF_VAR_EQ = "of_var_eq";
    OF_VAR_EQ_MUL = "of_var_eq_mul";
    OF_VAR_EQ_VAR = "of_var_eq_var";
    OR_OVER_CASES = "orOver_cases";
    POLY = "Poly";
    POLY_DENOTE2 = "Poly.denote'";
    POW_EQ = "pow_eq";
    VAR_EQ = "var_eq";
}

type Thm = &'static LeanLazy<Expr>;

/// An expression of the module's as a key of `exprDecls` (`instHashableExpr_lean`, `instBEqExpr`).
struct Term(LinExpr);

impl PartialEq for Term {
    fn eq(&self, other: &Term) -> bool {
        lean_types::derive::BEq::beq(&self.0, &other.0)
    }
}

impl Key for Term {
    fn hash(&self) -> u64 {
        lean_types::derive::Hashable::hash(&self.0)
    }
}

/// What a proof names in one order of the variables, each with the free variable that stands for it: `EpochDecls`.
#[derive(Default)]
struct Decls {
    vars: Map<Natural, Expr>,
    polys: Map<Poly, Expr>,
    exprs: Map<Term, Expr>,
}

/// `CtxKey`: a variable context by the split depth of the goal where it's used and its order of the variables.
#[derive(PartialEq)]
struct CtxKey {
    depth: Natural,
    epoch: Natural,
}

impl Key for CtxKey {
    fn hash(&self) -> u64 {
        hash_of(0, [self.depth.low_u64(), self.epoch.low_u64()])
    }
}

/// `HoistedFact`
struct Fact {
    depth: Nat,
    idx: Nat,
    proof: Expr,
}

/// `ProofM.Context`
#[derive(Clone)]
struct At {
    /// The order that the constraint at hand uses: each `.reorder` goes to the one before.
    epoch: Nat,
    /// The split depth of the goal whose state is used.
    depth: Nat,
    /// Whether the proof of a case is made, which abstracts a decision.
    under_decision: bool,
}

/// `ProofM`: its context and its state, and the goal. The declarations and the contexts stand in the order of Lean's maps, which `mkProof` shows.
struct PM<'b, 'a> {
    g: &'b mut GoalM<'a>,
    here: At,
    state: Made,
}

/// `ProofM.State`
#[derive(Default)]
struct Made {
    /// The proofs so far, by the constraint's address, as in Lean: whoever asks for one holds it. Each with the split depth of the goal where it
    /// was made: it holds there and below.
    cache: FxHashMap<usize, (Nat, Expr)>,
    /// The declarations of each order, the current one's last.
    decls: Vec<Decls>,
    ring_polys: Map<RingPoly, Expr>,
    ring_exprs: Map<RingTerm, Expr>,
    ctxs: Map<CtxKey, Expr>,
    ring_ctxs: Map<Natural, Expr>,
    facts: Vec<Fact>,
}

fn goal<'c, 'a>(m: &'c mut PM<'_, 'a>) -> &'c mut GoalM<'a> {
    m.g
}

/// `getContext` (private): the free variable that stands for the variable context of the split depth and the order at hand.
fn get_context(m: &mut PM<'_, '_>) -> Expr {
    let (depth, epoch) = ((&m.here.depth).into(), (&m.here.epoch).into());
    declare(&mut m.state.ctxs, CtxKey { depth, epoch }, m.g)
}

/// `getRingContext` (private): the same for the ring's variables, which have one order.
fn get_ring_context(m: &mut PM<'_, '_>) -> Expr {
    declare(&mut m.state.ring_ctxs, (&m.here.depth).into(), m.g)
}

/// `withReader`: `k` at `here`.
fn at_place<'b, 'a, R>(
    m: &mut PM<'b, 'a>,
    here: At,
    k: impl FnOnce(&mut PM<'b, 'a>) -> Res<R>,
) -> Res<R> {
    let before = std::mem::replace(&mut m.here, here);
    let r = k(m);
    m.here = before;
    r
}

/// `withPrevEpoch k` (private): `k` in the order before the one at hand.
fn with_prev_epoch<'b, 'a, R>(
    m: &mut PM<'b, 'a>,
    k: impl FnOnce(&mut PM<'b, 'a>) -> Res<R>,
) -> Res<R> {
    let epoch = m.here.epoch.sub(&Nat::small(1));
    let here = At {
        epoch,
        ..m.here.clone()
    };
    at_place(m, here, k)
}

/// `h.toExprProofCore` with `underDecVar`.
fn proof_of_case(m: &mut PM<'_, '_>, h: &Unsat) -> Res<Expr> {
    let here = At {
        under_decision: true,
        ..m.here.clone()
    };
    at_place(m, here, |m| unsat_proof(m, h))
}

/// `cutsatExt.getStateCore goal`
fn state_of(goal: &GoalState) -> &CState {
    let states = goal.sstates().as_slice();
    CState::cast_ref(super::util::ext_id().of(states).expect("cutsat's state"))
}

type History = PersistentArray<Prod<Vars, VarMap>>;

/// `State.getEpochVars? s epoch` (private): the variables in the order `epoch`, if `s` has that.
fn epoch_vars(s: &CState, epoch: &Nat) -> Option<Vars> {
    let history = History::cast_ref(s.vars_history());
    match epoch.cmp(PersistentArrayExt::size(history)) {
        std::cmp::Ordering::Less => Some(at(history, epoch).fst().clone()),
        std::cmp::Ordering::Equal => Some(Vars::cast_ref(s.vars()).clone()),
        std::cmp::Ordering::Greater => None,
    }
}

/// `getEpochVars epoch` (private), of the state `s`.
fn get_epoch_vars(g: &mut GoalM<'_>, s: &CState, epoch: &Nat) -> Res<Vars> {
    match epoch_vars(s, epoch) {
        Some(vars) => Ok(vars),
        None => throw_error(
            g,
            m!(
                "`grind` internal error, cutsat epoch ",
                crate::core::rt::message::of_text(&epoch.to_string()),
                " is not available"
            ),
        ),
    }
}

/// `getCurrVars` (private).
fn get_curr_vars(m: &mut PM<'_, '_>) -> Res<Vars> {
    let s = get(m.g)?;
    get_epoch_vars(m.g, &s, &m.here.epoch)
}

/// `(← getCurrVars)[x]!`
fn curr_var(m: &mut PM<'_, '_>, x: &Natural) -> Res<Expr> {
    Ok(persistent_expr(&get_curr_vars(m)?, &Nat::from(x)))
}

/// `getVarMap` (private).
fn get_var_map(m: &mut PM<'_, '_>) -> Res<VarMap> {
    let s = get(m.g)?;
    let history = History::cast_ref(s.vars_history());
    if m.here.epoch == *PersistentArrayExt::size(history) {
        return Ok(VarMap::cast_ref(s.var_map()).clone());
    }
    Ok(at(history, &m.here.epoch).snd().clone())
}

/// `getVarOf e` (private).
fn get_var_of(m: &mut PM<'_, '_>, e: &Expr) -> Res<Natural> {
    let vm = get_var_map(m)?;
    match vm.find(&ExprPtr::mk(e.clone())) {
        Some(x) => Ok(x.into()),
        None => throw_error(
            goal(m),
            m!(
                "`grind` internal error, missing cutsat variable",
                indent_expr(e)
            ),
        ),
    }
}

/// `caching c k` (private): `k`'s proof of the constraint `c`.
fn caching<'b, 'a, C>(
    m: &mut PM<'b, 'a>,
    c: &Arc<C>,
    k: impl FnOnce(&mut PM<'b, 'a>) -> Res<Expr>,
) -> Res<Expr> {
    let at = Arc::as_ptr(c).addr();
    let depth = m.here.depth.clone();
    if let Some((made_at, h)) = m.state.cache.get(&at)
        && *made_at <= depth
    {
        return Ok(h.clone());
    }
    let h = k(m)?;
    m.state.cache.insert(at, (depth, h.clone()));
    Ok(h)
}

/// `withGoalAtDepth depth k` (private): `k` with the state of the goal of the enclosing case split at `depth`. The goal stack stays, so that
/// declarations can still be hoisted to all enclosing splits of the goal that's proved, and so does the local context, which extends that goal's.
fn with_goal_at_depth<'b, 'a, R>(
    m: &mut PM<'b, 'a>,
    depth: &Nat,
    k: impl FnOnce(&mut PM<'b, 'a>) -> Res<R>,
) -> Res<R> {
    if *depth == m.here.depth {
        return k(m);
    }
    let goal = m.g.with_state(Clone::clone);
    let stack = goal.to_goal_state().goal_stack().clone();
    let Some(entry) = depth.cut().of(stack.as_slice()) else {
        return throw_error(
            m.g,
            m!(
                "`grind` internal error, no case split at depth ",
                crate::core::rt::message::of_text(&depth.to_string())
            ),
        );
    };
    let s = crate::grind::goal_fields::take_up_state(entry.snd().clone());
    let s = s.with_goal_stack(stack);
    m.g.state().update(|now| now.with_to_goal_state(s));
    let here = At {
        depth: depth.clone(),
        ..m.here.clone()
    };
    let r = at_place(m, here, k);
    m.g.state().set(goal);
    r
}

/// `hoisting c depth? p type k` (private): where `c` was stored in the goal of an enclosing case split, a free variable for its proof there, one
/// for all goals of that split; else `k`. The proof is `k` in that split's goal, declared after the facts that it uses, and says `type e`, where `e`
/// is what `p` stands for in the order at hand. One that's a free variable itself (a hypothesis) gets no declaration. Nothing is hoisted out of a
/// proof that abstracts a decision, which `c`'s may have.
///
/// `depth?` may be above the depth of the goal at hand, whose stack was cut when its split was done: that goal's is taken then.
///
/// Lean knows a constraint by its address. Each goal of a split was filled before that, so all have one object for `c` (`known.rs`).
fn hoisting<'b, 'a>(
    m: &mut PM<'b, 'a>,
    c: Cnstr,
    depth: &Option<Natural>,
    p: &Poly,
    ty: impl FnOnce(Expr) -> Expr,
    k: impl FnOnce(&mut PM<'b, 'a>) -> Res<Expr>,
) -> Res<Expr> {
    let Some(depth) = depth else {
        return k(m);
    };
    let depth = Nat::from(depth).min(m.here.depth.clone());
    if depth >= hoist::get_goal_stack_depth(m.g)? || m.here.under_decision {
        return k(m);
    }
    let key = HoistKey::ptr(ObjectPtr::mk(NonScalar::from_obj(object_of(m.g, c))));
    if let Some(x) = hoist::find_hoisted_decl_q(m.g, &depth, &key)?.get() {
        return Ok(Expr::fvar(x.clone()));
    }
    let proof = with_goal_at_depth(m, &depth, k)?;
    if crate::data::vocab::expr::is_fvar(&proof) {
        return Ok(proof);
    }
    let e = denote_poly(&get_curr_vars(m)?, p);
    let (x, idx) = hoist::reserve_hoisted_decl(m.g, &depth, key, ty(e))?;
    m.state.facts.push(Fact { depth, idx, proof });
    Ok(Expr::fvar(x))
}

/// `declareInEpoch`: the free variable that stands for `k` among the declarations `of` of the order at hand.
fn declare_here<K: Key>(
    m: &mut PM<'_, '_>,
    k: K,
    of: impl FnOnce(&mut Decls) -> &mut Map<K, Expr>,
) -> Expr {
    let at = m.here.epoch.cut().min(m.state.decls.len());
    match m.state.decls.get_mut(at) {
        Some(decls) => declare(of(decls), k, m.g),
        // (a program's own `ProofM`: an order without declarations is reported and gets none)
        None => {
            crate::compiler_ir::array_get_bang_out_of_bounds(());
            fresh_fvar(m.g)
        }
    }
}

/// `mkVarDecl x` (private).
fn var(m: &mut PM<'_, '_>, x: &Natural) -> Expr {
    declare_here(m, x.clone(), |decls| &mut decls.vars)
}

/// `mkPolyDecl p` (private).
fn poly(m: &mut PM<'_, '_>, p: &Poly) -> Expr {
    declare_here(m, p.clone(), |decls| &mut decls.polys)
}

/// `mkPolyRefl p` (private): `Eq.refl p` for the declaration of `p`: the certificate `p = f ...` is checked by definitional equality.
fn poly_refl(m: &mut PM<'_, '_>, p: &Poly) -> Expr {
    let p = poly(m, p);
    apps(refl(), [POLY.get().clone(), p])
}

/// `Eq.refl.{1}`
fn refl() -> Expr {
    let one = lean_types::lean::level::Level::succ(lean_types::lean::level::Level::zero());
    Expr::r#const(EQ_REFL.get().clone(), List::from_vec(vec![one]))
}

/// `mkExprDecl e` (private).
fn expr(m: &mut PM<'_, '_>, e: &LinExpr) -> Expr {
    declare_here(m, Term(e.clone()), |decls| &mut decls.exprs)
}

/// `Grind.CommRing.norm_int_k rctx (re) (rp) eagerReflBoolTrue` of a `commRingNorm` step.
fn ring_norm(m: &mut PM<'_, '_>, given: &Given) -> Expr {
    match given {
        Given::Ring(e, p) => ring_norm_by(m, e, p),
        _ => unreachable!("{IN_USE}"),
    }
}

fn ring_norm_by(m: &mut PM<'_, '_>, e: &RingExpr, p: &RingPoly) -> Expr {
    let ctx = get_ring_context(m);
    // `mkRingExprDecl`, `mkRingPolyDecl`: one for all orders
    let e = declare(&mut m.state.ring_exprs, RingTerm(e.clone()), m.g);
    let p = declare(&mut m.state.ring_polys, p.clone(), m.g);
    let f = Expr::r#const(NORM_INT_K.get().clone(), List::nil());
    apps(f, [ctx, e, p, rfl_true()])
}

/// `mkConst n`
fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// `mkOrHullAltProof q d h alt` (private): a proof of `q.denote' ctx ≤ 0` given `h : d`, where `q` is the declaration of an `orHull` constraint
/// and `alt` says how `d` implies it.
fn or_hull_alt(m: &mut PM<'_, '_>, q: &Expr, d: &Expr, h: Expr, alt: &OrHullAlt) -> Res<Expr> {
    let (mut d, mut h) = (d.clone(), h);
    for right in alt.path().iter() {
        let (head, args) = spine(&d);
        let Some([a, b]) = app_of(&head, &args, AND.get(), 2) else {
            let d = indent_expr(&d);
            return throw_error(
                goal(m),
                m!("`grind` internal error, conjunction expected", d),
            );
        };
        let (f, of) = match right.get() {
            true => (AND_RIGHT.get(), b),
            false => (AND_LEFT.get(), a),
        };
        h = apps(konst(f), [a.clone(), b.clone(), h]);
        let of = of.clone();
        d = of;
    }
    if let Some(to_int) = alt.to_int_thm_q().get() {
        h = Expr::app(to_int.clone(), h);
    }
    let p = difference(alt.lhs(), alt.rhs());
    let ctx = get_context(m);
    let (l, r) = (expr(m, alt.lhs()), expr(m, alt.rhs()));
    let pd = poly(m, &p);
    let (norm, weaken) = match alt.kind() {
        OrHullKind::Le => (&LE_NORM_EXPR, &LE_WEAKEN),
        OrHullKind::Eq => (&EQ_NORM_EXPR, &EQ_LE_WEAKEN),
        OrHullKind::EqNeg => (&EQ_NORM_EXPR, &EQ_LE_WEAKEN_NEG),
    };
    let refl = poly_refl(m, &p);
    let h = thm(norm, [ctx.clone(), l, r, pd.clone(), refl, h])?;
    let k = int_to_expr(alt.k());
    thm(weaken, [ctx, pd, q.clone(), k, rfl_true(), h])
}

/// `mkOrHullProof q motive e h alts` (private): a proof of `motive := q.denote' ctx ≤ 0` given `h : e`, by cases on the disjunction `e`.
fn or_hull(
    m: &mut PM<'_, '_>,
    (q, motive): (&Expr, &Expr),
    e: &Expr,
    h: Expr,
    alts: &[OrHullAlt],
) -> Res<Expr> {
    let (alt, rest) = match alts {
        [] => return throw_error(goal(m), m!("`grind` internal error, empty disjunction")),
        [alt] => return or_hull_alt(m, q, e, h, alt),
        [alt, rest @ ..] => (alt, rest),
    };
    let (head, args) = spine(e);
    let Some([a, b]) = app_of(&head, &args, OR.get(), 2) else {
        let e = indent_expr(e);
        return throw_error(
            goal(m),
            m!("`grind` internal error, disjunction expected", e),
        );
    };
    let x = || Expr::bvar(Nat::small(0));
    let f = or_hull_alt(m, q, a, x(), alt)?;
    let g = or_hull(m, (q, motive), b, x(), rest)?;
    let case = |ty: &Expr, h| Expr::lam(H.get().clone(), ty.clone(), h, BinderInfo::Default);
    let args = [
        a.clone(),
        b.clone(),
        motive.clone(),
        h,
        case(a, f),
        case(b, g),
    ];
    Ok(apps(konst(OR_ELIM.get()), args))
}

/// `DvdCnstr.get_d_a c` (private).
fn dvd_get_d_a(g: &mut GoalM<'_>, c: &Dvd) -> Res<(Integer, Integer)> {
    match c.p.split() {
        Some((k, ..)) => Ok((c.d.clone(), k.clone())),
        None => dvd_unexpected(g, &c.d, &c.p),
    }
}

fn i(k: &Integer) -> Expr {
    int_to_expr(&Int::from(k))
}

fn n(k: &Natural) -> Expr {
    nat_to_expr(&Nat::from(k))
}

/// The theorem `f` applied to `args`. (They're made in their order, which is Lean's: a declaration gets the next free variable.)
fn thm(f: Thm, args: impl IntoIterator<Item = Expr>) -> Res<Expr> {
    Ok(apps(f.get().clone(), args))
}

fn same(a: &Expr, b: &Expr) -> bool {
    lean_glue::instances::lean_expr_eqv(a.obj(), b.obj())
}

/// `MulEqProof`
enum MulEq {
    /// `const k h`
    Const(Integer, Expr),
    /// `mulVar k a h`
    MulVar(Integer, Expr, Expr),
    /// `none`
    None,
}

/// The factors of a product: `a?`, which has no value, and `cs`, those that have one, by an equation.
struct Factors<'a> {
    a: Option<&'a Expr>,
    known: &'a [Expr],
    cs: &'a [(Integer, Eqn)],
}

/// `mkMulEqProof x a? cs c'` (private).
fn mk_mul_eq_proof(m: &mut PM<'_, '_>, x: &Natural, of: &Factors<'_>, p: &Poly) -> Res<Expr> {
    let ex = curr_var(m, x)?;
    match mul_go(m, of, &ex)? {
        MulEq::Const(k, h) => {
            let ctx = get_context(m);
            let args = [ctx, var(m, x), i(&k), poly(m, p), rfl_true(), h];
            thm(&OF_VAR_EQ, args)
        }
        MulEq::MulVar(k, a, h) => {
            if !of.a.is_some_and(|a0| same(a0, &a)) {
                // (`ProofM` has a state: the default term)
                report_panic(&format!(
                    "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.Arith.Cutsat.mkMulEqProof {MODULE}:360:4: assertion violation: a? == some a\n    "
                ));
                return Ok(inst_inhabited_expr());
            }
            let y = get_var_of(m, &a)?;
            let ctx = get_context(m);
            let vars = [var(m, x), i(&k), var(m, &y)];
            let [xv, k, yv] = vars;
            thm(&OF_VAR_EQ_MUL, [ctx, xv, k, yv, poly(m, p), rfl_true(), h])
        }
        MulEq::None => throw_error(
            goal(m),
            m!(
                "`grind` internal error, cutsat failed to construct proof for multiplication equality"
            ),
        ),
    }
}

/// `mkMulEqProof.goVar e` (private).
fn mul_go_var(m: &mut PM<'_, '_>, of: &Factors<'_>, e: &Expr) -> Res<MulEq> {
    if of.a.is_some_and(|a| same(a, e)) {
        let h = Expr::app(EQ_ONE_MUL.get().clone(), e.clone());
        return Ok(MulEq::MulVar(Integer::ONE, e.clone(), h));
    }
    let mut known = of.known.iter().zip(of.cs);
    let Some((_, (k, c))) = known.find(|(e2, _)| same(e2, e)) else {
        return Ok(MulEq::None);
    };
    let x = get_var_of(m, e)?;
    let h = var_eq(m, &x, i(k), c)?;
    Ok(MulEq::Const(k.clone(), h))
}

/// `var_eq ctx x k c.p rfl h`: `x` is `k`, by `c`.
fn var_eq(m: &mut PM<'_, '_>, x: &Natural, k: Expr, c: &Eqn) -> Res<Expr> {
    let ctx = get_context(m);
    let (x, p) = (var(m, x), poly(m, &c.p));
    let h = eq_proof(m, c)?;
    thm(&VAR_EQ, [ctx, x, k, p, rfl_true(), h])
}

/// `mkMulEqProof.go e` (private).
fn mul_go(m: &mut PM<'_, '_>, of: &Factors<'_>, e: &Expr) -> Res<MulEq> {
    let (head, args) = spine(e);
    let Some([_, _, _, inst, x, y]) = app_of(&head, &args, HMUL.get(), 6) else {
        return mul_go_var(m, of, e);
    };
    let (inst, x, y) = (inst.clone(), x.clone(), y.clone());
    if !inst_testers::is_inst(meta(goal(m)), &inst_testers::int::HMUL, &inst) {
        return mul_go_var(m, of, e);
    }
    let a = mul_go(m, of, &x)?;
    if let MulEq::Const(k, h) = &a
        && k.is_zero()
    {
        let h = apps(MUL_EQ_ZERO_LEFT.get().clone(), [x, y, h.clone()]);
        return Ok(MulEq::Const(Integer::ZERO, h));
    }
    let b = mul_go(m, of, &y)?;
    if let MulEq::Const(k, h) = &b
        && k.is_zero()
    {
        let h = apps(MUL_EQ_ZERO_RIGHT.get().clone(), [x, y, h.clone()]);
        return Ok(MulEq::Const(Integer::ZERO, h));
    }
    let t = rfl_true;
    Ok(match (a, b) {
        (MulEq::Const(k1, h1), MulEq::Const(k2, h2)) => {
            let k = &k1 * &k2;
            let args = [x, y, i(&k1), i(&k2), i(&k), h1, h2, t()];
            MulEq::Const(k, apps(MUL_EQ_KK.get().clone(), args))
        }
        (MulEq::Const(k1, h1), MulEq::MulVar(k2, c, h2)) => {
            let k = &k1 * &k2;
            let args = [x, y, i(&k1), i(&k2), c.clone(), i(&k), h1, h2, t()];
            MulEq::MulVar(k, c, apps(MUL_EQ_KKX.get().clone(), args))
        }
        (MulEq::MulVar(k1, c, h1), MulEq::Const(k2, h2)) => {
            let k = &k1 * &k2;
            let args = [x, y, i(&k1), c.clone(), i(&k2), i(&k), h1, h2, t()];
            MulEq::MulVar(k, c, apps(MUL_EQ_KXK.get().clone(), args))
        }
        _ => MulEq::None,
    })
}

/// The `a` and `b` of `F _ _ _ _ a b` (`let_expr`).
fn bin_args(e: &Expr, f: &Name) -> Option<(Expr, Expr)> {
    let (head, args) = spine(e);
    app_of(&head, &args, f, 6).map(|a| (a[4].clone(), a[5].clone()))
}

/// The variable that `p` defines, and the two sides of what it's defined as, by the operation `f`.
fn defined(m: &mut PM<'_, '_>, p: &Poly, f: &Name) -> Res<(Natural, Expr, Expr)> {
    let Some((_, x, _)) = p.split() else {
        return eq_unexpected(goal(m), p);
    };
    let e = curr_var(m, x)?;
    match bin_args(&e, f) {
        Some((a, b)) => Ok((x.clone(), a, b)),
        None => eq_unexpected(goal(m), p),
    }
}

/// `mkDivEqProof`/`mkModEqProof k y? c c'` (private).
fn mk_div_mod_eq_proof(
    m: &mut PM<'_, '_>,
    k: &Integer,
    y: Option<&Natural>,
    c: &Eqn,
    p: &Poly,
    div: bool,
) -> Res<Expr> {
    let (x, a, b) = defined(m, p, if div { HDIV.get() } else { HMOD.get() })?;
    let b_var = get_var_of(m, &b)?;
    // `toExpr k` once: the compiled code's CSE shares it between `var_eq` and `div_eq`/`mod_eq`
    // (one object in the proof term, as the stock .olean's sharing has it).
    let ek = i(k);
    let h = var_eq(m, &b_var, ek.clone(), c)?;
    let (of_var, of_num) = match div {
        true => (&DIV_EQ, &DIV_EQ2),
        false => (&MOD_EQ, &MOD_EQ2),
    };
    if let Some(y) = y {
        let h = thm(of_var, [a, b, ek, h])?;
        let ctx = get_context(m);
        let args = [ctx, var(m, &x), var(m, y), poly(m, p), rfl_true(), h];
        return thm(&OF_VAR_EQ_VAR, args);
    }
    let Some(a_val) = crate::meta::lit_values::exports::get_int_value_q(meta(goal(m)), a.clone())?
        .get()
        .map(Integer::from)
    else {
        let (decl, line) = if div {
            ("mkDivEqProof", 409)
        } else {
            ("mkModEqProof", 424)
        };
        report_panic(&format!(
            "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.Arith.Cutsat.{decl} {MODULE}:{line}:37: unreachable code has been reached"
        ));
        return Ok(inst_inhabited_expr());
    };
    let (q, r) = a_val.ediv_emod(k);
    // `toExpr k` (the quotient or remainder) once, shared by `div_eq'`/`mod_eq'` and
    // `of_var_eq` as in the compiled code; `toExpr b'` is a fresh one there too.
    let value = i(if div { &q } else { &r });
    let h = thm(of_num, [a, b, i(k), value.clone(), h, rfl_true()])?;
    let ctx = get_context(m);
    let args = [ctx, var(m, &x), value, poly(m, p), rfl_true(), h];
    thm(&OF_VAR_EQ, args)
}

fn int_type() -> Expr {
    Expr::r#const(INT.get().clone(), List::nil())
}

/// `mkPowEqProof ka ca? kb cb? c'` (private).
fn mk_pow_eq_proof(
    m: &mut PM<'_, '_>,
    (ka, ca): &(Integer, Option<Eqn>),
    (kb, cb): &(Natural, Option<Eqn>),
    p: &Poly,
) -> Res<Expr> {
    let (x, a, b) = defined(m, p, HPOW.get())?;
    let itself = |k: &Integer| {
        let value = crate::data::vocab::expr3::mk_int_lit(&Int::from(k));
        apps(refl(), [int_type(), value])
    };
    let h1 = match ca {
        Some(ca) => {
            let av = get_var_of(m, &a)?;
            var_eq(m, &av, i(ka), ca)?
        }
        None => itself(ka),
    };
    let kb_int = Integer::from(kb.clone());
    let h2 = match cb {
        Some(cb) => {
            let b2 = super::nat::mk_nat_var(goal(m), b.clone())?.fst().clone();
            let bv = get_var_of(m, &b2)?;
            var_eq(m, &bv, i(&kb_int), cb)?
        }
        None => itself(&kb_int),
    };
    let k = Integer::from(&int_pow(&Int::from(ka), &Nat::from(kb)));
    // `toExpr k` once, shared by `pow_eq` and `of_var_eq` as in the compiled code.
    let ek = i(&k);
    let args = [a, b, i(ka), i(&kb_int), ek.clone(), h1, h2, rfl_true()];
    let h = apps(POW_EQ.get().clone(), args);
    let ctx = get_context(m);
    let args = [ctx, var(m, &x), ek, poly(m, p), rfl_true(), h];
    thm(&OF_VAR_EQ, args)
}

/// `0`
fn zero() -> Expr {
    crate::data::vocab::expr3::mk_int_lit(&Int::from_i64(0))
}

/// `e = 0`
fn is_zero(e: Expr) -> Expr {
    crate::data::vocab::expr3::mk_int_eq(e, zero())
}

/// `e ≤ 0`
fn is_no_more_than_zero(e: Expr) -> Expr {
    crate::data::vocab::expr3::mk_int_le(e, zero())
}

/// `EqCnstr.toExprProof c'`
fn eq_proof(m: &mut PM<'_, '_>, c2: &Eqn) -> Res<Expr> {
    caching(m, c2, |m| {
        hoisting(m, c2.into(), &c2.depth, &c2.p, is_zero, |m| {
            trace(goal(m), CLS_PROOF.get(), |g| eq_pp(g, &c2.p))?;
            eq_step(m, c2)
        })
    })
}

/// The step that gives `c'`.
fn eq_step(m: &mut PM<'_, '_>, c2: &Eqn) -> Res<Expr> {
    let p = &c2.p;
    let t = rfl_true;
    match &c2.why {
        EqWhy::Common(Why::Given(given)) => eq_proof_of(m, given, p),
        EqWhy::Common(Why::Norm(c)) => {
            let ctx = get_context(m);
            let (p1, p2, refl) = (poly(m, &c.p), poly(m, p), poly_refl(m, p));
            thm(&EQ_NORM, [ctx, p1, p2, refl, eq_proof(m, c)?])
        }
        EqWhy::Common(Why::DivCoeffs(c)) => {
            let k = i(&c.p.gcd_coeffs(c.p.constant()));
            let ctx = get_context(m);
            let args = [ctx, poly(m, &c.p), poly(m, p), k, t(), eq_proof(m, c)?];
            thm(&EQ_COEFF, args)
        }
        EqWhy::Common(Why::Reorder(c)) => with_prev_epoch(m, |m| eq_proof(m, c)),
        EqWhy::Common(Why::CommRingNorm(c, given)) => {
            let h = ring_norm(m, given);
            let ctx = get_context(m);
            let args = [ctx, poly(m, &c.p), poly(m, p), h, eq_proof(m, c)?];
            thm(&EQ_NORM_POLY, args)
        }
        EqWhy::Subst(x, c1, c2) => {
            let (a, b) = (i(&c1.p.coeff(x)), i(&c2.p.coeff(x)));
            let ctx = get_context(m);
            let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
            let [p1, p2, p3] = ps;
            let refl = poly_refl(m, p);
            let hs = [eq_proof(m, c1)?, eq_proof(m, c2)?];
            let [h1, h2] = hs;
            thm(&EQ_EQ_SUBST2, [ctx, a, b, p1, p2, p3, refl, h1, h2])
        }
        EqWhy::OfLeGe(c1, c2) => {
            let ctx = get_context(m);
            let args = [
                ctx,
                poly(m, &c1.p),
                poly(m, &c2.p),
                t(),
                le_proof(m, c1)?,
                le_proof(m, c2)?,
            ];
            thm(&EQ_OF_LE_GE, args)
        }
        EqWhy::OfZeroDvd(c) => {
            let args = [get_context(m), poly(m, &c.p), dvd_proof(m, c)?];
            thm(&EQ_OF_ZERO_DVD, args)
        }
        EqWhy::OfDvdDiv(c, x, Given::DvdDiv { e, t: of }) => {
            let ctx = get_context(m);
            let args = [
                ctx,
                i(&c.d),
                expr(m, e),
                poly(m, &c.p),
                poly(m, p),
                var(m, x),
                eq_refl(m, of)?,
                t(),
                dvd_proof(m, c)?,
            ];
            thm(&EQ_OF_DVD_EDIV, args)
        }
        EqWhy::Mul(Given::Mul { a, known }, cs) => {
            let Some((_, x, _)) = p.split() else {
                return eq_unexpected(goal(m), p);
            };
            let a = a.as_ref();
            mk_mul_eq_proof(m, x, &Factors { a, known, cs }, p)
        }
        EqWhy::Div(k, y, c) => mk_div_mod_eq_proof(m, k, y.as_ref(), c, p, true),
        EqWhy::Mod(k, y, c) => mk_div_mod_eq_proof(m, k, y.as_ref(), c, p, false),
        EqWhy::Pow(a, b) => mk_pow_eq_proof(m, a, b, p),
        EqWhy::Common(Why::Gone) | EqWhy::Mul(..) | EqWhy::OfDvdDiv(..) => {
            unreachable!("{IN_USE}")
        }
    }
}

const IN_USE: &str = "one that's in use, with what its proof needs";

/// The theorem `f`, by which the normal form of `l - r` is `p`, with `h`, which is about `l` and `r`; the certificate is `p`'s own.
fn normed(m: &mut PM<'_, '_>, f: Thm, [l, r]: &[LinExpr; 2], p: &Poly, h: Expr) -> Res<Expr> {
    let ctx = get_context(m);
    let (l, r) = (expr(m, l), expr(m, r));
    let (p, refl) = (poly(m, p), poly_refl(m, p));
    thm(f, [ctx, l, r, p, refl, h])
}

/// The proof of the equation `p = 0` that the core, a definition or a fact gives.
fn eq_proof_of(m: &mut PM<'_, '_>, given: &Given, p: &Poly) -> Res<Expr> {
    let t = rfl_true;
    match given {
        Given::Zero { a, zero } => {
            crate::grind::proof::mk_eq_proof(goal(m), a.clone(), zero.clone())
        }
        Given::Two { a, b, p: [p1, p2] } => {
            let h = crate::grind::proof::mk_eq_proof(goal(m), a.clone(), b.clone())?;
            let ctx = get_context(m);
            let ps = [poly(m, p1), poly(m, p2), poly(m, p)];
            let [p1, p2, p3] = ps;
            thm(&EQ_OF_CORE, [ctx, p1, p2, p3, poly_refl(m, p), h])
        }
        Given::ToInt {
            a,
            b,
            thm: to_int,
            sides,
        } => {
            let h = crate::grind::proof::mk_eq_proof(goal(m), a.clone(), b.clone())?;
            normed(m, &EQ_NORM_EXPR, sides, p, Expr::app(to_int.clone(), h))
        }
        Given::Hyp { h, sides } => normed(m, &EQ_NORM_EXPR, sides, p, h.clone()),
        Given::Defn { e, p: of } => {
            let x = get_var_of(m, e)?;
            let ctx = get_context(m);
            let args = [
                ctx,
                var(m, &x),
                poly(m, of),
                poly(m, p),
                poly_refl(m, p),
                eq_refl(m, e)?,
            ];
            thm(&EQ_DEF, args)
        }
        Given::DefnExpr { h, x, is } => {
            let ctx = get_context(m);
            let (x, is) = (var(m, x), expr(m, is));
            let (p, refl) = (poly(m, p), poly_refl(m, p));
            thm(&EQ_DEF2, [ctx, x, is, p, refl, h.clone()])
        }
        Given::DefnCommRing {
            e,
            p: [p1, p2],
            ring,
        } => {
            let h = ring_norm_by(m, &ring.0, &ring.1);
            let x = get_var_of(m, e)?;
            let ctx = get_context(m);
            let x = var(m, &x);
            let ps = [poly(m, p1), poly(m, p2), poly(m, p)];
            let [p1, p2, p3] = ps;
            thm(&EQ_DEF_NORM, [ctx, x, p1, p2, p3, t(), eq_refl(m, e)?, h])
        }
        Given::DefnExprCommRing {
            h,
            x,
            is,
            p: [p1, p2],
            ring,
        } => {
            let h2 = ring_norm_by(m, &ring.0, &ring.1);
            let ctx = get_context(m);
            let (x, is) = (var(m, x), expr(m, is));
            let ps = [poly(m, p1), poly(m, p2), poly(m, p)];
            let [p1, p2, p3] = ps;
            thm(&EQ_DEF2_NORM, [ctx, x, is, p1, p2, p3, t(), h.clone(), h2])
        }
        _ => unreachable!("{IN_USE}"),
    }
}

fn eq_refl(m: &mut PM<'_, '_>, e: &Expr) -> Res<Expr> {
    mk_eq_refl(meta(goal(m)), e.clone())
}

/// The proof of `e`, which is `True` or `False`: `mkOfEqTrue (← mkEqTrueProof e)`.
fn of_eq_true(m: &mut PM<'_, '_>, e: &Expr) -> Res<Expr> {
    let h = crate::grind::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
    crate::meta::app_builder::exports::mk_of_eq_true(meta(goal(m)), h)
}

/// What a theorem about a split says of what it's on: its polynomials, and `d` where it has a divisibility.
fn pred_args(m: &mut PM<'_, '_>, pred: &CooperPred<Given>) -> Vec<Expr> {
    let mut args = vec![
        get_context(m),
        poly(m, &pred.lower.p),
        poly(m, &pred.upper.p),
    ];
    if let Some(c) = &pred.dvd {
        args.push(poly(m, &c.p));
        args.push(i(&c.d));
    }
    args
}

/// What's said of a split, for a bound from below and one from above, and for these with a divisibility.
type OfSplit = [Thm; 4];

const CASES: OfSplit = [
    &COOPER_LEFT,
    &COOPER_RIGHT,
    &COOPER_DVD_LEFT,
    &COOPER_DVD_RIGHT,
];
const CASE: OfSplit = [
    &COOPER_LEFT_SPLIT,
    &COOPER_RIGHT_SPLIT,
    &COOPER_DVD_LEFT_SPLIT,
    &COOPER_DVD_RIGHT_SPLIT,
];
const BOUND: OfSplit = [
    &COOPER_LEFT_SPLIT_INEQ,
    &COOPER_RIGHT_SPLIT_INEQ,
    &COOPER_DVD_LEFT_SPLIT_INEQ,
    &COOPER_DVD_RIGHT_SPLIT_INEQ,
];
/// That the bound's coefficient divides it: the split's only divisibility, or its first one.
const DIVIDES: OfSplit = [
    &COOPER_LEFT_SPLIT_DVD,
    &COOPER_RIGHT_SPLIT_DVD,
    &COOPER_DVD_LEFT_SPLIT_DVD1,
    &COOPER_DVD_RIGHT_SPLIT_DVD1,
];

/// The theorem of `all` for the split `pred`.
fn on(all: OfSplit, pred: &CooperPred<Given>) -> Expr {
    let at = 2 * usize::from(pred.dvd.is_some()) + usize::from(!pred.left);
    all[at].get().clone()
}

/// The theorem `f`, which is about a split, for its case `s`, `of` and the polynomial `p`.
fn of_split(m: &mut PM<'_, '_>, f: Expr, s: &Split, of: Expr, p: &Poly) -> Res<Expr> {
    let mut args = pred_args(m, &s.pred);
    args.extend([n(&s.k), of, poly(m, p), split_proof(m, s)?, rfl_true()]);
    Ok(apps(f, args))
}

/// `DvdCnstr.toExprProof c'` (private).
fn dvd_proof(m: &mut PM<'_, '_>, c2: &Dvd) -> Res<Expr> {
    let ty = |e| crate::data::vocab::expr3::mk_int_dvd(i(&c2.d), e);
    caching(m, c2, |m| {
        hoisting(m, c2.into(), &c2.depth, &c2.p, ty, |m| {
            trace(goal(m), CLS_PROOF.get(), |g| dvd_pp(g, &c2.d, &c2.p))?;
            dvd_step(m, c2)
        })
    })
}

/// The step that gives `c'`.
fn dvd_step(m: &mut PM<'_, '_>, c2: &Dvd) -> Res<Expr> {
    let (d, p) = (&c2.d, &c2.p);
    let t = rfl_true;
    match &c2.why {
        DvdWhy::Common(Why::Given(Given::Core(e))) => of_eq_true(m, e),
        DvdWhy::Common(Why::Given(Given::DvdOfNat {
            e,
            thm: to_int,
            d,
            a,
        })) => {
            let h = Expr::app(to_int.clone(), of_eq_true(m, e)?);
            let d = i(&d.clone().into());
            let args = [get_context(m), d, expr(m, a), poly(m, p), t(), h];
            thm(&DVD_NORM_EXPR, args)
        }
        DvdWhy::Common(Why::Norm(c)) => {
            let ctx = get_context(m);
            let args = [
                ctx,
                i(&c.d),
                poly(m, &c.p),
                poly(m, p),
                t(),
                dvd_proof(m, c)?,
            ];
            thm(&DVD_NORM, args)
        }
        DvdWhy::Common(Why::DivCoeffs(c)) => {
            let g = c.p.gcd_coeffs(&c.d);
            let g = i(&if c.d.is_below_zero() { -g } else { g });
            let ctx = get_context(m);
            let (p1, p3) = (poly(m, &c.p), poly(m, p));
            thm(
                &DVD_COEFF,
                [ctx, i(&c.d), p1, i(d), p3, g, t(), dvd_proof(m, c)?],
            )
        }
        DvdWhy::Common(Why::Reorder(c)) => with_prev_epoch(m, |m| dvd_proof(m, c)),
        DvdWhy::Common(Why::CommRingNorm(c, given)) => {
            let h = ring_norm(m, given);
            let ctx = get_context(m);
            let args = [ctx, i(&c.d), poly(m, &c.p), poly(m, p), h, dvd_proof(m, c)?];
            thm(&DVD_NORM_POLY, args)
        }
        DvdWhy::Elim(c) => {
            let ctx = get_context(m);
            let (p1, p3) = (poly(m, &c.p), poly(m, p));
            thm(
                &DVD_ELIM,
                [ctx, i(&c.d), p1, i(d), p3, t(), dvd_proof(m, c)?],
            )
        }
        DvdWhy::SolveCombine(c1, c2) => {
            let (d1, a1) = dvd_get_d_a(goal(m), c1)?;
            let (d2, a2) = dvd_get_d_a(goal(m), c2)?;
            let (g, alpha, beta) = gcd_ext(&(a1 * &d2), &(a2 * &d1));
            let ctx = get_context(m);
            let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
            let [p1, p2, p3] = ps;
            let args = [
                ctx,
                i(&d1),
                p1,
                i(&d2),
                p2,
                i(d),
                p3,
                i(&g),
                i(&alpha),
                i(&beta),
            ];
            let h = apps(DVD_SOLVE_COMBINE.get().clone(), args);
            Ok(apps(h, [t(), dvd_proof(m, c1)?, dvd_proof(m, c2)?]))
        }
        DvdWhy::SolveElim(c1, c2) => {
            let ctx = get_context(m);
            let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
            let [p1, p2, p3] = ps;
            let h = apps(
                DVD_SOLVE_ELIM.get().clone(),
                [ctx, i(&c1.d), p1, i(&c2.d), p2, i(d), p3, t()],
            );
            Ok(apps(h, [dvd_proof(m, c1)?, dvd_proof(m, c2)?]))
        }
        DvdWhy::BmodCoeffs(c, a) => {
            let ctx = get_context(m);
            let (p1, p3) = (poly(m, &c.p), poly(m, p));
            let args = [ctx, i(&c.d), p1, p3, i(a), t(), dvd_proof(m, c)?];
            thm(&DVD_BMOD_COEFFS, args)
        }
        DvdWhy::OfEqZero(c) => {
            let args = [get_context(m), i(d), poly(m, p), eq_proof(m, c)?];
            thm(&DVD_OF_EQ_ZERO, args)
        }
        DvdWhy::Subst(x, c1, c2) => {
            let ctx = get_context(m);
            let x = var(m, x);
            let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
            let [p1, p2, p3] = ps;
            let h = apps(
                EQ_DVD_SUBST.get().clone(),
                [ctx, x, p1, i(&c2.d), p2, i(d), p3, t()],
            );
            Ok(apps(h, [eq_proof(m, c1)?, dvd_proof(m, c2)?]))
        }
        DvdWhy::Cooper1(s) => of_split(m, on(DIVIDES, &s.pred), s, i(d), p),
        DvdWhy::Cooper2(s) if s.pred.dvd.is_some() => {
            let f = match s.pred.left {
                true => &COOPER_DVD_LEFT_SPLIT_DVD2,
                false => &COOPER_DVD_RIGHT_SPLIT_DVD2,
            };
            of_split(m, f.get().clone(), s, i(d), p)
        }
        DvdWhy::Cooper2(_) => throw_error(
            goal(m),
            m!("`grind` internal error, unexpected `cooper₂` proof"),
        ),
        DvdWhy::Common(Why::Given(_) | Why::Gone) => unreachable!("{IN_USE}"),
    }
}

/// `LeCnstr.toExprProof c'` (private).
fn le_proof(m: &mut PM<'_, '_>, c2: &Le) -> Res<Expr> {
    caching(m, c2, |m| {
        hoisting(m, c2.into(), &c2.depth, &c2.p, is_no_more_than_zero, |m| {
            trace(goal(m), CLS_PROOF.get(), |g| le_pp(g, &c2.p))?;
            le_step(m, c2)
        })
    })
}

/// The step that gives `c'`.
fn le_step(m: &mut PM<'_, '_>, c2: &Le) -> Res<Expr> {
    let p = &c2.p;
    let t = rfl_true;
    match &c2.why {
        LeWhy::Common(Why::Given(given)) => le_proof_of(m, given, p),
        LeWhy::Common(Why::Norm(c)) => {
            let ctx = get_context(m);
            let (p1, p2, refl) = (poly(m, &c.p), poly(m, p), poly_refl(m, p));
            thm(&LE_NORM, [ctx, p1, p2, refl, le_proof(m, c)?])
        }
        LeWhy::Common(Why::DivCoeffs(c)) => {
            let k = i(&c.p.gcd_of_coeffs().into());
            let ctx = get_context(m);
            let args = [ctx, poly(m, &c.p), poly(m, p), k, t(), le_proof(m, c)?];
            thm(&LE_COEFF, args)
        }
        LeWhy::Common(Why::Reorder(c)) => with_prev_epoch(m, |m| le_proof(m, c)),
        LeWhy::Common(Why::CommRingNorm(c, given)) => {
            let h = ring_norm(m, given);
            let ctx = get_context(m);
            let args = [ctx, poly(m, &c.p), poly(m, p), h, le_proof(m, c)?];
            thm(&LE_NORM_POLY, args)
        }
        LeWhy::Combine(c1, c2) => {
            let ctx = get_context(m);
            let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
            let [p1, p2, p3] = ps;
            let refl = poly_refl(m, p);
            let args = [ctx, p1, p2, p3, refl, le_proof(m, c1)?, le_proof(m, c2)?];
            thm(&LE_COMBINE, args)
        }
        LeWhy::CombineDivCoeffs(c1, c2, k) => {
            let size = |c: &Le| Integer::from(c.p.lead_coeff().magnitude().clone());
            let whole = c1.p.combine_multiples(&size(c2), &c2.p, &size(c1));
            let ctx = get_context(m);
            let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, &whole), poly(m, p)];
            let [p1, p2, p3, p4] = ps;
            let args = [
                ctx,
                p1,
                p2,
                p3,
                p4,
                i(k),
                poly_refl(m, &whole),
                t(),
                poly_refl(m, p),
                le_proof(m, c1)?,
                le_proof(m, c2)?,
            ];
            thm(&LE_COMBINE_COEFF, args)
        }
        LeWhy::Subst(x, c1, c2) => {
            let f = match c1.p.coeff(x).is_below_zero() {
                false => &EQ_LE_SUBST_NONNEG,
                true => &EQ_LE_SUBST_NONPOS,
            };
            let ctx = get_context(m);
            let x = var(m, x);
            let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
            let [p1, p2, p3] = ps;
            let refl = poly_refl(m, p);
            let hs = [eq_proof(m, c1)?, le_proof(m, c2)?];
            let [h1, h2] = hs;
            thm(f, [ctx, x, p1, p2, p3, t(), refl, h1, h2])
        }
        LeWhy::OfLeDiseq(c1, c2) => {
            let ctx = get_context(m);
            let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
            let [p1, p2, p3] = ps;
            let args = [ctx, p1, p2, p3, t(), le_proof(m, c1)?, diseq_proof(m, c2)?];
            thm(&LE_OF_LE_DISEQ, args)
        }
        LeWhy::DvdTightMod { by, of, t: k, g } => {
            let ctx = get_context(m);
            let ps = [poly(m, &by.p), poly(m, &of.p), poly(m, p)];
            let [p1, p2, p3] = ps;
            let args = [
                ctx,
                i(&by.d),
                p1,
                p2,
                p3,
                i(k),
                i(g),
                t(),
                dvd_proof(m, by)?,
                le_proof(m, of)?,
            ];
            thm(&DVD_LE_TIGHT_MOD, args)
        }
        LeWhy::OfDiseqSplit(c, h, Given::DiseqSplit { dec_var, .. }) => {
            let q = c.p.add_const(&Integer::ONE);
            let h = proof_of_case(m, h)?;
            let vars = get_curr_vars(m)?;
            let ty = is_no_more_than_zero(denote_poly(&vars, &q));
            let h_not = without_decision(ty, &h, dec_var);
            let ctx = get_context(m);
            let ps = [poly(m, &c.p), poly(m, &q), poly(m, p)];
            let [p1, p2, p3] = ps;
            let args = [ctx, p1, p2, p3, t(), diseq_proof(m, c)?, h_not];
            thm(&DISEQ_SPLIT_RESOLVE, args)
        }
        LeWhy::Cooper(s) => {
            let pred = &s.pred;
            let of = if pred.left { &pred.upper } else { &pred.lower };
            of_split(m, on(BOUND, pred), s, i(&of.p.lead_coeff()), p)
        }
        LeWhy::Common(Why::Gone) | LeWhy::OfDiseqSplit(..) => unreachable!("{IN_USE}"),
    }
}

/// `fun h : ty => proof`, whose `h` is the decision `x`.
fn without_decision(ty: Expr, proof: &Expr, x: &FVarId) -> Expr {
    let xs = LArray::from_vec(vec![Expr::fvar(x.clone())]);
    let body = slean_leanobj::abstract_::abstract_(proof, &xs);
    Expr::lam(H.get().clone(), ty, body, BinderInfo::Default)
}

/// The proof of the bound `p ≤ 0` that the core or a fact gives, or that's decided.
fn le_proof_of(m: &mut PM<'_, '_>, given: &Given, p: &Poly) -> Res<Expr> {
    use crate::grind::goal_types::{mk_eq_false_proof, mk_eq_true_proof};
    use crate::meta::app_builder::exports;
    let t = rfl_true;
    match given {
        Given::Core(e) => of_eq_true(m, e),
        Given::CoreNeg { e, p: p1 } => {
            let h = mk_eq_false_proof(goal(m), e.clone())?;
            let h = exports::mk_of_eq_false(meta(goal(m)), h)?;
            thm(&LE_NEG, [get_context(m), poly(m, p1), poly(m, p), t(), h])
        }
        Given::LeToInt {
            e,
            pos,
            thm: to_int,
            sides,
        } => {
            let h = if *pos {
                let h = mk_eq_true_proof(goal(m), e.clone())?;
                exports::mk_of_eq_true_core_e(e.clone(), h)
            } else {
                let h = mk_eq_false_proof(goal(m), e.clone())?;
                exports::mk_of_eq_false_core_e(e.clone(), h)
            };
            normed(m, &LE_NORM_EXPR, sides, p, Expr::app(to_int.clone(), h))
        }
        Given::LeExpr {
            e,
            pos: true,
            sides,
        } => {
            let h = of_eq_true(m, e)?;
            normed(m, &LE_NORM_EXPR, sides, p, h)
        }
        Given::LeExpr { e, sides, .. } => {
            let h = mk_eq_false_proof(goal(m), e.clone())?;
            let h = exports::mk_of_eq_false(meta(goal(m)), h)?;
            let ctx = get_context(m);
            let (l, r) = (expr(m, &sides[0]), expr(m, &sides[1]));
            thm(&NOT_LE_NORM_EXPR, [ctx, l, r, poly(m, p), t(), h])
        }
        Given::Hyp { h, sides } => normed(m, &LE_NORM_EXPR, sides, p, h.clone()),
        Given::OrHull { e, alts } => {
            let q = poly(m, p);
            let of = apps(POLY_DENOTE2.get().clone(), [get_context(m), q.clone()]);
            let motive = is_no_more_than_zero(of);
            let h = of_eq_true(m, e)?;
            or_hull(m, (&q, &motive), e, h, alts.as_slice())
        }
        Given::OfNatNonneg(a) => {
            let f = Expr::r#const(TO_NAT_NONNEG.get().clone(), List::nil());
            Ok(Expr::app(f, a.clone()))
        }
        Given::Bound(h) => Ok(h.clone()),
        Given::Decided(h) => Ok(Expr::fvar(h.clone())),
        _ => unreachable!("{IN_USE}"),
    }
}

/// `DiseqCnstr.toExprProof c'` (private).
fn diseq_proof(m: &mut PM<'_, '_>, c2: &Diseq) -> Res<Expr> {
    let ty = |e| crate::data::vocab::expr3::mk_not(is_zero(e));
    caching(m, c2, |m| {
        hoisting(m, c2.into(), &c2.depth, &c2.p, ty, |m| diseq_step(m, c2))
    })
}

/// The step that gives `c'`.
fn diseq_step(m: &mut PM<'_, '_>, c2: &Diseq) -> Res<Expr> {
    let p = &c2.p;
    let t = rfl_true;
    match &c2.why {
        DiseqWhy::Common(Why::Given(Given::Zero { a, zero })) => {
            crate::grind::diseq::mk_diseq_proof(goal(m), a.clone(), zero.clone())
        }
        DiseqWhy::Common(Why::Given(Given::Two { a, b, p: [p1, p2] })) => {
            let h = crate::grind::diseq::mk_diseq_proof(goal(m), a.clone(), b.clone())?;
            let args = [get_context(m), poly(m, p1), poly(m, p2), poly(m, p), t(), h];
            thm(&DISEQ_OF_CORE, args)
        }
        DiseqWhy::Common(Why::Given(Given::ToInt {
            a,
            b,
            thm: to_int,
            sides: [l, r],
        })) => {
            let h = crate::grind::diseq::mk_diseq_proof(goal(m), a.clone(), b.clone())?;
            let h = Expr::app(to_int.clone(), h);
            let args = [get_context(m), expr(m, l), expr(m, r), poly(m, p), t(), h];
            thm(&NOT_EQ_NORM_EXPR, args)
        }
        DiseqWhy::Common(Why::Norm(c)) => {
            let ctx = get_context(m);
            let (p1, p2, refl) = (poly(m, &c.p), poly(m, p), poly_refl(m, p));
            thm(&DISEQ_NORM, [ctx, p1, p2, refl, diseq_proof(m, c)?])
        }
        DiseqWhy::Neg(c) => {
            let args = [
                get_context(m),
                poly(m, &c.p),
                poly(m, p),
                t(),
                diseq_proof(m, c)?,
            ];
            thm(&DISEQ_NEG, args)
        }
        DiseqWhy::Common(Why::DivCoeffs(c)) => {
            let k = i(&c.p.gcd_coeffs(c.p.constant()));
            let ctx = get_context(m);
            let args = [ctx, poly(m, &c.p), poly(m, p), k, t(), diseq_proof(m, c)?];
            thm(&DISEQ_COEFF, args)
        }
        DiseqWhy::Common(Why::Reorder(c)) => with_prev_epoch(m, |m| diseq_proof(m, c)),
        DiseqWhy::Common(Why::CommRingNorm(c, given)) => {
            let h = ring_norm(m, given);
            let args = [
                get_context(m),
                poly(m, &c.p),
                poly(m, p),
                h,
                diseq_proof(m, c)?,
            ];
            thm(&DISEQ_NORM_POLY, args)
        }
        DiseqWhy::Subst(x, c1, c2) => {
            let ctx = get_context(m);
            let x = var(m, x);
            let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, p)];
            let [p1, p2, p3] = ps;
            let refl = poly_refl(m, p);
            let hs = [eq_proof(m, c1)?, diseq_proof(m, c2)?];
            let [h1, h2] = hs;
            thm(&EQ_DISEQ_SUBST, [ctx, x, p1, p2, p3, t(), refl, h1, h2])
        }
        DiseqWhy::Common(Why::Given(_) | Why::Gone) => unreachable!("{IN_USE}"),
    }
}

/// `CooperSplit.toExprProof s` (private).
fn split_proof(m: &mut PM<'_, '_>, s: &Split) -> Res<Expr> {
    caching(m, s, |m| {
        let (hs, refuted) = match &s.why {
            SplitWhy::Decided(Given::Decided(h)) => return Ok(Expr::fvar(h.clone())),
            SplitWhy::Last(hs, Given::Last { refuted, .. }) => (hs, refuted),
            _ => unreachable!("{IN_USE}"),
        };
        let pred = &*s.pred;
        let cases = pred.num_cases();
        if Natural::from(hs.len() + 1) != cases {
            return unexpected_cases(m, pred, hs.len(), &cases);
        }
        let mut args = pred_args(m, pred);
        args.extend([n(&cases), rfl_true()]);
        args.extend([le_proof(m, &pred.lower)?, le_proof(m, &pred.upper)?]);
        if let Some(c) = &pred.dvd {
            args.push(dvd_proof(m, c)?);
        }
        let base = apps(on(CASES, pred), args);
        let args = pred_args(m, pred);
        let case = apps(on(CASE, pred), args);
        let mut k = cases - Natural::ONE;
        let mut result = apps(OR_OVER_CASES.get().clone(), [n(&k), case.clone(), base]);
        for (x, h) in refuted.iter().zip(hs) {
            let ty = Expr::app(case.clone(), n(&k));
            let h = proof_of_case(m, h)?;
            result = Expr::app(result, without_decision(ty, &h, x));
            k = k - Natural::ONE;
        }
        Ok(result)
    })
}

/// The error that a split has another number of cases than was refuted.
fn unexpected_cases(
    m: &mut PM<'_, '_>,
    pred: &CooperPred<Given>,
    refuted: usize,
    cases: &Natural,
) -> Res<Expr> {
    let of_text = crate::core::rt::message::of_text;
    let a = le_pp(goal(m), &pred.lower.p)?;
    let b = le_pp(goal(m), &pred.upper.p)?;
    let c = match &pred.dvd {
        Some(c) => dvd_pp(goal(m), &c.d, &c.p)?,
        None => m!(""),
    };
    throw_error(
        goal(m),
        m!(
            "`grind` internal error, unexpected number of cases at `CooperSplit` hs.size: ",
            of_text(&refuted.to_string()),
            ", n: ",
            of_text(&cases.to_string()),
            ", left: ",
            of_text(if pred.left { "true" } else { "false" }),
            "\nc₁: ",
            a,
            "\nc₂: ",
            b,
            "\nc₃: ",
            c
        ),
    )
}

/// `UnsatProof.toExprProofCore h` (private): the proof of `False`.
fn unsat_proof(m: &mut PM<'_, '_>, h: &Unsat) -> Res<Expr> {
    let t = rfl_true;
    match h {
        Unsat::Le(c) => {
            let args = [get_context(m), poly(m, &c.p), t(), le_proof(m, c)?];
            thm(&LE_UNSAT, args)
        }
        Unsat::Dvd(c) => {
            let args = [
                get_context(m),
                i(&c.d),
                poly(m, &c.p),
                t(),
                dvd_proof(m, c)?,
            ];
            thm(&DVD_UNSAT, args)
        }
        Unsat::Eq(c) if c.p.is_unsat_eq() => {
            let args = [get_context(m), poly(m, &c.p), t(), eq_proof(m, c)?];
            thm(&EQ_UNSAT, args)
        }
        Unsat::Eq(c) => {
            let k = i(&c.p.gcd_of_coeffs().into());
            let args = [get_context(m), poly(m, &c.p), k, t(), eq_proof(m, c)?];
            thm(&EQ_UNSAT_COEFF, args)
        }
        Unsat::Diseq(c) => {
            let args = [get_context(m), poly(m, &c.p), t(), diseq_proof(m, c)?];
            thm(&DISEQ_UNSAT, args)
        }
        Unsat::Cooper(c1, c2, c3) => {
            let Some((c, ..)) = c3.p.split() else {
                return dvd_unexpected(goal(m), &c3.d, &c3.p);
            };
            let (_, alpha, beta) = gcd_ext(c, &c3.d);
            let ctx = get_context(m);
            let ps = [poly(m, &c1.p), poly(m, &c2.p), poly(m, &c3.p)];
            let [p1, p2, p3] = ps;
            let args = [ctx, p1, p2, p3, i(&c3.d), i(&alpha), i(&beta)];
            let h = apps(COOPER_UNSAT.get().clone(), args);
            Ok(apps(
                h,
                [t(), le_proof(m, c1)?, le_proof(m, c2)?, dvd_proof(m, c3)?],
            ))
        }
    }
}

/// `CollectDecVarsM.run h.collectDecVars`: the decisions that `h` depends on, some more than once; how many constraints it comes from; and how
/// often one that was seen is named again.
pub(super) fn collect_dec_vars(h: &Unsat) -> (Vec<FVarId>, usize, usize) {
    let mut found = Vec::new();
    let mut again = 0;
    let mut seen = slean_base::hash::table::FxHashSet::default();
    let mut left: Vec<Cnstr> = h.named().into_vec();
    while let Some(c) = left.pop() {
        if !seen.insert(c.at()) {
            again += 1;
            continue;
        }
        match c.given() {
            Some(Given::Decided(h)) => found.push(h.clone()),
            Some(Given::DiseqSplit { dec_vars, .. } | Given::Last { dec_vars, .. }) => {
                found.extend(dec_vars.iter().cloned());
            }
            _ => {}
        }
        match &c {
            // (what refuted the other case was looked at then)
            Cnstr::Le(c) if matches!(c.why, LeWhy::OfDiseqSplit(..)) => {}
            // (Lean goes to what the split is of, and not to the pair of bounds that's shared by all its cases)
            Cnstr::Split(s) => left.extend(Cnstr::from(&s.pred).named()),
            _ => left.extend(c.named()),
        }
    }
    (found, seen.len(), again)
}

// ---------------------------------------------------------------------------------------------
// `mkProof`: the variables renamed, the declarations put in their places, the variable contexts hoisted or bound by `let`s; then
// `UnsatProof.toExprProof` and `setInconsistent`.
// ---------------------------------------------------------------------------------------------

names! {
    C_RARRAY = "Lean.RArray";
    N_CTX_CTX = "ctx";
    N_CTX_RCTX = "rctx";
}

/// `ctxType` (private): `RArray Int`
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.ctxType",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof"
)]
pub fn ctx_type() -> Expr {
    let us = List::from_vec(vec![lean_types::lean::level::Level::zero()]);
    Expr::app(Expr::r#const(C_RARRAY.get().clone(), us), int_type())
}

/// The variables that `decls` names, the smallest first.
fn used_vars(decls: &Decls) -> Vec<Natural> {
    let mut used: BTreeSet<Natural> = decls.vars.iter().map(|(x, _)| x.clone()).collect();
    for (p, _) in decls.polys.iter() {
        used.extend(p.terms().iter().map(|(_, x)| x.clone()));
    }
    let found = decls.exprs.iter();
    let found = found.fold(FoundVars::empty(), |found, (e, _)| collect(&e.0, found));
    used.extend(found_vars_to_array(&found).iter().map(Natural::from));
    used.into_iter().collect()
}

/// `getCtxDepth depth epoch vars` (private): the outermost enclosing case split, up to `depth`, whose goal has the variables `vars` in the order
/// `epoch`: a context with these can be declared there.
fn ctx_depth(g: &mut GoalM<'_>, key: &CtxKey, vars: &[Natural]) -> Nat {
    let (depth, epoch) = (Nat::from(&key.depth), Nat::from(&key.epoch));
    let Some(last) = vars.last().map(Nat::from) else {
        return Nat::small(0);
    };
    let stack = g.with_state(|goal| goal.to_goal_state().goal_stack().clone());
    let mut enclosing = depth.cut().take(stack.iter());
    let has = |entry: &Prod<MVarId, GoalState>| {
        let vars = epoch_vars(state_of(entry.snd()), &epoch);
        vars.is_some_and(|vars| last < *PersistentArrayExt::size(&vars))
    };
    enclosing.position(has).map_or(depth, Nat::small)
}

/// What stands for the variable contexts in a proof, and the declarations that go around it.
struct Contexts {
    goal_depth: Nat,
    /// The free variables that stand for something, and what.
    xs: Vec<Expr>,
    vs: Vec<Expr>,
    /// The contexts that no enclosing split can have, by the free variables that stand for them: `locals`.
    around: Vec<(Expr, Name, LArray<Expr>)>,
}

impl Contexts {
    fn put(&mut self, x: &Expr, v: Expr) {
        self.xs.push(x.clone());
        self.vs.push(v);
    }

    /// The context `x` of `atoms`: hoisted to the split at `depth`, or around the proof.
    fn add(
        &mut self,
        g: &mut GoalM<'_>,
        x: &Expr,
        name: Name,
        depth: &Nat,
        atoms: Vec<Expr>,
    ) -> Res<()> {
        let atoms = LArray::from_vec(atoms);
        if *depth >= self.goal_depth {
            self.around.push((x.clone(), name, atoms));
            return Ok(());
        }
        let key = HoistKey::ctx(atoms.clone());
        let value = |g: &mut GoalM<'_>| to_context_expr_core(meta(g), &atoms, &int_type());
        let of = hoist::hoist_decl(g, depth, key, name, ctx_type(), value, false, true)?;
        self.put(x, Expr::fvar(of));
        Ok(())
    }
}

/// `mkProof h s` (private): `h`, and the hoisted facts, with their variables numbered anew (all by one numbering: the variables come in the order in
/// which they were made, so those of an enclosing goal are the first of them), the ground terms of variables, polynomials and expressions in their
/// places, and the variable contexts declared in enclosing splits, or bound by `let`s around `h`.
fn mk_proof(g: &mut GoalM<'_>, h: Expr, made: Made) -> Res<Expr> {
    let goal_depth = hoist::get_goal_stack_depth(g)?;
    let mut all = Contexts {
        goal_depth,
        xs: Vec::new(),
        vs: Vec::new(),
        around: Vec::new(),
    };
    let used: Vec<Vec<Natural>> = made.decls.iter().map(used_vars).collect();
    for (decls, used) in made.decls.iter().zip(&used) {
        let new = |x: &Natural| used.binary_search(x).expect("a used variable");
        for (x, at) in decls.vars.iter() {
            all.put(at, nat_to_expr(&Nat::small(new(x))));
        }
        let rename = mk_var_rename(&used.iter().map(Nat::from).collect());
        for (e, at) in decls.exprs.iter() {
            let e = expr_rename_vars(e.0.clone(), &rename);
            all.put(at, int_of_linear_expr(e));
        }
        for (p, at) in decls.polys.iter() {
            all.put(at, poly_to_expr(&p.rename(|x| new(x).into())));
        }
    }
    let now = get(g)?;
    for (key, x) in made.ctxs.iter() {
        let (depth, epoch) = (Nat::from(&key.depth), Nat::from(&key.epoch));
        // The variables of the goal at `depth` are the first ones.
        let there = hoist::get_goal_at_depth(g, &depth)?;
        let vars = get_epoch_vars(g, state_of(there.to_goal_state()), &epoch)?;
        let count = Natural::from(PersistentArrayExt::size(&vars));
        let used = key.epoch.cut().of(&used).expect("each order's");
        let vars: Vec<Natural> = used.iter().filter(|x| **x < count).cloned().collect();
        let here = get_epoch_vars(g, &now, &epoch)?;
        let atoms = vars.iter().map(|x| persistent_expr(&here, &Nat::from(x)));
        let atoms = atoms.collect();
        let is_last = Nat::small(made.decls.len()) == epoch.add(&Nat::small(1));
        let name = N_CTX_CTX.get().clone();
        let name = match is_last {
            true => name,
            false => slean_init::core_data::init::meta::defs::name_append_index_after(name, epoch),
        };
        let depth = ctx_depth(g, key, &vars);
        all.add(g, x, name, &depth, atoms)?;
    }
    if !made.ring_ctxs.is_empty() {
        add_ring_contexts(g, &made, &mut all)?;
    }
    let Contexts { xs, vs, around, .. } = all;
    let (xs, vs) = (LArray::from_vec(xs), LArray::from_vec(vs));
    let filled = |h: &Expr| crate::data::vocab::expr2::replace_fvars(h, &xs, &vs);
    for fact in made.facts {
        hoist::set_hoisted_decl_value(g, &fact.depth, &fact.idx, filled(&fact.proof))?;
    }
    // The values of these contexts do not use each other, so they can be abstracted in a single pass.
    let ctxs: LArray<Expr> = around.iter().map(|(x, ..)| x.clone()).collect();
    let mut h = slean_leanobj::abstract_::abstract_(&filled(&h), &ctxs);
    for (_, name, atoms) in around.into_iter().rev() {
        let value = to_context_expr_core(meta(g), &atoms, &int_type())?;
        h = Expr::let_e(name, ctx_type(), value, h, false);
    }
    Ok(h)
}

/// The ring's part of [`mk_proof`].
fn add_ring_contexts(g: &mut GoalM<'_>, made: &Made, all: &mut Contexts) -> Res<()> {
    use crate::grind::arith::comm_ring::types::{comm_ring_state_vars, state_get_ring};
    use crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT;
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context;
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::State as RingState;
    let Some(ring) = get_int_ring_id_q(g)?.get().cloned() else {
        return throw_error(
            g,
            m!("`grind` internal error, cutsat `CommRing` is not available"),
        );
    };
    let here = {
        let ctx = Context::mk(ring.clone(), false);
        let mut r = lean_obj::monad::ReaderLayer::new(&ctx, g.reborrow());
        let st = crate::grind::arith::comm_ring::ring_m::get_comm_ring_state(&mut r)?;
        Vars::cast_ref(comm_ring_state_vars(&st)).clone()
    };
    let mut used: BTreeSet<Natural> = vars_of_terms(&made.ring_exprs).collect();
    used.extend(made.ring_polys.iter().flat_map(|(p, _)| vars_of_poly(p)));
    let used: Vec<Natural> = used.into_iter().collect();
    let renamed = |x: &Natural| Natural::from(used.binary_search(x).expect("a used variable"));
    let rename = mk_var_rename(&used.iter().map(Nat::from).collect());
    for (e, x) in terms(&made.ring_exprs, &rename) {
        all.put(x, e);
    }
    for (p, x) in made.ring_polys.iter() {
        all.put(x, poly_expr(&renamed_poly(p, renamed)));
    }
    for (depth, x) in made.ring_ctxs.iter() {
        let depth = Nat::from(depth);
        let there = hoist::get_goal_at_depth(g, &depth)?;
        let states = there.to_goal_state().sstates().as_slice();
        let state = RING_EXT.get().id().cut().of(states);
        let state = RingState::cast_ref(state.expect("the ring solver's state"));
        let st = state_get_ring(state, &ring);
        let count = PersistentArrayExt::size(Vars::cast_ref(comm_ring_state_vars(&st)));
        let atoms = used.iter().map(Nat::from).filter(|x| x < count);
        let atoms = atoms.map(|x| persistent_expr(&here, &x)).collect();
        all.add(g, x, N_CTX_RCTX.get().clone(), &depth, atoms)?;
    }
    Ok(())
}

/// `UnsatProof.toExprProof h`: the proof of `False` for the unsatisfiability witness `h`.
pub(super) fn unsat_to_expr_proof(g: &mut GoalM<'_>, h: &Unsat) -> Res<Expr> {
    let epoch = PersistentArrayExt::size(History::cast_ref(get(g)?.vars_history())).clone();
    let depth = hoist::get_goal_stack_depth(g)?;
    let mut decls: Vec<Decls> = epoch.cut().times().map(|()| Decls::default()).collect();
    decls.push(Decls::default());
    let here = At {
        epoch,
        depth,
        under_decision: false,
    };
    let state = Made {
        decls,
        ..Made::default()
    };
    let mut m = PM { g, here, state };
    let h = unsat_proof(&mut m, h)?;
    let PM { g, state, .. } = m;
    mk_proof(g, h, state)
}

/// `UnsatProof.toExprProof`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.UnsatProof.toExprProof", boxed)]
pub fn entry_unsat_to_expr_proof(g: &mut GoalM<'_>, h: UnsatProof) -> Res<Expr> {
    let h = known(g, |known| known.unsat_of(&h));
    unsat_to_expr_proof(g, &h)
}

/// `setInconsistent h`: the conflict recorded while case splits are active, else the goal closed.
pub(super) fn set_inconsistent(g: &mut GoalM<'_>, h: Unsat) -> Res<()> {
    if get(g)?.case_splits() {
        called(beats::CONFLICT);
        super::store::change(g, |s| s.set_conflict(h))
    } else {
        let p = unsat_to_expr_proof(g, &h)?;
        crate::grind::types_misc::close_goal(g, p)
    }
}

/// `toContextExprCore vars type` (private): the variables' `RArray` over `type` (`0` when there
/// are none).
pub fn to_context_expr_core(
    m: &mut lean_types::monad::MetaM<'_>,
    vars: &LArray<Expr>,
    ty: &Expr,
) -> Res<Expr> {
    let v: Vec<Expr> = vars.iter().cloned().collect();
    let zero = crate::data::vocab::expr3::mk_int_lit(&lean_obj::Int::from_i64(0));
    crate::sym::arith::to_expr::mk_context(m, ty, &zero, &v)
}

/// `getIntRingId?` (`Cutsat/CommRing.lean`): the commutative-ring id of `Int`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getIntRingId?", boxed, red_arg(x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_int_ring_id_q(g: &mut GoalM<'_>) -> Res<LOption<Nat>> {
    let int = crate::sym::sym_m::get_int_expr(crate::grind::handles::sym(g))?;
    crate::grind::arith::comm_ring::ring_id::get_comm_ring_id(g, int)
}

/// A program's own `ProofM`, for the one function of it that has a symbol.
#[path = "proof/entry.rs"]
pub mod entry;

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "proof/derived.rs"]
pub mod derived;
