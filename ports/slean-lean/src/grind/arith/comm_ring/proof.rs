//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Proof.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the proof terms of the ring solver — the
//! stepwise certificates of equations (`EqCnstr.toExprProof`) and polynomial derivations, checked
//! step by step with merge hints, at once by Kronecker substitution, or with a sum tree of packed
//! polynomials; the contradictions, the implied equalities, and the normalization proofs of
//! (in)equalities other solvers ask for.
//!
//! `ProofM` is IR's `CommRingProofM` handle: its declarations (`declare!`) are Lean `Std.HashMap`s
//! built through Lean's `BEq`/`Hashable` instances, since `mkLetOfMap` binds them in their fold
//! order; the proof cache is keyed by address (spec 023 FR57: only lookups, never traversed). The
//! generic `toContextExpr`, `toSContextExpr'`, `nonzeroCharInst?` and `Sym.Arith`'s denotations
//! are written at the monads they are used at. Every `(← …)` of a Lean `mkAppN` runs in source
//! order: the declarations get fresh free variables in that order.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use super::arith_insts::{NcRingArith, NcSemiringArith, RingArith, SemiringArith};
use super::non_comm::{nc_get_ring, nc_get_ring_state, nc_get_semiring, nc_get_semiring_state};
use super::ring_m::{get_comm_ring, get_comm_ring_state, no_zero_divisors_inst_q};
use super::semiring_m::{get_comm_semiring, get_semiring_state};
use super::types::{poly_derivation_p, semiring_m_run};
use crate::core::rt::message::indent_expr;
use crate::grind::handles::{Res, meta, panic_m, throw_error};
use crate::grind::var_rename::{found_vars_to_array, mk_var_rename};
use crate::m;
use crate::name;
use crate::sym::arith::to_expr::{int_to_expr, nat_to_expr, of_mon, of_ring_expr};
use crate::sym::arith::var_rename::{
    expr_collect_vars, expr_rename_vars, mon_collect_vars, mon_rename_vars, poly_collect_vars,
    poly_rename_vars,
};
use lean_obj::monad::{MonadHandle, ReaderLayer, StateLayer};
use lean_obj::{Int, LArray, Nat, Obj, Value};
use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, Mon, Poly, PolyView};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::arith::types::CommSemiring;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::proof::{
    Context as ProofContext, NormResult, State as ProofState,
};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    DiseqCnstr, EqCnstr, EqCnstrProofView, PolyDerivation, PolyDerivationView,
};
use lean_types::lean::meta::tactic::grind::var_rename::VarRename;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{CommRingProofM, GoalM, NonCommRingM, NonCommSemiringM, RingM, SemiringM};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, List, Option as LOption, Prod};
use slean_init::tactics::init::grind::ring::comm_solver as cs;
use slean_rt::containers::key::{Instances, KeyOps};
use slean_rt::containers::{HashMapExt, HashSetExt, PersistentArrayExt};

name! {
    CORE = "Lean.Grind.CommRing.Stepwise.core",
    CORE_C = "Lean.Grind.CommRing.Stepwise.coreC",
    CORE_K = "Lean.Grind.CommRing.Stepwise.coreK",
    CORE_KC = "Lean.Grind.CommRing.Stepwise.coreKC",
    SIMP1 = "Lean.Grind.CommRing.Stepwise.simp1",
    SIMP1_C = "Lean.Grind.CommRing.Stepwise.simp1C",
    SIMPS_K = "Lean.Grind.CommRing.Stepwise.simpsK",
    SIMPS_KC = "Lean.Grind.CommRing.Stepwise.simpsKC",
    SIMPS_M = "Lean.Grind.CommRing.Stepwise.simpsM",
    SIMPS_MC = "Lean.Grind.CommRing.Stepwise.simpsMC",
    SIMPS_P = "Lean.Grind.CommRing.Stepwise.simpsP",
    SIMPS_PC = "Lean.Grind.CommRing.Stepwise.simpsPC",
    D_STEPS_K = "Lean.Grind.CommRing.Stepwise.d_stepsK",
    D_STEPS_KC = "Lean.Grind.CommRing.Stepwise.d_stepsKC",
    D_STEPS_M = "Lean.Grind.CommRing.Stepwise.d_stepsM",
    D_STEPS_MC = "Lean.Grind.CommRing.Stepwise.d_stepsMC",
    D_STEPS_P = "Lean.Grind.CommRing.Stepwise.d_stepsP",
    D_STEPS_PC = "Lean.Grind.CommRing.Stepwise.d_stepsPC",
    IMP_1EQ_K = "Lean.Grind.CommRing.Stepwise.imp_1eqK",
    IMP_1EQ_KC = "Lean.Grind.CommRing.Stepwise.imp_1eqKC",
    IMP_KEQ_K = "Lean.Grind.CommRing.Stepwise.imp_keqK",
    IMP_KEQ_KC = "Lean.Grind.CommRing.Stepwise.imp_keqKC",
    PPOLY = "Lean.Grind.CommRing.PPoly",
    PPOLY_NUM = "Lean.Grind.CommRing.PPoly.num",
    PPOLY_ADD = "Lean.Grind.CommRing.PPoly.add",
    PSUM_TREE_ALL_ZERO = "Lean.Grind.CommRing.PSumTree.AllZero",
    PSUM_TREE_NODE = "Lean.Grind.CommRing.PSumTree.node",
    PSUM_TREE_LEAF = "Lean.Grind.CommRing.PSumTree.leaf",
    PSUM_TREE_LEAF_ZERO = "Lean.Grind.CommRing.PSumTree.leaf_zero",
    MLIST_NIL = "Lean.Grind.CommRing.MList.nil",
    MLIST_CONS = "Lean.Grind.CommRing.MList.cons",
    MLIST_ALL_ZERO_NIL = "Lean.Grind.CommRing.MList.allZero_nil",
    MLIST_ALL_ZERO_CONS = "Lean.Grind.CommRing.MList.allZero_cons",
    KLIST_NIL = "Lean.Grind.CommRing.KList.nil",
    KLIST_CONS = "Lean.Grind.CommRing.KList.cons",
    KLIST_ALL_ZERO_NIL = "Lean.Grind.CommRing.KList.allZero_nil",
    KLIST_ALL_ZERO_CONS = "Lean.Grind.CommRing.KList.allZero_cons",
    POLY_NUM = "Lean.Grind.CommRing.Poly.num",
    POLY_ADD = "Lean.Grind.CommRing.Poly.add",
    EQ_REFL = "Eq.refl",
    AND_INTRO = "And.intro",
    NAT = "Nat",
    LIST_NIL = "List.nil",
    LIST_CONS = "List.cons",
    N_PP = "pp",
    SUPERPOSE = "Lean.Grind.CommRing.Stepwise.superpose",
    SUPERPOSE_C = "Lean.Grind.CommRing.Stepwise.superposeC",
    SIMP = "Lean.Grind.CommRing.Stepwise.simp",
    SIMP_C = "Lean.Grind.CommRing.Stepwise.simpC",
    MUL = "Lean.Grind.CommRing.Stepwise.mul",
    MUL_C = "Lean.Grind.CommRing.Stepwise.mulC",
    DIV = "Lean.Grind.CommRing.Stepwise.div",
    DIV_C = "Lean.Grind.CommRing.Stepwise.divC",
    D_INIT = "Lean.Grind.CommRing.Stepwise.d_init",
    D_STEP1 = "Lean.Grind.CommRing.Stepwise.d_step1",
    D_STEP1_C = "Lean.Grind.CommRing.Stepwise.d_step1C",
    D_STEPK = "Lean.Grind.CommRing.Stepwise.d_stepk",
    D_STEPK_C = "Lean.Grind.CommRing.Stepwise.d_stepkC",
    IMP_1EQ = "Lean.Grind.CommRing.Stepwise.imp_1eq",
    IMP_1EQ_C = "Lean.Grind.CommRing.Stepwise.imp_1eqC",
    IMP_KEQ = "Lean.Grind.CommRing.Stepwise.imp_keq",
    IMP_KEQ_C = "Lean.Grind.CommRing.Stepwise.imp_keqC",
    UNSAT_EQ = "Lean.Grind.CommRing.Stepwise.unsat_eq",
    UNSAT_EQ_C = "Lean.Grind.CommRing.Stepwise.unsat_eqC",
    OF_EQ = "Lean.Grind.Ring.OfSemiring.of_eq",
    OF_DISEQ = "Lean.Grind.Ring.OfSemiring.of_diseq",
    EQ_GCD = "Lean.Grind.CommRing.eq_gcd",
    EQ_NORM_EQ0 = "Lean.Grind.CommRing.eq_normEq0",
    D_NORM_EQ0 = "Lean.Grind.CommRing.d_normEq0",
    ONE_EQ_ZERO_UNSAT = "Lean.Grind.CommRing.one_eq_zero_unsat",
    EQ_NORM_S = "Lean.Grind.CommRing.eq_normS",
    EQ_NORM_S_NC = "Lean.Grind.CommRing.eq_normS_nc",
    EQ_OF_TO_POLY_C_NC_EQ = "Lean.Grind.CommRing.Expr.eq_of_toPolyC_nc_eq",
    EQ_OF_TO_POLY_NC_EQ = "Lean.Grind.CommRing.Expr.eq_of_toPoly_nc_eq",
    EQ_OF_TO_POLY_EQ = "Lean.Grind.CommRing.Expr.eq_of_toPoly_eq",
    LE_NORM_EXPR = "Lean.Grind.CommRing.le_norm_expr",
    LT_NORM_EXPR = "Lean.Grind.CommRing.lt_norm_expr",
    EQ_NORM_EXPR = "Lean.Grind.CommRing.eq_norm_expr",
    LE_NORM_EXPR_NC = "Lean.Grind.CommRing.le_norm_expr_nc",
    LT_NORM_EXPR_NC = "Lean.Grind.CommRing.lt_norm_expr_nc",
    EQ_NORM_EXPR_NC = "Lean.Grind.CommRing.eq_norm_expr_nc",
    EQ_OF_CHAR_ONE = "Lean.Grind.IsCharP.eq_of_charOne",
    POLY = "Lean.Grind.CommRing.Poly",
    MON = "Lean.Grind.CommRing.Mon",
    EXPR = "Lean.Grind.CommRing.Expr",
    RARRAY = "Lean.RArray",
    EQ = "Eq",
    LE = "LE.le",
    LT = "LT.lt",
    N_P = "p",
    N_M = "m",
    N_E = "e",
    N_S = "s",
    N_CTX = "ctx",
    N_SCTX = "sctx",
}

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.CommRing.Proof";

type PM<'a> = CommRingProofM<'a>;

fn ring_of<'b, 'a>(pm: &'b mut PM<'a>) -> &'b mut RingM<'a> {
    pm.inner_mut().inner_mut()
}

fn goal_of<'b, 'a>(pm: &'b mut PM<'a>) -> &'b mut GoalM<'a> {
    pm.inner_mut().inner_mut().inner_mut()
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

fn cnst(n: &Name, u: &Level) -> Expr {
    Expr::r#const(n.clone(), List::from_vec(vec![u.clone()]))
}

fn cnst0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn refl_true() -> Expr {
    crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone()
}

fn i2e(k: &Int) -> Expr {
    int_to_expr(k)
}

fn n2e(k: &Nat) -> Expr {
    nat_to_expr(k)
}

fn fresh_fvar(g: &mut GoalM<'_>) -> Expr {
    let id: FVarId = crate::meta::basic::MetaOps::mk_fresh_fvar_id(meta(g));
    Expr::fvar(id)
}

/// `PolyDerivation.getMultiplier d`: the product of the multipliers `k₁` of the chain's steps.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.PolyDerivation.getMultiplier", boxed)]
pub fn get_multiplier(d: &PolyDerivation) -> Int {
    get_multiplier_go(d, Int::from_i64(1))
}

/// `PolyDerivation.getMultiplier.go d acc`.
pub fn get_multiplier_go(d: &PolyDerivation, acc: Int) -> Int {
    let mut d = d.clone();
    let mut acc = acc;
    loop {
        let next = match d.view() {
            PolyDerivationView::Input { .. } => return acc,
            PolyDerivationView::Step { k1, d, .. } => {
                acc = k1.mul(&acc);
                d.clone()
            }
            PolyDerivationView::NormEq0 { d, .. } => d.clone(),
            _ => unreachable!(),
        };
        d = next;
    }
}

/// The export of `getMultiplier.go` (the accumulator owned).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.PolyDerivation.getMultiplier.go",
    boxed
)]
pub fn entry_get_multiplier_go(d: &PolyDerivation, acc: Int) -> Int {
    get_multiplier_go(d, acc)
}

/// `throwNoNatZeroDivisors` (private).
pub fn throw_no_nat_zero_divisors<T>(m: &mut RingM<'_>) -> Res<T> {
    let ty = get_comm_ring(m)?.to_ring().r#type().clone();
    throw_error(
        m.inner_mut(),
        m!(
            "`grind` internal error, `NoNatZeroDivisors` instance is needed, but it is not available for",
            indent_expr(&ty)
        ),
    )
}

/// `getPolyConst p` (private): the constant of a constant polynomial.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.getPolyConst",
    boxed
)]
pub fn get_poly_const(m: &mut RingM<'_>, p: Poly) -> Res<Int> {
    match p.view() {
        PolyView::Num { k } => Ok(k.clone()),
        _ => {
            let e = crate::sym::arith::denote_expr::denote_poly(&mut RingArith(m), &p)?;
            throw_error(
                m.inner_mut(),
                m!(
                    "`grind` internal error, constant polynomial expected ",
                    indent_expr(&e)
                ),
            )
        }
    }
}

/// `getContext` (private): the variable context's free variable.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.getContext", monad = CommRingProofM, boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_context(pm: &mut PM<'_>) -> Res<Expr> {
    Ok(pm.ctx().ctx().clone())
}

/// `getSContext` (private): the semiring variable context's free variable.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.getSContext", monad = CommRingProofM, boxed)]
pub fn get_s_context(pm: &mut PM<'_>) -> Res<Expr> {
    match pm.ctx().sctx_q().get() {
        Some(s) => Ok(s.clone()),
        None => throw_error(
            goal_of(pm),
            m!("`grind` internal error, semiring context is not available"),
        ),
    }
}

/// `caching c k` (private): `k`'s proof, cached by `c`'s address (`ptrAddrUnsafe c >>> 2`).
fn caching(pm: &mut PM<'_>, c: &Obj, k: impl FnOnce(&mut PM<'_>) -> Res<Expr>) -> Res<Expr> {
    let addr = cache_key(c);
    if let Some(h) = pm.inner_mut().with_state(|s| s.cache().get(&addr).cloned()) {
        return Ok(h);
    }
    let h = k(pm)?;
    cache_insert(pm, addr, h.clone());
    Ok(h)
}

/// `modify fun s => { s with cache := s.cache.insert addr h }`.
fn cache_insert(pm: &mut PM<'_>, addr: Boxed<u64>, h: Expr) {
    // In place: the cache (a `Std.HashMap`) taken out of the exclusive state, not cloned.
    pm.inner_mut().state().update(move |s| {
        crate::core::rt::fields::modify_field(
            s,
            0,
            |s| lean_obj::Value::as_obj(s.cache()),
            |c| {
                let c = <lean_types::lean_std::data::hash_map::basic::HashMap<
                    lean_types::Boxed<u64>,
                    Expr,
                > as lean_obj::Value>::from_obj(c);
                lean_obj::Value::into_obj(c.insert(addr, h))
            },
        )
    });
}

/// The `BEq`/`Hashable` instances of the declaration maps' keys.
fn poly_inst() -> (Obj, Obj) {
    (
        slean_init::lean_globals::init::grind::ring::comm_solver::INST_B_EQ_POLY
            .get()
            .as_obj()
            .clone(),
        slean_init::lean_globals::init::grind::ring::comm_solver::INST_HASHABLE_POLY
            .get()
            .as_obj()
            .clone(),
    )
}

fn mon_inst() -> (Obj, Obj) {
    (
        slean_init::lean_globals::init::grind::ring::comm_solver::INST_B_EQ_MON
            .get()
            .as_obj()
            .clone(),
        slean_init::lean_globals::init::grind::ring::comm_solver::INST_HASHABLE_MON
            .get()
            .as_obj()
            .clone(),
    )
}

fn expr_inst() -> (Obj, Obj) {
    (
        slean_init::lean_globals::init::grind::ring::comm_solver::INST_B_EQ_EXPR
            .get()
            .as_obj()
            .clone(),
        slean_init::lean_globals::init::grind::ring::comm_solver::INST_HASHABLE_EXPR
            .get()
            .as_obj()
            .clone(),
    )
}

/// Which declaration map of `ProofM.State` (`declare!`'s `decls`).
#[derive(Clone, Copy)]
enum Decls {
    Poly,
    Mon,
    Expr,
    SExpr,
    PPoly,
}

fn decls_of(s: &ProofState, d: Decls) -> Obj {
    match d {
        Decls::Poly => s.poly_decls().as_obj().clone(),
        Decls::Mon => s.mon_decls().as_obj().clone(),
        Decls::Expr => s.expr_decls().as_obj().clone(),
        Decls::SExpr => s.sexpr_decls().as_obj().clone(),
        Decls::PPoly => s.ppoly_decls().as_obj().clone(),
    }
}

fn with_decls(s: ProofState, d: Decls, m: Obj) -> ProofState {
    match d {
        Decls::Poly => s.with_poly_decls(HashMap::from_obj(m)),
        Decls::Mon => s.with_mon_decls(HashMap::from_obj(m)),
        Decls::Expr => s.with_expr_decls(HashMap::from_obj(m)),
        Decls::SExpr => s.with_sexpr_decls(HashMap::from_obj(m)),
        Decls::PPoly => s.with_ppoly_decls(HashMap::from_obj(m)),
    }
}

/// The Lean `BEq`/`Hashable` instances of a declaration map's keys (`ppolyDecls` has its own
/// [`PPolyKey`]).
fn inst_of(d: Decls) -> Option<(Obj, Obj)> {
    match d {
        Decls::Poly => Some(poly_inst()),
        Decls::Mon => Some(mon_inst()),
        Decls::Expr | Decls::SExpr => Some(expr_inst()),
        Decls::PPoly => None,
    }
}

/// The key operations of `ppolyDecls : Std.HashMap (Poly × Nat) Expr`: `instHashableProd`
/// (`mixHash (hash p) (hash B)`) and `instBEqProd`, over `Poly`'s derived instances and `Nat`'s.
struct PPolyKey;

impl KeyOps for PPolyKey {
    fn hash(&self, k: &Obj) -> u64 {
        let k = Prod::<Poly, Nat>::cast_ref(k);
        lean_types::hash_eq::mix_hash(
            <Poly as slean_rt::containers::Key>::key_hash(k.fst()),
            <Nat as slean_rt::containers::Key>::key_hash(k.snd()),
        )
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        let (a, b) = (
            Prod::<Poly, Nat>::cast_ref(a),
            Prod::<Poly, Nat>::cast_ref(b),
        );
        <Poly as slean_rt::containers::Key>::key_eq(a.fst(), b.fst()) && a.snd() == b.snd()
    }
}

/// `declare! decls a`: the free variable declared for `a`, or a fresh one recorded for it.
fn declare(pm: &mut PM<'_>, d: Decls, a: &Obj) -> Res<Expr> {
    match inst_of(d) {
        Some(inst) => {
            let ops = Instances {
                beq: &inst.0,
                hash: &inst.1,
            };
            declare_with(pm, d, a, &ops)
        }
        None => declare_with(pm, d, a, &PPolyKey),
    }
}

/// [`declare`] with the map's key operations.
fn declare_with(pm: &mut PM<'_>, d: Decls, a: &Obj, ops: &impl KeyOps) -> Res<Expr> {
    let found = pm.inner_mut().with_state(|s| {
        let map = decls_of(s, d);
        slean_rt::containers::hash_map::raw::find_entry(ops, &map, a)
            .map(|(_, v)| Expr::cast_ref(v).clone())
    });
    if let Some(x) = found {
        return Ok(x);
    }
    let x = fresh_fvar(goal_of(pm));
    let (a2, x2) = (a.clone(), x.clone());
    pm.inner_mut().state().update(move |s| {
        let map = decls_of(&s, d);
        let s = with_decls(s, d, slean_rt::containers::hash_map::raw::empty(0));
        let map = slean_rt::containers::hash_map::raw::insert(ops, map, a2, x2.into_obj(), true);
        with_decls(s, d, map)
    });
    Ok(x)
}

/// `mkPPolyDecl p B` (private): the packed polynomial `p` in base `B`.
fn mk_ppoly_decl(pm: &mut PM<'_>, p: &Poly, b: &Nat) -> Res<Expr> {
    let key = Prod::new(p.clone(), b.clone());
    declare(pm, Decls::PPoly, key.as_obj())
}

/// `mkPolyDecl p` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.mkPolyDecl", monad = CommRingProofM, boxed)]
pub fn mk_poly_decl(pm: &mut PM<'_>, p: Poly) -> Res<Expr> {
    declare(pm, Decls::Poly, p.as_obj())
}

/// `mkExprDecl e` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.mkExprDecl", monad = CommRingProofM, boxed)]
pub fn mk_expr_decl(pm: &mut PM<'_>, e: RingExpr) -> Res<Expr> {
    declare(pm, Decls::Expr, e.as_obj())
}

/// `mkSExprDecl e` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.mkSExprDecl", monad = CommRingProofM, boxed)]
pub fn mk_s_expr_decl(pm: &mut PM<'_>, e: RingExpr) -> Res<Expr> {
    declare(pm, Decls::SExpr, e.as_obj())
}

/// `mkMonDecl m` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.mkMonDecl", monad = CommRingProofM, boxed)]
pub fn mk_mon_decl(pm: &mut PM<'_>, m: Mon) -> Res<Expr> {
    declare(pm, Decls::Mon, m.as_obj())
}

/// `mkStepBasicPrefix declName` (private): `declName ring.type ring.commRingInst ctx`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.mkStepBasicPrefix", monad = CommRingProofM, boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
pub fn mk_step_basic_prefix(pm: &mut PM<'_>, decl_name: Name) -> Res<Expr> {
    let ctx = get_context(pm)?;
    let ring = get_comm_ring(ring_of(pm))?;
    let r = ring.to_ring();
    Ok(apps(
        cnst(&decl_name, r.u()),
        [r.r#type().clone(), ring.comm_ring_inst().clone(), ctx],
    ))
}

/// `nonzeroCharInst?` at `ProofM`: the characteristic instance when the characteristic is not
/// zero.
fn nonzero_char_inst_q(pm: &mut PM<'_>) -> Res<Option<(Expr, Nat)>> {
    let ring = get_comm_ring(ring_of(pm))?;
    if let Some(ci) = ring.to_ring().char_inst_q().get()
        && !ci.snd().is_zero()
    {
        return Ok(Some((ci.fst().clone(), ci.snd().clone())));
    }
    Ok(None)
}

/// `mkStepPrefix declName declNameC` (private): the characteristic's variant of the step when
/// the ring has a nonzero characteristic.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.mkStepPrefix", monad = CommRingProofM, boxed)]
pub fn mk_step_prefix(pm: &mut PM<'_>, decl_name: Name, decl_name_c: Name) -> Res<Expr> {
    if let Some((char_inst, char)) = nonzero_char_inst_q(pm)? {
        let ctx = get_context(pm)?;
        let ring = get_comm_ring(ring_of(pm))?;
        let r = ring.to_ring();
        Ok(apps(
            cnst(&decl_name_c, r.u()),
            [
                r.r#type().clone(),
                n2e(&char),
                ring.comm_ring_inst().clone(),
                char_inst,
                ctx,
            ],
        ))
    } else {
        mk_step_basic_prefix(pm, decl_name)
    }
}

/// `getSemiringIdOf` (private): the semiring the ring envelopes.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.getSemiringIdOf",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.getSemiringOf",
    boxed
)]
pub fn get_semiring_of(m: &mut RingM<'_>) -> Res<CommSemiring> {
    let id = get_semiring_id_of(m)?;
    semiring_m_run(m.inner_mut(), id, get_comm_semiring)
}

/// `mkSemiringPrefix declName` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.mkSemiringPrefix", monad = CommRingProofM, boxed)]
pub fn mk_semiring_prefix(pm: &mut PM<'_>, decl_name: Name) -> Res<Expr> {
    let sctx = get_s_context(pm)?;
    let semiring = get_semiring_of(ring_of(pm))?;
    let s = semiring.to_semiring();
    Ok(apps(
        cnst(&decl_name, s.u()),
        [s.r#type().clone(), s.semiring_inst().clone(), sctx],
    ))
}

/// `mkSemiringAddRightCancelPrefix declName` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.mkSemiringAddRightCancelPrefix", monad = CommRingProofM, boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
pub fn mk_semiring_add_right_cancel_prefix(pm: &mut PM<'_>, decl_name: Name) -> Res<Expr> {
    let sctx = get_s_context(pm)?;
    let semiring = get_semiring_of(ring_of(pm))?;
    let id = get_semiring_id_of(ring_of(pm))?;
    let inst = semiring_m_run(goal_of(pm), id, |s| {
        Ok(LOption::from_option(
            crate::sym::arith::functions::get_add_right_cancel_inst_q(&mut SemiringArith(s))?,
        ))
    })?;
    let Some(inst) = inst.get().cloned() else {
        return throw_error(
            goal_of(pm),
            m!("`grind` internal error, `AddRightCancel` instance is not available"),
        );
    };
    let s = semiring.to_semiring();
    Ok(apps(
        cnst(&decl_name, s.u()),
        [s.r#type().clone(), s.semiring_inst().clone(), inst, sctx],
    ))
}

/// `Nat`'s `max`.
fn nmax(a: Nat, b: Nat) -> Nat {
    if a <= b { b } else { a }
}

fn raw_nat(n: Nat) -> Expr {
    crate::data::vocab::expr::mk_raw_nat_lit(n)
}

fn refl_false() -> Expr {
    crate::lean_globals::lean::expr::EAGER_REFL_BOOL_FALSE
        .get()
        .clone()
}

/// `@Eq.refl.{1} type x`.
fn eq_refl1(ty: Expr, x: Expr) -> Expr {
    apps(
        Expr::r#const(
            EQ_REFL.get().clone(),
            List::from_vec(vec![Level::succ(Level::zero())]),
        ),
        [ty, x],
    )
}

/// `mkPolyRefl p` (private): the proof `p = p` of the certificate argument `p = …` of a step
/// checked by definitional equality.
fn mk_poly_refl(pm: &mut PM<'_>, p: &Poly) -> Res<Expr> {
    let x = mk_poly_decl(pm, p.clone())?;
    Ok(eq_refl1(cnst0(POLY.get()), x))
}

/// `nonzeroChar?` at `ProofM`.
fn nonzero_char(pm: &mut PM<'_>) -> Res<Option<Nat>> {
    Ok(super::safe_poly::nonzero_char_q(ring_of(pm))?
        .get()
        .cloned())
}

/// `mulConstR k p` (private): `k * p`, modulo the nonzero characteristic.
fn mul_const_r(pm: &mut PM<'_>, k: &Int, p: &Poly) -> Res<Poly> {
    Ok(match nonzero_char(pm)? {
        Some(c) => cs::mul_const_c(k, p.clone(), c),
        None => cs::mul_const(k, p.clone()),
    })
}

/// `mulMonR k m p` (private): `k * m * p`, modulo the nonzero characteristic.
fn mul_mon_r(pm: &mut PM<'_>, k: &Int, m: &Mon, p: &Poly) -> Res<Poly> {
    Ok(match nonzero_char(pm)? {
        Some(c) => cs::mul_mon_c(k, m.clone(), p.clone(), c),
        None => cs::mul_mon(k, m.clone(), p.clone()),
    })
}

/// `Ordering.gt` and `Ordering.eq` as `Mon.grevlex` returns them.
const GT: u8 = 2;
const EQ_ORD: u8 = 1;

/// `mergeHints a b acc` (private): the hints of `Grind.CommRing.Poly.mergeHint`, one per monomial
/// of `b` (`Grind.CommRing.Poly.mergeHintG`): `2 * n + 1` when it merges with the monomial of `a`
/// after `n` others, `2 * n` when it goes before that one.
fn merge_hints(a: &Poly, b: &Poly, mut acc: Vec<u64>) -> Vec<u64> {
    let (mut a, mut b) = (a, b);
    let mut n: u64 = 0;
    loop {
        let PolyView::Add { v: m, p: b2, .. } = b.view() else {
            return acc;
        };
        match a.view() {
            PolyView::Add { v: m2, p: a2, .. } => match cs::grevlex(m2, m) {
                GT => {
                    a = a2;
                    n += 1;
                }
                EQ_ORD => {
                    acc.push(2 * n + 1);
                    a = a2;
                    b = b2;
                    n = 0;
                }
                _ => {
                    acc.push(2 * n);
                    b = b2;
                    n = 0;
                }
            },
            PolyView::Num { .. } => {
                acc.push(2 * n);
                b = b2;
                n = 0;
            }
        }
    }
}

/// `combineHints a b char?` (private): the sum of `a` and `b` (`Poly.combineC` in characteristic
/// `c`, `Poly.combine` otherwise) together with `mergeHints a b #[]`, in one walk.
fn combine_hints(a: &Poly, b: &Poly, char: &Option<Nat>) -> (Poly, Vec<u64>) {
    let reduce = |k: Int| match char {
        Some(c) => k.emod(&Int::of_nat(c)),
        None => k,
    };
    let (mut a, mut b) = (a, b);
    let mut n: u64 = 0;
    let mut hs = Vec::new();
    let mut ms: Vec<(Int, Mon)> = Vec::new();
    loop {
        match b.view() {
            PolyView::Num { k: k2 } => {
                // `rest a ms`
                loop {
                    match a.view() {
                        PolyView::Add { k, v, p } => {
                            ms.push((k.clone(), v.clone()));
                            a = p;
                        }
                        PolyView::Num { k: k1 } => {
                            let k = reduce(k1.add(k2));
                            let p = ms
                                .into_iter()
                                .rev()
                                .fold(Poly::num(k), |p, (k, m)| Poly::add(k, m, p));
                            return (p, hs);
                        }
                    }
                }
            }
            PolyView::Add {
                k: k2,
                v: m2,
                p: b2,
            } => match a.view() {
                PolyView::Add {
                    k: k1,
                    v: m1,
                    p: a2,
                } => match cs::grevlex(m1, m2) {
                    GT => {
                        ms.push((k1.clone(), m1.clone()));
                        a = a2;
                        n += 1;
                    }
                    EQ_ORD => {
                        let k = reduce(k1.add(k2));
                        hs.push(2 * n + 1);
                        if k != Int::from_i64(0) {
                            ms.push((k, m1.clone()));
                        }
                        a = a2;
                        b = b2;
                        n = 0;
                    }
                    _ => {
                        hs.push(2 * n);
                        ms.push((k2.clone(), m2.clone()));
                        b = b2;
                        n = 0;
                    }
                },
                PolyView::Num { .. } => {
                    hs.push(2 * n);
                    ms.push((k2.clone(), m2.clone()));
                    b = b2;
                    n = 0;
                }
            },
        }
    }
}

/// `hintsWalk hs` (private): the number of monomials the kernel walks to check
/// `a.mergeHint hs b`.
fn hints_walk(hs: &[u64]) -> u64 {
    hs.iter().fold(0, |n, h| n + h / 2 + 1)
}

/// `hintsToExpr hs` (private): the `List Nat` of raw literals.
fn hints_to_expr(hs: &[u64]) -> Expr {
    let nat = cnst0(NAT.get());
    let lvl0 = || List::from_vec(vec![Level::zero()]);
    let nil = Expr::app(Expr::r#const(LIST_NIL.get().clone(), lvl0()), nat.clone());
    hs.iter().rev().fold(nil, |e, h| {
        apps(
            Expr::r#const(LIST_CONS.get().clone(), lvl0()),
            [nat.clone(), raw_nat(Nat::from_u64(*h)), e],
        )
    })
}

/// `combineR a b` (private): `a + b`, modulo the nonzero characteristic.
fn combine_r(pm: &mut PM<'_>, a: &Poly, b: &Poly) -> Res<Poly> {
    Ok(match nonzero_char(pm)? {
        Some(c) => cs::combine_c(a.clone(), b.clone(), c),
        None => cs::combine(a.clone(), b.clone()),
    })
}

/// The option `grind.debug`.
fn grind_debug(pm: &mut PM<'_>) -> bool {
    let (name, default) = crate::core::rt::imports::bool_option(
        crate::lean_globals::lean::meta::tactic::grind::types::DEBUG.get(),
    );
    let opts = meta(goal_of(pm)).inner().ctx().to_cold().options().clone();
    crate::core::rt::options::get_bool(&opts, &name, default)
}

/// `mkMergeHintsOf a b p hs` (private): the expression of the hints `hs` for checking
/// `p = a.mergeHint hs b`; with `grind.debug`, `p` is checked to be the sum of `a` and `b` first.
fn mk_merge_hints_of(pm: &mut PM<'_>, a: &Poly, b: &Poly, p: &Poly, hs: &[u64]) -> Res<Expr> {
    if grind_debug(pm) && combine_r(pm, a, b)? != *p {
        return throw_error(
            goal_of(pm),
            m!("`grind` internal error, unexpected polynomial in ring proof step"),
        );
    }
    Ok(hints_to_expr(hs))
}

/// `mkMergeHints a b p` (private): the hints for checking `p = a.mergeHint hs b`.
fn mk_merge_hints(pm: &mut PM<'_>, a: &Poly, b: &Poly, p: &Poly) -> Res<Expr> {
    let hs = merge_hints(a, b, Vec::new());
    mk_merge_hints_of(pm, a, b, p, &hs)
}

/// `sumTreeCost leaves lo hi` (private): the sum of `leaves[lo:hi]` and the kernel's cost of
/// combining them in a balanced tree.
fn sum_tree_cost(
    pm: &mut PM<'_>,
    leaves: &[(Poly, Expr)],
    lo: usize,
    hi: usize,
) -> Res<(Poly, u64)> {
    if hi - lo == 1 {
        return Ok((leaves[lo].0.clone(), 0));
    }
    let mid = (lo + hi) / 2;
    let (a, ca) = sum_tree_cost(pm, leaves, lo, mid)?;
    let (b, cb) = sum_tree_cost(pm, leaves, mid, hi)?;
    let char = nonzero_char(pm)?;
    let (p, hs) = combine_hints(&a, &b, &char);
    Ok((p, ca + cb + hints_walk(&hs)))
}

/// `packedPolyExpr B p` (private): `p` as a `Grind.CommRing.PPoly` in base `B`, with the same
/// order of terms: each monomial its degree and its code `Σ kᵢ * B ^ xᵢ`.
fn packed_poly_expr(b: &Nat, p: &Poly) -> Expr {
    let mk_int = crate::sym::arith::to_expr::mk_int_lit_k;
    let mut terms = Vec::new();
    let mut q = p;
    let k0 = loop {
        match q.view() {
            PolyView::Num { k } => break k,
            PolyView::Add { k, v, p } => {
                terms.push((k, v));
                q = p;
            }
        }
    };
    let last = Expr::app(cnst0(PPOLY_NUM.get()), mk_int(k0));
    terms.into_iter().rev().fold(last, |e, (k, m)| {
        apps(
            cnst0(PPOLY_ADD.get()),
            [
                mk_int(k),
                raw_nat(cs::degree(m)),
                raw_nat(crate::sym::arith::kronecker::mon_code(b, m)),
                e,
            ],
        )
    })
}

/// `mkPSumTree B leaves lo hi` (private): a balanced `Grind.CommRing.PSumTree` of `leaves[lo:hi]`,
/// and the proof of its `PSumTree.AllZero`.
fn mk_psum_tree(
    pm: &mut PM<'_>,
    b: &Expr,
    leaves: &[(Expr, Expr)],
    lo: usize,
    hi: usize,
) -> Res<(Expr, Expr)> {
    if hi - lo == 1 {
        return Ok(leaves[lo].clone());
    }
    let mid = (lo + hi) / 2;
    let (ta, ha) = mk_psum_tree(pm, b, leaves, lo, mid)?;
    let (tb, hb) = mk_psum_tree(pm, b, leaves, mid, hi)?;
    let ring = get_comm_ring(ring_of(pm))?;
    let ctx = get_context(pm)?;
    let r = ring.to_ring();
    let all_zero = |t: &Expr| {
        apps(
            cnst(PSUM_TREE_ALL_ZERO.get(), r.u()),
            [
                r.r#type().clone(),
                r.ring_inst().clone(),
                ctx.clone(),
                b.clone(),
                t.clone(),
            ],
        )
    };
    let h = apps(
        cnst0(AND_INTRO.get()),
        [all_zero(&ta), all_zero(&tb), ha, hb],
    );
    Ok((apps(cnst0(PSUM_TREE_NODE.get()), [ta, tb]), h))
}

/// A multiple `k * m * q` of a chain, with the proof of `q = 0`.
type Leaf = (Int, Mon, Poly, Expr);

/// The base `B` of the packed codes of a chain: larger than every degree of the step.
fn chain_base(base: &Poly, p: &Poly, leaves: &[Leaf]) -> Nat {
    use crate::sym::arith::kronecker::poly_max_deg;
    let deg = leaves.iter().fold(
        nmax(poly_max_deg(base), poly_max_deg(p)),
        |d, (_, m, q, _)| nmax(d, cs::degree(m).add(&poly_max_deg(q))),
    );
    nmax(Nat::small(2), deg.add(&Nat::small(1)))
}

/// `mkPackedSum declName declNameC pre base p leaves` (private): the proof that `p` is `base` plus
/// the multiples `kᵢ * mᵢ * qᵢ` of `leaves`, with the step theorem `declName`
/// (`Stepwise.simpsP`, `Stepwise.d_stepsP`) applied to `pre`, checked with packed monomials in a
/// base larger than every degree of the step. Each polynomial `qᵢ` is packed once.
fn mk_packed_sum(
    pm: &mut PM<'_>,
    decl_name: &Name,
    decl_name_c: &Name,
    pre: Vec<Expr>,
    base: &Poly,
    p: &Poly,
    leaves: &[Leaf],
) -> Res<Expr> {
    let b = chain_base(base, p, leaves);
    let be = raw_nat(b.clone());
    let ring = get_comm_ring(ring_of(pm))?;
    let ctx = get_context(pm)?;
    let r = ring.to_ring();
    let pp_t = cnst0(PPOLY.get());
    // `packed : Std.HashMap Poly (Expr × Expr)`, only looked up.
    let mut packed: std::collections::HashMap<Poly, (Expr, Expr)> =
        std::collections::HashMap::new();
    let mut ls = Vec::with_capacity(leaves.len());
    for (k, m, q, h) in leaves {
        let (qe, hq) = match packed.get(q) {
            Some(r) => r.clone(),
            None => {
                let qe = mk_ppoly_decl(pm, q, &b)?;
                let qd = mk_poly_decl(pm, q.clone())?;
                let hq = apps(
                    cnst(PSUM_TREE_LEAF_ZERO.get(), r.u()),
                    [
                        r.r#type().clone(),
                        ring.comm_ring_inst().clone(),
                        ctx.clone(),
                        be.clone(),
                        qd,
                        qe.clone(),
                        refl_true(),
                        eq_refl1(pp_t.clone(), qe.clone()),
                        h.clone(),
                    ],
                );
                packed.insert(q.clone(), (qe.clone(), hq.clone()));
                (qe, hq)
            }
        };
        let md = mk_mon_decl(pm, m.clone())?;
        let leaf = apps(
            cnst0(PSUM_TREE_LEAF.get()),
            [
                i2e(k),
                md,
                raw_nat(crate::sym::arith::kronecker::poly_max_deg(q)),
                qe,
            ],
        );
        ls.push((leaf, hq));
    }
    let (t, h_all) = mk_psum_tree(pm, &be, &ls, 0, ls.len())?;
    let pe = mk_ppoly_decl(pm, p, &b)?;
    let refl = eq_refl1(pp_t, pe.clone());
    let h = mk_step_prefix(pm, decl_name.clone(), decl_name_c.clone())?;
    let base_d = mk_poly_decl(pm, base.clone())?;
    let p_d = mk_poly_decl(pm, p.clone())?;
    Ok(apps(
        h,
        pre.into_iter().chain([
            be,
            base_d,
            p_d,
            pe,
            t,
            refl_true(),
            refl.clone(),
            refl,
            h_all,
        ]),
    ))
}

/// `kronQuotientMaxTerms` (private): the largest number of terms of the quotient `E` of a
/// Kronecker certificate in a nonzero characteristic (the kernel recurses through its term).
const KRON_QUOTIENT_MAX_TERMS: u64 = 2048;

/// The bit limit of the values at the point of a Kronecker certificate.
const KRON_MAX_BITS: u64 = 4_000_000;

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
    use lean_types::init::grind::ring::comm_solver::ExprView;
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
        &crate::sym::arith::kronecker::expr_deg_b(e),
        HashSetExt::size(&vars),
    );
    nmin(by_size, by_vars)
}

/// `Nat`'s `min`.
fn nmin(a: Nat, b: Nat) -> Nat {
    if a <= b { a } else { b }
}

/// The quotient `E` of a Kronecker certificate in characteristic `c`: the difference `d` over
/// `Int` is `c * E`, and `E` is stated as a packed polynomial (`none` when `c` does not divide
/// `d`, or, with a bound, when `E` has too many terms).
fn kron_quotient(c: &Nat, d: Poly, max_terms: Option<u64>) -> Option<Poly> {
    let ci = Int::of_nat(c);
    let e = cs::div_const(d.clone(), &ci);
    if cs::mul_const(&ci, e.clone()) != d {
        return None;
    }
    if let Some(n) = max_terms
        && crate::sym::arith::poly::poly_length(&e) > Nat::from_u64(n)
    {
        return None;
    }
    Some(e)
}

/// `mkKronSum? declName declNameC declNameM declNameMC pre base p leaves` (private): the proof
/// that `p` is `base` plus the multiples `kᵢ * mᵢ * qᵢ` of `leaves` by Kronecker substitution
/// (`Stepwise.simpsK`, `Stepwise.d_stepsK`, or `Stepwise.simpsM`, `Stepwise.d_stepsM` with the
/// multiples grouped by polynomial), applied to `pre`, if the values at the point stay below a few
/// million bits. In characteristic `c`, the difference over `Int` is `c * E` for a stated `E`.
#[allow(clippy::too_many_arguments)]
fn mk_kron_sum_q(
    pm: &mut PM<'_>,
    decl_name: &Name,
    decl_name_c: &Name,
    decl_name_m: &Name,
    decl_name_mc: &Name,
    pre: Vec<Expr>,
    base: &Poly,
    p: &Poly,
    leaves: &[Leaf],
) -> Res<Option<Expr>> {
    use crate::sym::arith::kronecker::{kron_exponent_q, mon_code, poly_max_code, poly_norm1};
    let b = chain_base(base, p, leaves);
    let norm0 = leaves
        .iter()
        .fold(poly_norm1(p).add(&poly_norm1(base)), |n, (k, _, q, _)| {
            n.add(&k.nat_abs().mul(&poly_norm1(q)))
        });
    let max_code = leaves.iter().fold(
        nmax(poly_max_code(&b, base), poly_max_code(&b, p)),
        |c, (_, m, q, _)| nmax(c, mon_code(&b, m).add(&poly_max_code(&b, q))),
    );
    let bits = Nat::from_u64(KRON_MAX_BITS);
    // As in `mkKronCore?`, the bound is checked without the characteristic quotient first.
    if kron_exponent_q(&norm0, &max_code, &bits).is_none() {
        return Ok(None);
    }
    let char = nonzero_char(pm)?;
    let e = match &char {
        None => Poly::num(Int::from_i64(0)),
        Some(c) => {
            let d = leaves.iter().fold(
                cs::combine(p.clone(), cs::mul_const(&Int::from_i64(-1), base.clone())),
                |acc, (k, m, q, _)| cs::combine(acc, cs::mul_mon(&k.neg(), m.clone(), q.clone())),
            );
            let Some(e) = kron_quotient(c, d, Some(KRON_QUOTIENT_MAX_TERMS)) else {
                return Ok(None);
            };
            e
        }
    };
    let c = char.clone().unwrap_or_else(|| Nat::small(0));
    let Some(kk) = kron_exponent_q(&norm0.add(&c.mul(&poly_norm1(&e))), &max_code, &bits) else {
        return Ok(None);
    };
    let ring = get_comm_ring(ring_of(pm))?;
    let ctx = get_context(pm)?;
    let r = ring.to_ring();
    // The multiples `kᵢ * mᵢ * q` of the same `q` are one multiple `(Σ kᵢ * mᵢ) * q` (`MList`);
    // `idx : Std.HashMap Poly Nat` is only looked up.
    let mut idx: std::collections::HashMap<Poly, usize> = std::collections::HashMap::new();
    let mut groups: Vec<(Poly, Poly, Expr)> = Vec::new();
    for (k, m, q, h) in leaves {
        if let Some(&i) = idx.get(q) {
            let g = &mut groups[i];
            g.0 = Poly::add(k.clone(), m.clone(), g.0.clone());
        } else {
            idx.insert(q.clone(), groups.len());
            groups.push((
                Poly::add(k.clone(), m.clone(), Poly::num(Int::from_i64(0))),
                q.clone(),
                h.clone(),
            ));
        }
    }
    // Grouping pays off when the polynomials repeat: a group costs a product of two values, a
    // multiple a shift.
    let grouped = 4 * groups.len() < leaves.len();
    let (decl_name, decl_name_c) = if grouped {
        (decl_name_m, decl_name_mc)
    } else {
        (decl_name, decl_name_c)
    };
    let ty = r.r#type().clone();
    let ring_inst = r.ring_inst().clone();
    let (ls, h_all) = if grouped {
        let mut ls = cnst0(MLIST_NIL.get());
        let mut h_all = apps(
            cnst(MLIST_ALL_ZERO_NIL.get(), r.u()),
            [ty.clone(), ring_inst.clone(), ctx.clone()],
        );
        for (mm, q, h) in groups.iter().rev() {
            let me = mk_poly_decl(pm, mm.clone())?;
            let qe = mk_poly_decl(pm, q.clone())?;
            h_all = apps(
                cnst(MLIST_ALL_ZERO_CONS.get(), r.u()),
                [
                    ty.clone(),
                    ring_inst.clone(),
                    ctx.clone(),
                    me.clone(),
                    qe.clone(),
                    ls.clone(),
                    h.clone(),
                    h_all,
                ],
            );
            ls = apps(cnst0(MLIST_CONS.get()), [me, qe, ls]);
        }
        (ls, h_all)
    } else {
        let mut ls = cnst0(KLIST_NIL.get());
        let mut h_all = apps(
            cnst(KLIST_ALL_ZERO_NIL.get(), r.u()),
            [ty.clone(), ring_inst.clone(), ctx.clone()],
        );
        for (k, m, q, h) in leaves.iter().rev() {
            let ke = i2e(k);
            let me = mk_mon_decl(pm, m.clone())?;
            let qe = mk_poly_decl(pm, q.clone())?;
            h_all = apps(
                cnst(KLIST_ALL_ZERO_CONS.get(), r.u()),
                [
                    ty.clone(),
                    ring_inst.clone(),
                    ctx.clone(),
                    ke.clone(),
                    me.clone(),
                    qe.clone(),
                    ls.clone(),
                    h.clone(),
                    h_all,
                ],
            );
            ls = apps(cnst0(KLIST_CONS.get()), [ke, me, qe, ls]);
        }
        (ls, h_all)
    };
    let pe = mk_poly_decl(pm, p.clone())?;
    let h = mk_step_prefix(pm, decl_name.clone(), decl_name_c.clone())?;
    let e_args = if char.is_some() {
        vec![mk_ppoly_decl(pm, &e, &b)?]
    } else {
        vec![]
    };
    let base_d = mk_poly_decl(pm, base.clone())?;
    let args = pre
        .into_iter()
        .chain([raw_nat(kk), raw_nat(b), base_d, pe])
        .chain(e_args)
        .chain([ls, refl_true(), refl_true(), h_all]);
    Ok(Some(apps(h, args)))
}

/// `Poly.length p`, as a cost in monomials.
fn poly_len(p: &Poly) -> u64 {
    crate::sym::arith::poly::poly_length(p)
        .to_u64()
        .unwrap_or(u64::MAX)
}

/// `stepwiseCost p₀ steps` (private): an estimate of the kernel's cost of checking a chain
/// `p₀, …, pₙ` with `pᵢ = pᵢ₋₁ + qᵢ` one step at a time, in monomials: each step walks `pᵢ₋₁` and
/// `qᵢ`, and each intermediate `pᵢ` is data of the proof.
fn stepwise_cost(p0: &Poly, steps: &[(Poly, Poly)]) -> u64 {
    let mut cost = 0u64;
    let mut prev = poly_len(p0);
    for (i, (q, p)) in steps.iter().enumerate() {
        let n = poly_len(p);
        cost = cost + prev + poly_len(q);
        if i + 1 < steps.len() {
            cost += n / 2;
        }
        prev = n;
    }
    cost
}

/// `useSumTree treeCost seqCost` (private): a chain is checked with a sum tree rather than one
/// step at a time (the tree has a fixed cost per node, and pays off only when the multiples are
/// small compared to the polynomials of the chain).
fn use_sum_tree(tree_cost: u64, seq_cost: u64) -> bool {
    3 * tree_cost < seq_cost
}

/// The proof cache's key of `c` (`ptrAddrUnsafe c >>> 2`).
fn cache_key(c: &Obj) -> Boxed<u64> {
    Boxed::new((c.addr() as u64) >> 2)
}

/// `isProofCached c` (private): the proof of `c` was already built.
fn is_proof_cached(pm: &mut PM<'_>, c: &EqCnstr) -> bool {
    let addr = cache_key(c.as_obj());
    pm.inner_mut()
        .with_state(|s| s.cache().get(&addr).is_some())
}

/// A simplification step of a chain: `k₂`, `m₂`, the equation `c₂` it uses, and the constraint
/// it derives.
type SimpStep = (Int, Mon, EqCnstr, EqCnstr);

/// `collectSimps1 c acc` (private): the simplification steps with multiplier `1` leading to `c`,
/// from the last one down, and the constraint below them. It stops at a constraint whose proof
/// was already built.
fn collect_simps1(
    pm: &mut PM<'_>,
    c: &EqCnstr,
    mut acc: Vec<SimpStep>,
) -> (EqCnstr, Vec<SimpStep>) {
    let mut c = c.clone();
    loop {
        if is_proof_cached(pm, &c) {
            return (c, acc);
        }
        let h = c.h().clone();
        match h.view() {
            EqCnstrProofView::Simp { k1, c1, k2, m2, c2 } if *k1 == Int::from_i64(1) => {
                acc.push((k2.clone(), m2.clone(), c2.clone(), c));
                c = c1.clone();
            }
            _ => return (c, acc),
        }
    }
}

/// `mkKronCore? lhs rhs p h` (private): the proof of `p.denote ctx = 0` from `h : lhs = rhs`, where
/// `p` is the polynomial of `lhs - rhs`, by Kronecker substitution (`Stepwise.coreK`), if the
/// normalization multiplies out sums of degree 3 or more and the values stay below a few million
/// bits.
fn mk_kron_core_q(
    pm: &mut PM<'_>,
    lhs: &RingExpr,
    rhs: &RingExpr,
    p: &Poly,
    h: Expr,
) -> Res<Option<Expr>> {
    use crate::sym::arith::kronecker::{
        expr_deg_b, expr_expands_sum, expr_majorant, expr_max_code, kron_exponent_q, poly_max_code,
        poly_max_deg, poly_norm1,
    };
    let e = RingExpr::sub(lhs.clone(), rhs.clone());
    if !expr_expands_sum(&e) || expr_deg_b(&e) < Nat::small(3) {
        return Ok(None);
    }
    let b = nmax(
        Nat::small(2),
        nmax(expr_deg_b(&e), poly_max_deg(p)).add(&Nat::small(1)),
    );
    let max_code = nmax(expr_max_code(&b, &e), poly_max_code(&b, p));
    let bits = Nat::from_u64(KRON_MAX_BITS);
    // Expanding `e` over `Int` for the characteristic quotient can be much larger than `p`, so
    // the bound and the size of the expansion are checked first.
    let norm = expr_majorant(&e).add(&poly_norm1(p));
    if kron_exponent_q(&norm, &max_code, &bits).is_none() {
        return Ok(None);
    }
    let char = nonzero_char(pm)?;
    if char.is_some()
        && expr_terms_bound(KRON_QUOTIENT_MAX_TERMS, &e) > Nat::from_u64(KRON_QUOTIENT_MAX_TERMS)
    {
        return Ok(None);
    }
    let ep = match &char {
        None => Poly::num(Int::from_i64(0)),
        Some(c) => {
            let diff = cs::combine(
                cs::to_poly(e.clone()),
                cs::mul_const(&Int::from_i64(-1), p.clone()),
            );
            let Some(ep) = kron_quotient(c, diff, None) else {
                return Ok(None);
            };
            ep
        }
    };
    let c = char.clone().unwrap_or_else(|| Nat::small(0));
    let Some(kk) = kron_exponent_q(&norm.add(&c.mul(&poly_norm1(&ep))), &max_code, &bits) else {
        return Ok(None);
    };
    let pre = mk_step_prefix(pm, CORE_K.get().clone(), CORE_KC.get().clone())?;
    let e_args = if char.is_some() {
        vec![mk_ppoly_decl(pm, &ep, &b)?]
    } else {
        vec![]
    };
    let l = mk_expr_decl(pm, lhs.clone())?;
    let r = mk_expr_decl(pm, rhs.clone())?;
    let pd = mk_poly_decl(pm, p.clone())?;
    Ok(Some(apps(
        pre,
        [raw_nat(kk), raw_nat(b), l, r, pd]
            .into_iter()
            .chain(e_args)
            .chain([refl_true(), refl_true(), h]),
    )))
}

/// `EqCnstr.toExprProof c`: the stepwise certificate of `c`, cached by `c`'s address.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.toExprProof", monad = CommRingProofM, boxed)]
pub fn to_expr_proof(pm: &mut PM<'_>, c: EqCnstr) -> Res<Expr> {
    let key = c.as_obj().clone();
    caching(pm, &key, move |pm| to_expr_proof_core(pm, c))
}

fn to_expr_proof_core(pm: &mut PM<'_>, c: EqCnstr) -> Res<Expr> {
    let h = c.h().clone();
    match h.view() {
        EqCnstrProofView::Core { a, b, ra, rb } => {
            let heq = crate::grind::proof::mk_eq_proof(goal_of(pm), a.clone(), b.clone())?;
            if let Some(h) = mk_kron_core_q(pm, ra, rb, c.p(), heq)? {
                return Ok(h);
            }
            let h = mk_step_prefix(pm, CORE.get().clone(), CORE_C.get().clone())?;
            let x1 = mk_expr_decl(pm, ra.clone())?;
            let x2 = mk_expr_decl(pm, rb.clone())?;
            let x3 = mk_poly_decl(pm, c.p().clone())?;
            let x4 = mk_poly_refl(pm, c.p())?;
            let x5 = crate::grind::proof::mk_eq_proof(goal_of(pm), a.clone(), b.clone())?;
            Ok(apps(h, [x1, x2, x3, x4, x5]))
        }
        EqCnstrProofView::CoreS {
            a,
            b,
            sa,
            sb,
            ra,
            rb,
        } => {
            let h1 = mk_semiring_prefix(pm, OF_EQ.get().clone())?;
            let y1 = mk_s_expr_decl(pm, sa.clone())?;
            let y2 = mk_s_expr_decl(pm, sb.clone())?;
            let y3 = crate::grind::proof::mk_eq_proof(goal_of(pm), a.clone(), b.clone())?;
            let h1 = apps(h1, [y1, y2, y3]);
            if let Some(h) = mk_kron_core_q(pm, ra, rb, c.p(), h1.clone())? {
                return Ok(h);
            }
            let h = mk_step_prefix(pm, CORE.get().clone(), CORE_C.get().clone())?;
            let x1 = mk_expr_decl(pm, ra.clone())?;
            let x2 = mk_expr_decl(pm, rb.clone())?;
            let x3 = mk_poly_decl(pm, c.p().clone())?;
            let x4 = mk_poly_refl(pm, c.p())?;
            Ok(apps(h, [x1, x2, x3, x4, h1]))
        }
        EqCnstrProofView::Superpose {
            k1,
            m1,
            c1,
            k2,
            m2,
            c2,
        } => {
            let h = mk_step_prefix(pm, SUPERPOSE.get().clone(), SUPERPOSE_C.get().clone())?;
            let q1 = mul_mon_r(pm, k1, m1, c1.p())?;
            let q2 = mul_mon_r(pm, k2, m2, c2.p())?;
            let hs = mk_merge_hints(pm, &q1, &q2, c.p())?;
            let a2 = mk_mon_decl(pm, m1.clone())?;
            let a3 = mk_poly_decl(pm, c1.p().clone())?;
            let a5 = mk_mon_decl(pm, m2.clone())?;
            let a6 = mk_poly_decl(pm, c2.p().clone())?;
            let a7 = mk_poly_decl(pm, c.p().clone())?;
            let a9 = mk_poly_refl(pm, c.p())?;
            let a10 = to_expr_proof(pm, c1.clone())?;
            let a11 = to_expr_proof(pm, c2.clone())?;
            Ok(apps(
                h,
                [i2e(k1), a2, a3, i2e(k2), a5, a6, a7, hs, a9, a10, a11],
            ))
        }
        EqCnstrProofView::Simp { k1, c1, k2, m2, c2 } => {
            if *k1 == Int::from_i64(1) {
                return simp_chain_proof(pm, &c, c1, k2, m2, c2);
            }
            let h = mk_step_prefix(pm, SIMP.get().clone(), SIMP_C.get().clone())?;
            let q1 = mul_const_r(pm, k1, c1.p())?;
            let q2 = mul_mon_r(pm, k2, m2, c2.p())?;
            let hs = mk_merge_hints(pm, &q1, &q2, c.p())?;
            let a2 = mk_poly_decl(pm, c1.p().clone())?;
            let a4 = mk_mon_decl(pm, m2.clone())?;
            let a5 = mk_poly_decl(pm, c2.p().clone())?;
            let a6 = mk_poly_decl(pm, c.p().clone())?;
            let a8 = mk_poly_refl(pm, c.p())?;
            let a9 = to_expr_proof(pm, c1.clone())?;
            let a10 = to_expr_proof(pm, c2.clone())?;
            Ok(apps(h, [i2e(k1), a2, i2e(k2), a4, a5, a6, hs, a8, a9, a10]))
        }
        EqCnstrProofView::Mul { k, e: c1 } => {
            let h = mk_step_prefix(pm, MUL.get().clone(), MUL_C.get().clone())?;
            let a1 = mk_poly_decl(pm, c1.p().clone())?;
            let a2 = i2e(k);
            let a3 = mk_poly_decl(pm, c.p().clone())?;
            let a5 = to_expr_proof(pm, c1.clone())?;
            Ok(apps(h, [a1, a2, a3, refl_true(), a5]))
        }
        EqCnstrProofView::Div { k, e: c1 } => {
            let h = mk_step_prefix(pm, DIV.get().clone(), DIV_C.get().clone())?;
            let Some(nz_inst) = no_zero_divisors_inst_q(ring_of(pm))?.get().cloned() else {
                return throw_no_nat_zero_divisors(ring_of(pm));
            };
            let a2 = mk_poly_decl(pm, c1.p().clone())?;
            let a3 = i2e(k);
            let a4 = mk_poly_decl(pm, c.p().clone())?;
            let a6 = to_expr_proof(pm, c1.clone())?;
            Ok(apps(h, [nz_inst, a2, a3, a4, refl_true(), a6]))
        }
        EqCnstrProofView::Gcd { a, b, c1, c2 } => {
            let h = mk_step_basic_prefix(pm, EQ_GCD.get().clone())?;
            let a1 = i2e(a);
            let a2 = i2e(b);
            let a3 = mk_poly_decl(pm, c1.p().clone())?;
            let a4 = mk_poly_decl(pm, c2.p().clone())?;
            let a5 = mk_poly_decl(pm, c.p().clone())?;
            let a7 = to_expr_proof(pm, c1.clone())?;
            let a8 = to_expr_proof(pm, c2.clone())?;
            Ok(apps(h, [a1, a2, a3, a4, a5, refl_true(), a7, a8]))
        }
        EqCnstrProofView::NumEq0 { k, c1, c2 } => {
            let h = mk_step_basic_prefix(pm, EQ_NORM_EQ0.get().clone())?;
            let a1 = n2e(k);
            let a2 = mk_poly_decl(pm, c1.p().clone())?;
            let a3 = mk_poly_decl(pm, c2.p().clone())?;
            let a4 = mk_poly_decl(pm, c.p().clone())?;
            let a6 = to_expr_proof(pm, c1.clone())?;
            let a7 = to_expr_proof(pm, c2.clone())?;
            Ok(apps(h, [a1, a2, a3, a4, refl_true(), a6, a7]))
        }
        _ => unreachable!(),
    }
}

/// `EqCnstr.toExprProof`'s `.simp 1 c₁ k₂ m₂ c₂` case: the chain of simplification steps with
/// multiplier `1` leading to `c` is checked at once by Kronecker substitution when it applies,
/// otherwise with a sum tree when it pays off, otherwise one step at a time, caching the proof of
/// each intermediate constraint (other proofs may use them).
fn simp_chain_proof(
    pm: &mut PM<'_>,
    c: &EqCnstr,
    c1: &EqCnstr,
    k2: &Int,
    m2: &Mon,
    c2: &EqCnstr,
) -> Res<Expr> {
    let (base, steps) = collect_simps1(
        pm,
        c1,
        vec![(k2.clone(), m2.clone(), c2.clone(), c.clone())],
    );
    let steps: Vec<SimpStep> = steps.into_iter().rev().collect();
    let mut leaves: Vec<(Poly, Expr)> = Vec::with_capacity(steps.len());
    for (k2, m2, c2, _) in &steps {
        let q = mul_mon_r(pm, k2, m2, c2.p())?;
        let hq = to_expr_proof(pm, c2.clone())?;
        leaves.push((q, hq));
    }
    let h_base = to_expr_proof(pm, base.clone())?;
    // The chain `c.p = base.p + Σ kᵢ * mᵢ * cᵢ.p`.
    let hs: Vec<Leaf> = steps
        .iter()
        .zip(&leaves)
        .map(|((k2, m2, c2, _), (_, h))| (k2.clone(), m2.clone(), c2.p().clone(), h.clone()))
        .collect();
    if steps.len() > 1
        && let Some(h) = mk_kron_sum_q(
            pm,
            SIMPS_K.get(),
            SIMPS_KC.get(),
            SIMPS_M.get(),
            SIMPS_MC.get(),
            vec![],
            base.p(),
            c.p(),
            &hs,
        )?
    {
        return Ok(Expr::app(h, h_base));
    }
    let (q, tree_cost) = sum_tree_cost(pm, &leaves, 0, leaves.len())?;
    let seq: Vec<(Poly, Poly)> = steps
        .iter()
        .zip(&leaves)
        .map(|((_, _, _, ci), (q, _))| (q.clone(), ci.p().clone()))
        .collect();
    let seq_cost = stepwise_cost(base.p(), &seq);
    let root_hs = merge_hints(base.p(), &q, Vec::new());
    if steps.len() > 1 && use_sum_tree(tree_cost + hints_walk(&root_hs), seq_cost) {
        let h = mk_packed_sum(
            pm,
            SIMPS_P.get(),
            SIMPS_PC.get(),
            vec![],
            base.p(),
            c.p(),
            &hs,
        )?;
        return Ok(Expr::app(h, h_base));
    }
    // One step at a time.
    let mut prev = base;
    let mut h_prev = h_base;
    for (i, ((k2, m2, c2, ci), (qi, hi))) in steps.iter().zip(&leaves).enumerate() {
        let hs = mk_merge_hints(pm, prev.p(), qi, ci.p())?;
        let f = mk_step_prefix(pm, SIMP1.get().clone(), SIMP1_C.get().clone())?;
        let a1 = mk_poly_decl(pm, prev.p().clone())?;
        let a3 = mk_mon_decl(pm, m2.clone())?;
        let a4 = mk_poly_decl(pm, c2.p().clone())?;
        let a5 = mk_poly_decl(pm, ci.p().clone())?;
        let a7 = mk_poly_refl(pm, ci.p())?;
        let pr = apps(f, [a1, i2e(k2), a3, a4, a5, hs, a7, h_prev, hi.clone()]);
        if i + 1 < steps.len() {
            cache_insert(pm, cache_key(ci.as_obj()), pr.clone());
        }
        prev = ci.clone();
        h_prev = pr;
    }
    Ok(h_prev)
}

/// A derivation step of a chain: `k₂`, `m₂`, the equation `c₂` it uses, and the polynomial it
/// derives.
type DStep = (Int, Mon, EqCnstr, Poly);

/// `collectSteps1 d acc` (private): the steps with multiplier `1` of the derivation `d`, from the
/// outermost one down, and the derivation below them.
fn collect_steps1(d: &PolyDerivation, mut acc: Vec<DStep>) -> (PolyDerivation, Vec<DStep>) {
    let mut d = d;
    loop {
        match d.view() {
            PolyDerivationView::Step {
                p,
                k1,
                d: d2,
                k2,
                m2,
                c,
            } if *k1 == Int::from_i64(1) => {
                acc.push((k2.clone(), m2.clone(), c.clone(), p.clone()));
                d = d2;
            }
            _ => return (d.clone(), acc),
        }
    }
}

/// `derivToExprProof d` (private): `(k, p₀, h)` with `h : k * p₀ = d.p`. A chain of steps with
/// multiplier `1` is checked at once by Kronecker substitution when it applies, otherwise with a
/// sum tree when it pays off, otherwise one step at a time.
pub fn deriv_to_expr_proof(pm: &mut PM<'_>, d: PolyDerivation) -> Res<(Int, Poly, Expr)> {
    match d.view() {
        PolyDerivationView::Step {
            p,
            k1,
            d: d0,
            k2,
            m2,
            c: c2,
        } if *k1 == Int::from_i64(1) => {
            let (base, steps) =
                collect_steps1(d0, vec![(k2.clone(), m2.clone(), c2.clone(), p.clone())]);
            if steps.len() == 1 {
                return deriv_step(pm, p, k1, d0, k2, m2, c2);
            }
            let steps: Vec<DStep> = steps.into_iter().rev().collect();
            let (k, p0, h1) = deriv_to_expr_proof(pm, base.clone())?;
            let mut leaves: Vec<(Poly, Expr)> = Vec::with_capacity(steps.len());
            for (k2, m2, c2, _) in &steps {
                let q = mul_mon_r(pm, k2, m2, c2.p())?;
                let hq = to_expr_proof(pm, c2.clone())?;
                leaves.push((q, hq));
            }
            // The chain `p = base.p + Σ kᵢ * mᵢ * pᵢ`.
            let hs: Vec<Leaf> = steps
                .iter()
                .zip(&leaves)
                .map(|((k2, m2, c2, _), (_, h))| {
                    (k2.clone(), m2.clone(), c2.p().clone(), h.clone())
                })
                .collect();
            let base_p = poly_derivation_p(&base);
            let p0d = mk_poly_decl(pm, p0.clone())?;
            if let Some(h) = mk_kron_sum_q(
                pm,
                D_STEPS_K.get(),
                D_STEPS_KC.get(),
                D_STEPS_M.get(),
                D_STEPS_MC.get(),
                vec![i2e(&k), p0d],
                &base_p,
                p,
                &hs,
            )? {
                return Ok((k, p0, Expr::app(h, h1)));
            }
            let (q, tree_cost) = sum_tree_cost(pm, &leaves, 0, leaves.len())?;
            let seq: Vec<(Poly, Poly)> = steps
                .iter()
                .zip(&leaves)
                .map(|((_, _, _, pi), (q, _))| (q.clone(), pi.clone()))
                .collect();
            let seq_cost = stepwise_cost(&base_p, &seq);
            let root_hs = merge_hints(&base_p, &q, Vec::new());
            if use_sum_tree(tree_cost + hints_walk(&root_hs), seq_cost) {
                let p0d = mk_poly_decl(pm, p0.clone())?;
                let h = mk_packed_sum(
                    pm,
                    D_STEPS_P.get(),
                    D_STEPS_PC.get(),
                    vec![i2e(&k), p0d],
                    &base_p,
                    p,
                    &hs,
                )?;
                return Ok((k, p0, Expr::app(h, h1)));
            }
            // One step at a time.
            let mut prev = base_p;
            let mut h_prev = h1;
            for ((k2, m2, c2, pi), (qi, hi)) in steps.iter().zip(&leaves) {
                let hs = mk_merge_hints(pm, &prev, qi, pi)?;
                let f = mk_step_prefix(pm, D_STEP1.get().clone(), D_STEP1_C.get().clone())?;
                let a2 = mk_poly_decl(pm, p0.clone())?;
                let a3 = mk_poly_decl(pm, prev.clone())?;
                let a5 = mk_mon_decl(pm, m2.clone())?;
                let a6 = mk_poly_decl(pm, c2.p().clone())?;
                let a7 = mk_poly_decl(pm, pi.clone())?;
                let a9 = mk_poly_refl(pm, pi)?;
                h_prev = apps(
                    f,
                    [
                        i2e(&k),
                        a2,
                        a3,
                        i2e(k2),
                        a5,
                        a6,
                        a7,
                        hs,
                        a9,
                        h_prev,
                        hi.clone(),
                    ],
                );
                prev = pi.clone();
            }
            Ok((k, p0, h_prev))
        }
        PolyDerivationView::Step {
            p,
            k1,
            d: d0,
            k2,
            m2,
            c: c2,
        } => deriv_step(pm, p, k1, d0, k2, m2, c2),
        PolyDerivationView::Input { p } => {
            let f = mk_step_basic_prefix(pm, D_INIT.get().clone())?;
            let x = mk_poly_decl(pm, p.clone())?;
            Ok((Int::from_i64(1), p.clone(), Expr::app(f, x)))
        }
        PolyDerivationView::NormEq0 { p, d: d0, c } => {
            let (k, p0, h1) = deriv_to_expr_proof(pm, d0.clone())?;
            let h2 = to_expr_proof(pm, c.clone())?;
            let a = match c.p().view() {
                PolyView::Num { k } => k.clone(),
                _ => {
                    return super::eq_cnstr::unreachable_at(
                        goal_of(pm),
                        MODULE,
                        "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.derivToExprProof",
                        605,
                        24,
                    );
                }
            };
            let h = mk_step_basic_prefix(pm, D_NORM_EQ0.get().clone())?;
            let a1 = i2e(&k);
            let a2 = n2e(&a.nat_abs());
            let a3 = mk_poly_decl(pm, p0.clone())?;
            let a4 = mk_poly_decl(pm, poly_derivation_p(d0))?;
            let a5 = mk_poly_decl(pm, c.p().clone())?;
            let a6 = mk_poly_decl(pm, p.clone())?;
            let h = apps(h, [a1, a2, a3, a4, a5, a6, refl_true(), h1, h2]);
            Ok((k, p0, h))
        }
        _ => unreachable!(),
    }
}

/// `derivToExprProof.derivStep p k₁ d k₂ m₂ c₂` (private): one step
/// `p = k₁ * d.p + k₂ * m₂ * c₂.p`, checked with merge hints.
fn deriv_step(
    pm: &mut PM<'_>,
    p: &Poly,
    k1: &Int,
    d: &PolyDerivation,
    k2: &Int,
    m2: &Mon,
    c2: &EqCnstr,
) -> Res<(Int, Poly, Expr)> {
    let (k, p0, h1) = deriv_to_expr_proof(pm, d.clone())?;
    let h2 = to_expr_proof(pm, c2.clone())?;
    let dp = poly_derivation_p(d);
    let (h, a) = if *k1 == Int::from_i64(1) {
        let f = mk_step_prefix(pm, D_STEP1.get().clone(), D_STEP1_C.get().clone())?;
        (f, dp.clone())
    } else {
        let f = mk_step_prefix(pm, D_STEPK.get().clone(), D_STEPK_C.get().clone())?;
        (Expr::app(f, i2e(k1)), mul_const_r(pm, k1, &dp)?)
    };
    let q = mul_mon_r(pm, k2, m2, c2.p())?;
    let hs = mk_merge_hints(pm, &a, &q, p)?;
    let a2 = mk_poly_decl(pm, p0.clone())?;
    let a3 = mk_poly_decl(pm, dp)?;
    let a5 = mk_mon_decl(pm, m2.clone())?;
    let a6 = mk_poly_decl(pm, c2.p().clone())?;
    let a7 = mk_poly_decl(pm, p.clone())?;
    let a9 = mk_poly_refl(pm, p)?;
    let h = apps(h, [i2e(&k), a2, a3, i2e(k2), a5, a6, a7, hs, a9, h1, h2]);
    Ok((k1.mul(&k), p0, h))
}

/// The export of `derivToExprProof` (`Int × Poly × Expr`).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.derivToExprProof", monad = CommRingProofM, boxed)]
pub fn entry_deriv_to_expr_proof(
    pm: &mut PM<'_>,
    d: PolyDerivation,
) -> Res<Prod<Int, Prod<Poly, Expr>>> {
    let (k, p, h) = deriv_to_expr_proof(pm, d)?;
    Ok(Prod::new(k, Prod::new(p, h)))
}

/// `mkKronImp? lhs rhs d k p₀ h₁` (private): the proof of `lhs = rhs` from `h₁ : k * p₀ = d.p`,
/// where `p₀` is the polynomial of `lhs - rhs` and `d.p = 0`, by Kronecker substitution
/// (`Stepwise.imp_1eqK`, `Stepwise.imp_keqK`), if the values at the point stay below a few million
/// bits.
fn mk_kron_imp_q(
    pm: &mut PM<'_>,
    lhs: &RingExpr,
    rhs: &RingExpr,
    d: &PolyDerivation,
    k: &Int,
    p0: &Poly,
    h1: &Expr,
) -> Res<Option<Expr>> {
    use crate::sym::arith::kronecker::{
        expr_deg_b, expr_majorant, expr_max_code, kron_exponent_q, poly_max_code, poly_max_deg,
        poly_norm1,
    };
    let e = RingExpr::sub(lhs.clone(), rhs.clone());
    let deg = nmax(expr_deg_b(&e), poly_max_deg(p0));
    let b = nmax(Nat::small(2), deg.add(&Nat::small(1)));
    let max_code = nmax(expr_max_code(&b, &e), poly_max_code(&b, p0));
    let bits = Nat::from_u64(KRON_MAX_BITS);
    let norm = expr_majorant(&e).add(&poly_norm1(p0));
    if kron_exponent_q(&norm, &max_code, &bits).is_none() {
        return Ok(None);
    }
    let char = nonzero_char(pm)?;
    if char.is_some()
        && expr_terms_bound(KRON_QUOTIENT_MAX_TERMS, &e) > Nat::from_u64(KRON_QUOTIENT_MAX_TERMS)
    {
        return Ok(None);
    }
    let ep = match &char {
        None => Poly::num(Int::from_i64(0)),
        Some(c) => {
            let diff = cs::combine(
                cs::to_poly(e.clone()),
                cs::mul_const(&Int::from_i64(-1), p0.clone()),
            );
            let Some(ep) = kron_quotient(c, diff, None) else {
                return Ok(None);
            };
            ep
        }
    };
    let c = char.clone().unwrap_or_else(|| Nat::small(0));
    let Some(kk) = kron_exponent_q(&norm.add(&c.mul(&poly_norm1(&ep))), &max_code, &bits) else {
        return Ok(None);
    };
    let one = Int::from_i64(1);
    let pre = if *k == one {
        mk_step_prefix(pm, IMP_1EQ_K.get().clone(), IMP_1EQ_KC.get().clone())?
    } else {
        let Some(nz_inst) = no_zero_divisors_inst_q(ring_of(pm))?.get().cloned() else {
            return Ok(None);
        };
        let f = mk_step_prefix(pm, IMP_KEQ_K.get().clone(), IMP_KEQ_KC.get().clone())?;
        apps(f, [nz_inst, i2e(k)])
    };
    let e_args = if char.is_some() {
        vec![mk_ppoly_decl(pm, &ep, &b)?]
    } else {
        vec![]
    };
    let dp = mk_poly_decl(pm, poly_derivation_p(d))?;
    let k_args = if *k == one {
        vec![]
    } else {
        vec![refl_false()]
    };
    let l = mk_expr_decl(pm, lhs.clone())?;
    let r = mk_expr_decl(pm, rhs.clone())?;
    let p0d = mk_poly_decl(pm, p0.clone())?;
    let dp_refl = eq_refl1(cnst0(POLY.get()), dp.clone());
    Ok(Some(apps(
        pre,
        [raw_nat(kk), raw_nat(b), l, r, p0d, dp]
            .into_iter()
            .chain(e_args)
            .chain(k_args)
            .chain([refl_true(), refl_true(), dp_refl, h1.clone()]),
    )))
}

/// `mkImpEqExprProof lhs rhs d` (private): from `d` deriving `k * (lhs - rhs) = 0`, a proof of
/// `lhs = rhs`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.mkImpEqExprProof", monad = CommRingProofM, boxed)]
pub fn mk_imp_eq_expr_proof(
    pm: &mut PM<'_>,
    lhs: RingExpr,
    rhs: RingExpr,
    d: PolyDerivation,
) -> Res<Expr> {
    let dp = poly_derivation_p(&d);
    if !matches!(dp.view(), PolyView::Num { k } if *k == Int::from_i64(0)) {
        return super::eq_cnstr::panic_goal(
            goal_of(pm),
            &format!(
                "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.Arith.CommRing.mkImpEqExprProof {MODULE}:668:2: assertion violation: d.p matches .num 0\n  "
            ),
        );
    }
    let (k, p0, h1) = deriv_to_expr_proof(pm, d.clone())?;
    if let Some(h) = mk_kron_imp_q(pm, &lhs, &rhs, &d, &k, &p0, &h1)? {
        return Ok(h);
    }
    let h = if k == Int::from_i64(1) {
        mk_step_prefix(pm, IMP_1EQ.get().clone(), IMP_1EQ_C.get().clone())?
    } else {
        let Some(nz_inst) = no_zero_divisors_inst_q(ring_of(pm))?.get().cloned() else {
            return throw_no_nat_zero_divisors(ring_of(pm));
        };
        let f = mk_step_prefix(pm, IMP_KEQ.get().clone(), IMP_KEQ_C.get().clone())?;
        apps(f, [nz_inst, i2e(&k)])
    };
    let a1 = mk_expr_decl(pm, lhs)?;
    let a2 = mk_expr_decl(pm, rhs)?;
    let a3 = mk_poly_decl(pm, p0)?;
    let a4 = mk_poly_decl(pm, dp)?;
    Ok(apps(h, [a1, a2, a3, a4, refl_true(), h1]))
}

/// The variables a map's keys mention (`collectMapVars m collectVars`).
fn collect_map_vars(
    map: &Obj,
    s: lean_types::lean_std::data::hash_set::basic::HashSet<Nat>,
    collect: impl Fn(
        &Obj,
        lean_types::lean_std::data::hash_set::basic::HashSet<Nat>,
    ) -> lean_types::lean_std::data::hash_set::basic::HashSet<Nat>,
) -> lean_types::lean_std::data::hash_set::basic::HashSet<Nat> {
    slean_rt::containers::hash_map::raw::fold(map, s, |s, k, _| collect(k, s))
}

/// `mkLetOfMap m e varPrefix varType toExpr` (Grind/ProofUtil.lean): the map's declarations
/// abstracted out of `e` and bound by `let`s, in the map's order.
fn mk_let_of_map(
    map: &Obj,
    e: Expr,
    var_prefix: &Name,
    var_type: &Expr,
    to_expr: impl Fn(&Obj) -> Expr,
) -> Expr {
    if slean_rt::containers::hash_map::raw::size(map) == 0 {
        return e;
    }
    let entries: Vec<(Obj, Expr)> =
        slean_rt::containers::hash_map::raw::fold(map, Vec::new(), |mut v, k, x| {
            v.push((k.clone(), Expr::cast_ref(x).clone()));
            v
        });
    let fvars: LArray<Expr> = entries.iter().map(|(_, x)| x.clone()).collect();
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

/// `SharedExprCache` (private): the expressions of the monomials and coefficients of a proof's
/// polynomials, built once each. The polynomials of a proof have few distinct monomials and
/// coefficients, but they are separate objects; without the caches their expressions would be
/// copies the kernel hash-conses again.
#[derive(Default)]
struct SharedExprCache {
    mons: std::collections::HashMap<Mon, Expr>,
    ints: std::collections::HashMap<IntKey, Expr>,
}

/// An `Int` key with `Hashable Int` and equality by value.
struct IntKey(Int);

impl PartialEq for IntKey {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Eq for IntKey {}

impl std::hash::Hash for IntKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(slean_rt::containers::Key::key_hash(&self.0));
    }
}

/// `monToExprShared m` (private).
fn mon_to_expr_shared(cache: &mut SharedExprCache, m: Mon) -> Expr {
    if let Some(e) = cache.mons.get(&m) {
        return e.clone();
    }
    let e = of_mon(m.clone());
    cache.mons.insert(m, e.clone());
    e
}

/// `intToExprShared k` (private).
fn int_to_expr_shared(cache: &mut SharedExprCache, k: &Int) -> Expr {
    let key = IntKey(k.clone());
    if let Some(e) = cache.ints.get(&key) {
        return e.clone();
    }
    let e = crate::sym::arith::to_expr::mk_int_lit_k(k);
    cache.ints.insert(key, e.clone());
    e
}

/// `polyToExprShared p` (private): `toExpr p` with shared monomial and coefficient expressions.
/// The terms are visited in the recursion's order (each coefficient, then its monomial).
fn poly_to_expr_shared(cache: &mut SharedExprCache, p: &Poly) -> Expr {
    let mut terms = Vec::new();
    let mut q = p;
    let last = loop {
        match q.view() {
            PolyView::Num { k } => break int_to_expr_shared(cache, k),
            PolyView::Add { k, v, p } => {
                let ke = int_to_expr_shared(cache, k);
                let me = mon_to_expr_shared(cache, v.clone());
                terms.push((ke, me));
                q = p;
            }
        }
    };
    terms
        .into_iter()
        .rev()
        .fold(Expr::app(cnst0(POLY_NUM.get()), last), |e, (ke, me)| {
            apps(cnst0(POLY_ADD.get()), [ke, me, e])
        })
}

/// `mkContext h` (private): the declarations of the ring's polynomials, monomials, packed
/// polynomials and expressions as `let`s over `h`, their variables renamed densely, and the
/// variable context bound when used.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.mkContext", monad = CommRingProofM, boxed)]
pub fn mk_context(pm: &mut PM<'_>, h: &Expr) -> Res<Expr> {
    let st = pm.inner_mut().with_state(|s| s.clone());
    let used = lean_types::lean_std::data::hash_set::basic::HashSet::<Nat>::empty();
    let used = collect_map_vars(st.mon_decls().as_obj(), used, |k, s| {
        mon_collect_vars(Mon::cast_ref(k), s)
    });
    let used = collect_map_vars(st.poly_decls().as_obj(), used, |k, s| {
        poly_collect_vars(Poly::cast_ref(k), s)
    });
    let used = collect_map_vars(st.expr_decls().as_obj(), used, |k, s| {
        expr_collect_vars(RingExpr::cast_ref(k), s)
    });
    let vars2 = found_vars_to_array(&used);
    let var_rename = mk_var_rename(&vars2);
    let all_vars = PersistentArray::<Expr>::cast_ref(
        crate::grind::arith::comm_ring::types::comm_ring_state_vars(&get_comm_ring_state(
            ring_of(pm),
        )?),
    )
    .clone();
    let vars = vars_at(&all_vars, &vars2)?;
    let r = var_rename.clone();
    // `vals` in `polyDecls`' order, then `mvals` in `monDecls`' order, with one cache.
    let mut cache = SharedExprCache::default();
    let vals = slean_rt::containers::hash_map::raw::fold(
        st.poly_decls().as_obj(),
        std::collections::HashMap::new(),
        |mut vals, p, _| {
            let p = Poly::cast_ref(p);
            let e = poly_to_expr_shared(&mut cache, &poly_rename_vars(p, &r));
            vals.insert(p.clone(), e);
            vals
        },
    );
    let mvals = slean_rt::containers::hash_map::raw::fold(
        st.mon_decls().as_obj(),
        std::collections::HashMap::new(),
        |mut vals, m, _| {
            let m = Mon::cast_ref(m);
            let e = mon_to_expr_shared(&mut cache, mon_rename_vars(m, &r));
            vals.insert(m.clone(), e);
            vals
        },
    );
    let h = mk_let_of_map(
        st.poly_decls().as_obj(),
        h.clone(),
        N_P.get(),
        &cnst0(POLY.get()),
        |p| vals[Poly::cast_ref(p)].clone(),
    );
    let h = mk_let_of_map(
        st.mon_decls().as_obj(),
        h,
        N_M.get(),
        &cnst0(MON.get()),
        |m| mvals[Mon::cast_ref(m)].clone(),
    );
    let h = mk_let_of_map(
        st.ppoly_decls().as_obj(),
        h,
        N_PP.get(),
        &cnst0(PPOLY.get()),
        |k| {
            let k = Prod::<Poly, Nat>::cast_ref(k);
            packed_poly_expr(k.snd(), &poly_rename_vars(k.fst(), &r))
        },
    );
    let h = mk_let_of_map(
        st.expr_decls().as_obj(),
        h,
        N_E.get(),
        &cnst0(EXPR.get()),
        |e| of_ring_expr(expr_rename_vars(RingExpr::cast_ref(e), &r)),
    );
    let ctx = pm.ctx().ctx().clone();
    let h = slean_leanobj::abstract_::abstract_(&h, &LArray::from_vec(vec![ctx]));
    if h.loose_bvar_range() > 0 {
        let ring = get_comm_ring(ring_of(pm))?;
        let r = ring.to_ring();
        let ctx_type = Expr::app(cnst(RARRAY.get(), r.u()), r.r#type().clone());
        let ctx_val = to_context_expr(&mut RingArith(ring_of(pm)), &vars)?;
        Ok(Expr::let_e(
            N_CTX.get().clone(),
            ctx_type,
            ctx_val,
            h,
            false,
        ))
    } else {
        Ok(h)
    }
}

/// `vars'.map fun x => vars[x]!`.
fn vars_at(all: &PersistentArray<Expr>, xs: &LArray<Nat>) -> Res<LArray<Expr>> {
    let mut out = Vec::with_capacity(xs.len());
    for x in xs.iter() {
        match x.to_small().and_then(|i| all.get(i)) {
            Some(e) => out.push(e.clone()),
            None => {
                return panic_m("Error: index out of bounds");
            }
        }
    }
    Ok(LArray::from_vec(out))
}

/// `mkSemiringContext h` (private): the semiring declarations as `let`s, as `mkContext`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.mkSemiringContext", monad = CommRingProofM, boxed)]
pub fn mk_semiring_context(pm: &mut PM<'_>, h: Expr) -> Res<Expr> {
    let Some(sctx) = pm.ctx().sctx_q().get().cloned() else {
        return Ok(h);
    };
    let Some(semiring_id) = get_comm_ring(ring_of(pm))?.semiring_id_q().get().cloned() else {
        return Ok(h);
    };
    let semiring = get_semiring_of(ring_of(pm))?;
    let st = pm.inner_mut().with_state(|s| s.clone());
    let used = collect_map_vars(
        st.sexpr_decls().as_obj(),
        lean_types::lean_std::data::hash_set::basic::HashSet::<Nat>::empty(),
        |k, s| expr_collect_vars(RingExpr::cast_ref(k), s),
    );
    let vars2 = found_vars_to_array(&used);
    let var_rename = mk_var_rename(&vars2);
    let svars = semiring_m_run(goal_of(pm), semiring_id.clone(), |s| {
        Ok(PersistentArray::<Expr>::cast_ref(
            crate::grind::arith::comm_ring::types::comm_semiring_state_vars(&get_semiring_state(
                s,
            )?),
        )
        .clone())
    })?;
    let vars = vars_at(&svars, &vars2)?;
    let r = var_rename.clone();
    let h = mk_let_of_map(
        st.sexpr_decls().as_obj(),
        h,
        N_S.get(),
        &cnst0(EXPR.get()),
        |e| of_ring_expr(expr_rename_vars(RingExpr::cast_ref(e), &r)),
    );
    let h = slean_leanobj::abstract_::abstract_(&h, &LArray::from_vec(vec![sctx]));
    if h.loose_bvar_range() > 0 {
        let s = semiring.to_semiring();
        let ctx_type = Expr::app(cnst(RARRAY.get(), s.u()), s.r#type().clone());
        let ctx_val = to_s_context_expr(ring_of(pm), &semiring_id, vars)?;
        Ok(Expr::let_e(
            N_SCTX.get().clone(),
            ctx_type,
            ctx_val,
            h,
            false,
        ))
    } else {
        Ok(h)
    }
}

/// `toSContextExpr semiringId vars` (private): the semiring variable context.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.toSContextExpr", boxed, red_arg(x0 borrowed, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn to_s_context_expr(m: &mut RingM<'_>, semiring_id: &Nat, vars: LArray<Expr>) -> Res<Expr> {
    semiring_m_run(m.inner_mut(), semiring_id.clone(), |s| {
        to_s_context_expr_prime(&mut SemiringArith(s), &vars)
    })
}

/// `{}` for a declaration map (`emptyWithCapacity 8`).
fn empty_decls<K: Value>() -> HashMap<K, Expr> {
    HashMap::from_obj(slean_rt::containers::hash_map::raw::empty(8))
}

/// `withProofContext x` (private): `x` in a fresh `ProofM`, its declarations then bound by
/// `mkContext` and `mkSemiringContext`.
pub fn with_proof_context(
    m: &mut RingM<'_>,
    x: impl FnOnce(&mut PM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    let ctx = fresh_fvar(m.inner_mut());
    let sctx = if get_comm_ring(m)?.semiring_id_q().get().is_some() {
        Some(fresh_fvar(m.inner_mut()))
    } else {
        None
    };
    let pctx = ProofContext::mk(ctx, LOption::from_option(sctx));
    // v4.37 added `ppolyDecls` (spec 036 FR4).
    let init = ProofState::mk(
        HashMap::<Boxed<u64>, Expr>::empty(),
        empty_decls(),
        empty_decls(),
        empty_decls(),
        empty_decls(),
        empty_decls(),
    );
    let (r, _) = StateLayer::run(init, m.reborrow(), |sl| {
        let mut pm = ReaderLayer::new(&pctx, sl.reborrow());
        let h = x(&mut pm)?;
        let h = mk_context(&mut pm, &h)?;
        mk_semiring_context(&mut pm, h)
    });
    r
}

/// `EqCnstr.setUnsat c`: `c` is a nonzero constant: the goal closed by its contradiction.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.setUnsat", boxed)]
pub fn eq_cnstr_set_unsat(m: &mut RingM<'_>, c: EqCnstr) -> Res<()> {
    let h = with_proof_context(m, |pm| {
        let ring = get_comm_ring(ring_of(pm))?;
        let r = ring.to_ring();
        if let Some(ci) = r.char_inst_q().get().cloned() {
            let (char_inst, char) = (ci.fst().clone(), ci.snd().clone());
            let mut h = mk_step_prefix(pm, UNSAT_EQ.get().clone(), UNSAT_EQ_C.get().clone())?;
            if char.is_zero() {
                h = Expr::app(h, char_inst);
            }
            let k = get_poly_const(ring_of(pm), c.p().clone())?;
            let a1 = mk_poly_decl(pm, c.p().clone())?;
            let a4 = to_expr_proof(pm, c.clone())?;
            Ok(apps(h, [a1, i2e(&k), refl_true(), a4]))
        } else if let Some(field_inst) = ring.field_inst_q().get().cloned() {
            let a3 = get_context(pm)?;
            let a4 = mk_poly_decl(pm, c.p().clone())?;
            let a6 = to_expr_proof(pm, c.clone())?;
            Ok(apps(
                cnst(ONE_EQ_ZERO_UNSAT.get(), r.u()),
                [r.r#type().clone(), field_inst, a3, a4, refl_true(), a6],
            ))
        } else {
            let e = super::denote_expr::eq_cnstr_denote_expr(&mut RingArith(ring_of(pm)), &c)?;
            throw_error(
                goal_of(pm),
                m!("`grind ring` internal error, unexpected unsat eq proof ", e),
            )
        }
    })?;
    crate::grind::types_misc::close_goal(m.inner_mut(), h).map(|_| ())
}

/// `DiseqCnstr.setUnsat c`: `c.d.p` is `0`: `lhs = rhs` contradicts the disequality.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.DiseqCnstr.setUnsat", boxed)]
pub fn diseq_cnstr_set_unsat(m: &mut RingM<'_>, c: DiseqCnstr) -> Res<()> {
    let h = with_proof_context(m, |pm| {
        let heq = mk_imp_eq_expr_proof(pm, c.rlhs().clone(), c.rrhs().clone(), c.d().clone())?;
        let hne = if let Some(sab) = c.of_semiring_q().get().cloned() {
            let h = mk_semiring_add_right_cancel_prefix(pm, OF_DISEQ.get().clone())?;
            let a1 = mk_s_expr_decl(pm, sab.fst().clone())?;
            let a2 = mk_s_expr_decl(pm, sab.snd().clone())?;
            let a3 =
                crate::grind::diseq::mk_diseq_proof(goal_of(pm), c.lhs().clone(), c.rhs().clone())?;
            apps(h, [a1, a2, a3])
        } else {
            crate::grind::diseq::mk_diseq_proof(goal_of(pm), c.lhs().clone(), c.rhs().clone())?
        };
        Ok(Expr::app(hne, heq))
    })?;
    crate::grind::types_misc::close_goal(m.inner_mut(), h).map(|_| ())
}

/// `propagateEq a b ra rb d`: the implied equality `a = b` (`d` derives `ra - rb = 0`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.propagateEq", boxed)]
pub fn propagate_eq(
    m: &mut RingM<'_>,
    a: Expr,
    b: Expr,
    ra: RingExpr,
    rb: RingExpr,
    d: PolyDerivation,
) -> Res<()> {
    let heq = with_proof_context(m, |pm| mk_imp_eq_expr_proof(pm, ra, rb, d))?;
    let ring = get_comm_ring(m)?;
    let r = ring.to_ring();
    let eq = apps(
        Expr::r#const(
            EQ.get().clone(),
            List::from_vec(vec![Level::succ(r.u().clone())]),
        ),
        [r.r#type().clone(), a.clone(), b.clone()],
    );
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
    let vs = vars_at(vars, &vars2)?;
    Ok((vs, var_rename))
}

/// `setSemiringDiseqUnsat a b sa sb`: `a ≠ b` while `sa` and `sb` normalize alike.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.setSemiringDiseqUnsat", boxed)]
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
    let h = apps(h, [of_ring_expr(sa), of_ring_expr(sb), refl_true()]);
    crate::grind::types_misc::close_goal(s.inner_mut(), Expr::app(hne, h)).map(|_| ())
}

/// `setNonCommRingDiseqUnsat a b ra rb`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.setNonCommRingDiseqUnsat", boxed)]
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
    let h = apps(h, [of_ring_expr(ra), of_ring_expr(rb), refl_true()]);
    crate::grind::types_misc::close_goal(n.inner_mut(), Expr::app(hne, h)).map(|_| ())
}

/// `setNonCommSemiringDiseqUnsat a b sa sb`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.setNonCommSemiringDiseqUnsat", boxed)]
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
    let h = apps(h, [of_ring_expr(sa), of_ring_expr(sb), refl_true()]);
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.norm",
    boxed
)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.mkLeIffProof", boxed)]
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
            of_ring_expr(nr.lhs().clone()),
            of_ring_expr(nr.rhs().clone()),
            of_ring_expr(nr.lhs_prime().clone()),
            of_ring_expr(nr.rhs_prime().clone()),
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
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.mkLtIffProof", boxed)]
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
            of_ring_expr(nr.lhs().clone()),
            of_ring_expr(nr.rhs().clone()),
            of_ring_expr(nr.lhs_prime().clone()),
            of_ring_expr(nr.rhs_prime().clone()),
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

/// `mkEqIffProof lhs rhs lhs' rhs'`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.mkEqIffProof", boxed)]
pub fn mk_eq_iff_proof(
    m: &mut RingM<'_>,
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
        cnst(EQ_NORM_EXPR.get(), r.u()),
        [r.r#type().clone(), ring.comm_ring_inst().clone()],
    );
    let h = apps(
        h,
        [
            ctx,
            of_ring_expr(nr.lhs().clone()),
            of_ring_expr(nr.rhs().clone()),
            of_ring_expr(nr.lhs_prime().clone()),
            of_ring_expr(nr.rhs_prime().clone()),
            refl_true(),
        ],
    );
    let f = eq_fn(r.u(), r.r#type());
    let vs = nr.vars().clone();
    let a = denote_prime(m, &vs, nr.lhs())?;
    let b = denote_prime(m, &vs, nr.rhs())?;
    let eq = apps(f.clone(), [a, b]);
    let a = denote_prime(m, &vs, nr.lhs_prime())?;
    let b = denote_prime(m, &vs, nr.rhs_prime())?;
    let eq2 = apps(f, [a, b]);
    Ok(expected(h, mk_prop_eq(eq, eq2)))
}

/// `mkTermEqProof e e'`: `e.denote ctx = e'.denote ctx` when both normalize alike.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.mkTermEqProof", boxed)]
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
            of_ring_expr(nr.lhs().clone()),
            of_ring_expr(nr.lhs_prime().clone()),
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
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.mkNonCommLeIffProof", boxed)]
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
            of_ring_expr(nr.lhs().clone()),
            of_ring_expr(nr.rhs().clone()),
            of_ring_expr(nr.lhs_prime().clone()),
            of_ring_expr(nr.rhs_prime().clone()),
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
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.mkNonCommLtIffProof", boxed)]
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
            of_ring_expr(nr.lhs().clone()),
            of_ring_expr(nr.rhs().clone()),
            of_ring_expr(nr.lhs_prime().clone()),
            of_ring_expr(nr.rhs_prime().clone()),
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

/// `mkNonCommEqIffProof lhs rhs lhs' rhs'`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.mkNonCommEqIffProof", boxed)]
pub fn mk_non_comm_eq_iff_proof(
    n: &mut NonCommRingM<'_>,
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
        cnst(EQ_NORM_EXPR_NC.get(), ring.u()),
        [ring.r#type().clone(), ring.ring_inst().clone()],
    );
    let h = apps(
        h,
        [
            ctx,
            of_ring_expr(nr.lhs().clone()),
            of_ring_expr(nr.rhs().clone()),
            of_ring_expr(nr.lhs_prime().clone()),
            of_ring_expr(nr.rhs_prime().clone()),
            refl_true(),
        ],
    );
    let f = eq_fn(ring.u(), ring.r#type());
    let vs = nr.vars().clone();
    let a = nc_denote_prime(n, &vs, nr.lhs())?;
    let b = nc_denote_prime(n, &vs, nr.rhs())?;
    let eq = apps(f.clone(), [a, b]);
    let a = nc_denote_prime(n, &vs, nr.lhs_prime())?;
    let b = nc_denote_prime(n, &vs, nr.rhs_prime())?;
    let eq2 = apps(f, [a, b]);
    Ok(expected(h, mk_prop_eq(eq, eq2)))
}

/// `mkNonCommTermEqProof e e'`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.mkNonCommTermEqProof", boxed)]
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
            of_ring_expr(nr.lhs().clone()),
            of_ring_expr(nr.lhs_prime().clone()),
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
