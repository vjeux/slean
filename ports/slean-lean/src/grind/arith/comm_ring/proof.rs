//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Proof.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the proof terms of the ring solver — the
//! stepwise certificates of equations (`EqCnstr.toExprProof`) and polynomial derivations, the
//! contradictions, the implied equalities, and the normalization proofs of (in)equalities other
//! solvers ask for.
//!
//! `ProofM` is IR's `CommRingProofM` handle: its declarations (`declare!`) are Lean `Std.HashMap`s
//! built through Lean's `BEq`/`Hashable` instances, since `mkLetOfMap` binds them in their fold
//! order; the proof cache is keyed by address (spec 023 FR57: only lookups, never traversed). The
//! generic `toContextExpr`, `toSContextExpr'`, `nonzeroCharInst?` and `Sym.Arith`'s denotations
//! stay Lean's: the ports call the compiled specializations (calls-aux.txt), or Rust at the one
//! monad a generic helper is used at. Every `(← …)` of a Lean `mkAppN` runs in source order: the
//! declarations get fresh free variables in that order.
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
use crate::sym::arith::to_expr::{int_to_expr, nat_to_expr, of_mon, of_poly, of_ring_expr};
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
use slean_rt::containers::key::Instances;
use slean_rt::containers::{HashMapExt, HashSetExt, PersistentArrayExt};

name! {
    CORE = "Lean.Grind.CommRing.Stepwise.core",
    CORE_C = "Lean.Grind.CommRing.Stepwise.coreC",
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
    let addr = Boxed::new((c.addr() as u64) >> 2);
    if let Some(h) = pm.inner_mut().with_state(|s| s.cache().get(&addr).cloned()) {
        return Ok(h);
    }
    let h = k(pm)?;
    let h2 = h.clone();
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
                lean_obj::Value::into_obj(c.insert(addr, h2))
            },
        )
    });
    Ok(h)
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
}

fn decls_of(s: &ProofState, d: Decls) -> Obj {
    match d {
        Decls::Poly => s.poly_decls().as_obj().clone(),
        Decls::Mon => s.mon_decls().as_obj().clone(),
        Decls::Expr => s.expr_decls().as_obj().clone(),
        Decls::SExpr => s.sexpr_decls().as_obj().clone(),
    }
}

fn with_decls(s: ProofState, d: Decls, m: Obj) -> ProofState {
    match d {
        Decls::Poly => s.with_poly_decls(HashMap::from_obj(m)),
        Decls::Mon => s.with_mon_decls(HashMap::from_obj(m)),
        Decls::Expr => s.with_expr_decls(HashMap::from_obj(m)),
        Decls::SExpr => s.with_sexpr_decls(HashMap::from_obj(m)),
    }
}

fn inst_of(d: Decls) -> (Obj, Obj) {
    match d {
        Decls::Poly => poly_inst(),
        Decls::Mon => mon_inst(),
        Decls::Expr | Decls::SExpr => expr_inst(),
    }
}

/// `declare! decls a`: the free variable declared for `a`, or a fresh one recorded for it.
fn declare(pm: &mut PM<'_>, d: Decls, a: &Obj) -> Res<Expr> {
    let inst = inst_of(d);
    let ops = Instances {
        beq: &inst.0,
        hash: &inst.1,
    };
    let found = pm.inner_mut().with_state(|s| {
        let map = decls_of(s, d);
        slean_rt::containers::hash_map::raw::find_entry(&ops, &map, a)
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
        let ops = Instances {
            beq: &inst.0,
            hash: &inst.1,
        };
        let map = slean_rt::containers::hash_map::raw::insert(&ops, map, a2, x2.into_obj(), true);
        with_decls(s, d, map)
    });
    Ok(x)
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

/// `EqCnstr.toExprProof c`: the stepwise certificate of `c`, cached by `c`'s address.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.toExprProof", monad = CommRingProofM, boxed)]
pub fn to_expr_proof(pm: &mut PM<'_>, c: EqCnstr) -> Res<Expr> {
    // v4.37 holds CommRing's ports (ports-compat.txt), and Rust reaches this one only through held
    // CommRing ports, so it does not run there (no `if_ge_4_37!` dispatch needed).
    let key = c.as_obj().clone();
    caching(pm, &key, move |pm| to_expr_proof_core(pm, c))
}

fn to_expr_proof_core(pm: &mut PM<'_>, c: EqCnstr) -> Res<Expr> {
    let h = c.h().clone();
    match h.view() {
        EqCnstrProofView::Core { a, b, ra, rb } => {
            let h = mk_step_prefix(pm, CORE.get().clone(), CORE_C.get().clone())?;
            let x1 = mk_expr_decl(pm, ra.clone())?;
            let x2 = mk_expr_decl(pm, rb.clone())?;
            let x3 = mk_poly_decl(pm, c.p().clone())?;
            let x5 = crate::grind::proof::mk_eq_proof(goal_of(pm), a.clone(), b.clone())?;
            Ok(apps(h, [x1, x2, x3, refl_true(), x5]))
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
            let h = mk_step_prefix(pm, CORE.get().clone(), CORE_C.get().clone())?;
            let x1 = mk_expr_decl(pm, ra.clone())?;
            let x2 = mk_expr_decl(pm, rb.clone())?;
            let x3 = mk_poly_decl(pm, c.p().clone())?;
            Ok(apps(h, [x1, x2, x3, refl_true(), h1]))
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
            let a1 = i2e(k1);
            let a2 = mk_mon_decl(pm, m1.clone())?;
            let a3 = mk_poly_decl(pm, c1.p().clone())?;
            let a4 = i2e(k2);
            let a5 = mk_mon_decl(pm, m2.clone())?;
            let a6 = mk_poly_decl(pm, c2.p().clone())?;
            let a7 = mk_poly_decl(pm, c.p().clone())?;
            let a9 = to_expr_proof(pm, c1.clone())?;
            let a10 = to_expr_proof(pm, c2.clone())?;
            Ok(apps(h, [a1, a2, a3, a4, a5, a6, a7, refl_true(), a9, a10]))
        }
        EqCnstrProofView::Simp { k1, c1, k2, m2, c2 } => {
            let h = mk_step_prefix(pm, SIMP.get().clone(), SIMP_C.get().clone())?;
            let a1 = i2e(k1);
            let a2 = mk_poly_decl(pm, c1.p().clone())?;
            let a3 = i2e(k2);
            let a4 = mk_mon_decl(pm, m2.clone())?;
            let a5 = mk_poly_decl(pm, c2.p().clone())?;
            let a6 = mk_poly_decl(pm, c.p().clone())?;
            let a8 = to_expr_proof(pm, c1.clone())?;
            let a9 = to_expr_proof(pm, c2.clone())?;
            Ok(apps(h, [a1, a2, a3, a4, a5, a6, refl_true(), a8, a9]))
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

/// `derivToExprProof d` (private): `(k, p₀, h)` with `h : k * p₀ = d.p`.
pub fn deriv_to_expr_proof(pm: &mut PM<'_>, d: PolyDerivation) -> Res<(Int, Poly, Expr)> {
    match d.view() {
        PolyDerivationView::Input { p } => {
            let f = mk_step_basic_prefix(pm, D_INIT.get().clone())?;
            let x = mk_poly_decl(pm, p.clone())?;
            Ok((Int::from_i64(1), p.clone(), Expr::app(f, x)))
        }
        PolyDerivationView::Step {
            p,
            k1,
            d: d0,
            k2,
            m2,
            c: c2,
        } => {
            let (k, p0, h1) = deriv_to_expr_proof(pm, d0.clone())?;
            let h2 = to_expr_proof(pm, c2.clone())?;
            let h = if *k1 == Int::from_i64(1) {
                mk_step_prefix(pm, D_STEP1.get().clone(), D_STEP1_C.get().clone())?
            } else {
                let f = mk_step_prefix(pm, D_STEPK.get().clone(), D_STEPK_C.get().clone())?;
                Expr::app(f, i2e(k1))
            };
            let a1 = i2e(&k);
            let a2 = mk_poly_decl(pm, p0.clone())?;
            let a3 = mk_poly_decl(pm, poly_derivation_p(d0))?;
            let a4 = i2e(k2);
            let a5 = mk_mon_decl(pm, m2.clone())?;
            let a6 = mk_poly_decl(pm, c2.p().clone())?;
            let a7 = mk_poly_decl(pm, p.clone())?;
            let h = apps(h, [a1, a2, a3, a4, a5, a6, a7, refl_true(), h1, h2]);
            Ok((k1.mul(&k), p0, h))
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
                        215,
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

/// The export of `derivToExprProof` (`Int × Poly × Expr`).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.derivToExprProof", monad = CommRingProofM, boxed)]
pub fn entry_deriv_to_expr_proof(
    pm: &mut PM<'_>,
    d: PolyDerivation,
) -> Res<Prod<Int, Prod<Poly, Expr>>> {
    let (k, p, h) = deriv_to_expr_proof(pm, d)?;
    Ok(Prod::new(k, Prod::new(p, h)))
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
    // v4.37 holds CommRing's ports (ports-compat.txt), and Rust reaches this one only through held
    // CommRing ports, so it does not run there (no `if_ge_4_37!` dispatch needed).
    let dp = poly_derivation_p(&d);
    if !matches!(dp.view(), PolyView::Num { k } if *k == Int::from_i64(0)) {
        return super::eq_cnstr::panic_goal(
            goal_of(pm),
            &format!(
                "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.Arith.CommRing.mkImpEqExprProof {MODULE}:227:2: assertion violation: d.p matches .num 0\n  "
            ),
        );
    }
    let (k, p0, h1) = deriv_to_expr_proof(pm, d)?;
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

/// `mkContext h` (private): the declarations of the ring's polynomials, monomials and
/// expressions as `let`s over `h`, their variables renamed densely, and the variable context
/// bound when used.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.mkContext", monad = CommRingProofM, boxed)]
pub fn mk_context(pm: &mut PM<'_>, h: &Expr) -> Res<Expr> {
    // v4.37 holds CommRing's ports (ports-compat.txt), and Rust reaches this one only through held
    // CommRing ports, so it does not run there (no `if_ge_4_37!` dispatch needed).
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
    let h = mk_let_of_map(
        st.poly_decls().as_obj(),
        h.clone(),
        N_P.get(),
        &cnst0(POLY.get()),
        |p| of_poly(poly_rename_vars(Poly::cast_ref(p), &r)),
    );
    let h = mk_let_of_map(
        st.mon_decls().as_obj(),
        h,
        N_M.get(),
        &cnst0(MON.get()),
        |m| of_mon(mon_rename_vars(Mon::cast_ref(m), &r)),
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
                return panic_m(
                    "PANIC at Lean.PersistentArray.get! Lean.Data.PersistentArray:178:41: index out of bounds",
                );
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
