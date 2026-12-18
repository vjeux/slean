//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/Proof.lean`, part one: the
//! proof terms of linarith's justifications (`IneqCnstr`/`DiseqCnstr`/`EqCnstr`
//! `toExprProof`, `UnsatProof.toExprProofCore`, the CommRing-side `RingIneqCnstr`/
//! `RingEqCnstr`/`RingDiseqCnstr` `toExprProof`), `caching` and the theorem prefixes.
//! `withProofContext`, `mkContext`, `mkRingContext`, the `declare!` declarations,
//! `UnsatProof.toExprProof`, `setInconsistent`, `propagateImpEq` and `collectDecVars` stay
//! Lean's (and call these).
//!
//! Every `(← …)` of a Lean `mkAppN` runs in source order here too: declarations get fresh free
//! variables in that order.
//!
//! Safe code over the `LinearProofM` handle and lean-types views; entries from export!.

use crate::grind::arith::linear::linear_m as lm;
use crate::grind::handles::Res;

use crate::m;
use crate::name;
use lean_obj::{Int, Nat, Value};
use lean_types::Boxed;
use lean_types::init::grind::ordered::linarith::{Expr as LinExpr, ExprApi as LinExprApi};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr};
use lean_types::lean::meta::tactic::grind::arith::linear::of_nat_module::{
    Context as NatCtx, ContextApi as NatCtxApi,
};
use lean_types::lean::meta::tactic::grind::arith::linear::proof::{ContextApi, StateApi};
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstr, DiseqCnstrApi, DiseqCnstrProofView, EqCnstr, EqCnstrApi, EqCnstrProofView,
    IneqCnstr, IneqCnstrApi, IneqCnstrProofView, NatStructApi, RingDiseqCnstr, RingDiseqCnstrApi,
    RingDiseqCnstrProofView, RingEqCnstr, RingEqCnstrApi, RingEqCnstrProofView, RingIneqCnstr,
    RingIneqCnstrApi, RingIneqCnstrProofView, StructApi, UnsatProof, UnsatProofView,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{GoalM, LinearM, LinearProofM, OfNatModuleM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_rt::containers::hash_map::HashMapExt;

name! {
    LT_NORM = "Lean.Grind.Linarith.lt_norm",
    LE_NORM = "Lean.Grind.Linarith.le_norm",
    NOT_LE_NORM = "Lean.Grind.Linarith.not_le_norm",
    NOT_LT_NORM = "Lean.Grind.Linarith.not_lt_norm",
    CR_LT_INT_MODULE = "Lean.Grind.CommRing.lt_int_module",
    CR_LE_INT_MODULE = "Lean.Grind.CommRing.le_int_module",
    OF_LT = "Lean.Grind.IntModule.OfNatModule.of_lt",
    OF_LE = "Lean.Grind.IntModule.OfNatModule.of_le",
    OF_NOT_LE = "Lean.Grind.IntModule.OfNatModule.of_not_le",
    OF_NOT_LT = "Lean.Grind.IntModule.OfNatModule.of_not_lt",
    OF_EQ = "Lean.Grind.IntModule.OfNatModule.of_eq",
    OF_DISEQ = "Lean.Grind.IntModule.OfNatModule.of_diseq",
    LT_LT_COMBINE = "Lean.Grind.Linarith.lt_lt_combine",
    LE_LT_COMBINE = "Lean.Grind.Linarith.le_lt_combine",
    LE_LE_COMBINE = "Lean.Grind.Linarith.le_le_combine",
    ZERO_LT_ONE = "Lean.Grind.Linarith.zero_lt_one",
    LE_OF_EQ = "Lean.Grind.Linarith.le_of_eq",
    CR_EQ_INT_MODULE = "Lean.Grind.CommRing.eq_int_module",
    DISEQ_SPLIT_RESOLVE = "Lean.Grind.Linarith.diseq_split_resolve",
    DISEQ_NORM = "Lean.Grind.Linarith.diseq_norm",
    CR_DISEQ_INT_MODULE = "Lean.Grind.CommRing.diseq_int_module",
    DISEQ_NEG = "Lean.Grind.Linarith.diseq_neg",
    EQ_DISEQ_SUBST = "Lean.Grind.Linarith.eq_diseq_subst",
    EQ_DISEQ_SUBST1 = "Lean.Grind.Linarith.eq_diseq_subst1",
    EQ_NORM = "Lean.Grind.Linarith.eq_norm",
    EQ_NEG = "Lean.Grind.Linarith.eq_neg",
    EQ_COEFF = "Lean.Grind.Linarith.eq_coeff",
    EQ_EQ_SUBST = "Lean.Grind.Linarith.eq_eq_subst",
    LT_UNSAT = "Lean.Grind.Linarith.lt_unsat",
    DISEQ_UNSAT = "Lean.Grind.Linarith.diseq_unsat",
    CR_LT_NORM = "Lean.Grind.CommRing.lt_norm",
    CR_LE_NORM = "Lean.Grind.CommRing.le_norm",
    CR_NOT_LE_NORM = "Lean.Grind.CommRing.not_le_norm",
    CR_NOT_LT_NORM = "Lean.Grind.CommRing.not_lt_norm",
    CR_LT_MUL = "Lean.Grind.CommRing.lt_mul",
    CR_LE_MUL = "Lean.Grind.CommRing.le_mul",
    CR_INV_INT_EQ = "Lean.Grind.CommRing.inv_int_eq'",
    CR_LT_CANCEL_VAR = "Lean.Grind.CommRing.lt_cancel_var",
    CR_LE_CANCEL_VAR = "Lean.Grind.CommRing.le_cancel_var",
    CR_EQ_NORM = "Lean.Grind.CommRing.eq_norm",
    CR_STEPWISE_INV = "Lean.Grind.CommRing.Stepwise.inv",
    CR_STEPWISE_EQ_MUL = "Lean.Grind.CommRing.Stepwise.eq_mul",
    CR_EQ_CANCEL_VAR = "Lean.Grind.CommRing.eq_cancel_var",
    CR_DISEQ_NORM = "Lean.Grind.CommRing.diseq_norm",
    CR_STEPWISE_DISEQ_MUL = "Lean.Grind.CommRing.Stepwise.diseq_mul",
    CR_DISEQ_CANCEL_VAR = "Lean.Grind.CommRing.diseq_cancel_var",
    H = "h",
}

fn lin<'b, 'a>(m: &'b mut LinearProofM<'a>) -> &'b mut LinearM<'a> {
    m.inner_mut().inner_mut()
}

fn goal<'b, 'a>(m: &'b mut LinearProofM<'a>) -> &'b mut GoalM<'a> {
    lin(m).inner_mut()
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
}

fn rfl_true() -> Expr {
    crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone()
}

/// `toExpr (k : Int)`.
fn int_e(k: &Int) -> Expr {
    crate::sym::arith::to_expr::int_to_expr(k)
}

/// `toExpr (k : Nat)`.
pub(crate) fn nat_e(k: &Nat) -> Expr {
    crate::sym::arith::to_expr::nat_to_expr(k)
}

/// `caching c k` (private): `k`'s proof cached by `c`'s address (`ptrAddrUnsafe c >>> 2`).
fn caching(
    m: &mut LinearProofM<'_>,
    c: &lean_obj::Obj,
    k: impl FnOnce(&mut LinearProofM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    let addr = Boxed::new((c.addr() as u64) >> 2);
    if let Some(h) = m.inner().with_state(|s| s.cache().get(&addr).cloned()) {
        return Ok(h);
    }
    let h = k(m)?;
    let h2 = h.clone();
    m.inner_mut().state().update(move |s| {
        let cache = s.cache().clone();
        let s = s.with_cache(HashMap::empty());
        s.with_cache(cache.insert(addr, h2))
    });
    Ok(h)
}

fn ctx(m: &LinearProofM<'_>) -> Expr {
    m.ctx().ctx().clone()
}

fn ring_ctx(m: &LinearProofM<'_>) -> Expr {
    m.ctx().ring_ctx().clone()
}

/// The `ProofM.State` map instances the compiled code uses, by key type.
struct LinPolyOps;
impl slean_rt::containers::key::KeyOps for LinPolyOps {
    fn hash(&self, k: &lean_obj::Obj) -> u64 {
        crate::derived::lean_meta_grind_arith_linear_inst_hashable_poly_lean_hash(
            lean_types::init::grind::ordered::linarith::Poly::cast_ref(k),
        )
    }
    fn eq(&self, a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        use lean_types::init::grind::ordered::linarith::Poly;
        ::lean_types::init::grind::ordered::linarith::lean_grind_linarith_inst_beq_poly_beq::<
            crate::data::derive_rt::Rt,
        >(Poly::cast_ref(a), Poly::cast_ref(b))
    }
}

struct LinExprOps;
impl slean_rt::containers::key::KeyOps for LinExprOps {
    fn hash(&self, k: &lean_obj::Obj) -> u64 {
        crate::derived::lean_meta_grind_arith_linear_inst_hashable_expr_lean_hash(
            LinExpr::cast_ref(k),
        )
    }
    fn eq(&self, a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        ::lean_types::init::grind::ordered::linarith::lean_grind_linarith_inst_beq_expr_beq::<
            crate::data::derive_rt::Rt,
        >(LinExpr::cast_ref(a), LinExpr::cast_ref(b))
    }
}

struct RingPolyOps;
impl slean_rt::containers::key::KeyOps for RingPolyOps {
    fn hash(&self, k: &lean_obj::Obj) -> u64 {
        ::lean_types::init::grind::ring::comm_solver::lean_grind_comm_ring_inst_hashable_poly_hash::<
            crate::data::derive_rt::Rt,
        >(lean_types::init::grind::ring::comm_solver::Poly::cast_ref(
            k,
        ))
    }
    fn eq(&self, a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        use lean_types::init::grind::ring::comm_solver::Poly;
        ::lean_types::init::grind::ring::comm_solver::lean_grind_comm_ring_inst_beq_poly_beq::<
            crate::data::derive_rt::Rt,
        >(Poly::cast_ref(a), Poly::cast_ref(b))
    }
}

struct RingExprOps;
impl slean_rt::containers::key::KeyOps for RingExprOps {
    fn hash(&self, k: &lean_obj::Obj) -> u64 {
        ::lean_types::init::grind::ring::comm_solver::lean_grind_comm_ring_inst_hashable_expr_hash::<
            crate::data::derive_rt::Rt,
        >(lean_types::init::grind::ring::comm_solver::Expr::cast_ref(
            k,
        ))
    }
    fn eq(&self, a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        use lean_types::init::grind::ring::comm_solver::Expr as RExpr;
        ::lean_types::init::grind::ring::comm_solver::lean_grind_comm_ring_inst_beq_expr_beq::<
            crate::data::derive_rt::Rt,
        >(RExpr::cast_ref(a), RExpr::cast_ref(b))
    }
}

fn fresh_fvar(m: &mut LinearProofM<'_>) -> Expr {
    let id = crate::meta::basic::MetaOps::mk_fresh_fvar_id(crate::grind::handles::meta(goal(m)));
    Expr::fvar(id)
}

/// Which `ProofM.State` map a `declare!` goes to.
#[derive(Clone, Copy)]
enum Decls {
    Var,
    Poly,
    Expr,
    RingPoly,
    RingExpr,
    RingVar,
}

fn decls_map(
    s: &lean_types::lean::meta::tactic::grind::arith::linear::proof::State,
    d: Decls,
) -> lean_obj::Obj {
    match d {
        Decls::Var => s.var_decls().obj().clone(),
        Decls::Poly => s.poly_decls().obj().clone(),
        Decls::Expr => s.expr_decls().obj().clone(),
        Decls::RingPoly => s.ring_poly_decls().obj().clone(),
        Decls::RingExpr => s.ring_expr_decls().obj().clone(),
        Decls::RingVar => s.ring_var_decls().obj().clone(),
    }
}

fn find_decl(d: Decls, map: &lean_obj::Obj, k: &lean_obj::Obj) -> Option<Expr> {
    use slean_rt::containers::hash_map::raw::find_entry;
    let r = match d {
        Decls::Var | Decls::RingVar => {
            let map = HashMap::<Nat, Expr>::cast_ref(map);
            return map.get(Nat::cast_ref(k)).cloned();
        }
        Decls::Poly => find_entry(&LinPolyOps, map, k),
        Decls::Expr => find_entry(&LinExprOps, map, k),
        Decls::RingPoly => find_entry(&RingPolyOps, map, k),
        Decls::RingExpr => find_entry(&RingExprOps, map, k),
    };
    r.map(|(_, v)| Expr::cast_ref(v).clone())
}

fn insert_decl(d: Decls, map: lean_obj::Obj, k: lean_obj::Obj, v: lean_obj::Obj) -> lean_obj::Obj {
    use slean_rt::containers::hash_map::raw::insert;
    match d {
        Decls::Var | Decls::RingVar => {
            let map = HashMap::<Nat, Expr>::from_obj(map);
            map.insert(Nat::from_obj(k), Expr::from_obj(v)).into_obj()
        }
        Decls::Poly => insert(&LinPolyOps, map, k, v, true),
        Decls::Expr => insert(&LinExprOps, map, k, v, true),
        Decls::RingPoly => insert(&RingPolyOps, map, k, v, true),
        Decls::RingExpr => insert(&RingExprOps, map, k, v, true),
    }
}

/// `declare! decls a` (the private `mk*Decl`s): `a`'s free variable, a fresh one the first time.
fn declare(m: &mut LinearProofM<'_>, d: Decls, a: &lean_obj::Obj) -> Res<Expr> {
    if let Some(x) = m.inner().with_state(|s| find_decl(d, &decls_map(s, d), a)) {
        return Ok(x);
    }
    let x = fresh_fvar(m);
    let (k, v) = (a.clone(), x.clone());
    m.inner_mut().state().update(move |s| {
        let map = decls_map(&s, d);
        let empty = slean_rt::containers::hash_map::raw::empty(8);
        let s = match d {
            Decls::Var => s.with_var_decls(HashMap::from_obj(empty)),
            Decls::Poly => s.with_poly_decls(HashMap::from_obj(empty)),
            Decls::Expr => s.with_expr_decls(HashMap::from_obj(empty)),
            Decls::RingPoly => s.with_ring_poly_decls(HashMap::from_obj(empty)),
            Decls::RingExpr => s.with_ring_expr_decls(HashMap::from_obj(empty)),
            Decls::RingVar => s.with_ring_var_decls(HashMap::from_obj(empty)),
        };
        let raw = insert_decl(d, map, k, v.into_obj());
        match d {
            Decls::Var => s.with_var_decls(HashMap::from_obj(raw)),
            Decls::Poly => s.with_poly_decls(HashMap::from_obj(raw)),
            Decls::Expr => s.with_expr_decls(HashMap::from_obj(raw)),
            Decls::RingPoly => s.with_ring_poly_decls(HashMap::from_obj(raw)),
            Decls::RingExpr => s.with_ring_expr_decls(HashMap::from_obj(raw)),
            Decls::RingVar => s.with_ring_var_decls(HashMap::from_obj(raw)),
        }
    });
    Ok(x)
}

/// `mkPolyDecl p`.
pub fn mk_poly_decl(
    m: &mut LinearProofM<'_>,
    p: &lean_types::init::grind::ordered::linarith::Poly,
) -> Res<Expr> {
    declare(m, Decls::Poly, p.obj())
}

/// `mkExprDecl e`.
pub fn mk_expr_decl(m: &mut LinearProofM<'_>, e: &LinExpr) -> Res<Expr> {
    declare(m, Decls::Expr, e.obj())
}

/// `mkVarDecl x`.
pub fn mk_var_decl(m: &mut LinearProofM<'_>, x: &Nat) -> Res<Expr> {
    declare(m, Decls::Var, &x.clone().into_obj())
}

/// `mkRingPolyDecl p`.
pub fn mk_ring_poly_decl(
    m: &mut LinearProofM<'_>,
    p: &lean_types::init::grind::ring::comm_solver::Poly,
) -> Res<Expr> {
    declare(m, Decls::RingPoly, p.obj())
}

/// `mkRingExprDecl e`.
pub fn mk_ring_expr_decl(
    m: &mut LinearProofM<'_>,
    e: &lean_types::init::grind::ring::comm_solver::Expr,
) -> Res<Expr> {
    declare(m, Decls::RingExpr, e.obj())
}

/// `mkRingVarDecl x`.
pub fn mk_ring_var_decl(m: &mut LinearProofM<'_>, x: &Nat) -> Res<Expr> {
    declare(m, Decls::RingVar, &x.clone().into_obj())
}

fn head(s: &lean_types::lean::meta::tactic::grind::arith::linear::types::Struct, n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::from_vec(vec![s.u().clone()]))
}

/// `mkIntModThmPrefix declName` (private).
fn int_mod(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    Ok(app_n(
        head(&s, n),
        &[s.r#type().clone(), s.int_module_inst().clone(), ctx(m)],
    ))
}

/// `mkIntModNoNatDivThmPrefix declName` (private).
fn int_mod_no_nat_div(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    let i = lm::get_no_nat_div_inst(lin(m))?;
    Ok(app_n(
        head(&s, n),
        &[s.r#type().clone(), s.int_module_inst().clone(), i, ctx(m)],
    ))
}

/// `mkIntModPreThmPrefix declName` (private).
fn int_mod_pre(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    let le = lm::get_le_inst(lin(m))?;
    let lt = lm::get_lt_inst(lin(m))?;
    let lawful = lm::get_lawful_order_lt_inst(lin(m))?;
    let pre = lm::get_is_preorder_inst(lin(m))?;
    Ok(app_n(
        head(&s, n),
        &[
            s.r#type().clone(),
            s.int_module_inst().clone(),
            le,
            lt,
            lawful,
            pre,
            ctx(m),
        ],
    ))
}

/// `mkIntModPreOrdThmPrefix declName` (private).
fn int_mod_pre_ord(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    let le = lm::get_le_inst(lin(m))?;
    let pre = lm::get_is_preorder_inst(lin(m))?;
    let oa = lm::get_ordered_add_inst(lin(m))?;
    Ok(app_n(
        head(&s, n),
        &[
            s.r#type().clone(),
            s.int_module_inst().clone(),
            le,
            pre,
            oa,
            ctx(m),
        ],
    ))
}

/// `mkIntModLawfulPreOrdThmPrefix declName` (private).
fn int_mod_lawful_pre_ord(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    let le = lm::get_le_inst(lin(m))?;
    let lt = lm::get_lt_inst(lin(m))?;
    let lawful = lm::get_lawful_order_lt_inst(lin(m))?;
    let pre = lm::get_is_preorder_inst(lin(m))?;
    let oa = lm::get_ordered_add_inst(lin(m))?;
    Ok(app_n(
        head(&s, n),
        &[
            s.r#type().clone(),
            s.int_module_inst().clone(),
            le,
            lt,
            lawful,
            pre,
            oa,
            ctx(m),
        ],
    ))
}

/// `mkIntModLinOrdThmPrefix declName` (private).
fn int_mod_lin_ord(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    let le = lm::get_le_inst(lin(m))?;
    let lt = lm::get_lt_inst(lin(m))?;
    let lawful = lm::get_lawful_order_lt_inst(lin(m))?;
    let lin_ord = lm::get_is_linear_order_inst(lin(m))?;
    let oa = lm::get_ordered_add_inst(lin(m))?;
    Ok(app_n(
        head(&s, n),
        &[
            s.r#type().clone(),
            s.int_module_inst().clone(),
            le,
            lt,
            lawful,
            lin_ord,
            oa,
            ctx(m),
        ],
    ))
}

/// `mkCommRingThmPrefix declName` (private).
fn comm_ring(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    let cr = lm::get_comm_ring_inst(lin(m))?;
    Ok(app_n(head(&s, n), &[s.r#type().clone(), cr, ring_ctx(m)]))
}

/// `mkCommRingNoNatDivThmPrefix declName` (private).
fn comm_ring_no_nat_div(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    let cr = lm::get_comm_ring_inst(lin(m))?;
    let i = lm::get_no_nat_div_inst(lin(m))?;
    Ok(app_n(
        head(&s, n),
        &[s.r#type().clone(), cr, i, ring_ctx(m)],
    ))
}

/// `mkCommRingLEThmPrefix declName` (private).
fn comm_ring_le(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    let cr = lm::get_comm_ring_inst(lin(m))?;
    let le = lm::get_le_inst(lin(m))?;
    Ok(app_n(
        head(&s, n),
        &[s.r#type().clone(), cr, le, ring_ctx(m)],
    ))
}

/// `mkCommRingLTThmPrefix declName` (private).
fn comm_ring_lt(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    let cr = lm::get_comm_ring_inst(lin(m))?;
    let lt = lm::get_lt_inst(lin(m))?;
    Ok(app_n(
        head(&s, n),
        &[s.r#type().clone(), cr, lt, ring_ctx(m)],
    ))
}

/// `mkCommRingPreOrdThmPrefix declName` (private).
fn comm_ring_pre_ord(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    let cr = lm::get_comm_ring_inst(lin(m))?;
    let le = lm::get_le_inst(lin(m))?;
    let lt = lm::get_lt_inst(lin(m))?;
    let pre = lm::get_is_preorder_inst(lin(m))?;
    let or = lm::get_ordered_ring_inst(lin(m))?;
    Ok(app_n(
        head(&s, n),
        &[s.r#type().clone(), cr, le, lt, pre, or, ring_ctx(m)],
    ))
}

/// `mkCommRingLawfulPreOrdThmPrefix declName` (private).
fn comm_ring_lawful_pre_ord(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    let cr = lm::get_comm_ring_inst(lin(m))?;
    let le = lm::get_le_inst(lin(m))?;
    let lt = lm::get_lt_inst(lin(m))?;
    let lawful = lm::get_lawful_order_lt_inst(lin(m))?;
    let pre = lm::get_is_preorder_inst(lin(m))?;
    let or = lm::get_ordered_ring_inst(lin(m))?;
    Ok(app_n(
        head(&s, n),
        &[s.r#type().clone(), cr, le, lt, lawful, pre, or, ring_ctx(m)],
    ))
}

/// `mkCommRingLinOrdThmPrefix declName` (private).
fn comm_ring_lin_ord(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    let cr = lm::get_comm_ring_inst(lin(m))?;
    let le = lm::get_le_inst(lin(m))?;
    let lt = lm::get_lt_inst(lin(m))?;
    let lawful = lm::get_lawful_order_lt_inst(lin(m))?;
    let lin_ord = lm::get_is_linear_order_inst(lin(m))?;
    let or = lm::get_ordered_ring_inst(lin(m))?;
    Ok(app_n(
        head(&s, n),
        &[
            s.r#type().clone(),
            cr,
            le,
            lt,
            lawful,
            lin_ord,
            or,
            ring_ctx(m),
        ],
    ))
}

/// `Option.get!` on a structure's instance (`none` cannot happen for the structures that reach
/// these proofs).
fn get_bang(o: &LOption<Expr>) -> Res<Expr> {
    match o.get() {
        Some(e) => Ok(e.clone()),
        None => crate::grind::handles::panic_m(
            "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
        ),
    }
}

/// `mkFieldChar0ThmPrefix declName` (private).
fn field_char0(m: &mut LinearProofM<'_>, n: &Name) -> Res<Expr> {
    let s = lm::get_struct(lin(m))?;
    let f = get_bang(s.field_inst_q())?;
    let ch = match s.char_inst_q().get() {
        Some(p) => p.fst().clone(),
        None => {
            return crate::grind::handles::panic_m(
                "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
            );
        }
    };
    Ok(app_n(head(&s, n), &[s.r#type().clone(), f, ch]))
}

/// `val ^ n` on `Int`.
fn int_pow(val: &Int, n: &Nat) -> Int {
    let mut r = Int::from_i64(1);
    let k = n.to_u64().unwrap_or(0);
    for _ in 0..k {
        r = r.mul(val);
    }
    r
}

/// `RingIneqCnstr.toExprProof c'`.
pub fn ring_ineq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c2: &RingIneqCnstr) -> Res<Expr> {
    let h = c2.h().clone();
    match h.view() {
        RingIneqCnstrProofView::Core { e, lhs, rhs } => {
            let (e, lhs, rhs) = (e.clone(), lhs.clone(), rhs.clone());
            let hp = if c2.strict() {
                comm_ring_lawful_pre_ord(m, CR_LT_NORM.get())?
            } else {
                comm_ring_pre_ord(m, CR_LE_NORM.get())?
            };
            let l = mk_ring_expr_decl(m, &lhs)?;
            let r = mk_ring_expr_decl(m, &rhs)?;
            let p = mk_ring_poly_decl(m, c2.p())?;
            let t = crate::grind::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
            Ok(app_n(
                hp,
                &[
                    l,
                    r,
                    p,
                    rfl_true(),
                    crate::meta::app_builder::exports::mk_of_eq_true_core_e(e, t),
                ],
            ))
        }
        RingIneqCnstrProofView::NotCore { e, lhs, rhs } => {
            let (e, lhs, rhs) = (e.clone(), lhs.clone(), rhs.clone());
            let hp = comm_ring_lin_ord(
                m,
                if c2.strict() {
                    CR_NOT_LE_NORM.get()
                } else {
                    CR_NOT_LT_NORM.get()
                },
            )?;
            let l = mk_ring_expr_decl(m, &lhs)?;
            let r = mk_ring_expr_decl(m, &rhs)?;
            let p = mk_ring_poly_decl(m, c2.p())?;
            let f = crate::grind::goal_types::mk_eq_false_proof(goal(m), e.clone())?;
            Ok(app_n(
                hp,
                &[
                    l,
                    r,
                    p,
                    rfl_true(),
                    crate::meta::app_builder::exports::mk_of_eq_false_core_e(e, f),
                ],
            ))
        }
        RingIneqCnstrProofView::CancelDen { c, val, x, n } => {
            let (c, val, x, n) = (c.clone(), val.clone(), x.clone(), n.clone());
            let hp = if c.strict() {
                comm_ring_lawful_pre_ord(m, CR_LT_MUL.get())?
            } else {
                comm_ring_pre_ord(m, CR_LE_MUL.get())?
            };
            let vn = int_pow(&val, &n);
            let p1 =
                slean_init::tactics::init::grind::ring::comm_solver::mul_const(&vn, c.p().clone());
            let p1 = mk_ring_poly_decl(m, &p1)?;
            let cp = mk_ring_poly_decl(m, c.p())?;
            let cproof = ring_ineq_cnstr_to_expr_proof(m, &c)?;
            let h = app_n(hp, &[cp, int_e(&vn), p1.clone(), rfl_true(), cproof]);
            let inv = field_char0(m, CR_INV_INT_EQ.get())?;
            let h_eq_one = app_n(inv, &[int_e(&val), rfl_true()]);
            let h2 = if c.strict() {
                comm_ring_lt(m, CR_LT_CANCEL_VAR.get())?
            } else {
                comm_ring_le(m, CR_LE_CANCEL_VAR.get())?
            };
            let xv = mk_ring_var_decl(m, &x)?;
            let pn = mk_ring_poly_decl(m, c2.p())?;
            Ok(app_n(
                h2,
                &[int_e(&val), xv, p1, pn, rfl_true(), h_eq_one, h],
            ))
        }
        _ => crate::grind::handles::panic_m(
            "PANIC at Lean.Meta.Grind.Arith.Linear.RingIneqCnstr.toExprProof: unreachable",
        ),
    }
}

/// `RingEqCnstr.toExprProof c'`.
pub fn ring_eq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c2: &RingEqCnstr) -> Res<Expr> {
    let h = c2.h().clone();
    match h.view() {
        RingEqCnstrProofView::Core { a, b, ra, rb } => {
            let (a, b, ra, rb) = (a.clone(), b.clone(), ra.clone(), rb.clone());
            let hp = comm_ring(m, CR_EQ_NORM.get())?;
            let l = mk_ring_expr_decl(m, &ra)?;
            let r = mk_ring_expr_decl(m, &rb)?;
            let p = mk_ring_poly_decl(m, c2.p())?;
            let pf = crate::grind::proof::mk_eq_proof(goal(m), a, b)?;
            Ok(app_n(hp, &[l, r, p, rfl_true(), pf]))
        }
        RingEqCnstrProofView::Symm { c } => {
            let c = c.clone();
            let h = ring_eq_cnstr_to_expr_proof(m, &c)?;
            let hp = comm_ring(m, CR_STEPWISE_INV.get())?;
            let cp = mk_ring_poly_decl(m, c.p())?;
            let p = mk_ring_poly_decl(m, c2.p())?;
            Ok(app_n(hp, &[cp, p, rfl_true(), h]))
        }
        RingEqCnstrProofView::CancelDen { c, val, x, n } => {
            let (c, val, x, n) = (c.clone(), val.clone(), x.clone(), n.clone());
            let hp = comm_ring(m, CR_STEPWISE_EQ_MUL.get())?;
            let vn = int_pow(&val, &n);
            let p1 =
                slean_init::tactics::init::grind::ring::comm_solver::mul_const(&vn, c.p().clone());
            let p1 = mk_ring_poly_decl(m, &p1)?;
            let cp = mk_ring_poly_decl(m, c.p())?;
            let cproof = ring_eq_cnstr_to_expr_proof(m, &c)?;
            let h = app_n(hp, &[cp, int_e(&vn), p1.clone(), rfl_true(), cproof]);
            let inv = field_char0(m, CR_INV_INT_EQ.get())?;
            let h_eq_one = app_n(inv, &[int_e(&val), rfl_true()]);
            let h2 = comm_ring(m, CR_EQ_CANCEL_VAR.get())?;
            let xv = mk_ring_var_decl(m, &x)?;
            let pn = mk_ring_poly_decl(m, c2.p())?;
            Ok(app_n(
                h2,
                &[int_e(&val), xv, p1, pn, rfl_true(), h_eq_one, h],
            ))
        }
        _ => crate::grind::handles::panic_m(
            "PANIC at Lean.Meta.Grind.Arith.Linear.RingEqCnstr.toExprProof: unreachable",
        ),
    }
}

/// `RingDiseqCnstr.toExprProof c'`.
pub fn ring_diseq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c2: &RingDiseqCnstr) -> Res<Expr> {
    let h = c2.h().clone();
    match h.view() {
        RingDiseqCnstrProofView::Core { a, b, ra, rb } => {
            let (a, b, ra, rb) = (a.clone(), b.clone(), ra.clone(), rb.clone());
            let hp = comm_ring(m, CR_DISEQ_NORM.get())?;
            let l = mk_ring_expr_decl(m, &ra)?;
            let r = mk_ring_expr_decl(m, &rb)?;
            let p = mk_ring_poly_decl(m, c2.p())?;
            let pf = crate::grind::diseq::mk_diseq_proof(goal(m), a, b)?;
            Ok(app_n(hp, &[l, r, p, rfl_true(), pf]))
        }
        RingDiseqCnstrProofView::CancelDen { c, val, x, n } => {
            let (c, val, x, n) = (c.clone(), val.clone(), x.clone(), n.clone());
            let hp = comm_ring_no_nat_div(m, CR_STEPWISE_DISEQ_MUL.get())?;
            let vn = int_pow(&val, &n);
            let p1 =
                slean_init::tactics::init::grind::ring::comm_solver::mul_const(&vn, c.p().clone());
            let p1 = mk_ring_poly_decl(m, &p1)?;
            let cp = mk_ring_poly_decl(m, c.p())?;
            let cproof = ring_diseq_cnstr_to_expr_proof(m, &c)?;
            let h = app_n(hp, &[cp, int_e(&vn), p1.clone(), rfl_true(), cproof]);
            let inv = field_char0(m, CR_INV_INT_EQ.get())?;
            let h_eq_one = app_n(inv, &[int_e(&val), rfl_true()]);
            let h2 = comm_ring(m, CR_DISEQ_CANCEL_VAR.get())?;
            let xv = mk_ring_var_decl(m, &x)?;
            let pn = mk_ring_poly_decl(m, c2.p())?;
            Ok(app_n(
                h2,
                &[int_e(&val), xv, p1, pn, rfl_true(), h_eq_one, h],
            ))
        }
        _ => crate::grind::handles::panic_m(
            "PANIC at Lean.Meta.Grind.Arith.Linear.RingDiseqCnstr.toExprProof: unreachable",
        ),
    }
}

/// `OfNatModuleM.run natStructId x` from `ProofM`.
fn run_of_nat<R>(
    m: &mut LinearProofM<'_>,
    id: &Nat,
    x: impl FnOnce(&mut OfNatModuleM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_obj::monad::MonadHandle;
    let c = NatCtx::mk(id.clone());
    let mut om = OfNatModuleM::new(&c, goal(m).reborrow());
    x(&mut om)
}

fn app_fn_arg(e: &Expr) -> (Expr, Expr) {
    // `e.appFn!.appArg!` and `e.appArg!`.
    match e.view() {
        lean_types::lean::expr::ExprView::App { r#fn, arg } => {
            let a = match r#fn.view() {
                lean_types::lean::expr::ExprView::App { arg: a, .. } => a.clone(),
                _ => crate::data::vocab::expr::app_arg_bang(
                    &crate::data::vocab::expr::app_fn_bang(e),
                ),
            };
            (a, arg.clone())
        }
        _ => {
            let a =
                crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(e));
            (a, crate::data::vocab::expr::app_arg_bang(e))
        }
    }
}

/// The `OfNatModule` relation proofs of `coreOfNat`/`notCoreOfNat` (an `of_lt`/`of_le`/…
/// application ending in the hypothesis proof `hp`).
fn of_nat_rel(
    m: &mut LinearProofM<'_>,
    id: &Nat,
    e: &Expr,
    strict: bool,
    negated: bool,
) -> Res<Expr> {
    let e = e.clone();
    run_of_nat(m, id, |om| {
        let (a, b) = app_fn_arg(&e);
        let ns = crate::grind::arith::linear::of_nat_module::get_nat_struct(om)?;
        let ab = crate::grind::arith::linear::of_nat_module::of_nat_module(om, a.clone())?;
        let bb = crate::grind::arith::linear::of_nat_module::of_nat_module(om, b.clone())?;
        let (a2, ha, b2, hb) = (
            ab.fst().clone(),
            ab.snd().clone(),
            bb.fst().clone(),
            bb.snd().clone(),
        );
        let u = List::from_vec(vec![ns.u().clone()]);
        let seven = |n: &Name| -> Res<Expr> {
            Ok(app_n(
                Expr::r#const(n.clone(), u.clone()),
                &[
                    ns.r#type().clone(),
                    ns.nat_module_inst().clone(),
                    get_bang(ns.le_inst_q())?,
                    get_bang(ns.lt_inst_q())?,
                    get_bang(ns.lawful_order_lt_inst_q())?,
                    get_bang(ns.is_preorder_inst_q())?,
                    get_bang(ns.ordered_add_inst_q())?,
                ],
            ))
        };
        let five = |n: &Name| -> Res<Expr> {
            Ok(app_n(
                Expr::r#const(n.clone(), u.clone()),
                &[
                    ns.r#type().clone(),
                    ns.nat_module_inst().clone(),
                    get_bang(ns.le_inst_q())?,
                    get_bang(ns.is_preorder_inst_q())?,
                    get_bang(ns.ordered_add_inst_q())?,
                ],
            ))
        };
        let h = match (negated, strict) {
            (false, true) => seven(OF_LT.get())?,
            (false, false) => five(OF_LE.get())?,
            (true, true) => five(OF_NOT_LE.get())?,
            (true, false) => seven(OF_NOT_LT.get())?,
        };
        let g = om.inner_mut();
        let hp = if negated {
            let f = crate::grind::goal_types::mk_eq_false_proof(g, e.clone())?;
            crate::meta::app_builder::exports::mk_of_eq_false_core_e(e.clone(), f)
        } else {
            let t = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
            crate::meta::app_builder::exports::mk_of_eq_true_core_e(e.clone(), t)
        };
        Ok(app_n(h, &[a, b, a2, b2, ha, hb, hp]))
    })
}

/// The `OfNatModule.of_eq` proof of `ofEqOfNat`/`coreOfNat` equalities.
fn of_nat_eq(m: &mut LinearProofM<'_>, id: &Nat, a: &Expr, b: &Expr) -> Res<Expr> {
    let (a, b) = (a.clone(), b.clone());
    run_of_nat(m, id, |om| {
        let ns = crate::grind::arith::linear::of_nat_module::get_nat_struct(om)?;
        let ab = crate::grind::arith::linear::of_nat_module::of_nat_module(om, a.clone())?;
        let bb = crate::grind::arith::linear::of_nat_module::of_nat_module(om, b.clone())?;
        let pf = crate::grind::proof::mk_eq_proof(om.inner_mut(), a.clone(), b.clone())?;
        Ok(app_n(
            Expr::r#const(OF_EQ.get().clone(), List::from_vec(vec![ns.u().clone()])),
            &[
                ns.r#type().clone(),
                ns.nat_module_inst().clone(),
                a,
                b,
                ab.fst().clone(),
                bb.fst().clone(),
                ab.snd().clone(),
                bb.snd().clone(),
                pf,
            ],
        ))
    })
}

fn zero_expr() -> LinExpr {
    LinExpr::zero()
}

/// `IneqCnstr.toExprProof c'`.
pub fn ineq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c2: &IneqCnstr) -> Res<Expr> {
    let obj = c2.obj().clone();
    caching(m, &obj, |m| ineq_core(m, c2))
}

fn le_or_lt_norm(m: &mut LinearProofM<'_>, strict: bool) -> Res<Expr> {
    if strict {
        int_mod_lawful_pre_ord(m, LT_NORM.get())
    } else {
        int_mod_pre_ord(m, LE_NORM.get())
    }
}

fn ineq_core(m: &mut LinearProofM<'_>, c2: &IneqCnstr) -> Res<Expr> {
    let h = c2.h().clone();
    match h.view() {
        IneqCnstrProofView::Core { e, lhs, rhs } => {
            let (e, lhs, rhs) = (e.clone(), lhs.clone(), rhs.clone());
            let hp = le_or_lt_norm(m, c2.strict())?;
            let l = mk_expr_decl(m, &lhs)?;
            let r = mk_expr_decl(m, &rhs)?;
            let p = mk_poly_decl(m, c2.p())?;
            let t = crate::grind::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
            Ok(app_n(
                hp,
                &[
                    l,
                    r,
                    p,
                    rfl_true(),
                    crate::meta::app_builder::exports::mk_of_eq_true_core_e(e, t),
                ],
            ))
        }
        IneqCnstrProofView::NotCore { e, lhs, rhs } => {
            let (e, lhs, rhs) = (e.clone(), lhs.clone(), rhs.clone());
            let hp = int_mod_lin_ord(
                m,
                if c2.strict() {
                    NOT_LE_NORM.get()
                } else {
                    NOT_LT_NORM.get()
                },
            )?;
            let l = mk_expr_decl(m, &lhs)?;
            let r = mk_expr_decl(m, &rhs)?;
            let p = mk_poly_decl(m, c2.p())?;
            let f = crate::grind::goal_types::mk_eq_false_proof(goal(m), e.clone())?;
            Ok(app_n(
                hp,
                &[
                    l,
                    r,
                    p,
                    rfl_true(),
                    crate::meta::app_builder::exports::mk_of_eq_false_core_e(e, f),
                ],
            ))
        }
        IneqCnstrProofView::Ring { c, lhs } => {
            let (c, lhs) = (c.clone(), lhs.clone());
            let h = ring_ineq_cnstr_to_expr_proof(m, &c)?;
            let h2 = if c2.strict() {
                comm_ring_lt(m, CR_LT_INT_MODULE.get())?
            } else {
                comm_ring_le(m, CR_LE_INT_MODULE.get())?
            };
            let cp = mk_ring_poly_decl(m, c.p())?;
            let h2 = app_n(h2, &[cp, h]);
            let hp = le_or_lt_norm(m, c2.strict())?;
            let l = mk_expr_decl(m, &lhs)?;
            let z = mk_expr_decl(m, &zero_expr())?;
            let p = mk_poly_decl(m, c2.p())?;
            Ok(app_n(hp, &[l, z, p, rfl_true(), h2]))
        }
        IneqCnstrProofView::CoreOfNat {
            e,
            nat_struct_id,
            lhs,
            rhs,
        } => {
            let (e, id, lhs, rhs) = (e.clone(), nat_struct_id.clone(), lhs.clone(), rhs.clone());
            let h2 = of_nat_rel(m, &id, &e, c2.strict(), false)?;
            let hp = le_or_lt_norm(m, c2.strict())?;
            let l = mk_expr_decl(m, &lhs)?;
            let r = mk_expr_decl(m, &rhs)?;
            let p = mk_poly_decl(m, c2.p())?;
            Ok(app_n(hp, &[l, r, p, rfl_true(), h2]))
        }
        IneqCnstrProofView::NotCoreOfNat {
            e,
            nat_struct_id,
            lhs,
            rhs,
        } => {
            let (e, id, lhs, rhs) = (e.clone(), nat_struct_id.clone(), lhs.clone(), rhs.clone());
            let h2 = of_nat_rel(m, &id, &e, c2.strict(), true)?;
            let hp = int_mod_lin_ord(
                m,
                if c2.strict() {
                    NOT_LE_NORM.get()
                } else {
                    NOT_LT_NORM.get()
                },
            )?;
            let l = mk_expr_decl(m, &lhs)?;
            let r = mk_expr_decl(m, &rhs)?;
            let p = mk_poly_decl(m, c2.p())?;
            Ok(app_n(hp, &[l, r, p, rfl_true(), h2]))
        }
        IneqCnstrProofView::Combine { c1, c2: c3 } => {
            let (c1, c3) = (c1.clone(), c3.clone());
            let (name, lawful, a, b) = match (c1.strict(), c3.strict()) {
                (true, true) => (LT_LT_COMBINE.get(), true, c1, c3),
                (true, false) => (LE_LT_COMBINE.get(), true, c3, c1),
                (false, true) => (LE_LT_COMBINE.get(), true, c1, c3),
                (false, false) => (LE_LE_COMBINE.get(), false, c1, c3),
            };
            let pre = if lawful {
                int_mod_lawful_pre_ord(m, name)?
            } else {
                int_mod_pre_ord(m, name)?
            };
            let pa = mk_poly_decl(m, a.p())?;
            let pb = mk_poly_decl(m, b.p())?;
            let p = mk_poly_decl(m, c2.p())?;
            let ha = ineq_cnstr_to_expr_proof(m, &a)?;
            let hb = ineq_cnstr_to_expr_proof(m, &b)?;
            Ok(app_n(pre, &[pa, pb, p, rfl_true(), ha, hb]))
        }
        IneqCnstrProofView::OneGtZero => {
            let s = lm::get_struct(lin(m))?;
            let ri = lm::get_ring_inst(lin(m))?;
            let le = lm::get_le_inst(lin(m))?;
            let lt = lm::get_lt_inst(lin(m))?;
            let lawful = lm::get_lawful_order_lt_inst(lin(m))?;
            let pre = lm::get_is_preorder_inst(lin(m))?;
            let or = lm::get_ordered_ring_inst(lin(m))?;
            let h = app_n(
                head(&s, ZERO_LT_ONE.get()),
                &[s.r#type().clone(), ri, le, lt, lawful, pre, or, ctx(m)],
            );
            let p = mk_poly_decl(m, c2.p())?;
            let one = lm::get_one(lin(m))?;
            let refl =
                crate::grind::meta_calls::mk_eq_refl(crate::grind::handles::meta(goal(m)), one)?;
            Ok(app_n(h, &[p, rfl_true(), refl]))
        }
        IneqCnstrProofView::OfEq { a, b, la, lb } => {
            let (a, b, la, lb) = (a.clone(), b.clone(), la.clone(), lb.clone());
            let hp = int_mod_pre_ord(m, LE_OF_EQ.get())?;
            let l = mk_expr_decl(m, &la)?;
            let r = mk_expr_decl(m, &lb)?;
            let p = mk_poly_decl(m, c2.p())?;
            let pf = crate::grind::proof::mk_eq_proof(goal(m), a, b)?;
            Ok(app_n(hp, &[l, r, p, rfl_true(), pf]))
        }
        IneqCnstrProofView::OfEqOfNat {
            a,
            b,
            nat_struct_id,
            la,
            lb,
        } => {
            let (a, b, id, la, lb) = (
                a.clone(),
                b.clone(),
                nat_struct_id.clone(),
                la.clone(),
                lb.clone(),
            );
            let h2 = of_nat_eq(m, &id, &a, &b)?;
            let hp = int_mod_pre_ord(m, LE_OF_EQ.get())?;
            let l = mk_expr_decl(m, &la)?;
            let r = mk_expr_decl(m, &lb)?;
            let p = mk_poly_decl(m, c2.p())?;
            Ok(app_n(hp, &[l, r, p, rfl_true(), h2]))
        }
        IneqCnstrProofView::RingEq { c, lhs } => {
            let (c, lhs) = (c.clone(), lhs.clone());
            let h2 = ring_eq_cnstr_to_expr_proof(m, &c)?;
            let pre = comm_ring(m, CR_EQ_INT_MODULE.get())?;
            let cp = mk_ring_poly_decl(m, c.p())?;
            let h2 = app_n(pre, &[cp, h2]);
            let hp = int_mod_pre_ord(m, LE_OF_EQ.get())?;
            let l = mk_expr_decl(m, &lhs)?;
            let z = mk_expr_decl(m, &zero_expr())?;
            let p = mk_poly_decl(m, c2.p())?;
            Ok(app_n(hp, &[l, z, p, rfl_true(), h2]))
        }
        IneqCnstrProofView::Dec { h } => Ok(Expr::fvar(h.clone())),
        IneqCnstrProofView::OfDiseqSplit { c1, dec_var, h, .. } => {
            let (c1, fvar_id, h) = (c1.clone(), dec_var.clone(), h.clone());
            let h_false = unsat_proof_to_expr_proof_core(m, &h)?;
            let s = lm::get_struct(lin(m))?;
            let Some(lt) = s.lt_fn_q().get().cloned() else {
                return crate::grind::handles::throw_error(
                    goal(m),
                    m!("`grind linarith` internal error, structure is not an ordered module"),
                );
            };
            let d = crate::grind::arith::linear::var::poly_denote_expr(lin(m), c1.p())?;
            let z = lm::get_zero(lin(m))?;
            let body = slean_leanobj::abstract_::abstract_(
                &h_false,
                &lean_obj::LArray::from_vec(vec![Expr::fvar(fvar_id)]),
            );
            let h_not = Expr::lam(
                H.get().clone(),
                app_n(lt, &[d, z]),
                body,
                BinderInfo::Default,
            );
            let hp = int_mod_lin_ord(m, DISEQ_SPLIT_RESOLVE.get())?;
            let p1 = mk_poly_decl(m, c1.p())?;
            let p = mk_poly_decl(m, c2.p())?;
            let h1 = diseq_cnstr_to_expr_proof(m, &c1)?;
            Ok(app_n(hp, &[p1, p, rfl_true(), h1, h_not]))
        }
        _ => crate::grind::handles::throw_error(goal(m), m!("NIY")),
    }
}

/// `DiseqCnstr.toExprProof c'`.
pub fn diseq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c2: &DiseqCnstr) -> Res<Expr> {
    let obj = c2.obj().clone();
    caching(m, &obj, |m| diseq_core(m, c2))
}

fn diseq_core(m: &mut LinearProofM<'_>, c2: &DiseqCnstr) -> Res<Expr> {
    let h = c2.h().clone();
    match h.view() {
        DiseqCnstrProofView::Core { a, b, lhs, rhs } => {
            let (a, b, lhs, rhs) = (a.clone(), b.clone(), lhs.clone(), rhs.clone());
            let hp = int_mod(m, DISEQ_NORM.get())?;
            let l = mk_expr_decl(m, &lhs)?;
            let r = mk_expr_decl(m, &rhs)?;
            let p = mk_poly_decl(m, c2.p())?;
            let pf = crate::grind::diseq::mk_diseq_proof(goal(m), a, b)?;
            Ok(app_n(hp, &[l, r, p, rfl_true(), pf]))
        }
        DiseqCnstrProofView::Ring { c, lhs } => {
            let (c, lhs) = (c.clone(), lhs.clone());
            let h2 = ring_diseq_cnstr_to_expr_proof(m, &c)?;
            let pre = comm_ring(m, CR_DISEQ_INT_MODULE.get())?;
            let cp = mk_ring_poly_decl(m, c.p())?;
            let h2 = app_n(pre, &[cp, h2]);
            let hp = int_mod(m, DISEQ_NORM.get())?;
            let l = mk_expr_decl(m, &lhs)?;
            let z = mk_expr_decl(m, &zero_expr())?;
            let p = mk_poly_decl(m, c2.p())?;
            Ok(app_n(hp, &[l, z, p, rfl_true(), h2]))
        }
        DiseqCnstrProofView::CoreOfNat {
            a,
            b,
            nat_struct_id,
            lhs,
            rhs,
        } => {
            let (a, b, id, lhs, rhs) = (
                a.clone(),
                b.clone(),
                nat_struct_id.clone(),
                lhs.clone(),
                rhs.clone(),
            );
            let h = run_of_nat(m, &id, |om| {
                let ns = crate::grind::arith::linear::of_nat_module::get_nat_struct(om)?;
                let ab = crate::grind::arith::linear::of_nat_module::of_nat_module(om, a.clone())?;
                let bb = crate::grind::arith::linear::of_nat_module::of_nat_module(om, b.clone())?;
                let pf = crate::grind::diseq::mk_diseq_proof(om.inner_mut(), a.clone(), b.clone())?;
                Ok(app_n(
                    Expr::r#const(OF_DISEQ.get().clone(), List::from_vec(vec![ns.u().clone()])),
                    &[
                        ns.r#type().clone(),
                        ns.nat_module_inst().clone(),
                        get_bang(ns.add_right_cancel_inst_q())?,
                        a.clone(),
                        b.clone(),
                        ab.fst().clone(),
                        bb.fst().clone(),
                        ab.snd().clone(),
                        bb.snd().clone(),
                        pf,
                    ],
                ))
            })?;
            let hp = int_mod(m, DISEQ_NORM.get())?;
            let l = mk_expr_decl(m, &lhs)?;
            let r = mk_expr_decl(m, &rhs)?;
            let p = mk_poly_decl(m, c2.p())?;
            Ok(app_n(hp, &[l, r, p, rfl_true(), h]))
        }
        DiseqCnstrProofView::Neg { c } => {
            let c = c.clone();
            let hp = int_mod(m, DISEQ_NEG.get())?;
            let cp = mk_poly_decl(m, c.p())?;
            let p = mk_poly_decl(m, c2.p())?;
            let h = diseq_cnstr_to_expr_proof(m, &c)?;
            Ok(app_n(hp, &[cp, p, rfl_true(), h]))
        }
        DiseqCnstrProofView::Subst { k1, k2, c1, c2: c3 } => {
            let (k1, k2, c1, c3) = (k1.clone(), k2.clone(), c1.clone(), c3.clone());
            let hp = int_mod_no_nat_div(m, EQ_DISEQ_SUBST.get())?;
            let p1 = mk_poly_decl(m, c1.p())?;
            let p2 = mk_poly_decl(m, c3.p())?;
            let p = mk_poly_decl(m, c2.p())?;
            let h1 = eq_cnstr_to_expr_proof(m, &c1)?;
            let h2 = diseq_cnstr_to_expr_proof(m, &c3)?;
            Ok(app_n(
                hp,
                &[int_e(&k1), int_e(&k2), p1, p2, p, rfl_true(), h1, h2],
            ))
        }
        DiseqCnstrProofView::Subst1 { k, c1, c2: c3 } => {
            let (k, c1, c3) = (k.clone(), c1.clone(), c3.clone());
            let hp = int_mod(m, EQ_DISEQ_SUBST1.get())?;
            let p1 = mk_poly_decl(m, c1.p())?;
            let p2 = mk_poly_decl(m, c3.p())?;
            let p = mk_poly_decl(m, c2.p())?;
            let h1 = eq_cnstr_to_expr_proof(m, &c1)?;
            let h2 = diseq_cnstr_to_expr_proof(m, &c3)?;
            Ok(app_n(hp, &[int_e(&k), p1, p2, p, rfl_true(), h1, h2]))
        }
        _ => crate::grind::handles::throw_error(goal(m), m!("not implemented yet")),
    }
}

/// `EqCnstr.toExprProof c'`.
pub fn eq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c2: &EqCnstr) -> Res<Expr> {
    let obj = c2.obj().clone();
    caching(m, &obj, |m| eq_core(m, c2))
}

fn eq_core(m: &mut LinearProofM<'_>, c2: &EqCnstr) -> Res<Expr> {
    let h = c2.h().clone();
    match h.view() {
        EqCnstrProofView::Core { a, b, lhs, rhs } => {
            let (a, b, lhs, rhs) = (a.clone(), b.clone(), lhs.clone(), rhs.clone());
            let hp = int_mod(m, EQ_NORM.get())?;
            let l = mk_expr_decl(m, &lhs)?;
            let r = mk_expr_decl(m, &rhs)?;
            let p = mk_poly_decl(m, c2.p())?;
            let pf = crate::grind::proof::mk_eq_proof(goal(m), a, b)?;
            Ok(app_n(hp, &[l, r, p, rfl_true(), pf]))
        }
        EqCnstrProofView::CoreCommRing { .. } => {
            crate::grind::handles::throw_error(goal(m), m!("not implemented yet"))
        }
        EqCnstrProofView::CoreOfNat {
            a,
            b,
            nat_struct_id,
            lhs,
            rhs,
        } => {
            let (a, b, id, lhs, rhs) = (
                a.clone(),
                b.clone(),
                nat_struct_id.clone(),
                lhs.clone(),
                rhs.clone(),
            );
            let h2 = of_nat_eq(m, &id, &a, &b)?;
            let hp = int_mod(m, EQ_NORM.get())?;
            let l = mk_expr_decl(m, &lhs)?;
            let r = mk_expr_decl(m, &rhs)?;
            let p = mk_poly_decl(m, c2.p())?;
            Ok(app_n(hp, &[l, r, p, rfl_true(), h2]))
        }
        EqCnstrProofView::Neg { c } => {
            let c = c.clone();
            let hp = int_mod(m, EQ_NEG.get())?;
            let cp = mk_poly_decl(m, c.p())?;
            let p = mk_poly_decl(m, c2.p())?;
            let h = eq_cnstr_to_expr_proof(m, &c)?;
            Ok(app_n(hp, &[cp, p, rfl_true(), h]))
        }
        EqCnstrProofView::Coeff { k, c } => {
            let (k, c) = (k.clone(), c.clone());
            let hp = int_mod_no_nat_div(m, EQ_COEFF.get())?;
            let cp = mk_poly_decl(m, c.p())?;
            let p = mk_poly_decl(m, c2.p())?;
            let h = eq_cnstr_to_expr_proof(m, &c)?;
            Ok(app_n(hp, &[cp, p, nat_e(&k), rfl_true(), h]))
        }
        EqCnstrProofView::Subst { x, c1, c2: c3 } => {
            let (x, c1, c3) = (x.clone(), c1.clone(), c3.clone());
            let hp = int_mod(m, EQ_EQ_SUBST.get())?;
            let xv = mk_var_decl(m, &x)?;
            let p1 = mk_poly_decl(m, c1.p())?;
            let p2 = mk_poly_decl(m, c3.p())?;
            let p = mk_poly_decl(m, c2.p())?;
            let h1 = eq_cnstr_to_expr_proof(m, &c1)?;
            let h2 = eq_cnstr_to_expr_proof(m, &c3)?;
            Ok(app_n(hp, &[xv, p1, p2, p, rfl_true(), h1, h2]))
        }
        _ => crate::grind::handles::panic_m(
            "PANIC at Lean.Meta.Grind.Arith.Linear.EqCnstr.toExprProof: unreachable",
        ),
    }
}

/// `UnsatProof.toExprProofCore h`.
pub fn unsat_proof_to_expr_proof_core(m: &mut LinearProofM<'_>, h: &UnsatProof) -> Res<Expr> {
    match h.view() {
        UnsatProofView::Lt { c } => {
            let c = c.clone();
            let pre = int_mod_pre(m, LT_UNSAT.get())?;
            let p = ineq_cnstr_to_expr_proof(m, &c)?;
            Ok(Expr::app(pre, p))
        }
        UnsatProofView::Diseq { c } => {
            let c = c.clone();
            let pre = int_mod(m, DISEQ_UNSAT.get())?;
            let p = diseq_cnstr_to_expr_proof(m, &c)?;
            Ok(Expr::app(pre, p))
        }
        _ => crate::grind::handles::panic_m(
            "PANIC at Lean.Meta.Grind.Arith.Linear.UnsatProof.toExprProofCore: unreachable",
        ),
    }
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `IneqCnstr.toExprProof`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.IneqCnstr.toExprProof", boxed)]
pub fn entry_ineq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c: IneqCnstr) -> Res<Expr> {
    ineq_cnstr_to_expr_proof(m, &c)
}

/// `DiseqCnstr.toExprProof`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.DiseqCnstr.toExprProof", boxed)]
pub fn entry_diseq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c: DiseqCnstr) -> Res<Expr> {
    diseq_cnstr_to_expr_proof(m, &c)
}

/// `EqCnstr.toExprProof`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.EqCnstr.toExprProof", boxed)]
pub fn entry_eq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c: EqCnstr) -> Res<Expr> {
    eq_cnstr_to_expr_proof(m, &c)
}

/// `UnsatProof.toExprProofCore`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.UnsatProof.toExprProofCore", boxed)]
pub fn entry_unsat_proof_to_expr_proof_core(m: &mut LinearProofM<'_>, h: UnsatProof) -> Res<Expr> {
    unsat_proof_to_expr_proof_core(m, &h)
}

/// `RingIneqCnstr.toExprProof`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.RingIneqCnstr.toExprProof", boxed)]
pub fn entry_ring_ineq_cnstr_to_expr_proof(
    m: &mut LinearProofM<'_>,
    c: RingIneqCnstr,
) -> Res<Expr> {
    ring_ineq_cnstr_to_expr_proof(m, &c)
}

/// `RingEqCnstr.toExprProof`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.RingEqCnstr.toExprProof", boxed)]
pub fn entry_ring_eq_cnstr_to_expr_proof(m: &mut LinearProofM<'_>, c: RingEqCnstr) -> Res<Expr> {
    ring_eq_cnstr_to_expr_proof(m, &c)
}

/// `RingDiseqCnstr.toExprProof`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.RingDiseqCnstr.toExprProof", boxed)]
pub fn entry_ring_diseq_cnstr_to_expr_proof(
    m: &mut LinearProofM<'_>,
    c: RingDiseqCnstr,
) -> Res<Expr> {
    ring_diseq_cnstr_to_expr_proof(m, &c)
}

// ---------------------------------------------------------------------------------------------
// The proof context (`mkContext`, `mkRingContext`, `withProofContext`), `UnsatProof.toExprProof`,
// `setInconsistent`, `propagateImpEq` and the decision-variable collection (`collectDecVars`).
// ---------------------------------------------------------------------------------------------

name! {
    RARRAY = "Lean.RArray",
    LIN_EXPR = "Lean.Grind.Linarith.Expr",
    LIN_POLY = "Lean.Grind.Linarith.Poly",
    CR_EXPR = "Lean.Grind.CommRing.Expr",
    CR_POLY = "Lean.Grind.CommRing.Poly",
    N_E = "e",
    N_P = "p",
    N_RE = "re",
    N_RP = "rp",
    N_CTX = "ctx",
    N_RCTX = "rctx",
    IMP_EQ = "Lean.Grind.Linarith.imp_eq",
}

type FoundVars = crate::grind::var_rename::FoundVars;

fn cnst0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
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

/// `collectMapVars m collectVars s`: the variables a map's keys mention.
pub(crate) fn collect_map_vars(
    map: &lean_obj::Obj,
    s: FoundVars,
    collect: impl Fn(&lean_obj::Obj, FoundVars) -> FoundVars,
) -> FoundVars {
    slean_rt::containers::hash_map::raw::fold(map, s, |s, k, _| collect(k, s))
}

/// `vars'.map fun x => vars[x]!`.
pub(crate) fn vars_at(
    all: &lean_types::lean::data::persistent_array::PersistentArray<Expr>,
    xs: &lean_obj::LArray<Nat>,
) -> Res<lean_obj::LArray<Expr>> {
    use slean_rt::containers::PersistentArrayExt;
    let mut out = Vec::with_capacity(xs.len());
    for x in xs.iter() {
        match x.to_small().and_then(|i| all.get(i)) {
            Some(e) => out.push(e.clone()),
            None => {
                return crate::grind::handles::panic_m("Error: index out of bounds");
            }
        }
    }
    Ok(lean_obj::LArray::from_vec(out))
}

fn proof_state(
    m: &mut LinearProofM<'_>,
) -> lean_types::lean::meta::tactic::grind::arith::linear::proof::State {
    m.inner().with_state(|s| s.clone())
}

/// `mkContext h` (private): the linear polynomials and expressions declared as `let`s over `h`,
/// their variables renamed densely, and the variable context bound when used.
fn mk_context(m: &mut LinearProofM<'_>, h: Expr) -> Res<Expr> {
    use crate::grind::arith::linear::var_rename as vr;
    use crate::grind::var_rename::{collect_var, found_vars_to_array, mk_var_rename};
    use lean_types::init::grind::ordered::linarith::Poly as LinPoly;
    use slean_rt::containers::HashSetExt;
    let st = proof_state(m);
    let var_decls = st.var_decls().obj().clone();
    let poly_decls = st.poly_decls().obj().clone();
    let expr_decls = st.expr_decls().obj().clone();
    let used = collect_map_vars(&var_decls, FoundVars::empty(), |k, s| {
        collect_var(Nat::cast_ref(k).clone(), s)
    });
    let used = collect_map_vars(&poly_decls, used, |k, s| {
        vr::poly_collect_vars(LinPoly::cast_ref(k).clone(), s)
    });
    let used = collect_map_vars(&expr_decls, used, |k, s| {
        vr::expr_collect_vars(LinExpr::cast_ref(k).clone(), s)
    });
    let vars2 = found_vars_to_array(&used);
    let var_rename = mk_var_rename(&vars2);
    let s = lm::get_struct(lin(m))?;
    let all = lean_types::lean::data::persistent_array::PersistentArray::<Expr>::cast_ref(s.vars())
        .clone();
    let vars = vars_at(&all, &vars2)?;
    let vd = HashMap::<Nat, Expr>::cast_ref(&var_decls);
    let default = crate::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .default()
        .clone();
    let var_fvars: lean_obj::LArray<Expr> = vars2
        .iter()
        .map(|x| vd.get(x).cloned().unwrap_or_else(|| default.clone()))
        .collect();
    let var_ids: lean_obj::LArray<Expr> = (0..vars2.len()).map(|i| nat_e(&Nat::small(i))).collect();
    let h = crate::data::vocab::expr2::replace_fvars(&h, &var_fvars, &var_ids);
    let r = var_rename.clone();
    let h = mk_let_of_map(&expr_decls, h, N_E.get(), &cnst0(LIN_EXPR.get()), |e| {
        crate::grind::arith::linear::to_expr::of_lin_expr(vr::expr_rename_vars(
            LinExpr::cast_ref(e).clone(),
            &r,
        ))
    });
    let h = mk_let_of_map(&poly_decls, h, N_P.get(), &cnst0(LIN_POLY.get()), |p| {
        crate::grind::arith::linear::to_expr::of_poly(vr::poly_rename_vars(
            LinPoly::cast_ref(p).clone(),
            &r,
        ))
    });
    let c = ctx(m);
    let h = slean_leanobj::abstract_::abstract_(&h, &lean_obj::LArray::from_vec(vec![c]));
    if h.loose_bvar_range() > 0 {
        let s = lm::get_struct(lin(m))?;
        let ctx_type = Expr::app(
            Expr::r#const(RARRAY.get().clone(), List::from_vec(vec![s.u().clone()])),
            s.r#type().clone(),
        );
        let ctx_val = to_context_expr(lin(m), &vars)?;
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

/// `mkRingContext h` (private): the commutative-ring declarations as `let`s, as `mkContext`.
fn mk_ring_context(m: &mut LinearProofM<'_>, h: Expr) -> Res<Expr> {
    use crate::grind::var_rename::{collect_var, found_vars_to_array, mk_var_rename, rename};
    use crate::sym::arith::var_rename as svr;
    use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, Poly as RingPoly};
    use slean_rt::containers::HashSetExt;
    if !lm::is_comm_ring(lin(m))? {
        return Ok(h);
    }
    let s = lm::get_struct(lin(m))?;
    let Some(ring_id) = s.ring_id_q().get().cloned() else {
        return crate::grind::arith::linear::linear_m::entry_throw_not_comm_ring(lin(m)).map(|_| h);
    };
    let rctx = lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context::mk(
        ring_id, false,
    );
    let all = {
        use lean_obj::monad::MonadHandle;
        let mut rm = lean_obj::monad::ReaderLayer::new(&rctx, goal(m).reborrow());
        let st = crate::grind::arith::comm_ring::ring_m::get_comm_ring_state(&mut rm)?;
        lean_types::lean::data::persistent_array::PersistentArray::<Expr>::cast_ref(
            crate::grind::arith::comm_ring::types::comm_ring_state_vars(&st),
        )
        .clone()
    };
    let st = proof_state(m);
    let ring_var_decls = st.ring_var_decls().obj().clone();
    let ring_poly_decls = st.ring_poly_decls().obj().clone();
    let ring_expr_decls = st.ring_expr_decls().obj().clone();
    let used = collect_map_vars(&ring_poly_decls, FoundVars::empty(), |k, s| {
        svr::poly_collect_vars(RingPoly::cast_ref(k), s)
    });
    let used = collect_map_vars(&ring_expr_decls, used, |k, s| {
        svr::expr_collect_vars(RingExpr::cast_ref(k), s)
    });
    let used = collect_map_vars(&ring_var_decls, used, |k, s| {
        collect_var(Nat::cast_ref(k).clone(), s)
    });
    let vars2 = found_vars_to_array(&used);
    let var_rename = mk_var_rename(&vars2);
    let vars = vars_at(&all, &vars2)?;
    let r = var_rename.clone();
    let h = mk_let_of_map(
        &ring_expr_decls,
        h,
        N_RE.get(),
        &cnst0(CR_EXPR.get()),
        |e| {
            crate::sym::arith::to_expr::of_ring_expr(svr::expr_rename_vars(
                RingExpr::cast_ref(e),
                &r,
            ))
        },
    );
    let h = mk_let_of_map(
        &ring_poly_decls,
        h,
        N_RP.get(),
        &cnst0(CR_POLY.get()),
        |p| crate::sym::arith::to_expr::of_poly(svr::poly_rename_vars(RingPoly::cast_ref(p), &r)),
    );
    let entries: Vec<(Nat, Expr)> =
        slean_rt::containers::hash_map::raw::fold(&ring_var_decls, Vec::new(), |mut v, k, x| {
            v.push((Nat::cast_ref(k).clone(), Expr::cast_ref(x).clone()));
            v
        });
    let var_fvars: lean_obj::LArray<Expr> = entries.iter().map(|(_, x)| x.clone()).collect();
    let var_ids: lean_obj::LArray<Expr> = entries
        .iter()
        .map(|(v, _)| nat_e(&rename(&var_rename, v)))
        .collect();
    let h = crate::data::vocab::expr2::replace_fvars(&h, &var_fvars, &var_ids);
    let rc = ring_ctx(m);
    let h = slean_leanobj::abstract_::abstract_(&h, &lean_obj::LArray::from_vec(vec![rc]));
    if h.loose_bvar_range() > 0 {
        let ctx_type = Expr::app(
            Expr::r#const(RARRAY.get().clone(), List::from_vec(vec![s.u().clone()])),
            s.r#type().clone(),
        );
        let ctx_val = to_context_expr(lin(m), &vars)?;
        Ok(Expr::let_e(
            N_RCTX.get().clone(),
            ctx_type,
            ctx_val,
            h,
            false,
        ))
    } else {
        Ok(h)
    }
}

/// `withProofContext x` (private): `x` in a fresh `ProofM`, its declarations then bound by
/// `mkRingContext` and `mkContext`.
pub fn with_proof_context(
    m: &mut LinearM<'_>,
    x: impl FnOnce(&mut LinearProofM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    use lean_obj::monad::{MonadHandle, ReaderLayer, StateLayer};
    use lean_types::lean::meta::tactic::grind::arith::linear::proof::{
        Context as PCtx, State as PState,
    };
    let meta = crate::grind::handles::meta(m.inner_mut());
    let c = Expr::fvar(crate::meta::basic::MetaOps::mk_fresh_fvar_id(meta));
    let meta = crate::grind::handles::meta(m.inner_mut());
    let rc = Expr::fvar(crate::meta::basic::MetaOps::mk_fresh_fvar_id(meta));
    let pctx = PCtx::mk(c, rc);
    let e8 = || slean_rt::containers::hash_map::raw::empty(8);
    let init = PState::mk(
        HashMap::from_obj(e8()),
        HashMap::from_obj(e8()),
        HashMap::from_obj(e8()),
        HashMap::from_obj(e8()),
        HashMap::from_obj(e8()),
        HashMap::from_obj(e8()),
        HashMap::from_obj(e8()),
    );
    let (r, _) = StateLayer::run(init, m.reborrow(), |sl| {
        let mut pm = ReaderLayer::new(&pctx, sl.reborrow());
        let h = x(&mut pm)?;
        let h = mk_ring_context(&mut pm, h)?;
        mk_context(&mut pm, h)
    });
    r
}

/// `UnsatProof.toExprProof h`: the proof of `False` for the unsatisfiability witness `h`.
pub fn unsat_proof_to_expr_proof(m: &mut LinearM<'_>, h: UnsatProof) -> Res<Expr> {
    with_proof_context(m, |pm| unsat_proof_to_expr_proof_core(pm, &h))
}

/// `setInconsistent h`: the conflict recorded while case splits are active, else the goal closed.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.setInconsistent", boxed)]
pub fn set_inconsistent(m: &mut LinearM<'_>, h: UnsatProof) -> Res<()> {
    if lm::get_struct(m)?.case_splits() {
        lm::modify_struct_with(m, move |s| s.with_conflict_q(LOption::some(h)));
        Ok(())
    } else {
        let p = unsat_proof_to_expr_proof(m, h)?;
        crate::grind::types_misc::close_goal(m.inner_mut(), p)
    }
}

/// `propagateImpEq c`: `x - y = 0` turned into the equality `a = b` of the variables' terms.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.propagateImpEq", boxed)]
pub fn propagate_imp_eq(m: &mut LinearM<'_>, c: EqCnstr) -> Res<()> {
    use lean_types::init::grind::ordered::linarith::PolyView;
    let p = c.p().clone();
    let (x, y) = match p.view() {
        PolyView::Add { k, v, p: rest } if *k == Int::from_i64(1) => match rest.view() {
            PolyView::Add {
                k: k2,
                v: v2,
                p: tail,
            } if *k2 == Int::from_i64(-1) && matches!(tail.view(), PolyView::Nil) => {
                (v.clone(), v2.clone())
            }
            _ => {
                return crate::grind::handles::panic_m(
                    "PANIC at Lean.Meta.Grind.Arith.Linear.propagateImpEq: unreachable code has been reached",
                );
            }
        },
        _ => {
            return crate::grind::handles::panic_m(
                "PANIC at Lean.Meta.Grind.Arith.Linear.propagateImpEq: unreachable code has been reached",
            );
        }
    };
    let a = lm::get_var(m, &x)?;
    let b = lm::get_var(m, &y)?;
    let cc = c.clone();
    let h = with_proof_context(m, move |pm| {
        let h = int_mod(pm, IMP_EQ.get())?;
        let pd = mk_poly_decl(pm, cc.p())?;
        let xd = mk_var_decl(pm, &x)?;
        let yd = mk_var_decl(pm, &y)?;
        let hc = eq_cnstr_to_expr_proof(pm, &cc)?;
        Ok(app_n(h, &[pd, xd, yd, rfl_true(), hc]))
    })?;
    let eq = crate::grind::meta_calls::mk_eq(
        crate::grind::handles::meta(m.inner_mut()),
        a.clone(),
        b.clone(),
    )?;
    let h = crate::grind::meta_calls::mk_expected_prop_hint(h, eq);
    crate::grind::goal_types::push_eq(m.inner_mut(), a, b, h)
}

/// `CollectDecVarsM`'s state: the visited constraints (by address) and the decision variables
/// found.
struct DecVars {
    visited: std::collections::HashSet<usize>,
    found: Vec<lean_types::lean::expr::FVarId>,
}

/// The `CollectDecVarsM` state the walk threads: `alreadyVisited` and `markAsFound`.
pub(crate) trait DecVarsSink {
    /// `alreadyVisited c`.
    fn already_visited(&mut self, o: &lean_obj::Obj) -> bool;
    /// `markAsFound h`.
    fn mark_as_found(&mut self, h: &lean_types::lean::expr::FVarId);
}

impl DecVarsSink for DecVars {
    fn already_visited(&mut self, o: &lean_obj::Obj) -> bool {
        !self.visited.insert(o.addr())
    }
    fn mark_as_found(&mut self, h: &lean_types::lean::expr::FVarId) {
        self.found.push(h.clone())
    }
}

/// Lean's `CollectDecVars.State` (`visited` addresses `>>> 2`, `found` an `FVarIdSet`).
pub(crate) struct LeanDecVars(pub lean_types::lean::meta::tactic::grind::arith::util::State);

impl DecVarsSink for LeanDecVars {
    fn already_visited(&mut self, o: &lean_obj::Obj) -> bool {
        use lean_types::lean::meta::tactic::grind::arith::util::StateApi;
        use slean_rt::containers::HashSetExt;
        let addr = lean_types::Boxed::<u64>::new((o.addr() as u64) >> 2);
        if self.0.visited().contains(&addr) {
            return true;
        }
        // In place: the state moved out of `self` and `visited` out of it (a `Std.HashSet`), not
        // cloned.
        let s = std::mem::replace(
            &mut self.0,
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(0)),
        );
        self.0 = crate::core::rt::fields::modify_field(
            s,
            0,
            |s| lean_obj::Value::as_obj(s.visited()),
            |v| {
                let v = <lean_types::lean_std::data::hash_set::basic::HashSet<
                    lean_types::Boxed<u64>,
                > as lean_obj::Value>::from_obj(v);
                lean_obj::Value::into_obj(v.insert(addr))
            },
        );
        false
    }
    fn mark_as_found(&mut self, h: &lean_types::lean::expr::FVarId) {
        use lean_types::lean::meta::tactic::grind::arith::util::StateApi;
        let found = crate::data::vocab::expr_odb::entries::fvar_id_set_insert(
            self.0.found().clone(),
            h.clone(),
        );
        self.0 = self.0.clone().with_found(found);
    }
}

/// `IneqCnstr.collectDecVars c`.
pub(crate) fn ineq_collect<S: DecVarsSink>(c: &IneqCnstr, st: &mut S) {
    if st.already_visited(c.obj()) {
        return;
    }
    match c.h().view() {
        IneqCnstrProofView::Combine { c1, c2 } => {
            ineq_collect(c1, st);
            ineq_collect(c2, st);
        }
        IneqCnstrProofView::Norm { c1, .. } => ineq_collect(c1, st),
        IneqCnstrProofView::Dec { h } => st.mark_as_found(h),
        IneqCnstrProofView::OfDiseqSplit { dec_vars, .. } => {
            for h in dec_vars.iter() {
                st.mark_as_found(h);
            }
        }
        IneqCnstrProofView::Subst { c1, c2, .. } => {
            eq_collect(c1, st);
            ineq_collect(c2, st);
        }
        _ => {}
    }
}

/// `DiseqCnstr.collectDecVars c`.
pub(crate) fn diseq_collect<S: DecVarsSink>(c: &DiseqCnstr, st: &mut S) {
    if st.already_visited(c.obj()) {
        return;
    }
    match c.h().view() {
        DiseqCnstrProofView::Neg { c } => diseq_collect(c, st),
        DiseqCnstrProofView::Subst { c1, c2, .. } | DiseqCnstrProofView::Subst1 { c1, c2, .. } => {
            eq_collect(c1, st);
            diseq_collect(c2, st);
        }
        _ => {}
    }
}

/// `EqCnstr.collectDecVars c`.
pub(crate) fn eq_collect<S: DecVarsSink>(c: &EqCnstr, st: &mut S) {
    if st.already_visited(c.obj()) {
        return;
    }
    match c.h().view() {
        EqCnstrProofView::Subst { c1, c2, .. } => {
            eq_collect(c1, st);
            eq_collect(c2, st);
        }
        EqCnstrProofView::Neg { c } | EqCnstrProofView::Coeff { c, .. } => eq_collect(c, st),
        _ => {}
    }
}

/// `CollectDecVarsM.run (h.collectDecVars) decVars`: the decision variables `h` depends on.
pub fn unsat_proof_collect_dec_vars(h: &UnsatProof) -> Vec<lean_types::lean::expr::FVarId> {
    let mut st = DecVars {
        visited: std::collections::HashSet::new(),
        found: Vec::new(),
    };
    match h.view() {
        UnsatProofView::Lt { c } => ineq_collect(c, &mut st),
        UnsatProofView::Diseq { c } => diseq_collect(c, &mut st),
    }
    st.found
}

/// `UnsatProof.toExprProof`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.UnsatProof.toExprProof", boxed)]
pub fn entry_unsat_proof_to_expr_proof(m: &mut LinearM<'_>, h: UnsatProof) -> Res<Expr> {
    unsat_proof_to_expr_proof(m, h)
}

/// `toContextExpr vars`: the variables' `RArray` over the structure's type (its `zero` when there
/// are none), `RArray.toExpr type id (RArray.ofFn (vars[·]) h)`.
pub fn to_context_expr(m: &mut LinearM<'_>, vars: &lean_obj::LArray<Expr>) -> Res<Expr> {
    let s = crate::grind::arith::linear::linear_m::get_struct(m)?;
    let v: Vec<Expr> = vars.iter().cloned().collect();
    crate::sym::arith::to_expr::mk_context(
        crate::grind::handles::meta(m.inner_mut()),
        s.r#type(),
        s.zero(),
        &v,
    )
}

/// `toContextExpr`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.toContextExpr", boxed)]
pub fn entry_to_context_expr(m: &mut LinearM<'_>, vars: lean_obj::LArray<Expr>) -> Res<Expr> {
    let vars = &vars;
    to_context_expr(m, vars)
}

/// `mkVarDecl`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkVarDecl", boxed)]
pub fn entry_mk_var_decl(m: &mut LinearProofM<'_>, x: Nat) -> Res<Expr> {
    mk_var_decl(m, &x)
}

/// `mkPolyDecl`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkPolyDecl", boxed)]
pub fn entry_mk_poly_decl(
    m: &mut LinearProofM<'_>,
    p: lean_types::init::grind::ordered::linarith::Poly,
) -> Res<Expr> {
    mk_poly_decl(m, &p)
}

/// `mkExprDecl`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkExprDecl", boxed)]
pub fn entry_mk_expr_decl(m: &mut LinearProofM<'_>, e: LinExpr) -> Res<Expr> {
    mk_expr_decl(m, &e)
}

/// `mkRingPolyDecl`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkRingPolyDecl", boxed)]
pub fn entry_mk_ring_poly_decl(
    m: &mut LinearProofM<'_>,
    p: lean_types::init::grind::ring::comm_solver::Poly,
) -> Res<Expr> {
    mk_ring_poly_decl(m, &p)
}

/// `mkRingExprDecl`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkRingExprDecl", boxed)]
pub fn entry_mk_ring_expr_decl(
    m: &mut LinearProofM<'_>,
    e: lean_types::init::grind::ring::comm_solver::Expr,
) -> Res<Expr> {
    mk_ring_expr_decl(m, &e)
}

/// `mkRingVarDecl`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkRingVarDecl", boxed)]
pub fn entry_mk_ring_var_decl(m: &mut LinearProofM<'_>, x: Nat) -> Res<Expr> {
    mk_ring_var_decl(m, &x)
}

fn collect_out(st: LeanDecVars) -> lean_obj::Obj {
    use lean_types::ProdApi;
    lean_types::Prod::<lean_obj::Obj, lean_types::lean::meta::tactic::grind::arith::util::State>::new(
        lean_obj::Obj::boxed(0),
        st.0,
    )
    .into_obj()
}

type DecVarSet =
    lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::lean::expr::FVarId>;
type CollectState = lean_types::lean::meta::tactic::grind::arith::util::State;

/// `IneqCnstr.collectDecVars`'s C entry signature (`CollectDecVarsM`: the decision variables
/// read, the state threaded).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.IneqCnstr.collectDecVars", boxed)]
pub fn entry_ineq_collect_dec_vars(
    c: IneqCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    let mut st = LeanDecVars(s);
    ineq_collect(&c, &mut st);
    collect_out(st)
}

/// `DiseqCnstr.collectDecVars`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.DiseqCnstr.collectDecVars", boxed, red_arg(x0 borrowed, x2), red_arg_boxed)]
pub fn entry_diseq_collect_dec_vars(
    c: &DiseqCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    let mut st = LeanDecVars(s);
    diseq_collect(c, &mut st);
    collect_out(st)
}

/// `EqCnstr.collectDecVars`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.EqCnstr.collectDecVars", boxed, red_arg(x0 borrowed, x2), red_arg_boxed)]
pub fn entry_eq_collect_dec_vars(
    c: &EqCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    let mut st = LeanDecVars(s);
    eq_collect(c, &mut st);
    collect_out(st)
}

/// `UnsatProof.collectDecVars`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.UnsatProof.collectDecVars", boxed)]
pub fn entry_unsat_proof_collect_dec_vars(
    h: UnsatProof,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    let mut st = LeanDecVars(s);
    match h.view() {
        UnsatProofView::Lt { c } => ineq_collect(c, &mut st),
        UnsatProofView::Diseq { c } => diseq_collect(c, &mut st),
    }
    collect_out(st)
}

/// `getContext` (private abbrev)'s C entry signature: the variable context.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.getContext", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn entry_get_context(m: &mut LinearProofM<'_>) -> Res<Expr> {
    Ok(ctx(m))
}

/// `getRingContext` (private abbrev)'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.getRingContext", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn entry_get_ring_context(m: &mut LinearProofM<'_>) -> Res<Expr> {
    Ok(ring_ctx(m))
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
