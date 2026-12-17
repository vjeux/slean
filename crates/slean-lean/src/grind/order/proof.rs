//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Order/Proof.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the proof terms of the order solver, for plain
//! preorders/partial/linear orders (`…Core`) and ordered rings with offsets (`…Offset`).
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use super::order_m::{get_order, get_struct, is_ring, nodes};
use crate::grind::handles::{Res, panic_m};
use crate::name;
use crate::sym::arith::to_expr::int_to_expr;
use lean_containers::PersistentArrayExt;
use lean_obj::{Int, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::order::types::{ProofInfo, Weight};
use lean_types::monad::OrderM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

name! {
    LE_TRANS = "Lean.Grind.Order.le_trans",
    LE_LT_TRANS = "Lean.Grind.Order.le_lt_trans",
    LT_LE_TRANS = "Lean.Grind.Order.lt_le_trans",
    LT_TRANS = "Lean.Grind.Order.lt_trans",
    LE_TRANS_K = "Lean.Grind.Order.le_trans_k",
    LE_LT_TRANS_K = "Lean.Grind.Order.le_lt_trans_k",
    LT_LE_TRANS_K = "Lean.Grind.Order.lt_le_trans_k",
    LT_TRANS_K = "Lean.Grind.Order.lt_trans_k",
    LE_EQ_TRUE_OF_LT = "Lean.Grind.Order.le_eq_true_of_lt",
    LE_EQ_TRUE_OF_LE_K = "Lean.Grind.Order.le_eq_true_of_le_k",
    LE_EQ_TRUE_OF_LT_K = "Lean.Grind.Order.le_eq_true_of_lt_k",
    LT_EQ_TRUE_OF_LE_K = "Lean.Grind.Order.lt_eq_true_of_le_k",
    LT_EQ_TRUE_OF_LT_K = "Lean.Grind.Order.lt_eq_true_of_lt_k",
    LE_EQ_TRUE_K = "Lean.Grind.Order.le_eq_true_k",
    LT_EQ_TRUE_K = "Lean.Grind.Order.lt_eq_true_k",
    LE_EQ_TRUE = "Lean.Grind.Order.le_eq_true",
    LE_EQ_FALSE_OF_LT = "Lean.Grind.Order.le_eq_false_of_lt",
    LT_EQ_FALSE_OF_LE = "Lean.Grind.Order.lt_eq_false_of_le",
    LT_EQ_FALSE_OF_LT = "Lean.Grind.Order.lt_eq_false_of_lt",
    LE_EQ_FALSE_OF_LE_K = "Lean.Grind.Order.le_eq_false_of_le_k",
    LE_EQ_FALSE_OF_LT_K = "Lean.Grind.Order.le_eq_false_of_lt_k",
    LT_EQ_FALSE_OF_LE_K = "Lean.Grind.Order.lt_eq_false_of_le_k",
    LT_EQ_FALSE_OF_LT_K = "Lean.Grind.Order.lt_eq_false_of_lt_k",
    LE_EQ_FALSE_K = "Lean.Grind.Order.le_eq_false_k",
    LT_EQ_FALSE_K = "Lean.Grind.Order.lt_eq_false_k",
    LT_EQ_FALSE = "Lean.Grind.Order.lt_eq_false",
    LT_UNSAT = "Lean.Grind.Order.lt_unsat",
    LT_UNSAT_K = "Lean.Grind.Order.lt_unsat_k",
    LE_UNSAT_K = "Lean.Grind.Order.le_unsat_k",
    EQ_OF_LE_OF_LE = "Lean.Grind.Order.eq_of_le_of_le",
    EQ_OF_LE_OF_LE_0 = "Lean.Grind.Order.eq_of_le_of_le_0",
}

const MOD: &str = "Lean.Meta.Tactic.Grind.Order.Proof";
const PRIV: &str = "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.";

fn app_n(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `o.get!` of an instance the order's classification provides.
fn get_bang(o: &LOption<Expr>) -> Res<Expr> {
    match o.get() {
        Some(e) => Ok(e.clone()),
        None => panic_m("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none"),
    }
}

fn eager_refl_bool_true() -> Expr {
    crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone()
}

/// `mkConst declName [s.u]`.
fn head(m: &mut OrderM<'_>, decl_name: &Name) -> Res<(Expr, super::order_m::CompatOrder)> {
    let s = get_order(m)?;
    Ok((
        Expr::r#const(decl_name.clone(), List::from_vec(vec![s.u().clone()])),
        s,
    ))
}

/// `mkLePreorderPrefix declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkLePreorderPrefix", boxed)]
pub fn mk_le_preorder_prefix(m: &mut OrderM<'_>, decl_name: Name) -> Res<Expr> {
    let (c, s) = head(m, &decl_name)?;
    Ok(app_n(
        c,
        [
            s.r#type().clone(),
            s.le_inst().clone(),
            s.is_preorder_inst().clone(),
        ],
    ))
}

/// `mkLePartialPrefix declName`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkLePartialPrefix",
    boxed
)]
pub fn mk_le_partial_prefix(m: &mut OrderM<'_>, decl_name: Name) -> Res<Expr> {
    let (c, s) = head(m, &decl_name)?;
    let p = get_bang(s.is_partial_inst_q())?;
    Ok(app_n(c, [s.r#type().clone(), s.le_inst().clone(), p]))
}

/// `mkLeLtPrefix declName`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkLeLtPrefix",
    boxed
)]
pub fn mk_le_lt_prefix(m: &mut OrderM<'_>, decl_name: Name) -> Res<Expr> {
    let (c, s) = head(m, &decl_name)?;
    let lt = get_bang(s.lt_inst_q())?;
    let lawful = get_bang(s.lawful_order_lt_inst_q())?;
    Ok(app_n(
        c,
        [s.r#type().clone(), s.le_inst().clone(), lt, lawful],
    ))
}

/// `mkLeLtPreorderPrefix declName`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkLeLtPreorderPrefix",
    boxed
)]
pub fn mk_le_lt_preorder_prefix(m: &mut OrderM<'_>, decl_name: Name) -> Res<Expr> {
    let s = get_order(m)?;
    let h = mk_le_lt_prefix(m, decl_name)?;
    Ok(Expr::app(h, s.is_preorder_inst().clone()))
}

/// `mkLeLtLinearPrefix declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkLeLtLinearPrefix", boxed)]
pub fn mk_le_lt_linear_prefix(m: &mut OrderM<'_>, decl_name: Name) -> Res<Expr> {
    let s = get_order(m)?;
    let h = mk_le_lt_prefix(m, decl_name)?;
    Ok(Expr::app(h, get_bang(s.is_linear_pre_inst_q())?))
}

/// `mkLeLinearPrefix declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkLeLinearPrefix", boxed)]
pub fn mk_le_linear_prefix(m: &mut OrderM<'_>, decl_name: Name) -> Res<Expr> {
    let (c, s) = head(m, &decl_name)?;
    let lin = get_bang(s.is_linear_pre_inst_q())?;
    Ok(app_n(c, [s.r#type().clone(), s.le_inst().clone(), lin]))
}

/// `mkOrdRingPrefix declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkOrdRingPrefix", boxed)]
pub fn mk_ord_ring_prefix(m: &mut OrderM<'_>, decl_name: Name) -> Res<Expr> {
    let s = get_order(m)?;
    let h = mk_le_lt_preorder_prefix(m, decl_name)?;
    Ok(app_n(
        h,
        [
            get_bang(s.ring_inst_q())?,
            get_bang(s.ordered_ring_inst_q())?,
        ],
    ))
}

/// `mkLinearOrdRingPrefix declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkLinearOrdRingPrefix", boxed)]
pub fn mk_linear_ord_ring_prefix(m: &mut OrderM<'_>, decl_name: Name) -> Res<Expr> {
    let s = get_order(m)?;
    let h = mk_le_lt_linear_prefix(m, decl_name)?;
    Ok(app_n(
        h,
        [
            get_bang(s.ring_inst_q())?,
            get_bang(s.ordered_ring_inst_q())?,
        ],
    ))
}

/// `mkTransCoreProof u v w strict₁ strict₂ h₁ h₂`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkTransCoreProof",
    boxed
)]
pub fn mk_trans_core_proof(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    w: Expr,
    strict1: bool,
    strict2: bool,
    h1: Expr,
    h2: Expr,
) -> Res<Expr> {
    let h = match (strict1, strict2) {
        (false, false) => mk_le_preorder_prefix(m, LE_TRANS.get().clone())?,
        (false, true) => mk_le_lt_preorder_prefix(m, LE_LT_TRANS.get().clone())?,
        (true, false) => mk_le_lt_preorder_prefix(m, LT_LE_TRANS.get().clone())?,
        (true, true) => mk_le_lt_preorder_prefix(m, LT_TRANS.get().clone())?,
    };
    Ok(app_n(h, [u, v, w, h1, h2]))
}

/// `ns[i]!` of the structure's nodes.
fn node(
    ns: &lean_types::lean::data::persistent_array::PersistentArray<Expr>,
    i: &Nat,
) -> Res<Expr> {
    match i.to_small().and_then(|i| ns.get(i)) {
        Some(e) => Ok(e.clone()),
        None => panic_m("PANIC at outOfBounds Init.GetElem:18:2: index out of bounds"),
    }
}

/// `mkTransCore p₁ p₂ v`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkTransCore",
    boxed
)]
pub fn mk_trans_core(m: &mut OrderM<'_>, p1: ProofInfo, p2: ProofInfo, v: &Nat) -> Res<ProofInfo> {
    let (u, s1, h1) = (p1.w().clone(), p1.k().strict(), p1.proof().clone());
    let (w, s2, h2) = (p2.w().clone(), p2.k().strict(), p2.proof().clone());
    let ns = nodes(&get_struct(m)?).clone();
    let (nu, nw, nv) = (node(&ns, &u)?, node(&ns, &w)?, node(&ns, v)?);
    let h = mk_trans_core_proof(m, nu, nw, nv, s1, s2, h1, h2)?;
    // `{ w := p₁.w, k.strict := s₁ || s₂, proof := h }`: `k.k` is the default 0.
    Ok(ProofInfo::mk(
        p1.w().clone(),
        Weight::mk(Int::from_i64(0), s1 || s2),
        h,
    ))
}

/// `mkTransOffsetProof u v w k₁ k₂ h₁ h₂`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkTransOffsetProof",
    boxed
)]
pub fn mk_trans_offset_proof(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    w: Expr,
    k1: &Weight,
    k2: &Weight,
    h1: Expr,
    h2: Expr,
) -> Res<Expr> {
    let h = match (k1.strict(), k2.strict()) {
        (false, false) => mk_ord_ring_prefix(m, LE_TRANS_K.get().clone())?,
        (false, true) => mk_ord_ring_prefix(m, LE_LT_TRANS_K.get().clone())?,
        (true, false) => mk_ord_ring_prefix(m, LT_LE_TRANS_K.get().clone())?,
        (true, true) => mk_ord_ring_prefix(m, LT_TRANS_K.get().clone())?,
    };
    let k = k1.k().add(k2.k());
    let h = app_n(
        h,
        [
            u,
            v,
            w,
            int_to_expr(k1.k()),
            int_to_expr(k2.k()),
            int_to_expr(&k),
        ],
    );
    Ok(app_n(h, [h1, h2, eager_refl_bool_true()]))
}

/// `mkTransOffset p₁ p₂ v`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkTransOffset",
    boxed
)]
pub fn mk_trans_offset(
    m: &mut OrderM<'_>,
    p1: ProofInfo,
    p2: ProofInfo,
    v: &Nat,
) -> Res<ProofInfo> {
    let (u, k1, h1) = (p1.w().clone(), p1.k().clone(), p1.proof().clone());
    let (w, k2, h2) = (p2.w().clone(), p2.k().clone(), p2.proof().clone());
    let ns = nodes(&get_struct(m)?).clone();
    let (nu, nw, nv) = (node(&ns, &u)?, node(&ns, &w)?, node(&ns, v)?);
    let h = mk_trans_offset_proof(m, nu, nw, nv, &k1, &k2, h1, h2)?;
    Ok(ProofInfo::mk(
        p1.w().clone(),
        Weight::mk(k1.k().add(k2.k()), k1.strict() || k2.strict()),
        h,
    ))
}

/// `mkTrans p₁ p₂ v`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkTrans", boxed)]
pub fn mk_trans(m: &mut OrderM<'_>, p1: ProofInfo, p2: ProofInfo, v: &Nat) -> Res<ProofInfo> {
    if is_ring(m)? {
        mk_trans_offset(m, p1, p2, v)
    } else {
        mk_trans_core(m, p1, p2, v)
    }
}

/// `mkPropagateEqTrueProofCore u v k huv k'`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkPropagateEqTrueProofCore",
    boxed
)]
pub fn mk_propagate_eq_true_proof_core(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    k: &Weight,
    huv: Expr,
    k2: &Weight,
) -> Res<Expr> {
    if k.strict() == k2.strict() {
        return crate::meta::app_builder::exports::mk_eq_true(
            crate::grind::handles::meta(m.inner_mut()),
            huv,
        );
    }
    if !(k.strict() && !k2.strict()) {
        return panic_m(&format!(
            "PANIC at {PRIV}mkPropagateEqTrueProofCore {MOD}:133:4: assertion violation: k.strict && !k'.strict\n    "
        ));
    }
    let h = mk_le_lt_prefix(m, LE_EQ_TRUE_OF_LT.get().clone())?;
    Ok(app_n(h, [u, v, huv]))
}

/// `mkPropagateEqTrueProofOffset u v k huv k'`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkPropagateEqTrueProofOffset",
    boxed
)]
pub fn mk_propagate_eq_true_proof_offset(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    k: &Weight,
    huv: Expr,
    k2: &Weight,
) -> Res<Expr> {
    let decl = match (k2.strict(), k.strict()) {
        (false, false) => LE_EQ_TRUE_OF_LE_K.get(),
        (false, true) => LE_EQ_TRUE_OF_LT_K.get(),
        (true, false) => LT_EQ_TRUE_OF_LE_K.get(),
        (true, true) => LT_EQ_TRUE_OF_LT_K.get(),
    };
    let h = mk_ord_ring_prefix(m, decl.clone())?;
    Ok(app_n(
        h,
        [
            u,
            v,
            int_to_expr(k.k()),
            int_to_expr(k2.k()),
            eager_refl_bool_true(),
            huv,
        ],
    ))
}

/// `mkPropagateEqTrueProof u v k huv k'`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkPropagateEqTrueProof", boxed)]
pub fn mk_propagate_eq_true_proof(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    k: &Weight,
    huv: Expr,
    k2: &Weight,
) -> Res<Expr> {
    if is_ring(m)? {
        mk_propagate_eq_true_proof_offset(m, u, v, k, huv, k2)
    } else {
        mk_propagate_eq_true_proof_core(m, u, v, k, huv, k2)
    }
}

/// `mkPropagateSelfEqTrueProofOffset u k`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkPropagateSelfEqTrueProofOffset",
    boxed
)]
pub fn mk_propagate_self_eq_true_proof_offset(
    m: &mut OrderM<'_>,
    u: Expr,
    k: &Weight,
) -> Res<Expr> {
    let decl = if k.strict() {
        LT_EQ_TRUE_K.get()
    } else {
        LE_EQ_TRUE_K.get()
    };
    let h = mk_ord_ring_prefix(m, decl.clone())?;
    Ok(app_n(h, [u, int_to_expr(k.k()), eager_refl_bool_true()]))
}

/// `mkPropagateSelfEqTrueProofCore u`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkPropagateSelfEqTrueProofCore",
    boxed
)]
pub fn mk_propagate_self_eq_true_proof_core(m: &mut OrderM<'_>, u: Expr) -> Res<Expr> {
    let h = mk_le_preorder_prefix(m, LE_EQ_TRUE.get().clone())?;
    Ok(Expr::app(h, u))
}

/// `mkPropagateSelfEqTrueProof u k`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkPropagateSelfEqTrueProof", boxed)]
pub fn mk_propagate_self_eq_true_proof(m: &mut OrderM<'_>, u: Expr, k: &Weight) -> Res<Expr> {
    if is_ring(m)? {
        return mk_propagate_self_eq_true_proof_offset(m, u, k);
    }
    if k.strict() {
        return panic_m(&format!(
            "PANIC at Lean.Meta.Grind.Order.mkPropagateSelfEqTrueProof {MOD}:175:4: assertion violation: !k.strict\n    "
        ));
    }
    mk_propagate_self_eq_true_proof_core(m, u)
}

/// `panic._at_.mkPropagateEqFalseProofCore.spec_0 msg`: the compiled specialization of `panic` at
/// `Name` (`unreachable!` in a `let` of the proof's constant name), `panicCore msg` with
/// `Name.anonymous` as the default, which the caller goes on with.
#[lean_obj::lean_export(
    "panic._at_._private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkPropagateEqFalseProofCore.spec_0"
)]
pub fn mk_propagate_eq_false_proof_core_panic(msg: lean_obj::Obj) -> lean_obj::Obj {
    propagate_eq_false_unreachable(<lean_obj::LString as lean_obj::Value>::from_obj(msg)).into_obj()
}
fn propagate_eq_false_unreachable(msg: lean_obj::LString) -> Name {
    let inst = lean_types::init::prelude::Inhabited::mk(Name::anonymous());
    lean_types::externs::init::prelude::panic_core::<Name>(&inst, msg)
}

/// `mkPropagateEqFalseProofCore u v k huv k'`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkPropagateEqFalseProofCore",
    boxed
)]
pub fn mk_propagate_eq_false_proof_core(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    k: &Weight,
    huv: Expr,
    k2: &Weight,
) -> Res<Expr> {
    let decl = match (k2.strict(), k.strict()) {
        (false, false) => propagate_eq_false_unreachable(lean_obj::LString::new(&format!(
            "PANIC at {PRIV}mkPropagateEqFalseProofCore {MOD}:183:22: unreachable code has been reached"
        ))),
        (false, true) => LE_EQ_FALSE_OF_LT.get().clone(),
        (true, false) => LT_EQ_FALSE_OF_LE.get().clone(),
        (true, true) => LT_EQ_FALSE_OF_LT.get().clone(),
    };
    let h = mk_le_lt_preorder_prefix(m, decl)?;
    Ok(app_n(h, [u, v, huv]))
}

/// `mkPropagateEqFalseProofOffset u v k huv k'`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkPropagateEqFalseProofOffset",
    boxed
)]
pub fn mk_propagate_eq_false_proof_offset(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    k: &Weight,
    huv: Expr,
    k2: &Weight,
) -> Res<Expr> {
    let decl = match (k2.strict(), k.strict()) {
        (false, false) => LE_EQ_FALSE_OF_LE_K.get(),
        (false, true) => LE_EQ_FALSE_OF_LT_K.get(),
        (true, false) => LT_EQ_FALSE_OF_LE_K.get(),
        (true, true) => LT_EQ_FALSE_OF_LT_K.get(),
    };
    let h = mk_ord_ring_prefix(m, decl.clone())?;
    Ok(app_n(
        h,
        [
            u,
            v,
            int_to_expr(k.k()),
            int_to_expr(k2.k()),
            eager_refl_bool_true(),
            huv,
        ],
    ))
}

/// `mkPropagateEqFalseProof u v k huv k'`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkPropagateEqFalseProof", boxed)]
pub fn mk_propagate_eq_false_proof(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    k: &Weight,
    huv: Expr,
    k2: &Weight,
) -> Res<Expr> {
    if is_ring(m)? {
        mk_propagate_eq_false_proof_offset(m, u, v, k, huv, k2)
    } else {
        mk_propagate_eq_false_proof_core(m, u, v, k, huv, k2)
    }
}

/// `mkPropagateSelfEqFalseProofOffset u k`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkPropagateSelfEqFalseProofOffset",
    boxed
)]
pub fn mk_propagate_self_eq_false_proof_offset(
    m: &mut OrderM<'_>,
    u: Expr,
    k: &Weight,
) -> Res<Expr> {
    let decl = if k.strict() {
        LT_EQ_FALSE_K.get()
    } else {
        LE_EQ_FALSE_K.get()
    };
    let h = mk_ord_ring_prefix(m, decl.clone())?;
    Ok(app_n(h, [u, int_to_expr(k.k()), eager_refl_bool_true()]))
}

/// `mkPropagateSelfEqFalseProofCore u`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkPropagateSelfEqFalseProofCore",
    boxed
)]
pub fn mk_propagate_self_eq_false_proof_core(m: &mut OrderM<'_>, u: Expr) -> Res<Expr> {
    let h = mk_le_lt_prefix(m, LT_EQ_FALSE.get().clone())?;
    Ok(Expr::app(h, u))
}

/// `mkPropagateSelfEqFalseProof u k`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkPropagateSelfEqFalseProof", boxed)]
pub fn mk_propagate_self_eq_false_proof(m: &mut OrderM<'_>, u: Expr, k: &Weight) -> Res<Expr> {
    if is_ring(m)? {
        return mk_propagate_self_eq_false_proof_offset(m, u, k);
    }
    if !k.strict() {
        return panic_m(&format!(
            "PANIC at Lean.Meta.Grind.Order.mkPropagateSelfEqFalseProof {MOD}:228:4: assertion violation: k.strict\n    "
        ));
    }
    mk_propagate_self_eq_false_proof_core(m, u)
}

/// `mkSelfUnsatProofCore u h`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkSelfUnsatProofCore",
    boxed
)]
pub fn mk_self_unsat_proof_core(m: &mut OrderM<'_>, u: Expr, h: Expr) -> Res<Expr> {
    let hf = mk_le_lt_preorder_prefix(m, LT_UNSAT.get().clone())?;
    Ok(app_n(hf, [u, h]))
}

/// `mkSelfUnsatProofOffset u k h`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkSelfUnsatProofOffset",
    boxed
)]
pub fn mk_self_unsat_proof_offset(m: &mut OrderM<'_>, u: Expr, k: &Weight, h: Expr) -> Res<Expr> {
    let decl = if k.strict() {
        LT_UNSAT_K.get()
    } else {
        LE_UNSAT_K.get()
    };
    let hf = mk_ord_ring_prefix(m, decl.clone())?;
    Ok(app_n(
        hf,
        [u, int_to_expr(k.k()), eager_refl_bool_true(), h],
    ))
}

/// `mkSelfUnsatProof u k h`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkSelfUnsatProof", boxed)]
pub fn mk_self_unsat_proof(m: &mut OrderM<'_>, u: Expr, k: &Weight, h: Expr) -> Res<Expr> {
    if is_ring(m)? {
        mk_self_unsat_proof_offset(m, u, k, h)
    } else {
        mk_self_unsat_proof_core(m, u, h)
    }
}

/// `mkUnsatProofCore u v k₁ h₁ k₂ h₂`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkUnsatProofCore",
    boxed
)]
pub fn mk_unsat_proof_core(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    k1: &Weight,
    h1: Expr,
    k2: &Weight,
    h2: Expr,
) -> Res<Expr> {
    let h = mk_trans_core_proof(m, u.clone(), v, u.clone(), k1.strict(), k2.strict(), h1, h2)?;
    if !(k1.strict() || k2.strict()) {
        return panic_m(&format!(
            "PANIC at {PRIV}mkUnsatProofCore {MOD}:255:2: assertion violation: k₁.strict || k₂.strict\n  "
        ));
    }
    let hf = mk_le_lt_preorder_prefix(m, LT_UNSAT.get().clone())?;
    Ok(app_n(hf, [u, h]))
}

/// `mkUnsatProofOffset u v k₁ h₁ k₂ h₂`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkUnsatProofOffset",
    boxed
)]
pub fn mk_unsat_proof_offset(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    k1: &Weight,
    h1: Expr,
    k2: &Weight,
    h2: Expr,
) -> Res<Expr> {
    let h = mk_trans_offset_proof(m, u.clone(), v, u.clone(), k1, k2, h1, h2)?;
    let decl = if k1.strict() || k2.strict() {
        LT_UNSAT_K.get()
    } else {
        LE_UNSAT_K.get()
    };
    let hf = mk_ord_ring_prefix(m, decl.clone())?;
    Ok(app_n(
        hf,
        [
            u,
            int_to_expr(&k1.k().add(k2.k())),
            eager_refl_bool_true(),
            h,
        ],
    ))
}

/// `mkUnsatProof u v k₁ h₁ k₂ h₂`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkUnsatProof", boxed)]
pub fn mk_unsat_proof(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    k1: &Weight,
    h1: Expr,
    k2: &Weight,
    h2: Expr,
) -> Res<Expr> {
    if is_ring(m)? {
        mk_unsat_proof_offset(m, u, v, k1, h1, k2, h2)
    } else {
        mk_unsat_proof_core(m, u, v, k1, h1, k2, h2)
    }
}

/// `mkEqProofOfLeOfLeCore u v h₁ h₂`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkEqProofOfLeOfLeCore", boxed)]
pub fn mk_eq_proof_of_le_of_le_core(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    h1: Expr,
    h2: Expr,
) -> Res<Expr> {
    let h = mk_le_partial_prefix(m, EQ_OF_LE_OF_LE.get().clone())?;
    Ok(app_n(h, [u, v, h1, h2]))
}

/// `mkEqProofOfLeOfLeOffset u v h₁ h₂`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkEqProofOfLeOfLeOffset", boxed)]
pub fn mk_eq_proof_of_le_of_le_offset(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    h1: Expr,
    h2: Expr,
) -> Res<Expr> {
    let h = mk_le_partial_prefix(m, EQ_OF_LE_OF_LE_0.get().clone())?;
    let s = get_order(m)?;
    let h = Expr::app(h, get_bang(s.ring_inst_q())?);
    Ok(app_n(h, [u, v, h1, h2]))
}

/// `mkEqProofOfLeOfLe u v h₁ h₂`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkEqProofOfLeOfLe", boxed)]
pub fn mk_eq_proof_of_le_of_le(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    h1: Expr,
    h2: Expr,
) -> Res<Expr> {
    if is_ring(m)? {
        mk_eq_proof_of_le_of_le_offset(m, u, v, h1, h2)
    } else {
        mk_eq_proof_of_le_of_le_core(m, u, v, h1, h2)
    }
}
