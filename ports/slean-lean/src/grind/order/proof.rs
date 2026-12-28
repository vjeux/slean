//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Order/Proof.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): the
//! proof terms of the order solver. Lean has each function twice, for an order alone (`…Core`) and for an ordered ring, whose weights stand
//! in the theorems (`…Offset`); here the two are one.

use super::order_m::{get_struct, is_ring, nodes};
use crate::data::panic::{option_expr, persistent_expr, unreachable_at};
use crate::grind::ac::proof::{app_n, rfl_true};
use crate::grind::handles::{Res, meta, panic_goal};
use crate::sym::arith::to_expr::int_to_expr;
use lean_obj::{Int, LeanLazy, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::order::types::{
    ProofInfo, ProofInfoApi, StructApi as _, Weight, WeightApi,
};
use lean_types::monad::OrderM;
use lean_types::prelude::*;

names! {
    LE_TRANS = "Lean.Grind.Order.le_trans";
    LE_LT_TRANS = "Lean.Grind.Order.le_lt_trans";
    LT_LE_TRANS = "Lean.Grind.Order.lt_le_trans";
    LT_TRANS = "Lean.Grind.Order.lt_trans";
    LE_TRANS_K = "Lean.Grind.Order.le_trans_k";
    LE_LT_TRANS_K = "Lean.Grind.Order.le_lt_trans_k";
    LT_LE_TRANS_K = "Lean.Grind.Order.lt_le_trans_k";
    LT_TRANS_K = "Lean.Grind.Order.lt_trans_k";
    LE_EQ_TRUE_OF_LT = "Lean.Grind.Order.le_eq_true_of_lt";
    LE_EQ_TRUE_OF_LE_K = "Lean.Grind.Order.le_eq_true_of_le_k";
    LE_EQ_TRUE_OF_LT_K = "Lean.Grind.Order.le_eq_true_of_lt_k";
    LT_EQ_TRUE_OF_LE_K = "Lean.Grind.Order.lt_eq_true_of_le_k";
    LT_EQ_TRUE_OF_LT_K = "Lean.Grind.Order.lt_eq_true_of_lt_k";
    LE_EQ_TRUE_K = "Lean.Grind.Order.le_eq_true_k";
    LT_EQ_TRUE_K = "Lean.Grind.Order.lt_eq_true_k";
    LE_EQ_TRUE = "Lean.Grind.Order.le_eq_true";
    LE_EQ_FALSE_OF_LT = "Lean.Grind.Order.le_eq_false_of_lt";
    LT_EQ_FALSE_OF_LE = "Lean.Grind.Order.lt_eq_false_of_le";
    LT_EQ_FALSE_OF_LT = "Lean.Grind.Order.lt_eq_false_of_lt";
    LE_EQ_FALSE_OF_LE_K = "Lean.Grind.Order.le_eq_false_of_le_k";
    LE_EQ_FALSE_OF_LT_K = "Lean.Grind.Order.le_eq_false_of_lt_k";
    LT_EQ_FALSE_OF_LE_K = "Lean.Grind.Order.lt_eq_false_of_le_k";
    LT_EQ_FALSE_OF_LT_K = "Lean.Grind.Order.lt_eq_false_of_lt_k";
    LE_EQ_FALSE_K = "Lean.Grind.Order.le_eq_false_k";
    LT_EQ_FALSE_K = "Lean.Grind.Order.lt_eq_false_k";
    LT_EQ_FALSE = "Lean.Grind.Order.lt_eq_false";
    LT_UNSAT = "Lean.Grind.Order.lt_unsat";
    LT_UNSAT_K = "Lean.Grind.Order.lt_unsat_k";
    LE_UNSAT_K = "Lean.Grind.Order.le_unsat_k";
    EQ_OF_LE_OF_LE = "Lean.Grind.Order.eq_of_le_of_le";
    EQ_OF_LE_OF_LE_0 = "Lean.Grind.Order.eq_of_le_of_le_0";
}

const MOD: &str = "Lean.Meta.Tactic.Grind.Order.Proof";
const PRIV: &str = "_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.";

/// An instance of the order's.
#[derive(Clone, Copy)]
pub(super) enum Inst {
    Lt,
    LawfulLt,
    Preorder,
    Partial,
    Linear,
    Ring,
    OrderedRing,
}

use Inst::{LawfulLt, Linear, Lt, OrderedRing, Partial, Preorder, Ring};

pub(super) const PREORDER: &[Inst] = &[Preorder];
const PARTIAL: &[Inst] = &[Partial];
const LE_LT: &[Inst] = &[Lt, LawfulLt];
const LE_LT_PREORDER: &[Inst] = &[Lt, LawfulLt, Preorder];
pub(super) const LE_LT_LINEAR: &[Inst] = &[Lt, LawfulLt, Linear];
pub(super) const LE_LINEAR: &[Inst] = &[Linear];
pub(super) const ORD_RING: &[Inst] = &[Lt, LawfulLt, Preorder, Ring, OrderedRing];
pub(super) const LINEAR_ORD_RING: &[Inst] = &[Lt, LawfulLt, Linear, Ring, OrderedRing];

/// `declName α leInst …`, with the instances `with` behind.
pub(super) fn prefix(m: &mut OrderM<'_>, name: &Name, with: &[Inst]) -> Res<Expr> {
    let s = get_struct(m)?;
    let head = Expr::r#const(name.clone(), List::from_vec(vec![s.u().clone()]));
    let h = app_n(head, [s.r#type().clone(), s.le_inst().clone()]);
    let inst = |i: &Inst| match i {
        Lt => option_expr(s.lt_inst_q()),
        LawfulLt => option_expr(s.lawful_order_lt_inst_q()),
        Preorder => s.is_preorder_inst().clone(),
        Partial => option_expr(s.is_partial_inst_q()),
        Linear => option_expr(s.is_linear_pre_inst_q()),
        Ring => option_expr(s.ring_inst_q()),
        OrderedRing => option_expr(s.ordered_ring_inst_q()),
    };
    Ok(app_n(h, with.iter().map(inst)))
}

macro_rules! prefix_entries {
    ($($(#[$lean:meta])* $entry:ident => $with:ident;)*) => {$(
        /// A theorem with the instances that it asks for.
        $(#[$lean])* pub fn $entry(m: &mut OrderM<'_>, decl_name: Name) -> Res<Expr> {
            prefix(m, &decl_name, $with)
        }
    )*};
}

prefix_entries! {
    #[lean_obj::lean_export("Lean.Meta.Grind.Order.mkLePreorderPrefix", boxed)] mk_le_preorder_prefix => PREORDER;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkLePartialPrefix", boxed)] mk_le_partial_prefix => PARTIAL;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkLeLtPrefix", boxed)] mk_le_lt_prefix => LE_LT;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Proof.0.Lean.Meta.Grind.Order.mkLeLtPreorderPrefix", boxed)] mk_le_lt_preorder_prefix => LE_LT_PREORDER;
    #[lean_obj::lean_export("Lean.Meta.Grind.Order.mkLeLtLinearPrefix", boxed)] mk_le_lt_linear_prefix => LE_LT_LINEAR;
    #[lean_obj::lean_export("Lean.Meta.Grind.Order.mkLeLinearPrefix", boxed)] mk_le_linear_prefix => LE_LINEAR;
    #[lean_obj::lean_export("Lean.Meta.Grind.Order.mkOrdRingPrefix", boxed)] mk_ord_ring_prefix => ORD_RING;
    #[lean_obj::lean_export("Lean.Meta.Grind.Order.mkLinearOrdRingPrefix", boxed)] mk_linear_ord_ring_prefix => LINEAR_ORD_RING;
}

type Names<const N: usize> = [&'static LeanLazy<Name>; N];

/// Of four theorems the one for these two: neither strict, the second, the first, both.
fn by_strict(names: Names<4>, a: bool, b: bool) -> &'static Name {
    names[usize::from(a) * 2 + usize::from(b)].get()
}

/// `mkTransCoreProof` and `mkTransOffsetProof`
fn trans_proof(
    m: &mut OrderM<'_>,
    nodes: [Expr; 3],
    [k1, k2]: [&Weight; 2],
    proofs: [Expr; 2],
) -> Res<Expr> {
    let (s1, s2) = (k1.strict(), k2.strict());
    if !is_ring(m)? {
        let names = [&LE_TRANS, &LE_LT_TRANS, &LT_LE_TRANS, &LT_TRANS];
        let with = if s1 || s2 { LE_LT_PREORDER } else { PREORDER };
        let h = prefix(m, by_strict(names, s1, s2), with)?;
        return Ok(app_n(h, nodes.into_iter().chain(proofs)));
    }
    let names = [&LE_TRANS_K, &LE_LT_TRANS_K, &LT_LE_TRANS_K, &LT_TRANS_K];
    let h = prefix(m, by_strict(names, s1, s2), ORD_RING)?;
    let ks = [k1.k(), k2.k(), &k1.k().add(k2.k())].map(int_to_expr);
    let h = app_n(h, nodes.into_iter().chain(ks).chain(proofs));
    Ok(Expr::app(h, rfl_true()))
}

/// `mkTrans p₁ p₂ v`: `p₁` for `u → w`, `p₂` for `w → v`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkTrans", boxed)]
pub fn mk_trans(m: &mut OrderM<'_>, p1: ProofInfo, p2: ProofInfo, v: &Nat) -> Res<ProofInfo> {
    let (k1, k2) = (p1.k(), p2.k());
    let k = match is_ring(m)? {
        true => k1.k().add(k2.k()),
        false => Int::from_i64(0),
    };
    let st = get_struct(m)?;
    let at = [p1.w(), p2.w(), v].map(|n| persistent_expr(nodes(&st), n));
    let proofs = [p1.proof().clone(), p2.proof().clone()];
    let h = trans_proof(m, at, [k1, k2], proofs)?;
    let k = Weight::mk(k, k1.strict() || k2.strict());
    Ok(ProofInfo::mk(p1.w().clone(), k, h))
}

/// An `assert!` of these functions'.
fn assert_(m: &mut OrderM<'_>, ok: bool, of: &str, at: &str) -> Res<()> {
    if ok {
        return Ok(());
    }
    let report = format!("PANIC at {of} {MOD}:{at}");
    panic_goal(m.inner_mut(), &report)
}

/// The proof that a constraint of weight `k'` between `u` and `v` is what its theorem in `names` says, by the path `huv` of weight `k`.
fn by_path(
    m: &mut OrderM<'_>,
    names: Names<4>,
    [u, v]: [Expr; 2],
    [k, k2]: [&Weight; 2],
    huv: Expr,
) -> Res<Expr> {
    let h = prefix(m, by_strict(names, k2.strict(), k.strict()), ORD_RING)?;
    let ks = [int_to_expr(k.k()), int_to_expr(k2.k())];
    Ok(app_n(
        h,
        [u, v].into_iter().chain(ks).chain([rfl_true(), huv]),
    ))
}

/// `mkPropagateEqTrueProof u v k huv k'`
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
        let le = [&LE_EQ_TRUE_OF_LE_K, &LE_EQ_TRUE_OF_LT_K];
        let names = [le[0], le[1], &LT_EQ_TRUE_OF_LE_K, &LT_EQ_TRUE_OF_LT_K];
        return by_path(m, names, [u, v], [k, k2], huv);
    }
    if k.strict() == k2.strict() {
        return crate::meta::app_builder::exports::mk_eq_true(meta(m.inner_mut()), huv);
    }
    let of = format!("{PRIV}mkPropagateEqTrueProofCore");
    let at = "133:4: assertion violation: k.strict && !k'.strict\n    ";
    assert_(m, k.strict() && !k2.strict(), &of, at)?;
    let h = prefix(m, LE_EQ_TRUE_OF_LT.get(), LE_LT)?;
    Ok(app_n(h, [u, v, huv]))
}

/// `mkPropagateSelfEqTrueProof u k`
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkPropagateSelfEqTrueProof", boxed)]
pub fn mk_propagate_self_eq_true_proof(m: &mut OrderM<'_>, u: Expr, k: &Weight) -> Res<Expr> {
    if is_ring(m)? {
        return by_weight(m, [&LE_EQ_TRUE_K, &LT_EQ_TRUE_K], u, k);
    }
    let of = "Lean.Meta.Grind.Order.mkPropagateSelfEqTrueProof";
    let at = "175:4: assertion violation: !k.strict\n    ";
    assert_(m, !k.strict(), of, at)?;
    Ok(Expr::app(prefix(m, LE_EQ_TRUE.get(), PREORDER)?, u))
}

/// `mkPropagateEqFalseProof u v k huv k'`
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
        let le = [&LE_EQ_FALSE_OF_LE_K, &LE_EQ_FALSE_OF_LT_K];
        let names = [le[0], le[1], &LT_EQ_FALSE_OF_LE_K, &LT_EQ_FALSE_OF_LT_K];
        return by_path(m, names, [u, v], [k, k2], huv);
    }
    let name = match (k2.strict(), k.strict()) {
        (false, false) => {
            let of = format!("{PRIV}mkPropagateEqFalseProofCore");
            unreachable_at(Name::anonymous(), MOD, &of, 183, 22)
        }
        (false, true) => LE_EQ_FALSE_OF_LT.get().clone(),
        (true, false) => LT_EQ_FALSE_OF_LE.get().clone(),
        (true, true) => LT_EQ_FALSE_OF_LT.get().clone(),
    };
    Ok(app_n(prefix(m, &name, LE_LT_PREORDER)?, [u, v, huv]))
}

/// `mkPropagateSelfEqFalseProof u k`
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkPropagateSelfEqFalseProof", boxed)]
pub fn mk_propagate_self_eq_false_proof(m: &mut OrderM<'_>, u: Expr, k: &Weight) -> Res<Expr> {
    if is_ring(m)? {
        return by_weight(m, [&LE_EQ_FALSE_K, &LT_EQ_FALSE_K], u, k);
    }
    let of = "Lean.Meta.Grind.Order.mkPropagateSelfEqFalseProof";
    let at = "228:4: assertion violation: k.strict\n    ";
    assert_(m, k.strict(), of, at)?;
    Ok(Expr::app(prefix(m, LT_EQ_FALSE.get(), LE_LT)?, u))
}

/// What a ring's theorem for `≤` or `<` says of `u` and `u + k`.
fn by_weight(m: &mut OrderM<'_>, [le, lt]: Names<2>, u: Expr, k: &Weight) -> Res<Expr> {
    let name = if k.strict() { lt } else { le };
    let h = prefix(m, name.get(), ORD_RING)?;
    Ok(app_n(h, [u, int_to_expr(k.k()), rfl_true()]))
}

/// `mkSelfUnsatProof u k h`: `False` by `h`, a path from `u` to itself of weight `k`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkSelfUnsatProof", boxed)]
pub fn mk_self_unsat_proof(m: &mut OrderM<'_>, u: Expr, k: &Weight, h: Expr) -> Res<Expr> {
    let hf = match is_ring(m)? {
        true => by_weight(m, [&LE_UNSAT_K, &LT_UNSAT_K], u, k)?,
        false => Expr::app(prefix(m, LT_UNSAT.get(), LE_LT_PREORDER)?, u),
    };
    Ok(Expr::app(hf, h))
}

/// `mkUnsatProof u v k₁ h₁ k₂ h₂`: `False` by the paths `h₁` from `u` to `v` and `h₂` back.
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
    let h = trans_proof(m, [u.clone(), v, u.clone()], [k1, k2], [h1, h2])?;
    let strict = k1.strict() || k2.strict();
    let k = match is_ring(m)? {
        true => k1.k().add(k2.k()),
        false => {
            let of = format!("{PRIV}mkUnsatProofCore");
            let at = "255:2: assertion violation: k₁.strict || k₂.strict\n  ";
            assert_(m, strict, &of, at)?;
            Int::from_i64(0)
        }
    };
    mk_self_unsat_proof(m, u, &Weight::mk(k, strict), h)
}

/// `mkEqProofOfLeOfLeCore u v h₁ h₂`
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkEqProofOfLeOfLeCore", boxed)]
pub fn mk_eq_proof_of_le_of_le_core(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    h1: Expr,
    h2: Expr,
) -> Res<Expr> {
    let h = prefix(m, EQ_OF_LE_OF_LE.get(), PARTIAL)?;
    Ok(app_n(h, [u, v, h1, h2]))
}

/// `mkEqProofOfLeOfLeOffset u v h₁ h₂`
#[lean_obj::lean_export("Lean.Meta.Grind.Order.mkEqProofOfLeOfLeOffset", boxed)]
pub fn mk_eq_proof_of_le_of_le_offset(
    m: &mut OrderM<'_>,
    u: Expr,
    v: Expr,
    h1: Expr,
    h2: Expr,
) -> Res<Expr> {
    let h = prefix(m, EQ_OF_LE_OF_LE_0.get(), &[Partial, Ring])?;
    Ok(app_n(h, [u, v, h1, h2]))
}

/// `mkEqProofOfLeOfLe u v h₁ h₂`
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
