//! Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Substructure.lean (Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0; spec 002 FR29): a `BVLogicalExpr` turned into an AIG with maximal subterm
//! sharing, its predicates bitblasted through the term-level cache. The gates are this module's
//! compiled specializations of `AIG.mk*Cached` at `BVBit` until `Std.Sat.AIG`'s cached gates are
//! Rust (they are the same functions, specialized).

use lean_obj::{Nat, Obj};
use lean_types::lean_std::sat::aig::basic::{AIG, Entrypoint, EntrypointApi, Ref, RefApi};
use lean_types::lean_std::tactic::bv_decide::bitblast::bool_expr::basic::{
    BoolExpr, BoolExprView, Gate,
};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{BVBit, BVPred};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::expr::Cache;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::pred::{
    Return, ReturnApi,
};

/// `Std.Tactic.BVDecide.BVLogicalExpr`.
pub type BVLogicalExpr = BoolExpr<BVPred>;

lean_obj::import! {
    /// `BVPred.bitblast aig ⟨pred, cache⟩` (Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Pred).
    fn bv_pred_bitblast(aig: AIG<BVBit>, input: Obj) -> Return = "l_Std_Tactic_BVDecide_BVPred_bitblast";
    /// `BVExpr.Cache.empty` (Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Expr).
    fn cache_empty(aig: &AIG<BVBit>) -> Cache = "l_Std_Tactic_BVDecide_BVExpr_Cache_empty";
    /// `AIG.mkGateCached` (`mkAndCached`) at `BVBit`.
    fn mk_gate_cached(aig: AIG<BVBit>, input: Obj) -> Entrypoint<BVBit> = "l_Std_Sat_AIG_mkGateCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__0";
    /// `AIG.mkXorCached` at `BVBit`.
    fn mk_xor_cached(aig: AIG<BVBit>, input: Obj) -> Entrypoint<BVBit> = "l_Std_Sat_AIG_mkXorCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__1";
    /// `AIG.mkBEqCached` at `BVBit`.
    fn mk_beq_cached(aig: AIG<BVBit>, input: Obj) -> Entrypoint<BVBit> = "l_Std_Sat_AIG_mkBEqCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__2";
    /// `AIG.mkOrCached` at `BVBit`.
    fn mk_or_cached(aig: AIG<BVBit>, input: Obj) -> Entrypoint<BVBit> = "l_Std_Sat_AIG_mkOrCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__3";
    /// `AIG.mkIfCached` at `BVBit`.
    fn mk_if_cached(aig: AIG<BVBit>, input: Obj) -> Entrypoint<BVBit> = "l_Std_Sat_AIG_mkIfCached___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblastWithCache_go_spec__4";
}

lean_obj::global! {
    /// `AIG.empty` at `BVBit` (this module's compiled specialization, a closed constant).
    pub static AIG_EMPTY: AIG<BVBit> = "l_Std_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0";
}

/// `BVLogicalExpr.bitblastWithCache expr aig cache`.
pub fn bitblast_with_cache(expr: BVLogicalExpr, aig: AIG<BVBit>, cache: Cache) -> Return {
    go(aig, expr, cache)
}

/// What [`go`] does with the reference a subexpression comes to: Lean's recursion, its pending
/// steps on a stack of their own (a formula nests as deep as the heap holds).
enum Then {
    /// `.not`: `mkNotCached`.
    Not,
    /// `.ite`, its discriminant read: its branches next.
    IteLhs(BVLogicalExpr, BVLogicalExpr),
    /// `.ite`, its `then` branch read.
    IteRhs(BVLogicalExpr, Ref<BVBit>),
    /// `.ite`, both branches read: `mkIfCached`.
    Ite(Ref<BVBit>, Ref<BVBit>),
    /// `.gate g`, its left operand read: the right one next.
    GateRhs(Gate, BVLogicalExpr),
    /// `.gate g`, both operands read: the gate's cached constructor.
    Gate(Gate, Ref<BVBit>),
}

/// `bitblastWithCache.go aig expr cache`: subexpressions left to right, each a reference into the
/// AIG that the next one extends, the term-level cache threaded through.
pub fn go(aig: AIG<BVBit>, expr: BVLogicalExpr, cache: Cache) -> Return {
    let (mut aig, mut cache) = (aig, cache);
    let mut stack: Vec<Then> = Vec::new();
    let mut expr = expr;
    loop {
        // Down to a literal or a constant, the steps on the way pending.
        let mut r: Ref<BVBit> = loop {
            match expr.view() {
                BoolExprView::Literal { a0 } => {
                    let ret =
                        bv_pred_bitblast(aig, structure([a0.clone().into_obj(), cache.into_obj()]));
                    let ep = Entrypoint::<BVBit>::from_obj(ret.result().clone());
                    aig = ep.aig().clone();
                    cache = ret.cache().clone();
                    break ep.r#ref().clone();
                }
                // `aig.mkConstCached val`: the `false` node, inverted for `true`.
                BoolExprView::Const { a0 } => break Ref::mk(Nat::from_u64(0), a0),
                BoolExprView::Not { a0 } => {
                    let e = a0.clone();
                    stack.push(Then::Not);
                    expr = e;
                }
                BoolExprView::Ite { a0, a1, a2 } => {
                    let (d, l, r) = (a0.clone(), a1.clone(), a2.clone());
                    stack.push(Then::IteLhs(l, r));
                    expr = d;
                }
                BoolExprView::Gate { a0, a1, a2 } => {
                    let (l, r) = (a1.clone(), a2.clone());
                    stack.push(Then::GateRhs(a0, r));
                    expr = l;
                }
                BoolExprView::_Phantom(never, _) => match never {},
            }
        };
        // The pending steps the reference completes, up to one that reads another subexpression.
        loop {
            match stack.pop() {
                None => return Return::mk(Entrypoint::mk(aig, r).into_obj(), cache),
                // `aig.mkNotCached ref`: `⟨aig, ref.not⟩`.
                Some(Then::Not) => r = Ref::mk(r.gate().clone(), !r.invert()),
                Some(Then::IteLhs(l, rhs)) => {
                    stack.push(Then::IteRhs(rhs, r));
                    expr = l;
                    break;
                }
                Some(Then::IteRhs(rhs, d)) => {
                    stack.push(Then::Ite(d, r));
                    expr = rhs;
                    break;
                }
                Some(Then::Ite(d, l)) => {
                    let ep =
                        mk_if_cached(aig, structure([d.into_obj(), l.into_obj(), r.into_obj()]));
                    aig = ep.aig().clone();
                    r = ep.r#ref().clone();
                }
                Some(Then::GateRhs(g, rhs)) => {
                    stack.push(Then::Gate(g, r));
                    expr = rhs;
                    break;
                }
                Some(Then::Gate(g, l)) => {
                    let input = structure([l.into_obj(), r.into_obj()]);
                    let ep = match g {
                        Gate::And => mk_gate_cached(aig, input),
                        Gate::Xor => mk_xor_cached(aig, input),
                        Gate::Beq => mk_beq_cached(aig, input),
                        Gate::Or => mk_or_cached(aig, input),
                    };
                    aig = ep.aig().clone();
                    r = ep.r#ref().clone();
                }
            }
        }
    }
}

/// `BVLogicalExpr.bitblast expr`: bitblasted from the empty AIG and cache, the entrypoint alone.
pub fn bitblast(expr: BVLogicalExpr) -> Entrypoint<BVBit> {
    let aig = AIG_EMPTY.get().clone();
    let cache = cache_empty(&aig);
    let ret = go(aig, expr, cache);
    Entrypoint::from_obj(ret.result().clone())
}

/// A structure of object fields only (`BinaryInput`, `TernaryInput`, `WithCache`: constructor 0,
/// no scalars).
fn structure<const N: usize>(fields: [Obj; N]) -> Obj {
    Obj::new_ctor(0, fields, 0).finish()
}
