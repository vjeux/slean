//! Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Substructure.lean (Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0; spec 002 FR29): a `BVLogicalExpr` turned into an AIG with maximal subterm
//! sharing. Its predicates are bitblasted through the term-level cache by `BVPred.bitblast`, which
//! stays compiled (bv_decide bitblasts in slean-sat, so Std's circuits are cold: spec 002 FR29's
//! end state runs them from their IR); its gates are slean-init's `AIG.mk*Cached` at `BVBit`
//! (Std/Sat/AIG/Cached.lean, the functions this module's compiled code specializes).

use crate::sat::lean_std::sat::aig::cached::{Builder, R};
use crate::sat::lean_std::sat::aig::{cached_gates, r#if};
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::sat::aig::basic::{
    AIG, AIGApi, Decl, DeclApi, Entrypoint, EntrypointApi, Ref,
};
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
    /// `instDecidableEqBVBit`, the closure compiled code passes as `DecidableEq BVBit` (derived:
    /// spec 002 FR17 leaves it to lean-derive).
    pap fn inst_decidable_eq_bv_bit() -> lean_obj::closure::Closure = "l_Std_Tactic_BVDecide_instDecidableEqBVBit___boxed" / 2;
}

/// `Hashable BVBit` and `DecidableEq BVBit`: the cached builders' instances.
fn instances() -> (Hashable<Obj>, Obj) {
    use lean_calls::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::INST_HASHABLE_BV_BIT;
    (
        Hashable::from_obj(INST_HASHABLE_BV_BIT.get().clone().into_obj()),
        inst_decidable_eq_bv_bit().into_obj(),
    )
}

/// `AIG.empty`: the constant node and an empty cache (`Cache.empty`, `{}`).
fn aig_empty() -> AIG<BVBit> {
    AIG::mk(
        LArray::from_vec(vec![Decl::r#false()]),
        lean_containers::hash_map::raw::empty(8),
    )
}

/// `BVExpr.Cache.empty`: `{}` (the structure is its map).
fn cache_empty() -> Cache {
    Cache::from_obj(lean_containers::hash_map::raw::empty(8))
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
    IteRhs(BVLogicalExpr, R),
    /// `.ite`, both branches read: `mkIfCached`.
    Ite(R, R),
    /// `.gate g`, its left operand read: the right one next.
    GateRhs(Gate, BVLogicalExpr),
    /// `.gate g`, both operands read: the gate's cached constructor.
    Gate(Gate, R),
}

/// `bitblastWithCache.go aig expr cache`: subexpressions left to right, each a reference into the
/// AIG that the next one extends, the term-level cache threaded through.
pub fn go(aig: AIG<BVBit>, expr: BVLogicalExpr, cache: Cache) -> Return {
    let (hash, deq) = instances();
    let (mut aig, mut cache) = (aig, cache);
    let mut stack: Vec<Then> = Vec::new();
    let mut expr = expr;
    // One batch of cached builders on `aig`.
    let build = |aig: AIG<BVBit>, f: &mut dyn FnMut(&mut Builder<'_>) -> R| {
        let mut b = Builder::new(&hash, &deq, lean_obj::retype(aig));
        let r = f(&mut b);
        (lean_obj::retype::<AIG<Obj>, AIG<BVBit>>(b.finish()), r)
    };
    loop {
        // Down to a literal or a constant, the steps on the way pending.
        let mut r: R = loop {
            match expr.view() {
                BoolExprView::Literal { a0 } => {
                    let ret =
                        bv_pred_bitblast(aig, structure([a0.clone().into_obj(), cache.into_obj()]));
                    let ep = Entrypoint::<BVBit>::from_obj(ret.result().clone());
                    aig = ep.aig().clone();
                    cache = ret.cache().clone();
                    break R::of(lean_obj::retype_ref(ep.r#ref()));
                }
                // `aig.mkConstCached val`: the `false` node, inverted for `true`.
                BoolExprView::Const { a0 } => break R::constant(a0),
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
                None => {
                    let r: Ref<BVBit> = lean_obj::retype(r.to_ref());
                    return Return::mk(Entrypoint::mk(aig, r).into_obj(), cache);
                }
                // `aig.mkNotCached ref`: `⟨aig, ref.not⟩`.
                Some(Then::Not) => r = r.not(),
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
                    let t = r;
                    (aig, r) = build(aig, &mut |b| r#if::if_gates(b, d, l, t));
                }
                Some(Then::GateRhs(g, rhs)) => {
                    stack.push(Then::Gate(g, r));
                    expr = rhs;
                    break;
                }
                Some(Then::Gate(g, l)) => {
                    let rr = r;
                    (aig, r) = build(aig, &mut |b| match g {
                        Gate::And => b.gate(l, rr),
                        Gate::Xor => cached_gates::xor(b, l, rr),
                        Gate::Beq => cached_gates::beq(b, l, rr),
                        Gate::Or => cached_gates::or(b, l, rr),
                    });
                }
            }
        }
    }
}

/// `BVLogicalExpr.bitblast expr`: bitblasted from the empty AIG and cache, the entrypoint alone.
pub fn bitblast(expr: BVLogicalExpr) -> Entrypoint<BVBit> {
    let ret = go(aig_empty(), expr, cache_empty());
    Entrypoint::from_obj(ret.result().clone())
}

/// A structure of object fields only (`WithCache`: constructor 0, no scalars).
fn structure<const N: usize>(fields: [Obj; N]) -> Obj {
    Obj::new_ctor(0, fields, 0).finish()
}
