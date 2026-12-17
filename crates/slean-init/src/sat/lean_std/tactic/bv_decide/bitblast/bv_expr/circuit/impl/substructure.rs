//! Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Substructure.lean (Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0; spec 002 FR29): a `BVLogicalExpr` turned into an AIG with maximal subterm
//! sharing. Its predicates are bitblasted through the term-level cache by `BVPred.bitblast`
//! ([`super::pred`]: slean-sat's circuits on Lean's AIG and cache); its gates are slean-init's
//! `AIG.mk*Cached` at `BVBit` (Std/Sat/AIG/Cached.lean, the functions this module's compiled
//! code specializes).

use crate::sat::lean_std::sat::aig::cached::{Builder, R};
use crate::sat::lean_std::sat::aig::{cached_gates, r#if};
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::sat::aig::basic::{AIG, Entrypoint, EntrypointApi, Ref};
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

/// `Hashable BVBit` and `DecidableEq BVBit`: the cached builders' instances.
pub(super) fn instances() -> (Hashable<Obj>, Obj) {
    use crate::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic as bv;
    (
        Hashable::from_obj(bv::inst_hashable_bv_bit()),
        bv::inst_decidable_eq_bv_bit().into_obj(),
    )
}

/// `AIG.empty`: the constant node and an empty cache (`Cache.empty`, `{}`).
fn aig_empty() -> AIG<BVBit> {
    crate::sat::lean_std::sat::aig::basic::aig_empty()
}

/// `BVExpr.Cache.empty`: `{}` (the structure is its map).
fn cache_empty() -> Cache {
    Cache::from_obj(lean_containers::hash_map::raw::empty(8))
}

/// `BVLogicalExpr.bitblastWithCache expr aig cache`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblastWithCache")]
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
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblastWithCache.go")]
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
                    let ret = super::pred::bitblast_pred(aig, a0, cache);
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
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblast")]
pub fn bitblast(expr: BVLogicalExpr) -> Entrypoint<BVBit> {
    let ret = go(aig_empty(), expr, cache_empty());
    Entrypoint::from_obj(ret.result().clone())
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Sat.AIG.empty._at_.Std.Tactic.BVDecide.BVLogicalExpr.bitblast.spec_0", module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Substructure")] pub c_l_std_sat_aig_empty_at_00std_tactic_bvdecide_bvlogicalexpr_bitblast_spec_0 "Std.Sat.AIG.empty._at_.Std.Tactic.BVDecide.BVLogicalExpr.bitblast.spec_0" = {
        let v6955_x_1 = boxed(0);
        let v6955_x_2 = nat(16);
        let v6956_x_1 = { let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v6955_x_2).to_u64().expect("a replicate count") as usize; obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![v6955_x_1.clone(); n])) };
        let v6956_x_2 = nat(0);
        let v6957_x_1 = ctor(0, [v6956_x_2.clone(), v6956_x_1.clone()], 0).finish();
        let v6954_x_1 = boxed(0);
        let _x_2 = nat(1);
        let v6954_x_3 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v6957_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6954_x_3.clone()).push(v6954_x_1.clone()));
        ctor(0, [v6957_x_2.clone(), v6957_x_1.clone()], 0).finish()
    } }
}
