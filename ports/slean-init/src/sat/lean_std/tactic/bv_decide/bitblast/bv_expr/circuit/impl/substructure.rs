//! Port of Lean v4.37.0's Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Substructure.lean
//! (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002 FR29): a `BVLogicalExpr` turned into an
//! AIG with maximal subterm sharing. Its predicates are bitblasted through the term-level cache by
//! `BVPred.bitblast` ([`super::pred`]: slean-sat's circuits on Lean's AIG and cache); its gates are
//! slean-init's `AIG.mk*Cached` at `BVBit` (Std/Sat/AIG/Cached.lean, the functions this module's
//! compiled code specializes). Since v4.37 `BVLogicalExpr.Cache` also maps each logical
//! subexpression already bitblasted to its reference (`goCache`), so a subexpression shared within
//! the expression, or met again by a later incremental call, is bitblasted once.

use crate::sat::lean_std::sat::aig::cached::{Builder, R};
use crate::sat::lean_std::sat::aig::{cached_gates, r#if};
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::internal::sat::aig::basic::{AIG, Entrypoint, EntrypointApi, Ref};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVBit, BVLogicalExpr, BVLogicalExprApi as _, BVLogicalExprView, Gate,
};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::expr::Cache as ExprCache;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::pred::ReturnApi as _;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::substructure::{
    Cache, CacheApi,
};
use lean_types::prelude::*;
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::KeyOps;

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

/// `{}`: an empty `Std.HashMap` (8 slots' capacity, as Lean's `{}`).
fn empty_map() -> Obj {
    slean_rt::containers::hash_map::raw::empty(8)
}

/// `BVLogicalExpr.Cache.empty`: `⟨.empty, {}⟩`, the expression cache (`BVExpr.Cache.empty`, its
/// map) and the logical-expression map both empty.
pub fn cache_empty() -> Cache {
    Cache::mk(
        ExprCache::from_obj(empty_map()),
        Value::from_obj(empty_map()),
    )
}

/// The keys of `Cache.map`, a `Std.HashMap BVLogicalExpr AIG.Fanin`: `instHashable`'s `hash` (the
/// computed `hashCode`) and `decEq`'s equality.
struct Keys;

impl KeyOps for Keys {
    fn hash(&self, k: &Obj) -> u64 {
        BVLogicalExpr::cast_ref(k).hash_code()
    }

    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        crate::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::bv_logical_expr_eq(
            BVLogicalExpr::cast_ref(a),
            BVLogicalExpr::cast_ref(b),
        )
    }
}

/// `AIG.Fanin.mk gate invert`: `gate * 2 ||| invert.toNat` (the structure is its number).
fn fanin(r: R) -> Nat {
    Nat::from_u64(r.gate * 2 + u64::from(r.invert))
}

/// `cache.get? expr`: the reference `expr` was bitblasted to (`⟨fanin.gate, fanin.invert⟩`).
fn cache_get(cache: &Cache, expr: &BVLogicalExpr) -> Option<R> {
    raw::find_entry(&Keys, cache.map().obj(), expr.obj()).map(|(_, v)| {
        let f = Nat::cast_ref(v)
            .to_u64()
            .expect("bv_decide: a Fanin indexes the AIG");
        R {
            gate: f >> 1,
            invert: f & 1 != 0,
        }
    })
}

/// `cache.insert expr ref`: `expr ↦ .mk ref.gate ref.invert` in the map, the expression cache as
/// it is.
fn cache_insert(cache: Cache, expr: BVLogicalExpr, r: R) -> Cache {
    let map = cache.map().obj().clone();
    let map = raw::insert(&Keys, map, expr.into_obj(), fanin(r).into_obj(), true);
    cache.with_map(Value::from_obj(map))
}

/// `BVLogicalExpr.Cache.empty aig` (v4.37: over the AIG it caches).
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.BVLogicalExpr.Cache.empty",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn entry_cache_empty(_aig: &AIG<BVBit>) -> Cache {
    cache_empty()
}

/// `Cache.get? aig cache expr`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.BVLogicalExpr.Cache.get?",
    boxed,
    red_arg(x1 borrowed, x2),
    red_arg_boxed
)]
pub fn entry_cache_get(
    _aig: &AIG<BVBit>,
    cache: &Cache,
    expr: BVLogicalExpr,
) -> lean_types::Option<Ref<BVBit>> {
    lean_types::Option::from_option(cache_get(cache, &expr).map(|r| lean_obj::retype(r.to_ref())))
}

/// `Cache.insert aig cache expr ref`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.BVLogicalExpr.Cache.insert",
    boxed,
    red_arg(x1, x2, x3 borrowed),
    red_arg_boxed
)]
pub fn entry_cache_insert(
    _aig: &AIG<BVBit>,
    cache: Cache,
    expr: BVLogicalExpr,
    r: &Ref<BVBit>,
) -> Cache {
    use lean_types::lean_std::internal::sat::aig::basic::RefApi as _;
    let r = R {
        gate: r.gate().to_u64().expect("bv_decide: a Ref indexes the AIG"),
        invert: r.invert(),
    };
    cache_insert(cache, expr, r)
}

/// `Cache.cast aig1 aig2 cache h`: the same cache over the extended AIG (`exprs.cast h`, the map
/// as it is: both are their maps, the proofs erased).
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.Cache.cast", erased = [3], boxed, red_arg(x2))]
pub fn entry_cache_cast(_aig1: &AIG<BVBit>, _aig2: &AIG<BVBit>, cache: Cache) -> Cache {
    cache
}

/// `BVLogicalExpr.Return aig`, `⟨result, cache⟩`: the entrypoint into the extended AIG and the
/// extended cache (a structure of two fields, the `Prod` layout; lean-types has no item for it).
pub type Return = lean_types::Prod<Entrypoint<BVBit>, Cache>;

/// `BVLogicalExpr.bitblastWithCache expr aig cache`: `goCache aig expr cache`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblastWithCache")]
pub fn bitblast_with_cache(expr: BVLogicalExpr, aig: AIG<BVBit>, cache: Cache) -> Return {
    go_cache(aig, expr, cache)
}

/// What [`go_cache`] does with the reference a subexpression comes to: Lean's recursion, its
/// pending steps on a stack of their own (a formula nests as deep as the heap holds). Each step
/// that completes a subexpression `go` read holds that subexpression, for `goCache` to insert.
enum Then {
    /// `go (.not x)`, `x` read: `mkNotCached`.
    Not(BVLogicalExpr),
    /// `go (.ite d l r)`, `d` read: `l` next.
    IteLhs(BVLogicalExpr, BVLogicalExpr, BVLogicalExpr),
    /// `go (.ite d l r)`, `l` read: `r` next.
    IteRhs(BVLogicalExpr, BVLogicalExpr, R),
    /// `go (.ite d l r)`, both branches read: `mkIfCached`.
    Ite(BVLogicalExpr, R, R),
    /// `go (.gate g x y)`, `x` read: `y` next.
    GateRhs(BVLogicalExpr, Gate, BVLogicalExpr),
    /// `go (.gate g x y)`, both operands read: the gate's cached constructor.
    Gate(BVLogicalExpr, Gate, R),
}

/// `bitblastWithCache.goCache aig expr cache`: the reference the cache holds for `expr`, else
/// `go`'s (subexpressions left to right through `goCache`, each a reference into the AIG that the
/// next one extends, the caches threaded through), inserted into the cache.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblastWithCache.goCache")]
pub fn go_cache(aig: AIG<BVBit>, expr: BVLogicalExpr, cache: Cache) -> Return {
    let (aig, r, cache) = run(aig, expr, cache, true);
    finish(aig, r, cache)
}

/// `bitblastWithCache.go aig expr cache`: `expr`'s constructor, its subexpressions through
/// `goCache`; `expr` itself is not looked up or inserted.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblastWithCache.go")]
pub fn go(aig: AIG<BVBit>, expr: BVLogicalExpr, cache: Cache) -> Return {
    let (aig, r, cache) = run(aig, expr, cache, false);
    finish(aig, r, cache)
}

/// `⟨⟨aig, ref⟩, cache⟩`.
fn finish(aig: AIG<BVBit>, r: R, cache: Cache) -> Return {
    let r: Ref<BVBit> = lean_obj::retype(r.to_ref());
    lean_types::Prod::new(Entrypoint::mk(aig, r), cache)
}

/// `goCache` (`look_up_root`) or `go` on `expr`: the extended AIG, `expr`'s reference into it and
/// the extended cache.
fn run(
    aig: AIG<BVBit>,
    expr: BVLogicalExpr,
    cache: Cache,
    look_up_root: bool,
) -> (AIG<BVBit>, R, Cache) {
    let (hash, deq) = instances();
    let (mut aig, mut cache) = (aig, cache);
    let mut stack: Vec<Then> = Vec::new();
    let mut expr = expr;
    // Whether the next `expr` goes through `goCache` (every subexpression does; the root only
    // for `goCache`).
    let mut cached = look_up_root;
    // One batch of cached builders on `aig`.
    let build = |aig: AIG<BVBit>, f: &mut dyn FnMut(&mut Builder<'_>) -> R| {
        let mut b = Builder::new(&hash, &deq, lean_obj::retype(aig));
        let r = f(&mut b);
        (lean_obj::retype::<AIG<Obj>, AIG<BVBit>>(b.finish()), r)
    };
    loop {
        // Down to a subexpression the cache holds, a literal or a constant, the steps on the way
        // pending; `r` its reference.
        let mut r: R = loop {
            if cached && let Some(r) = cache_get(&cache, &expr) {
                break r;
            }
            let node = expr.clone();
            match expr.view() {
                BVLogicalExprView::Literal { a0 } => {
                    let ret = super::pred::bitblast_pred(aig, a0, cache.exprs().clone());
                    let ep = Entrypoint::<BVBit>::from_obj(ret.result().clone());
                    aig = ep.aig().clone();
                    // `{ cache.cast hpred with exprs }`
                    cache = cache.with_exprs(ret.cache().clone());
                    let r = R::of(lean_obj::retype_ref(ep.r#ref()));
                    if cached {
                        cache = cache_insert(cache, node, r);
                    }
                    break r;
                }
                // `aig.mkConstCached val`: the `false` node, inverted for `true`.
                BVLogicalExprView::Const { a0 } => {
                    let r = R::constant(a0);
                    if cached {
                        cache = cache_insert(cache, node, r);
                    }
                    break r;
                }
                BVLogicalExprView::Not { a0 } => {
                    let e = a0.clone();
                    stack.push(Then::Not(node));
                    expr = e;
                }
                BVLogicalExprView::Ite { a0, a1, a2 } => {
                    let (d, l, rhs) = (a0.clone(), a1.clone(), a2.clone());
                    stack.push(Then::IteLhs(node, l, rhs));
                    expr = d;
                }
                BVLogicalExprView::Gate { a0, a1, a2 } => {
                    let (l, rhs) = (a1.clone(), a2.clone());
                    stack.push(Then::GateRhs(node, a0, rhs));
                    expr = l;
                }
            }
            cached = true;
        };
        // The pending steps the reference completes, up to one that reads another subexpression;
        // each completed subexpression inserted (`goCache`), save a root `go` was called on.
        loop {
            match stack.pop() {
                None => return (aig, r, cache),
                // `aig.mkNotCached ref`: `⟨aig, ref.not⟩`.
                Some(Then::Not(node)) => {
                    r = r.not();
                    cache = insert_unless_root(cache, node, r, look_up_root, stack.is_empty());
                }
                Some(Then::IteLhs(node, l, rhs)) => {
                    stack.push(Then::IteRhs(node, rhs, r));
                    expr = l;
                    break;
                }
                Some(Then::IteRhs(node, rhs, d)) => {
                    stack.push(Then::Ite(node, d, r));
                    expr = rhs;
                    break;
                }
                Some(Then::Ite(node, d, l)) => {
                    let t = r;
                    (aig, r) = build(aig, &mut |b| r#if::if_gates(b, d, l, t));
                    cache = insert_unless_root(cache, node, r, look_up_root, stack.is_empty());
                }
                Some(Then::GateRhs(node, g, rhs)) => {
                    stack.push(Then::Gate(node, g, r));
                    expr = rhs;
                    break;
                }
                Some(Then::Gate(node, g, l)) => {
                    let rr = r;
                    (aig, r) = build(aig, &mut |b| match g {
                        Gate::And => b.gate(l, rr),
                        Gate::Xor => cached_gates::xor(b, l, rr),
                        Gate::Beq => cached_gates::beq(b, l, rr),
                        Gate::Or => cached_gates::or(b, l, rr),
                    });
                    cache = insert_unless_root(cache, node, r, look_up_root, stack.is_empty());
                }
            }
        }
        cached = true;
    }
}

/// `goCache`'s `cache.insert expr result.val.ref` for a completed subexpression: the root's step
/// is the stack's last, and the root of a `go` call (not `goCache`) is its caller's to insert.
fn insert_unless_root(
    cache: Cache,
    node: BVLogicalExpr,
    r: R,
    root_cached: bool,
    is_root: bool,
) -> Cache {
    if is_root && !root_cached {
        cache
    } else {
        cache_insert(cache, node, r)
    }
}

/// `BVLogicalExpr.bitblast expr`: bitblasted from the empty AIG and caches, the entrypoint alone.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblast")]
pub fn bitblast(expr: BVLogicalExpr) -> Entrypoint<BVBit> {
    let (aig, r, _) = run(aig_empty(), expr, cache_empty(), true);
    Entrypoint::mk(aig, lean_obj::retype(r.to_ref()))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Internal.Sat.AIG.empty._at_.Std.Tactic.BVDecide.BVLogicalExpr.bitblast.spec_0", module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Substructure")] pub c_l_std_sat_aig_empty_at_00std_tactic_bvdecide_bvlogicalexpr_bitblast_spec_0 "Std.Internal.Sat.AIG.empty._at_.Std.Tactic.BVDecide.BVLogicalExpr.bitblast.spec_0" = {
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
