//! Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Substructure.lean (Lean v4.37.0; Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0; spec 002 FR29): a `BVLogicalExpr` turned into an AIG with maximal subterm
//! sharing, by slean-sat's bitblaster on Lean's own AIG and caches ([`super::pred`]). Since v4.37 there are two, of
//! expressions and of formulas: a formula met again, in the same formula or by a later incremental call, is
//! bitblasted once.

use super::pred::{LeanCache, extend};
use crate::sat::lean_std::sat::aig::cached::{of_fanin, of_ref, to_fanin, to_ref};
use lean_obj::{Obj, Value};
use lean_types::lean_std::sat::aig::basic::{AIG, Entrypoint, Fanin as LeanFanin, Ref};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVBit, BVLogicalExpr, BVLogicalExprApi as _,
};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::expr::Cache as ExprsCache;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::substructure::{
    Cache, CacheApi as _,
};
use lean_types::{OptionApi as _, ProdApi as _};
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::KeyOps;
use slean_sat::aig::Fanin;
use slean_sat::bitblast::{BoolId, BvId, ExprCache};
use slean_sat_lean::bitblast::{Reader, read, too_long};

/// `BVLogicalExpr.Cache.empty`: `⟨.empty, {}⟩`, both maps empty.
pub fn cache_empty() -> Cache {
    let empty = || raw::empty(8);
    Cache::mk(ExprsCache::from_obj(empty()), Value::from_obj(empty()))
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

/// `cache.get? expr` in the map `map`.
fn formula(map: &Obj, expr: &BVLogicalExpr) -> Option<Fanin> {
    let (_, r) = raw::find_entry(&Keys, map, expr.as_obj())?;
    Some(of_fanin(LeanFanin::cast_ref(r)))
}

/// `cache.insert expr r` in the map `map`.
fn with_formula(map: Obj, expr: BVLogicalExpr, r: Fanin) -> Obj {
    raw::insert(&Keys, map, expr.into_obj(), to_fanin(r).into_obj(), true)
}

/// Lean's `BVLogicalExpr.Cache`, as slean-sat's bitblaster reads and extends it: a formula's key is its object.
struct LeanCaches<'r> {
    exprs: LeanCache<'r>,
    reader: &'r Reader,
    map: Obj,
}

impl ExprCache for LeanCaches<'_> {
    fn get(&mut self, id: BvId) -> Option<Vec<Fanin>> {
        self.exprs.get(id)
    }

    fn insert(&mut self, id: BvId, refs: &[Fanin]) {
        self.exprs.insert(id, refs);
    }

    fn get_bool(&mut self, id: BoolId) -> Option<Fanin> {
        formula(&self.map, self.reader.bool_obj(id))
    }

    fn insert_bool(&mut self, id: BoolId, r: Fanin) {
        let map = std::mem::replace(&mut self.map, Obj::boxed(0));
        self.map = with_formula(map, self.reader.bool_obj(id).clone(), r);
    }
}

/// `BVLogicalExpr.Return aig`, `⟨result, cache⟩`: the entrypoint into the extended AIG and the
/// extended cache (a structure of two fields, the `Prod` layout; lean-types has no item for it).
pub type Return = lean_types::Prod<Entrypoint<BVBit>, Cache>;

/// `goCache aig expr cache` (`cached`), or `go`, which neither looks `expr` itself up nor adds it.
fn blast(aig: AIG<BVBit>, expr: &BVLogicalExpr, cache: Cache, cached: bool) -> Return {
    let (reader, root) = read(expr).unwrap_or_else(|| too_long());
    let (exprs, map) = (cache.exprs().clone(), cache.map().as_obj().clone());
    // (Its maps are extended in place where nobody else has them.)
    drop(cache);
    let mut caches = LeanCaches {
        exprs: LeanCache::of(&reader, exprs),
        reader: &reader,
        map,
    };
    let entry = extend(&reader, aig, |g| {
        let how = match cached {
            true => slean_sat::bitblast::bitblast_with_cache,
            false => slean_sat::bitblast::bitblast_go,
        };
        how(reader.problem(), root, g, &mut caches)
    });
    let cache = Cache::mk(caches.exprs.finish(), Value::from_obj(caches.map));
    lean_types::Prod::new(entry, cache)
}

/// `BVLogicalExpr.bitblastWithCache expr aig cache`: `goCache aig expr cache`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblastWithCache")]
pub fn bitblast_with_cache(expr: BVLogicalExpr, aig: AIG<BVBit>, cache: Cache) -> Return {
    blast(aig, &expr, cache, true)
}

/// `bitblastWithCache.goCache aig expr cache`: the reference the cache holds for `expr`, else
/// `go`'s (subexpressions left to right through `goCache`, each a reference into the AIG that the
/// next one extends, the caches threaded through), inserted into the cache.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblastWithCache.goCache")]
pub fn go_cache(aig: AIG<BVBit>, expr: BVLogicalExpr, cache: Cache) -> Return {
    blast(aig, &expr, cache, true)
}

/// `bitblastWithCache.go aig expr cache`: `expr`'s constructor, its subexpressions through
/// `goCache`; `expr` itself is not looked up or inserted.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblastWithCache.go")]
pub fn go(aig: AIG<BVBit>, expr: BVLogicalExpr, cache: Cache) -> Return {
    blast(aig, &expr, cache, false)
}

/// `BVLogicalExpr.bitblast expr`: bitblasted from the empty AIG and caches, the entrypoint alone.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblast")]
pub fn bitblast(expr: BVLogicalExpr) -> Entrypoint<BVBit> {
    let empty = crate::sat::lean_std::sat::aig::basic::aig_empty();
    blast(empty, &expr, cache_empty(), true).fst().clone()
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
    lean_types::Option::from_option(formula(cache.map().as_obj(), &expr).map(to_ref))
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
    let map = with_formula(cache.map().as_obj().clone(), expr, of_ref(r));
    cache.with_map(Value::from_obj(map))
}

/// `Cache.cast aig1 aig2 cache h`: the same cache over the extended AIG (`exprs.cast h`, the map
/// as it is: both are their maps, the proofs erased).
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.Cache.cast", erased = [3], boxed, red_arg(x2))]
pub fn entry_cache_cast(_aig1: &AIG<BVBit>, _aig2: &AIG<BVBit>, cache: Cache) -> Cache {
    cache
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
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
