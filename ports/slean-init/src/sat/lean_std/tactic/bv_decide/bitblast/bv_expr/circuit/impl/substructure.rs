//! Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Substructure.lean (Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0; spec 002 FR29): a `BVLogicalExpr` turned into an AIG with maximal subterm
//! sharing, by slean-sat's bitblaster on Lean's own AIG and term-level cache ([`super::pred`]).

use super::pred::extend;
use lean_types::lean_std::sat::aig::basic::{AIG, Entrypoint};
use lean_types::lean_std::tactic::bv_decide::bitblast::bool_expr::basic::BoolExpr;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{BVBit, BVPred};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::expr::Cache;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::pred::{
    Return, ReturnApi,
};
use slean_sat_lean::bitblast::{read, too_long};

/// `Std.Tactic.BVDecide.BVLogicalExpr`.
pub type BVLogicalExpr = BoolExpr<BVPred>;

/// `BVLogicalExpr.bitblastWithCache expr aig cache`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblastWithCache")]
pub fn bitblast_with_cache(expr: BVLogicalExpr, aig: AIG<BVBit>, cache: Cache) -> Return {
    go(aig, expr, cache)
}

/// `bitblastWithCache.go aig expr cache`: subexpressions left to right, each a reference into the
/// AIG that the next one extends, the term-level cache threaded through.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblastWithCache.go")]
pub fn go(aig: AIG<BVBit>, expr: BVLogicalExpr, cache: Cache) -> Return {
    let (reader, root) = read(&expr).unwrap_or_else(|| too_long());
    extend(&reader, aig, cache, |g, c| {
        slean_sat::bitblast::bitblast_with_cache(reader.problem(), root, g, c)
    })
}

/// `BVLogicalExpr.bitblast expr`: bitblasted from the empty AIG and cache (`{}`), the entrypoint alone.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.bitblast")]
pub fn bitblast(expr: BVLogicalExpr) -> Entrypoint<BVBit> {
    let empty = crate::sat::lean_std::sat::aig::basic::aig_empty();
    let cache = Cache::from_obj(slean_rt::containers::hash_map::raw::empty(8));
    Entrypoint::from_obj(go(empty, expr, cache).result().clone())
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
