//! `BVBit`'s instances as bv_decide passes them (Std/Tactic/BVDecide/Bitblast/BVExpr/Basic.lean's
//! `deriving Hashable, DecidableEq` and `ToString BVBit`, Lean v4.35.0): slean-init's Rust
//! (spec 002 FR29: no compiled instance).

use lean_obj::closure::Closure;
use lean_types::init::data::to_string::basic::ToString;
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit;

use slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic as bv;

/// `instDecidableEqBVBit` as the closure compiled code passes.
pub fn dec_eq_bv_bit() -> Closure {
    bv::inst_decidable_eq_bv_bit()
}

/// `instHashableBVBit`.
pub fn hashable_bv_bit() -> Hashable<BVBit> {
    lean_obj::Value::from_obj(bv::inst_hashable_bv_bit())
}

/// `instToStringBVBit`.
pub fn to_string_bv_bit() -> ToString<BVBit> {
    lean_obj::Value::from_obj(bv::inst_to_string_bv_bit())
}
