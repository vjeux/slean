//! `BVBit`'s and `PackedBitVec`'s instances as bv_decide passes them (Std/Tactic/BVDecide/Bitblast/
//! BVExpr/Basic.lean's `deriving Hashable, DecidableEq` and `ToString BVBit`): slean-init's Rust
//! from v4.36 (spec 002 FR29: no compiled instance), Std's compiled ones before (spec 036 FR4:
//! slean-init's sat ports are v4.36's).

use lean_obj::closure::Closure;
use lean_types::init::data::to_string::basic::ToString;
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{BVBit, PackedBitVec};

slean_version::if_ge_4_36! {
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

    /// `hash p` (the derived `Hashable PackedBitVec`).
    pub fn packed_bit_vec_hash(p: &PackedBitVec) -> u64 {
        bv::packed_bit_vec_hash(p)
    }

    /// `x == y` (the derived `DecidableEq PackedBitVec`).
    pub fn packed_bit_vec_eq(x: &PackedBitVec, y: &PackedBitVec) -> bool {
        bv::packed_bit_vec_eq(x, y)
    }

    /// `instInhabitedPackedBitVec`: the derived default, `⟨0#0⟩`.
    pub fn inhabited_packed_bit_vec() -> lean_types::init::prelude::Inhabited<PackedBitVec> {
        use lean_types::derive::Inhabited as _;
        lean_obj::Value::from_obj(lean_obj::Value::into_obj(PackedBitVec::default_value()))
    }
}

slean_version::if_lt_4_36! {
    lean_obj::import! {
        /// `instDecidableEqBVBit` as the closure compiled code passes.
        pap fn dec_eq_bv_bit_pap() -> Closure = "l_Std_Tactic_BVDecide_instDecidableEqBVBit___boxed" / 2;
        /// `Std.Tactic.BVDecide.BVExpr.instHashablePackedBitVec.hash`.
        fn packed_hash(x0: &PackedBitVec) -> u64 = "l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec_hash";
        /// `Std.Tactic.BVDecide.BVExpr.instDecidableEqPackedBitVec.decEq`.
        fn packed_dec_eq(x0: &PackedBitVec, x1: &PackedBitVec) -> bool = "l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec_decEq";
    }

    lean_obj::global! {
        /// `Std.Tactic.BVDecide.instHashableBVBit`.
        static INST_HASHABLE_BV_BIT: Hashable<BVBit> = "l_Std_Tactic_BVDecide_instHashableBVBit";
        /// `Std.Tactic.BVDecide.instToStringBVBit`.
        static INST_TO_STRING_BV_BIT: ToString<BVBit> = "l_Std_Tactic_BVDecide_instToStringBVBit";
        /// `Std.Tactic.BVDecide.BVExpr.instInhabitedPackedBitVec`.
        static INST_INHABITED_PACKED_BIT_VEC: lean_types::init::prelude::Inhabited<PackedBitVec> = "l_Std_Tactic_BVDecide_BVExpr_instInhabitedPackedBitVec";
    }

    /// `instDecidableEqBVBit` as the closure compiled code passes.
    pub fn dec_eq_bv_bit() -> Closure {
        dec_eq_bv_bit_pap()
    }

    /// `instHashableBVBit`.
    pub fn hashable_bv_bit() -> Hashable<BVBit> {
        INST_HASHABLE_BV_BIT.get().clone()
    }

    /// `instToStringBVBit`.
    pub fn to_string_bv_bit() -> ToString<BVBit> {
        INST_TO_STRING_BV_BIT.get().clone()
    }

    /// `hash p` (the derived `Hashable PackedBitVec`).
    pub fn packed_bit_vec_hash(p: &PackedBitVec) -> u64 {
        packed_hash(p)
    }

    /// `x == y` (the derived `DecidableEq PackedBitVec`).
    pub fn packed_bit_vec_eq(x: &PackedBitVec, y: &PackedBitVec) -> bool {
        packed_dec_eq(x, y)
    }

    /// `instInhabitedPackedBitVec`.
    pub fn inhabited_packed_bit_vec() -> lean_types::init::prelude::Inhabited<PackedBitVec> {
        INST_INHABITED_PACKED_BIT_VEC.get().clone()
    }
}
