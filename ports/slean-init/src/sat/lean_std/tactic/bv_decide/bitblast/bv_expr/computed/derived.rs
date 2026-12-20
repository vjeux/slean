//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Std.Tactic.BVDecide.instHashableBVBit.hash`: lean-types' `derive_hand::bv_bit_hash`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.instHashableBVBit.hash", boxed)]
pub fn std_tactic_bvdecide_inst_hashable_bvbit_hash(
        x: &lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit) -> u64 {
    lean_types::derive_hand::bv_bit_hash(&x)
}
lean_obj::import! {
    /// The closure compiled code builds over `Std.Tactic.BVDecide.instHashableBVBit.hash`.
    pap fn std_tactic_bvdecide_inst_hashable_bvbit_closure() -> lean_obj::closure::Closure = "l_Std_Tactic_BVDecide_instHashableBVBit_hash___boxed" / 1;
}
/// `Std.Tactic.BVDecide.instHashableBVBit`: the closure over its one method.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.instHashableBVBit",
    module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic"
)]
pub fn std_tactic_bvdecide_inst_hashable_bvbit() -> lean_types::init::prelude::Hashable<lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit> {
    <lean_types::init::prelude::Hashable<lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit> as lean_types::init::prelude::HashableApi<lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit>>::mk(
        lean_obj::Value::into_obj(std_tactic_bvdecide_inst_hashable_bvbit_closure()))
}
/// `Std.Tactic.BVDecide.instDecidableEqBVBit.decEq`: lean-types' `derive_hand::bv_bit_dec_eq`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.instDecidableEqBVBit.decEq", boxed)]
pub fn std_tactic_bvdecide_inst_decidable_eq_bvbit_dec_eq(
        a: &lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
        b: &lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit) -> bool {
    lean_types::derive_hand::bv_bit_dec_eq(&a, &b)
}
/// `Std.Tactic.BVDecide.instDecidableEqBVBit`: `fun a b => decEq a b`, the class being the function type.
#[lean_obj::lean_export("Std.Tactic.BVDecide.instDecidableEqBVBit", boxed)]
pub fn std_tactic_bvdecide_inst_decidable_eq_bvbit(
        a: &lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
        b: &lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit) -> bool {
    std_tactic_bvdecide_inst_decidable_eq_bvbit_dec_eq(a, b)
}
/// `Std.Tactic.BVDecide.BVExpr.instHashablePackedBitVec.hash`: lean-types' `derive_hand::packed_bit_vec_hash`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVExpr.instHashablePackedBitVec.hash", boxed)]
pub fn std_tactic_bvdecide_bvexpr_inst_hashable_packed_bit_vec_hash(
        x: &lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec) -> u64 {
    lean_types::derive_hand::packed_bit_vec_hash(&x)
}
lean_obj::import! {
    /// The closure compiled code builds over `Std.Tactic.BVDecide.BVExpr.instHashablePackedBitVec.hash`.
    pap fn std_tactic_bvdecide_bvexpr_inst_hashable_packed_bit_vec_closure() -> lean_obj::closure::Closure = "l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec_hash___boxed" / 1;
}
/// `Std.Tactic.BVDecide.BVExpr.instHashablePackedBitVec`: the closure over its one method.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.BVExpr.instHashablePackedBitVec",
    module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic"
)]
pub fn std_tactic_bvdecide_bvexpr_inst_hashable_packed_bit_vec() -> lean_types::init::prelude::Hashable<lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec> {
    <lean_types::init::prelude::Hashable<lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec> as lean_types::init::prelude::HashableApi<lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec>>::mk(
        lean_obj::Value::into_obj(std_tactic_bvdecide_bvexpr_inst_hashable_packed_bit_vec_closure()))
}
/// `Std.Tactic.BVDecide.BVExpr.instDecidableEqPackedBitVec.decEq`: lean-types' `derive_hand::packed_bit_vec_dec_eq`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVExpr.instDecidableEqPackedBitVec.decEq", boxed)]
pub fn std_tactic_bvdecide_bvexpr_inst_decidable_eq_packed_bit_vec_dec_eq(
        a: &lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec,
        b: &lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec) -> bool {
    lean_types::derive_hand::packed_bit_vec_dec_eq(&a, &b)
}
/// `Std.Tactic.BVDecide.BVExpr.instDecidableEqPackedBitVec`: `fun a b => decEq a b`, the class being the function type.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVExpr.instDecidableEqPackedBitVec", boxed)]
pub fn std_tactic_bvdecide_bvexpr_inst_decidable_eq_packed_bit_vec(
        a: &lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec,
        b: &lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec) -> bool {
    std_tactic_bvdecide_bvexpr_inst_decidable_eq_packed_bit_vec_dec_eq(a, b)
}
/// `Std.Tactic.BVDecide.instHashableBVPred.hash`: lean-types' `derive_hand::bv_pred_hash`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.instHashableBVPred.hash", boxed)]
pub fn std_tactic_bvdecide_inst_hashable_bvpred_hash(
        x: &lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred) -> u64 {
    lean_types::derive_hand::bv_pred_hash(&x)
}
lean_obj::import! {
    /// The closure compiled code builds over `Std.Tactic.BVDecide.instHashableBVPred.hash`.
    pap fn std_tactic_bvdecide_inst_hashable_bvpred_closure() -> lean_obj::closure::Closure = "l_Std_Tactic_BVDecide_instHashableBVPred_hash___boxed" / 1;
}
/// `Std.Tactic.BVDecide.instHashableBVPred`: the closure over its one method.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.instHashableBVPred",
    module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic"
)]
pub fn std_tactic_bvdecide_inst_hashable_bvpred() -> lean_types::init::prelude::Hashable<lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred> {
    <lean_types::init::prelude::Hashable<lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred> as lean_types::init::prelude::HashableApi<lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred>>::mk(
        lean_obj::Value::into_obj(std_tactic_bvdecide_inst_hashable_bvpred_closure()))
}
/// `Std.Tactic.BVDecide.instReprBVBit.repr`: lean-types' `derive_hand::bv_bit_repr`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.instReprBVBit.repr",
    boxed,
    red_arg(x0 borrowed),
    red_arg_boxed
)]
pub fn std_tactic_bvdecide_inst_repr_bvbit_repr(
    x: &lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
    prec: &lean_obj::Nat,
) -> lean_types::init::data::format::basic::Format {
    lean_types::derive_hand::bv_bit_repr(x, &prec)
}
lean_obj::import! {
    /// The closure compiled code builds over `Std.Tactic.BVDecide.instReprBVBit.repr`.
    pap fn std_tactic_bvdecide_inst_repr_bvbit_closure() -> lean_obj::closure::Closure = "l_Std_Tactic_BVDecide_instReprBVBit_repr___boxed" / 2;
}
/// `Std.Tactic.BVDecide.instReprBVBit`: the closure over its one method.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.instReprBVBit",
    module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic"
)]
pub fn std_tactic_bvdecide_inst_repr_bvbit() -> lean_types::init::data::repr::Repr<lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit> {
    <lean_types::init::data::repr::Repr<lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit> as lean_types::init::data::repr::ReprApi<lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit>>::mk(
        lean_obj::Value::into_obj(std_tactic_bvdecide_inst_repr_bvbit_closure()))
}
}
