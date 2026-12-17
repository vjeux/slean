//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Meta.Grind.Arith.Cutsat.instHashableExpr_lean.hash`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.instHashableExpr_lean.hash", boxed)]
pub fn lean_meta_grind_arith_cutsat_inst_hashable_expr_lean_hash(x: &lean_types::init::data::int::linear::Expr) -> u64 {
    Hashable::hash(x)
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Meta.Grind.Arith.Cutsat.instHashableExpr_lean.hash`.
    pap fn lean_meta_grind_arith_cutsat_inst_hashable_expr_lean_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_Cutsat_instHashableExpr__lean_hash___boxed" / 1;
}
/// `Lean.Meta.Grind.Arith.Cutsat.instHashableExpr_lean`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Cutsat.instHashableExpr_lean",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof"
)]
pub fn lean_meta_grind_arith_cutsat_inst_hashable_expr_lean() -> lean_types::init::prelude::Hashable<lean_types::init::data::int::linear::Expr> {
    <lean_types::init::prelude::Hashable<lean_types::init::data::int::linear::Expr> as lean_types::init::prelude::HashableApi<lean_types::init::data::int::linear::Expr>>::mk(
        lean_obj::Value::into_obj(lean_meta_grind_arith_cutsat_inst_hashable_expr_lean_closure()))
}
}
