//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Order/StructId.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0).
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries are
//! generated (`ports.txt`, `gen/exports.rs`).

use crate::handles::{grind_ctx, sym};
slean_version::if_ge_4_36! {
    use lean_calls::lean::meta::sym::arith::classify::classify_order_q;
}
use lean_obj::Nat;
use lean_types::Option as LOption;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::GoalM;
use lean_types::prelude::*;

/// `getStructId? type`: the order structure id of `type` when the `order` option is on
/// (`Sym.Arith.classifyOrder?` classifies and caches in >= v4.36).
pub fn get_struct_id(g: &mut GoalM<'_>, ty: Expr) -> Result<LOption<Nat>, Exception> {
    slean_version::if_4_35! { if true { return held_4_35_get_struct_id(g, ty); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    if !grind_ctx(g).config().order() {
        return Ok(LOption::none());
    }
    slean_version::if_else_ge_4_36!({
        classify_order_q(sym(g), ty)
    } else {
        {
            lean_obj::import! {
                fn v435_get_struct_id_q(
                    m: &mut GoalM<'_>,
                    ty: Expr,
                ) -> core::result::Result<LOption<Nat>, lean_types::lean::exception::Exception> =
                    "l_Lean_Meta_Grind_Order_getStructId_x3f"(ty, m..10);
            }
            v435_get_struct_id_q(g, ty)
        }
    })
}

// ---- port-drift --route v4.35: the compiled originals of this file's ports held there ----
slean_version::if_4_35! {
    lean_obj::import! {
        /// `Lean.Meta.Grind.Order.getStructId?` on v4.35: its compiled original.
        fn held_4_35_get_struct_id(g: & mut GoalM < '_ >, ty: Expr) -> Result < LOption < Nat > , Exception > = "l_Lean_Meta_Grind_Order_getStructId_x3f"(ty, g..10);
    }
}
// ---- end of port-drift --route v4.35 ----
