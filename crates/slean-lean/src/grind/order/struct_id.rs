//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Order/StructId.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0).
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries are
//! generated (`ports.txt`, `gen/exports.rs`).

use crate::grind::handles::{grind_ctx, sym};

use lean_calls::lean::meta::sym::arith::classify::classify_order_q;

use lean_obj::Nat;
use lean_types::Option as LOption;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::GoalM;
use lean_types::prelude::*;

/// `getStructId? type`: the order structure id of `type` when the `order` option is on
/// (`Sym.Arith.classifyOrder?` classifies and caches in >= v4.36).
#[lean_obj::lean_export("Lean.Meta.Grind.Order.getStructId?", boxed, red_arg(x0, x3 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn get_struct_id(g: &mut GoalM<'_>, ty: Expr) -> Result<LOption<Nat>, Exception> {
    if !grind_ctx(g).config().order() {
        return Ok(LOption::none());
    }

    crate::sym::arith::classify::entry_classify_order_q(sym(g), ty)
}
