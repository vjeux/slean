//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/ExprPtr.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): pointer equality and pointer hashes of hash-consed expressions.
//!
//! Safe code over lean-types handles; its C entries are generated (`ports.txt`,
//! `gen/exports.rs`). Containers keyed by `ExprPtr` use lean-types' `HashEq` for it.

use lean_types::lean::expr::Expr;

/// `isSameExpr a b`: pointer equality (all expressions in the e-graph are hash-consed).
pub fn is_same_expr(a: &Expr, b: &Expr) -> bool {
    a.ptr_eq(b)
}

/// `hashPtrExpr e`: the address shifted right by 3.
pub fn hash_ptr_expr(e: &Expr) -> u64 {
    (e.obj().addr() >> 3) as u64
}
