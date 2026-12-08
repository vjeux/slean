//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/ExprPtr.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): pointer equality and pointer hashes of hash-consed expressions.
//!
//! Safe code over lean-types handles; its C entries are generated (`ports.txt`,
//! `gen/exports.rs`). `EXPR_PTR` keys slean-leanobj's raw containers for the ports not yet on
//! lean-containers (which has `ExprPtr`'s own `HashEq`).

use lean_types::lean::expr::Expr;
use slean_leanobj::compiled::O;

/// `isSameExpr a b`: pointer equality (all expressions in the e-graph are hash-consed).
pub fn is_same_expr(a: &Expr, b: &Expr) -> bool {
    a.ptr_eq(b)
}

/// `hashPtrExpr e`: the address shifted right by 3.
pub fn hash_ptr_expr(e: &Expr) -> u64 {
    (e.obj().addr() >> 3) as u64
}

/// [`hash_ptr_expr`] of a raw expression, for the raw containers.
pub fn hash_ptr_raw(e: O) -> u64 {
    (e as usize >> 3) as u64
}

unsafe fn ptr_hash_ops(e: O) -> u64 {
    hash_ptr_raw(e)
}

unsafe fn ptr_eq_ops(a: O, b: O) -> bool {
    std::ptr::eq(a, b)
}

/// `ExprPtr`'s `Hashable` and `BEq`, for the raw containers keyed by it.
pub const EXPR_PTR: slean_leanobj::containers::KeyOps = slean_leanobj::containers::KeyOps {
    hash: ptr_hash_ops,
    eq: ptr_eq_ops,
};
