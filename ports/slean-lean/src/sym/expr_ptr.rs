//! Port of Lean v4.35.0's `src/Lean/Meta/Sym/ExprPtr.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): pointer equality and pointer hashes of hash-consed expressions.
//!
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes). Containers keyed by `ExprPtr` use lean-types' `HashEq` for it.

use lean_types::lean::expr::Expr;

/// `isSameExpr a b`: pointer equality (all expressions in the e-graph are hash-consed).
#[lean_obj::lean_export("Lean.Meta.Sym.isSameExpr", boxed)]
pub fn is_same_expr(a: &Expr, b: &Expr) -> bool {
    a.ptr_eq(b)
}

/// `hashPtrExpr e`: the address shifted right by 3.
#[lean_obj::lean_export("Lean.Meta.Sym.hashPtrExpr", boxed)]
pub fn hash_ptr_expr(e: &Expr) -> u64 {
    (e.obj().addr() >> 3) as u64
}

// ----- `instHashableExprPtr`, `instBEqExprPtr` (`ExprPtr` is its one field, unboxed): closures
// of their exported lambdas.

/// `instHashableExprPtr._lam_0 k`: `hashPtrExpr k.expr`.
#[lean_obj::lean_export("Lean.Meta.Sym.instHashableExprPtr._lam_0", boxed)]
pub fn entry_inst_hashable_expr_ptr_lam_0(k: &lean_obj::Obj) -> u64 {
    hash_ptr_expr(<Expr as lean_obj::Value>::cast_ref(k))
}

/// `instBEqExprPtr._lam_0 k₁ k₂`: `isSameExpr k₁.expr k₂.expr`.
#[lean_obj::lean_export("Lean.Meta.Sym.instBEqExprPtr._lam_0", boxed)]
pub fn entry_inst_beq_expr_ptr_lam_0(a: &lean_obj::Obj, b: &lean_obj::Obj) -> u8 {
    use lean_obj::Value;
    u8::from(is_same_expr(Expr::cast_ref(a), Expr::cast_ref(b)))
}

lean_obj::import! {
    pap fn hashable_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed" / 1;
    pap fn beq_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed" / 2;
}

/// `instHashableExprPtr`: `⟨hash⟩` (a one-field structure: the closure itself).
#[lean_obj::lean_export("Lean.Meta.Sym.instHashableExprPtr", module = "Lean.Meta.Sym.ExprPtr")]
pub fn inst_hashable_expr_ptr() -> lean_obj::Obj {
    lean_obj::Value::into_obj(hashable_pap())
}

/// `instBEqExprPtr`: `⟨beq⟩`.
#[lean_obj::lean_export("Lean.Meta.Sym.instBEqExprPtr", module = "Lean.Meta.Sym.ExprPtr")]
pub fn inst_beq_expr_ptr() -> lean_obj::Obj {
    lean_obj::Value::into_obj(beq_pap())
}
