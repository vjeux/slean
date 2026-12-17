lean_obj::import! {
    /// `Lean.Expr.eqv`
    #[slot]
    pub fn eqv(a0: &lean_types::lean::expr::Expr, b1: &lean_types::lean::expr::Expr) -> bool = "lean_expr_eqv";
    /// `Lean.Expr.dbgToString`
    #[slot]
    pub fn dbg_to_string(e0: &lean_types::lean::expr::Expr) -> lean_obj::LString = "lean_expr_dbg_to_string";
    /// `Lean.Expr.hashEx`
    #[slot]
    pub fn hash_ex(a0: lean_types::lean::expr::Expr) -> u64 = "lean_expr_hash";
}
