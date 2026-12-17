lean_obj::import! {
    /// `Lean.instantiateLevelMVarsImp`
    #[slot]
    pub fn instantiate_level_m_vars_imp(mctx0: lean_types::lean::metavar_context::MetavarContext, l1: lean_types::lean::level::Level) -> lean_types::Prod<lean_types::lean::metavar_context::MetavarContext, lean_types::lean::level::Level> = "lean_instantiate_level_mvars";
    /// `Lean.instantiateExprMVarsImp`
    #[slot]
    pub fn instantiate_expr_m_vars_imp(mctx0: lean_types::lean::metavar_context::MetavarContext, e1: lean_types::lean::expr::Expr) -> lean_types::Prod<lean_types::lean::metavar_context::MetavarContext, lean_types::lean::expr::Expr> = "lean_instantiate_expr_mvars";
}
