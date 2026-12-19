lean_obj::import! {
    /// `Lean.Meta.whnf`
    #[slot]
    pub fn whnf(m: &mut lean_types::monad::MetaM<'_>, a0: lean_types::lean::expr::Expr) -> core::result::Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> = "lean_whnf"(a0, m..4 owned(0, 1, 2, 3));
    /// `Lean.Meta.inferType`
    #[slot]
    pub fn infer_type(m: &mut lean_types::monad::MetaM<'_>, a0: lean_types::lean::expr::Expr) -> core::result::Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> = "lean_infer_type"(a0, m..4 owned(0, 1, 2, 3));
}
