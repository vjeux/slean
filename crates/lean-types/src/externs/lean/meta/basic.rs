lean_obj::import! {
    /// `Lean.Meta.whnf`
    #[slot]
    pub fn whnf(m: &mut lean_types::monad::MetaM<'_>, a0: lean_types::lean::expr::Expr) -> core::result::Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> = "lean_whnf"(a0, m..4 owned(0, 1, 2, 3));
    /// `Lean.MVarId.checkedAssign`
    #[slot]
    pub fn checked_assign(m: &mut lean_types::monad::MetaM<'_>, mvar_id0: lean_types::lean::expr::MVarId, val1: lean_types::lean::expr::Expr) -> core::result::Result<bool, lean_types::lean::exception::Exception> = "lean_checked_assign"(mvar_id0, val1, m..4 owned(0, 1, 2, 3));
    /// `Lean.Meta.inferType`
    #[slot]
    pub fn infer_type(m: &mut lean_types::monad::MetaM<'_>, a0: lean_types::lean::expr::Expr) -> core::result::Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> = "lean_infer_type"(a0, m..4 owned(0, 1, 2, 3));
}
