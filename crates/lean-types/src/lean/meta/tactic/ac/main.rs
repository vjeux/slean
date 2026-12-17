//! Lean module `Lean.Meta.Tactic.AC.Main`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.AC.PreContext")]
#[derive(LeanInhabited)]
#[lean(default = <PreContext as PreContextApi>::mk(lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none()))]
pub struct PreContext {
    id: lean_obj::Nat,
    op: crate::lean::expr::Expr,
    assoc: crate::lean::expr::Expr,
    comm: crate::Option<crate::lean::expr::Expr>,
    idem: crate::Option<crate::lean::expr::Expr>,
}

#[lean_obj::lean_enum("Lean.Meta.AC.PreExpr")]
pub enum PreExpr {
    Op { lhs: PreExpr, rhs: PreExpr },
    Var { e: crate::lean::expr::Expr },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PreContext;
    pub struct PreExpr;
}
