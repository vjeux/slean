//! Lean module `Lean.Meta.LetToHave`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Meta.LetToHave.0.Lean.Meta.LetToHave.Context", trivial)]
pub struct Context {
    let_f_vars: crate::List<crate::lean::expr::FVarId>,
}

#[lean_obj::lean_struct("_private.Lean.Meta.LetToHave.0.Lean.Meta.LetToHave.Result")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Meta.LetToHave.instInhabitedResult"))]
#[lean(default = <Result as ResultApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none()))]
pub struct Result {
    expr: crate::lean::expr::Expr,
    #[lean("type?")]
    type_q: crate::Option<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("_private.Lean.Meta.LetToHave.0.Lean.Meta.LetToHave.State")]
pub struct State {
    count: lean_obj::Nat,
    results:
        crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::ExprStructEq, Result>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct Result;
    pub struct State;
}
