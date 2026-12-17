//! Lean module `Lean.Elab.Tactic.Do.VCGen.Split`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Tactic.Do.SplitInfo")]
#[derive(LeanInhabited)]
#[lean(default = <SplitInfo as SplitInfoApi>::ite(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub enum SplitInfo {
    Ite {
        e: crate::lean::expr::Expr,
    },
    Dite {
        e: crate::lean::expr::Expr,
    },
    Cond {
        e: crate::lean::expr::Expr,
    },
    Matcher {
        matcher_app: crate::lean::meta::r#match::matcher_app::basic::MatcherApp,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SplitInfo;
}
