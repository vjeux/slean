//! Lean module `Lean.Meta.Transform`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.TransformStep")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <TransformStep as TransformStepApi>::done(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub enum TransformStep {
    Done {
        e: crate::lean::expr::Expr,
    },
    Visit {
        e: crate::lean::expr::Expr,
    },
    Continue {
        #[lean("e?")]
        e_q: crate::Option<crate::lean::expr::Expr>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TransformStep;
}
