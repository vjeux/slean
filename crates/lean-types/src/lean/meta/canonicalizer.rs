//! Lean module `Lean.Meta.Canonicalizer`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Canonicalizer.ExprVisited", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <ExprVisited as ExprVisitedApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct ExprVisited {
    e: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Canonicalizer.State")]
pub struct State {
    cache: crate::lean_std::data::hash_map::raw::Raw<ExprVisited, crate::Boxed<u64>>,
    key_to_exprs: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Boxed<u64>,
        crate::List<crate::lean::expr::Expr>,
    >,
}

/// `Hash`/`Eq` of [`ExprVisited`] from Lean's instances (spec 026 FR8).
impl lean_obj::HashEq for kinds::ExprVisited {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Meta_Canonicalizer_instHashableExprVisited___lam__0(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Meta_Canonicalizer_instBEqExprVisited___lam__0(a, b)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ExprVisited;
    pub struct State;
}
