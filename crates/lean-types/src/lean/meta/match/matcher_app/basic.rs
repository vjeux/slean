//! Lean module `Lean.Meta.Match.MatcherApp.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.MatcherApp")]
pub struct MatcherApp {
    to_matcher_info: crate::lean::meta::r#match::matcher_info::MatcherInfo,
    matcher_name: crate::init::prelude::Name,
    matcher_levels: lean_obj::LArray<crate::lean::level::Level>,
    params: lean_obj::LArray<crate::lean::expr::Expr>,
    motive: crate::lean::expr::Expr,
    discrs: lean_obj::LArray<crate::lean::expr::Expr>,
    alts: lean_obj::LArray<crate::lean::expr::Expr>,
    remaining: lean_obj::LArray<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MatcherApp;
}
