//! Lean module `Lean.PrettyPrinter.Delaborator.TopDownAnalyze`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.Context")]
#[derive(LeanInhabited)]
#[lean(default = <TopDownAnalyzeContext as TopDownAnalyzeContextApi>::mk(false, false, false, false, <crate::lean::sub_expr::SubExpr as crate::derive::Inhabited>::default_value()))]
pub struct TopDownAnalyzeContext {
    knows_type: bool,
    knows_level: bool,
    in_bottom_up: bool,
    parent_is_app: bool,
    sub_expr: crate::lean::sub_expr::SubExpr,
}

#[lean_obj::lean_struct("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.State")]
pub struct TopDownAnalyzeState {
    annotations: crate::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::Nat,
        crate::lean::data::options::Options,
    >,
    postponed: lean_obj::LArray<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TopDownAnalyzeContext;
    pub struct TopDownAnalyzeState;
}
