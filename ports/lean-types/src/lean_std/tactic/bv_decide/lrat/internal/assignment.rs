//! Lean module `Std.Tactic.BVDecide.LRAT.Internal.Assignment`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Std.Tactic.BVDecide.LRAT.Internal.Assignment")]
#[derive(LeanInhabited, LeanDecidableEq, LeanBEq)]
#[lean(
    skip(Elim),
    decl(DecidableEq = "Std.Tactic.BVDecide.LRAT.Internal.instDecidableEqAssignment")
)]
#[lean(default = crate::lean_std::tactic::bv_decide::lrat::internal::assignment::Assignment::Pos)]
pub enum Assignment {
    Pos,
    Neg,
    Both,
    Unassigned,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Assignment;
}
