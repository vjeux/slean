//! Lean module `Lean.Meta.Tactic.Grind.CheckResult`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.Grind.CheckResult")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::meta::tactic::grind::check_result::CheckResult::None)]
pub enum CheckResult {
    None,
    Progress,
    Propagated,
    Closed,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
