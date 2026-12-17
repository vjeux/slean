//! Lean module `Lean.Meta.Tactic.Grind.PP`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("_private.Lean.Meta.Tactic.Grind.PP.0.Lean.Meta.Grind.Result")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Meta.Grind.instInhabitedResult"))]
#[lean(default = crate::lean::meta::tactic::grind::pp::Result::Num)]
pub enum Result {
    Num,
    Cast,
    No,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
