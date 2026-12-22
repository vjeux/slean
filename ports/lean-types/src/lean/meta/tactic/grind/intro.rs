//! Lean module `Lean.Meta.Tactic.Grind.Intro`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum(
    "_private.Lean.Meta.Tactic.Grind.Intro.0.Lean.Meta.Grind.IntroResult",
    carries
)]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Meta.Grind.instInhabitedIntroResult"))]
#[lean(default = <IntroResult as IntroResultApi>::done(<crate::lean::meta::tactic::grind::types::Goal as crate::derive::Inhabited>::default_value()))]
pub enum IntroResult {
    Done {
        goal: crate::lean::meta::tactic::grind::types::Goal,
    },
    NewHyp {
        fvar_id: crate::lean::expr::FVarId,
        goal: crate::lean::meta::tactic::grind::types::Goal,
    },
    NewDepHyp {
        goal: crate::lean::meta::tactic::grind::types::Goal,
    },
    NewLocal {
        fvar_id: crate::lean::expr::FVarId,
        goal: crate::lean::meta::tactic::grind::types::Goal,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct IntroResult;
}
