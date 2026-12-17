//! Lean module `Lean.Elab.Tactic.Conv.Pattern`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Tactic.Conv.PatternMatchState")]
pub enum PatternMatchState {
    All {
        subgoals: lean_obj::LArray<crate::lean::expr::MVarId>,
    },
    Occs {
        subgoals: lean_obj::LArray<crate::Prod<lean_obj::Nat, crate::lean::expr::MVarId>>,
        idx: lean_obj::Nat,
        remaining: crate::List<crate::Prod<lean_obj::Nat, lean_obj::Nat>>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PatternMatchState;
}
