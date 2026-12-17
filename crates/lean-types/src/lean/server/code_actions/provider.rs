//! Lean module `Lean.Server.CodeActions.Provider`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.CodeAction.FindTacticResult")]
pub enum FindTacticResult {
    Tactic(crate::List<crate::Prod<crate::init::prelude::Syntax, lean_obj::Nat>>),
    TacticSeq {
        preferred: bool,
        insert_idx: lean_obj::Nat,
        #[lean("a._@._internal._hyg.0")]
        a2: crate::List<crate::Prod<crate::init::prelude::Syntax, lean_obj::Nat>>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FindTacticResult;
}
