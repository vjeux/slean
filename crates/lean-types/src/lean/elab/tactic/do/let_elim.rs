//! Lean module `Lean.Elab.Tactic.Do.LetElim`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Tactic.Do.BVarUses")]
#[lean(skip(Elim))]
pub enum BVarUses {
    None,
    Some {
        uses: crate::init::data::vector::basic::Vector<crate::Boxed<Uses>>,
    },
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.Do.Uses")]
#[derive(LeanBEq, LeanInhabited, LeanOrd)]
#[lean(default = crate::lean::elab::tactic::r#do::let_elim::Uses::Zero)]
pub enum Uses {
    Zero,
    One,
    Many,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BVarUses;
}
