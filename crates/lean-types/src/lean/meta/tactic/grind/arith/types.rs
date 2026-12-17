//! Lean module `Lean.Meta.Tactic.Grind.Arith.Types`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.State", structure)]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk_())]
pub enum State {
    #[lean(fn = mk_)]
    Mk,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}
