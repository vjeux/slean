//! Lean module `Lean.Meta.Tactic.Grind.Arith.CommRing.RingM`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.RingM.Context")]
pub struct Context {
    ring_id: lean_obj::Nat,
    check_coeff_dvd: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
}
